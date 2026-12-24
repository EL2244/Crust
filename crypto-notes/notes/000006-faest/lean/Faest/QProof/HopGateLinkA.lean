import Faest.QProof.HopGateDefs
import Faest.QProof.HopGateEv
import Faest.Proof.G2SimLift
import Faest.Proof.Encode
import Faest.Proof.VoleT3
/-! `qSimRun` as a run with the oracle as state. -/
namespace Faest
open Prog hiding pure bind
open HG0
namespace Ctx
namespace HG
variable {C : Ctx}

def gateOv (sel : C.Key → Bool) (recs : List (QRec C)) (q : Query) : Option C.Ans :=
  let iv := ofBits 128 q.inp
  let e := (ofBits 32 (q.inp.drop 128)).toNat
  let X : C.Key := ofBits _ (q.inp.drop 160)
  if q.tag = .H5 ∧ e < C.P.nmult ∧ q.inp = C.h5Input iv e X then
    recs.findSome? fun r =>
      let k' := X ^^^ r.masks.vals.getD e 0
      if r.masks.iv = iv ∧ sel k' then some (r.gate e k') else none
  else none

theorem override_eq (sel) (st : QSt C) (q) :
    C.override sel st q = (st.prog.lookup q).or (gateOv sel st.recs q) := rfl

def recOf (h : Hd C) (t : Transcript C) (g : C.Gate) : QRec C :=
  ⟨h.mu, h.a1.setWidth _, h.a2.setWidth _, (C.outOf t h.a3).map Signature.toBits,
    ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, g⟩

def push (h : Hd C) (t : Transcript C) (g : C.Gate) (st : QSt C) : QSt C :=
  ⟨progW C h t ++ st.prog, recOf h t g :: st.recs⟩

def view (st : QSt C) : V C := (st.view, false)

def PInv (st : QSt C) : Prop := ∀ e ∈ st.prog, e.1.tag ≠ .H5

theorem pinv_push (h t g) {st : QSt C} (hs : PInv st) : PInv (push h t g st) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · simp only [progW, q3Of, List.mem_cons, List.mem_map] at he
    rcases he with rfl | rfl | ⟨p, _, rfl⟩ <;> simp [q1Of, q2Of]
  · exact hs e he

theorem lookup_mem' {c : Cache C.P.M} {q a} (h : c.lookup q = some a) : (q, a) ∈ c := by
  induction c with
  | nil => cases h
  | cons e c ih =>
    obtain ⟨x, b⟩ := e
    by_cases e : q = x
    · subst e; rw [lookup_cons_self] at h; cases h; exact List.mem_cons_self
    · rw [lookup_cons_ne e] at h; exact List.mem_cons_of_mem _ (ih h)

theorem ovr_push {sel h t g} {st : QSt C} (hs : PInv st) (ws : Cache C.P.M) (hw : ∀ e ∈ ws, e.1.tag = .H5)
    (hg : ∀ q, gateOv sel (recOf h t g :: st.recs) q = (ws.lookup q).or (gateOv sel st.recs q)) (H) :
    ovr (C.override sel (push h t g st)) H = wr (progW C h t ++ ws) (ovr (C.override sel st) H) := by
  funext q
  simp only [wr, ovr, override_eq, push, hg, List.lookup_append]
  cases (progW C h t).lookup q with
  | some a => rfl
  | none =>
    cases e : ws.lookup q with
    | none => simp
    | some a =>
      cases e' : st.prog.lookup q with
      | none => simp
      | some b => exact absurd (hw (q, a) (lookup_mem' e)) (hs (q, b) (lookup_mem' e'))

theorem atMost_sampleUntil (T : Query → Bool) (n : Nat) : AtMost (S := C.O) T (C.sampleUntil n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro i
    simp only [Prog.bind]
    split
    · trivial
    · exact AtMost.bind (n := 0) (m := 0) ih fun _ => trivial

theorem qrun_thru {α : Type} (sel) (st : QSt C) (p : Prog C.O α) :
    C.qrun (ask (S := C.O)) (C.override sel) st p = thru (C.override sel st) p := by
  unfold qrun thru
  congr 1; funext q; cases C.override sel st q <;> rfl

theorem qSign_eq (sel pk) (body : C.QBody C.O) (msg) (st : QSt C) :
    C.qSign (ask (S := C.O)) (C.override sel) pk body msg st =
      (thru (C.override sel st) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu =>
      (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 => (C.sampleUntil (2 ^ 32)).bind fun a3 =>
      (body mu (C.chalOf a3) (a1.setWidth _) (a2.setWidth _)).bind fun p =>
      (thru (C.override sel st) p).bind fun tg =>
        .pure ((C.outOf tg.1 a3).map Signature.toBits, push ⟨mu, a1, a2, a3⟩ tg.1 tg.2 st) := by
  unfold qSign
  simp only [bind_eq, pure_eq, qrun_thru]
  refine congrArg _ (funext fun mu => congrArg _ (funext fun a1 => congrArg _ (funext fun a2 =>
    congrArg _ (funext fun a3 => congrArg _ (funext fun p => congrArg _ (funext fun tg => ?_))))))
  obtain ⟨t, g⟩ := tg
  simp only [push, recOf]
  rw [outOf, apply_ite (Option.map Signature.toBits)]
  rfl

theorem ev_qSign (sel pk) (body : C.QBody C.O) (msg) (st : QSt C) (H) (F : Option Bits × QSt C → Rat) :
    (C.qSign (ask (S := C.O)) (C.override sel) pk body msg st).ev H F =
      (head C pk msg).ev (ovr (C.override sel st) H) fun h =>
        (body h.mu (C.chalOf h.a3) (h.a1.setWidth _) (h.a2.setWidth _)).ev H fun p =>
          p.ev (ovr (C.override sel st) H) fun tg =>
            F ((C.outOf tg.1 h.a3).map Signature.toBits, push h tg.1 tg.2 st) := by
  rw [qSign_eq]
  simp only [head, ev_bind, ev_thru, ev_bits, ev_pure]
  refine congrArg _ (funext fun mu => avg_congr fun a1 => avg_congr fun a2 => ?_)
  exact ev_free (T := fun _ => true) (atMost_sampleUntil _ _) (fun _ h => nomatch h) _

theorem all_qSign (sel pk) (body : C.QBody C.O) (msg) {st : QSt C} (hs : PInv st) :
    All (fun r => PInv r.2) (C.qSign (ask (S := C.O)) (C.override sel) pk body msg st) := by
  rw [qSign_eq]
  refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall
    (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2
    (all_of_forall (fun _ => pinv_push _ _ _ hs) _)) _)) _)) _)) _)) _)

/-- The common part of both links. -/
theorem link_gen (sel k pk) (body : C.QBody C.O) (prog : Bool) {d α} (A : QProg C.WSig C.P.M d α) (fin) (H)
    (hb : ∀ (h : Hd C) (st : QSt C) (F : Option Bits → V C → Fn C.P.M → Rat), PInv st →
      ((body h.mu (C.chalOf h.a3) (h.a1.setWidth _) (h.a2.setWidth _)).ev H fun p =>
          p.ev (ovr (C.override sel st) H) fun tg =>
            F ((C.outOf tg.1 h.a3).map Signature.toBits) (view (push h tg.1 tg.2 st))
              (ovr (C.override sel (push h tg.1 tg.2 st)) H)) =
      (coins C (C.revealed (C.chalOf h.a3)).length).ev (ovr (C.override sel st) H) fun ω =>
        (mid C k pk prog false h ω (view st)).ev (ovr (C.override sel st) H) fun r =>
          F r.1 r.2.1 (wr r.2.2 (ovr (C.override sel st) H))) :
    (C.qSimRun (ask (S := C.O)) (C.override sel) pk body A fin).run H (qinit d) b2r =
      val C k pk prog false A fin H := by
  unfold QProg.run qSimRun val
  rw [runK_bind]
  refine (sim_runA _ (C.override sel) (hW C k pk prog false) view PInv H ?_ ?_ A _
    (finK C fin) ?_ {} (fun _ h => nomatch h) _).trans ?_
  · intro q s hs
    cases q with
    | ro q => exact all_bind.2 (all_of_forall (fun _ => hs) _)
    | sign msg => exact all_qSign sel pk body msg hs
  · intro q s F hs
    cases q with
    | ro q =>
      simp only [qSimOracles, qrun_thru, ev_bind, ev_thru, hW]
      rfl
    | sign msg =>
      refine (ev_qSign sel pk body msg s H _).trans ?_
      simp only [hW, sgn, ev_bind]
      exact congrArg _ (funext fun h => hb h s F hs)
  · intro a s χ _
    simp only [runK_ofProg, finK, finP, ev_bind, ev_pure, qrun_thru,
      ev_thru, view, Bool.not_false, Bool.true_and]
  · have : ovr (C.override sel {}) H = H := by
      funext q; simp only [ovr, override_eq, gateOv]; simp
    rw [this]; rfl

end HG
end Ctx
end Faest
