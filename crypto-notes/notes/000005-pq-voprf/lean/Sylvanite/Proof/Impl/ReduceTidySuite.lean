import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceTidy
import Sylvanite.Proof.Impl.ReduceVictimDefs
import Sylvanite.Proof.Math.Cost.DummyLaw
import Sylvanite.Proof.Math.Final.PoprfSuites
import Sylvanite.Proof.Math.Final.Lengths
/-!
Sylvanite's answers are short, so a forger on strings that simulates a typed one up to `ε` wins as often, up to `ε`.
-/
open ENNReal
namespace Sylvanite.Final.Setting
open Impl Cost Scheme Model Privacy Suite
open Sylvanite.Comp hiding pure
open Function (partialInv)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- Keys and requests are short, and so are batches. -/
structure Short : Prop where
  lens : T.Lens
  req : ∀ H ck t xs rnd n r st, ((C.seeding N).blindN ck t xs rnd).val H = some (n, some (r, st)) →
    (T.W.req r).length < 2 ^ 20
  tries : P.blindTries < 256
  main : P.nMain ≤ 1000

theorem brief_of_cut {b : Bytes} (e : cut b = b) : Brief b := by
  unfold cut at e; split_ifs at e with h
  · exact h.le.trans (by norm_num)
  · simp [← e]

theorem every_right {α} {H : ∀ q, TR C N q} {c : (C.seeding N).M α} {p : α → Prop}
    (h : Every (fun q => H (.inr q)) c p) : Every H (liftR c) p := by
  rwa [Every, eval_liftR']

theorem every_retryN {Q α : Type} {R : Q → Type} {H : ∀ q, R q} (c : Comp Q R (Option α)) (n) :
    Every H (retryN c n) (·.1 ≤ n) := by
  induction n with
  | zero => exact .pure le_rfl
  | succ n ih =>
    refine Every.triv.bind ?_
    rintro (_ | a) -
    exacts [.map (ih.mono fun _ h => Nat.succ_le_succ h), .pure (by simp)]

theorem every_firstSomeN {Q α τ : Type} {R : Q → Type} {H : ∀ q, R q} (c : τ → Comp Q R (Option α)) (l) :
    Every H (Seeding.firstSomeN c l) (·.1 ≤ l.length) := by
  induction l with
  | nil => exact .pure le_rfl
  | cons a l ih =>
    refine Every.triv.bind ?_
    rintro (_ | a) -
    exacts [.map (ih.mono fun _ h => Nat.succ_le_succ h), .pure (by simp)]

include T in
theorem det_blindSeeded (ck t xs rnd) : ((C.seeding N).blindN ck t xs rnd).Det := by
  have d : ∀ q, (Seeding.extra (Z := C.seeding N) q).Det := fun _ => .ask _
  refine Det.bind (Det.bind (d _) fun _ => Det.bind (Suite.det_forFin fun _ => ?_) fun _ =>
    Suite.det_forFin fun _ => ?_) fun ts => det_zlift (Det.bind (det_hash _) fun r => ?_)
  · exact d _
  · exact d _
  split
  swap; · exact .pure _
  refine (Suite.det_forFin fun _ => (det_hash _).map _).bind fun x => ?_
  split_ifs
  · exact .pure _
  refine det_liftCl ?_
  generalize List.ofFn ts = l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    refine Det.bind ?_ fun o => by cases o; exacts [ih.map _, .pure _]
    unfold Seeding.blindAttempt
    dsimp only
    split
    swap; · exact .pure _
    split
    swap; · exact .pure _
    refine (T.detCl ..).bind fun π => ?_
    cases π
    · exact .pure _
    · dsimp only; split_ifs <;> exact .pure _

theorem every_val {Q α : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} (d : c.Det) :
    Every H c fun a => c.val H = some a := fun a ha => by
  obtain ⟨b, e⟩ := d.eval_pure (H := H)
  rw [e] at ha; exact d.val_of_eval ((PMF.mem_support_pure_iff _ _).1 ha ▸ e)

variable {T} (h : T.Short)
include h

theorem brief_resp (r) : Brief (T.W.resp r) := by
  have : (C.suite N).P.nMain ≤ 1000 := h.main
  show (C.encResponse N r).length ≤ _
  rw [Consts.encResponse, List.length_append, Params.length_encFs]
  have : ((r.hc.map fun d => encD d).getD []).length ≤ num(digestBytes) := by
    cases r.hc; exacts [Nat.zero_le _, (length_encD _).le]
  omega

theorem tidyT (H : ∀ q, TR C N q) : Tidy T.sch T.lst T.sim (echo T.W T.Good) H
    fun k => Brief k.2 ∧ Brief (T.W.pk (k.1.pk, k.1.π)) where
  keyGen s := by
    dsimp only [sch, typed]; split
    · exact .pure ⟨by simp [attempts], nofun⟩
    rename_i s _
    refine every_right (Every.bind (P := fun x => x.1 = 0 ∧ ((C.seeding N).keyGen s).val _ = some x.2)
      (.map ((every_val (det_keyGen T s)).mono fun _ e => ⟨rfl, e⟩)) ?_)
    rintro ⟨_, _ | ⟨a, k⟩⟩ ⟨rfl, e⟩
    · exact .pure ⟨by simp, nofun⟩
    have b := brief_of_cut (h.lens.pk _ _ _ _ e)
    refine Every.triv.bind fun d _ => .pure ⟨by simp, ?_⟩
    rintro _ ⟨⟩
    exact ⟨⟨by
      have := length_encD d; have := length_encD k.kid
      simp [Consts.encSk, Consts.header, length_encD]; omega, b⟩, b⟩
  names k a := ⟨a.1, (congrArg (· + 1) (length_encD k.1.kid)).le.trans (by norm_num)⟩
  upkeep k a := .pure ⟨by simp, brief_some a.2⟩
  blindEval k t r := every_right (.map (by
    unfold Seeding.wEvaluate; split
    · exact .map (.of_all fun o => ⟨by simp, by cases o; exacts [nofun, brief_some (brief_resp h _)]⟩)
    · exact .pure ⟨by simp, nofun⟩))
  evaluate k t x := .map (every_right (.map (.of_all fun o =>
    ⟨by simp, by cases o; exacts [nofun, brief_some (by simp [length_encD])]⟩)))
  verify k t x y := every_right (.map (by
    unfold Seeding.wPrf; split
    · rename_i a b ea eb
      exact .of_all fun o => ⟨by simp, fun _ =>
        ⟨partialInv_some ea ▸ a.1.2, partialInv_some eb ▸ b.2⟩⟩
    · exact .pure ⟨by simp, fun e => nomatch (of_decide_eq_true (p := none = some y) e)⟩))
  validate pk r := .map (every_right (.map (.of_all fun o => by simp [expect])))
  blind k t xs := Every.triv.bind fun rnd _ => .map (every_right (by
    show Every _ (Seeding.wBlind ..) _
    unfold Seeding.wBlind; split
    swap; · exact .pure ⟨by simp, nofun⟩
    rename_i a b _ _
    refine .map fun o ho => ⟨?_, ?_⟩
    · revert o ho
      show Every _ _ _
      refine Every.triv.bind fun ts _ => ?_
      rw [Every, Seeding.eval_lift]
      refine Every.triv.bind fun r _ => ?_
      split
      swap; · exact .pure (by simp)
      refine Every.triv.bind fun x _ => ?_
      split_ifs
      · exact .pure (by simp)
      · intro o ho; rw [eval_liftCl] at ho
        exact (every_firstSomeN _ _ o ho).trans_lt (by rw [List.length_ofFn]; exact h.tries)
    · have e := every_val (T.det_blindSeeded _ _ _ _) o ho
      obtain ⟨n, _ | ⟨r, st⟩⟩ := o
      · nofun
      rintro _ ⟨⟩
      exact (h.req _ _ _ _ _ _ _ _ e).le.trans (by norm_num)))
  finalize st r := by
    rcases st with _ | st
    · exact .pure ⟨by simp [attempts], nofun⟩
    refine .map (every_right (.map (.of_all fun o => ⟨by simp, ?_⟩)))
    rcases o with _ | y
    · nofun
    · rintro _ ⟨⟩
      refine ⟨by rw [List.length_ofFn]; exact h.main, fun x hx => ?_⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (length_encD _).le.trans (by norm_num)
  start k t l := by
    dsimp only [sim, clientSim]; split
    swap; · exact .pure ⟨by simp, nofun⟩
    split_ifs with c
    · exact .pure ⟨by simp, nofun⟩
    refine .map (every_right fun o ho => ?_)
    rw [Seeding.eval_lift] at ho
    refine ⟨?_, ?_⟩
    · revert o ho
      show Every _ _ _
      unfold dummyBlind
      refine Every.triv.bind fun r _ => ?_
      split
      · intro o ho; rw [eval_liftCl] at ho
        exact (every_retryN _ _ o ho).trans_lt h.tries
      · exact .pure (by simp)
    · obtain ⟨n, _ | ⟨r, z⟩⟩ := o
      · nofun
      rintro _ ⟨⟩
      exact ⟨brief_of_cut (h.lens.dummy _ _ _ _ _ _ ho), by have := h.main; push Not at c; omega⟩
  finish st r := by
    rcases st with _ | ⟨kid, t, ct, z⟩
    · exact .pure (by simp)
    dsimp only [sim, clientSim]; split
    exacts [.pure (by simp), .map (.of_all fun _ => by simp)]
  reply st := every_right (by
    rcases st with _ | ⟨kid, t, ct, z⟩
    exacts [.pure (by simp), .map (.of_all fun _ => brief_resp h _)])
  again pk t r y := .map (every_right (by
    unfold Final.again; split
    swap; · exact .pure ⟨by simp, nofun⟩
    refine Every.triv.bind fun o _ => ?_
    split
    swap; · exact .pure ⟨by simp, nofun⟩
    rw [Every, Seeding.eval_lift]
    refine Every.triv.bind fun r _ => ?_
    split
    swap; · exact .pure ⟨by simp, nofun⟩
    exact .map (.of_all fun b => ⟨by simp, by cases b <;> simp⟩)))
  permit r t n := by
    dsimp only [lst, lastT]; split
    swap; · exact .pure ⟨by simp, nofun⟩
    rename_i a _ ea
    split_ifs with c
    · exact .pure ⟨by simp, nofun⟩
    · exact .map (.of_all fun _ => ⟨by simp, fun _ => ⟨partialInv_some ea ▸ a.1.2, by omega⟩⟩)
  verdict _ _ _ _ _ := .pure (by simp)
  out y hy := by
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; simp [length_encD]

omit h in
theorem every_lower {α} {O} {c : Comp (TQ C N) (TR C N) α} {p : α → Prop} (e : Every (T.ext O) c p) :
    Every (R := fun _ => Block) O (c.subst T.β.lower) p := fun a ha => e a (T.eval_subst_lower O c ▸ ha)

theorem tidy (O : Bytes → Block) : Tidy T.strS T.strL T.strX T.strE O
    fun k => Brief k.2 ∧ Brief (T.W.pk (k.1.pk, k.1.π)) :=
  have t := tidyT h (T.ext O)
  { keyGen := fun _ => every_lower (t.keyGen _), names := t.names
    upkeep := fun _ a => every_lower (t.upkeep _ a), blindEval := fun _ _ _ => every_lower (t.blindEval _ _ _)
    evaluate := fun _ _ _ => every_lower (t.evaluate _ _ _)
    verify := fun _ _ _ _ => every_lower (t.verify _ _ _ _)
    validate := fun _ _ => every_lower (t.validate _ _), blind := fun _ _ _ => every_lower (t.blind _ _ _)
    finalize := fun _ _ => every_lower (t.finalize _ _), start := fun _ _ _ => every_lower (t.start _ _ _)
    finish := fun _ _ => every_lower (t.finish _ _), reply := fun _ => every_lower (t.reply _)
    again := fun _ _ _ _ => every_lower (t.again _ _ _ _)
    permit := fun _ _ _ => every_lower (t.permit _ _ _)
    verdict := fun _ _ _ _ _ => every_lower (t.verdict _ _ _ _ _), out := t.out }

/-- The servers answer well while their keys are those of KeyGen. -/
theorem servers_good (O g) (s : T.strS.fresh.Servers)
    (hs : ∀ k, some k ∈ s.keys → Brief k.1.2 ∧ Brief (T.W.pk (k.1.1.pk, k.1.1.π))) :
    ∀ o ∈ ((T.strS.fresh.servers g s).eval O).support, Forger.Good g o.1 ∧
      ∀ k, some k ∈ o.2.keys → Brief k.1.2 ∧ Brief (T.W.pk (k.1.1.pk, k.1.1.π)) :=
  (tidy h O).servers g s hs

/-- Good answers to calls of the servers. -/
def _root_.Sylvanite.Impl.GoodAbove :
    ∀ q : Bytes ⊕ Srv, SumR (fun _ => Block) (Srv.Ans ℕ) q → Prop
  | .inl _, _ => True
  | .inr q, r => Forger.Good q r

/-- The typed answers that `O` gives. -/
noncomputable abbrev typedOf (T : Setting C N) (O : Bytes → Block) := T.β.typedFn O

omit h in
theorem parse_two (b) (e : two b = false) : T.lst.parse (.inl b) = none := by
  show Option.map _ (partialInv (h2In C) b) = none
  rw [Option.map_eq_none_iff, partialInv_none]
  rintro ⟨k, rfl⟩
  have g : ∀ (w : BitVec 64) (r : Bytes), two (Fips202.bytesOfLane w ++ r) =
      decide (((w >>> 32).setWidth 8).toNat = 2) := fun w r => by
    simp [two, Fips202.bytesOfLane, List.range_succ]
  have : two (h2In C k) = true := by
    refine (g _ _).trans (decide_eq_true ?_)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, tg, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [this] at e; cases e

/-- **The typed forger against the forger on strings**, for adversaries that are related above it. -/
theorem cross {α γ : Type} {B : T.model.Adv Srv (Srv.Ans ℕ) α} {B' : timed.Adv Srv (Srv.Ans ℕ) γ} {Ψ ε}
    (hB : ∀ H, Sim GoodAbove Ψ ε (fixT two H T.β.lower T.typedOf B) (fixP two H B')) (u : ℕ) :
    T.sch.fresh.omuAdv (T.sch.forger T.lst T.sim (echo T.W T.Good) u B) ≤
      T.strS.fresh.omuAdv (T.strS.forger T.strL T.strX T.strE u B') + ε := by
  refine forger_cross T.β.lower T.typedOf T.sch T.lst T.sim (echo T.W T.Good) (parse_two (T := T))
    (fun _ => rfl) (fun H q => T.eval_lower H (.inr q)) (fun _ => rfl) (good := fun _ => Forger.Good)
    _ (fun _ => nofun) (servers_good h) (fun _ => Neat) (fun _ => ⟨nofun, nofun⟩) ?_ hB u
  rintro H made hm (b | q) s hs τ g I hg t ht o ho
  · have := (tidy h H).forgeStr hg b hs t ht o ho
    exact ⟨trivial, this⟩
  · have := (tidy h H).forgeStep hg hm q hs t ht o ho
    exact ⟨this.1.1, this.1.2, this.2⟩

omit h in
theorem _root_.Sylvanite.Cost.Sim.refl {G α} {RG : G → Type} (good) (c : Comp G RG α) : Sim good Eq 0 c c := by
  induction c with
  | pure a => exact Sim.pure rfl
  | query q k ih => exact (Sim.ask q).bind0 (by rintro a _ ⟨rfl, -⟩; exact ih a)
  | sample p k ih => exact fun τ h I hI t ht => Lift.bind_same p fun b _ => ih b τ h I hI t ht

end Sylvanite.Final.Setting

namespace Sylvanite.Suites
open Final Consts
protected theorem _root_.Sylvanite.SuiteId.settingShort (s : SuiteId) : s.setting.Short :=
  ⟨s.lens, fun _ _ _ _ _ _ _ _ e => (cut_req s.fits s.proofFits s.small e).1, by cases s <;> decide, by cases s <;> decide⟩
end Sylvanite.Suites
