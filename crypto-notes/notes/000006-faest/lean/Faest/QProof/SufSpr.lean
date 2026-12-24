import Faest.QProof.SufDefsQ
import Faest.QProof.Run
import Faest.Proof.SufInv
import Faest.Proof.Wire
import Faest.Proof.TreeLeaves
/-! The reduction to A4. -/
namespace Faest
open Prog Ctx
namespace SS

theorem sim_sim {m d : Nat} {S S' S'' : Sig} {α σ τ : Type} (h : Handler S S' σ) (ov) (g : Handler S' S'' τ)
    (B : QProg S m d α) (s t) :
    ((B.simulate h ov s).simulate g (fun _ _ => none) t) =
      (B.simulate (comp h g) (fun st => ov st.1) (s, t)).bind fun r => .pure ((r.1, r.2.1), r.2.2) := by
  induction B generalizing s t <;>
    simp [QProg.simulate, QProg.bind, QProg.bind_assoc, QProg.ofProg_bind, QProg.simulate_bind,
      QProg.simulate_ofProg, comp, *]

variable {C : Ctx}

theorem ov_false (st : QSt C) (q) : C.override (fun _ => false) st q = st.prog.lookup q := by
  unfold override
  have : ∀ (iv : BitVec 128) (e : Nat) (X : C.Key), (st.recs.findSome? fun r =>
      if r.masks.iv = iv ∧ false = true then some (r.gate e (X ^^^ r.masks.vals.getD e 0)) else none)
      = none := fun _ _ _ => by simp
  simp only [this]
  split <;> simp

theorem qrun_spr {α : Type} (ov) (st : QSt C) (p : Prog C.O α) (s : List (SprCall C)) :
    (C.qrun C.sprRO ov st p).simulate C.sprOracles s =
      (C.qrun (ask (S := C.O)) ov st p).bind fun r => .pure (r, s) := by
  unfold qrun
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q k ih =>
    simp only [lift_query, simulate_bind, bind_assoc']
    cases ov st q with
    | some a => exact ih a
    | none => simp only [sim_ro, bind_assoc', pure_bind', ih]

def Rel (st : QSt C) (t : QSt C × List (SprCall C)) : Prop :=
  st.prog = t.1.prog ∧ st.view = t.1.view ∧ (∀ e ∈ st.prog, e.1.tag ≠ .H4) ∧
  ∀ x ∈ st.view, ∀ s, x.2.2.2 = some s →
    let σ := Signature.read C.P s
    (⟨x.1, σ.ch3.setWidth _, σ.ivpre, σ.nodes.toList.take (C.revealed (σ.ch3.setWidth _)).length⟩ : SprCall C) ∈ t.2

theorem ovr_eq {st : QSt C} {t} (h : Rel st t) (H : Fn C.P.M) :
    ovr (C.override (fun _ => false) st) H = ovr (C.override (fun _ => false) t.1) H := by
  funext q; simp only [ovr, ov_false, h.1]

theorem body_le (H G : Fn C.P.M) (pk : PK C.P) (mu δ ch1 ch2 calls) (f : Transcript C × C.Gate → Rat)
    (f' : (BitVec 128 × List C.Key) × List (SprCall C) → Transcript C × C.Gate → Rat)
    (h : ∀ (t : Transcript C) g g', t.nodes.length = (C.revealed δ).length →
      f (t, g) ≤ f' ((t.ivpre, t.nodes), ⟨mu, δ, t.ivpre, t.nodes⟩ :: calls) (t, g')) :
    (C.qSimBody pk mu δ ch1 ch2).ev G f ≤
      ((ask (S := C.SprSig) (.new mu δ)).simulate C.sprOracles calls).ev H fun a =>
        (C.qSprBody pk mu δ ch1 ch2 a.1.1 a.1.2).ev G (f' a) := by
  rw [sim_new]
  unfold qSimBody qSprBody
  simp only [bind_eq, pure_eq, ev_bind, ev_pure]
  rw [ev_bits, ev_bits]
  refine avg_mono fun _ => ?_
  rw [ev_vec_bits, ev_vec_bits]
  refine avg_mono fun nodes => ev_mono _ _ fun _ => ev_mono _ _ fun _ => ev_mono _ _ fun _ => ev_mono _ _ fun _ =>
    ev_mono _ _ fun _ => ev_mono _ _ fun _ => ev_le _ _ fun _ => ev_mono _ _ fun _ => ev_mono _ _ fun _ =>
    ev_mono _ _ fun _ => ev_le _ _ fun _ => h _ _ _ (by simp)

abbrev h0 (C : Ctx) (pk : PK C.P) := C.qSimOracles (ask (S := C.O)) (C.override fun _ => false) pk
    (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2))
abbrev b1 (C : Ctx) (pk : PK C.P) : C.QBody C.SprSig := fun mu δ ch1 ch2 =>
  (ask (S := C.SprSig) (.new mu δ)).bind fun o => .pure (C.qSprBody pk mu δ ch1 ch2 o.1 o.2)
abbrev h1 (C : Ctx) (pk : PK C.P) := C.qSimOracles C.sprRO (C.override fun _ => false) pk (b1 C pk)

theorem step (hP : ParamsOK C.P) (H : Fn C.P.M) (pk : PK C.P) (q) (s : QSt C) (t) (h : Rel s t)
    (F : C.WSig.R q × QSt C → Rat) (F' : C.WSig.R q × (QSt C × List (SprCall C)) → Rat)
    (hF : ∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) :
    (h0 C pk q s).ev H F ≤ (comp (h1 C pk) C.sprOracles q t).ev H F' := by
  obtain ⟨st, calls⟩ := t
  have o := ovr_eq h H
  cases q with
  | ro q =>
    simp only [comp, h0, h1, qSimOracles, simulate_bind, qrun_spr, ev_bind, ev_pure, simulate_pure, Ctx.ev_qrun, o]
    exact ev_mono _ _ fun a => hF _ _ _ h
  | sign msg =>
    have e : h0 C pk (.sign msg) s = C.qSign (ask (S := C.O)) (C.override fun _ => false) pk
      (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) msg s := rfl
    have e' : h1 C pk (.sign msg) st = C.qSign C.sprRO (C.override fun _ => false) pk (b1 C pk) msg st := rfl
    unfold comp
    rw [e, e']
    unfold qSign
    generalize 2 ^ 32 = N
    simp only [bind_eq, pure_eq, pure_bind', simulate_bind, qrun_spr, simulate_bits, sampleUntil_spr, b1,
      simulate_pure, bind_assoc', ev_bind, ev_pure, Ctx.ev_qrun, o]
    refine ev_mono _ _ fun mu => ev_mono _ _ fun a1 => ev_mono _ _ fun a2 => ev_mono _ _ fun a3 => ?_
    refine body_le H _ pk mu _ _ _ calls _ _ fun t g g' hl => hF _ _ _ ⟨?_, ?_, ?_, ?_⟩
    · simp only [h.1]
    · have := h.2.1; simp only [QSt.view, List.map_cons] at this ⊢; rw [this]
    · intro e he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | rfl | ⟨x, -, rfl⟩ | he
      · simp
      · simp
      · simp
      · exact h.2.2.1 e he
    · intro x hx r hr
      rcases List.mem_cons.1 hx with rfl | hx
      · refine List.mem_cons.2 (.inl ?_)
        dsimp only at hr ⊢
        split at hr
        · rename_i ad
          cases hr
          rw [ite_eq_left ad] at hl ⊢
          simp only [Signature.read_toBits]
          rw [← hl, pad_take _ (hl ▸ ((admissible_iff hP _).1 ad).2)]
        · cases hr
      · exact List.mem_cons_of_mem _ (h.2.2.2 x hx r hr)

theorem pick_wins {mu iv} {σ : Signature C.P} {st : QSt C} {t} (h : Rel st t) {o}
    (ho : C.sprPick mu iv σ st.view = some o) :
    o.1.mu = mu ∧ o.1.ivpre = σ.ivpre ∧ o.1 ∈ t.2 ∧ o.2.1 ∈ C.tweaked ∧
      C.secondPreimage iv o.1.δ (C.openedKeys iv o.1.δ o.1.nodes) o.2.1 o.2.2 = true := by
  obtain ⟨y, hy, ho⟩ := List.exists_of_findSome?_eq_some ho
  obtain ⟨s, hs, ho⟩ := Option.bind_eq_some_iff.1 ho
  dsimp only at ho
  split at ho
  · rename_i hc
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 ho
    have e1 : (Signature.read C.P s).ch3 = σ.ch3 := by rw [← hc.2]
    have e2 : (Signature.read C.P s).ivpre = σ.ivpre := by rw [← hc.2]
    have := h.2.2.2 y hy s hs
    dsimp only at this
    rw [e1, e2, hc.1] at this
    have hw := List.find?_some hn
    exact ⟨rfl, rfl, this, List.mem_of_find?_eq_some hn, hw⟩
  · cases ho

theorem ovr_h4 {st : QSt C} {t} (h : Rel st t) (H : Fn C.P.M) (inp) :
    ovr (C.override (fun _ => false) st) H ⟨.H4, inp⟩ = H ⟨.H4, inp⟩ := by
  have : st.prog.lookup (⟨.H4, inp⟩ : Query) = none := by
    cases e : st.prog.lookup (⟨.H4, inp⟩ : Query) with
    | none => rfl
    | some a => exact absurd rfl (h.2.2.1 _ (mem_of_lookup e))
  simp [ovr, ov_false, this]

end SS
open SS

theorem suf_spr {C : Ctx} {d : Nat} (hC : C.OK) {F : C.QFam d (Bits × Bits)} :
    avg (fun x => avg fun y => probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSpr ⟨x, y⟩))) ≤
      C.advQSPR (C.qSprAdv F) := by
  unfold advQSPR qSprAdv
  simp only [QProg.simulate_bind, QProg.simulate_ofProg, simulate_bits, QProg.ofProg_bind, QProg.bind_assoc,
    QProg.ofProg_pure, QProg.bind]
  rw [probQROM_bits]
  refine avg_mono fun x => ?_
  rw [probQROM_bits]
  refine avg_mono fun y => probQROM_mono fun H => ?_
  unfold QProg.run G6 qSimGame qSimRun
  rw [QProg.simulate_bind, sim_sim, runK_bind, runK_bind, runK_bind, runK_bind]
  refine runK_sim_le Rel (fun s t h => ovr_eq h H) (fun q s t h F F' _ hF => step hC.params H _ q s t h F F' hF)
    (fun r ψ => runK_nonneg _ _ (fun _ _ => runK_nonneg _ _ (fun _ _ => runK_nonneg _ _ (fun _ _ =>
      Rat.mul_nonneg (b2r_range _).1 (qnorm_nonneg _)) _) _) _) (fun a s t ψ h => ?_) _
    ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ _
  obtain ⟨st, calls⟩ := t
  have o := ovr_eq h H
  have o4 := ovr_h4 h H
  simp only [QProg.runK, QProg.simulate_ofProg, qrun_spr, runK_ofProg, ev_bind, ev_pure, Ctx.ev_qrun,
    finSpr, bind_eq, pure_eq, Ctx.ev_hash, ← o, o4, ← show s.view = st.view from h.2.1]
  refine ev_le _ _ fun ok => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)
  rw [b2r_eq, b2r_eq]
  refine ind_mono fun hh => ?_
  rw [Bool.and_eq_true, Option.isSome_iff_exists] at hh
  obtain ⟨-, w, hw⟩ := hh
  obtain ⟨a1, a2, a3, a4, a5⟩ := pick_wins h hw
  rw [hw, Option.getD_some, a1, a2]
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨⟨a3, a4⟩, a5⟩

end Faest
