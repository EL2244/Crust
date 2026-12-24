import Refine.MoulinMajorityFull.Proof.PackedCheckSums15
import Refine.MoulinMajorityFull.Proof.PackedRunCheckGateLast
import Refine.MoulinMajorityFull.Proof.PackedRunCheckGateMath
import MoulinMajority.Proof.Packed.SizePlaces
open Common Moulin MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {member : Bool}

theorem gate17' (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x₁ : Self} {s₁ : S} (hx₁ : At 13 x₁ s₁) {o₁ : Option link.Link} (eo₁ : I.link x₁ = ok o₁) {k1 k2 ck : Usize}
    (hk1 : k1.val = (plan t).k1) (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course}
    (hyl : y.l = l) (hyl' : y.l' = l') {a b : Kp} {q : field.Kq} (ha : Check.Is4 a y.r₀.1) (hq8 : Check.Is8 q y.r₀.2)
    (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0)
    {lists : Option packed.check.Lists} {data13 : alloc.vec.Vec (alloc.vec.Vec U8)} {packed3 : packed.program.Packed}
    (ef : packed.check.first_step o₁ packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 =
      ok ((lists, data13), packed3))
    {x₃ : Self} {s₃ : S} (hx₃ : At 15 x₃ s₃) {o₃ : Option link.Link} (eo₃ : I.link x₃ = ok o₃)
    {sums2 : alloc.vec.Vec field.Fp} {τ2 : ℕ → Moulin.Fp} (hsums2 : Check.Tab Check.IsP sums2.val (16 * (plan t).k1 - 16) τ2)
    (hτ2 : ∀ e, y.τ₂ e = quad (ofP τ2) (8 * e)) {w : Kp} (hw : Check.Is4 w y.r₁)
    {folded : Option packed.check.Folded} {data15 : alloc.vec.Vec (alloc.vec.Vec U8)}
    (es : packed.check.second_step o₃ lists (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref pair) (alloc.vec.Vec.deref sums2)
      w k1 = ok (folded, data15))
    {x : Self} {s : S} (hx : At 17 x s) (hs : p.own s = p.own s₁) (hs₃ : p.own s₃ = p.own s₁) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {sums4 : alloc.vec.Vec field.Fp} {τ8 : ℕ → Moulin.Fp} (hsums4 : Check.Tab Check.IsP sums4.val (16 * (plan t).k2) τ8)
    (hτ8 : ∀ e, y.τ₄ e = quad (ofP τ8) (8 * e)) {w2 : Kp} (hw2 : Check.Is4 w2 y.r₂) :
    packed.check.last_step folded packed3 (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref sums4) (a, q, w2)
      (Array.make 2#usize [k1, k2] (by simp)) ⦃ data =>
      ListData member true data ([(false, 16), (false, 8)] ++ if i ∈ t.signers then [(false, 24), (false, 8), (true, 16)] else [])
        (gate t y i (p.own s)) ⦄ ∧
    cut (if i ∈ t.signers then (56, 16) else (24, 0)) (gate t y i (p.own s)) = gate t y i (p.own s) := by
  refine ⟨?_, gate_cut y _⟩
  have h1 := first_left ht laws hL hc hl hT hx₁ (hs ▸ hv) (hs ▸ hq) eo₁ hk1 hk2 hck hyl hyl' ha hb hσ
  have h2 := second_left ht laws hL hc hl hT hx₁ eo₁ hk1 hk2 hck hyl hyl' ha hb hσ ef hx₃ hs₃ (hs₃ ▸ hs ▸ hv) (hs₃ ▸ hs ▸ hq) eo₃ hsums2 hτ2 hw
  rw [ef, spec_ok] at h1
  rw [es, spec_ok, hs₃, ← hs] at h2
  cases member
  · obtain rfl : folded = none := h2
    exact (spec_ok _).2 rfl
  obtain ⟨fd, rfl, hf⟩ : ∃ fd, folded = some fd ∧ _ := h2
  obtain rfl := hv rfl
  have hi : i ∈ t.parties := by
    obtain ⟨o, eo, so⟩ := hL.link 17 x s hx
    obtain ⟨L, rfl⟩ := Option.isSome_iff_exists.1 so
    obtain ⟨-, -, -, h, e⟩ := hL.party 17 x s L hx eo
    have : i ∈ allParties t := e ▸ List.getElem_mem h
    simpa [allParties, Task.receiverList, (sizes G _ ht).sizes.2.2.2.2.2.2.2.2.2, Task.partyList] using this
  have hb := bounds ht
  have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega, by have := products_le ht; omega⟩
  have k2s : 2 * ((plan t).k2 + 1) - 2 ≤ 6400 := (sizes G _ ht).check.2.2.1.2.2
  simp only [Bool.true_and, hi, decide_true] at hc hT
  have own' : decide (i ∈ t.signers) = true → Check.Tab Check.IsP (alloc.vec.Vec.deref own).val (32 + 16 * (plan t).k1 + 16 * (plan t).k2)
      fun j => vals t i (p.own s) true (Packed.top t true + j) := fun k => by
    have := hT.own
    rw [if_pos k] at this
    refine ((Check.tab_of_map this.1 this.2).congr fun j u => ?_).deref
    have := count_true (t := t)
    simp only [Packed.top, if_true, ownCount] at this u ⊢
    rw [keptAt, if_pos (by omega)]
    congr 1; omega
  have at' (L : List (secret.Secret (alloc.vec.Vec U8))) (n : ℕ) : L.getD n default = L[n]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  refine spec_mono (last_step_some (fits_spec ht hc (h1.1 rfl) a q ha hq8) fun z ⟨z0, z1, z2⟩ =>
    last_entry_spec' hsz hf.x hf.y' hf.kept hf.plain own' hsums4.deref (τ := y.τ₄) (fun m u => ?_) hw2 (by simp [hk1, hk2])
      (at' z.val _ ▸ z0)
      (at' z.val _ ▸ z1) (at' z.val _ ▸ z2) ?_ ?_ ?_) fun o ⟨d, e1, e2⟩ => ⟨d, e1, e2.trans ?_⟩
  · rw [Engine.nth, dif_pos (by omega), hτ8]; rfl
  · rw [if_pos rfl, Byte.pack_length]; decide
  · split_ifs
    · rw [Byte.pack_length]; decide
    · exact Nat.zero_le _
  · split_ifs
    · rw [Byte.pack_length]; decide
    · exact Nat.zero_le _
  · rw [if_pos rfl, if_pos rfl, gate_bytes y _ (hq rfl)]
    have m : (fun m => quad4 (fun j => vals t i (p.own s) true (Packed.top t true + (16 * (plan t).k1 + 32 + j))) m) =
        mask4 t (vals t i (p.own s)) := funext fun m => by simp only [quad4, mask4, ch, Nat.add_assoc]
    rw [m]
    by_cases k : i ∈ t.signers <;> simp only [k, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
end Refine.MoulinMajorityFull.Packed
