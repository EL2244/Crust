import Refine.MoulinMajorityFull.Proof.PackedCheckSums13
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Core
open Common Moulin MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {member : Bool}

theorem second_both (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x₁ : Self} {s₁ : S} (hx₁ : At 13 x₁ s₁) {o₁ : Option link.Link} (eo₁ : I.link x₁ = ok o₁) {k1 k2 ck : Usize}
    (hk1 : k1.val = (plan t).k1) (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course}
    (hyl : y.l = l) (hyl' : y.l' = l') {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0)
    {lists : Option packed.check.Lists} {data13 : alloc.vec.Vec (alloc.vec.Vec U8)} {packed3 : packed.program.Packed}
    (ef : packed.check.first_step o₁ packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 =
      ok ((lists, data13), packed3))
    {x : Self} {s : S} (hx : At 15 x s) (hs : p.own s = p.own s₁) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {sums : alloc.vec.Vec field.Fp} {τ : ℕ → Moulin.Fp}
    (hsums : Check.Tab Check.IsP sums.val (16 * (plan t).k1 - 16) τ) (hτ : ∀ e, y.τ₂ e = quad (ofP τ) (8 * e))
    {w : Kp} (hw : Check.Is4 w y.r₁) :
    packed.check.second_step o lists (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref pair) (alloc.vec.Vec.deref sums) w k1 ⦃ r =>
      SumData member r.2 [(false, 16 * (plan t).k2)] (cut (16 * (plan t).k2, 0)
        (ofP (flatten (field4 t y (vals t i (p.own s)) i)) + padOver i t.parties (p.own s).streams (.opening (.ofNat 32 15)))) ∧
      if member then ∃ fd, r.1 = some fd ∧ FoldedIs fd t y (vals t i (p.own s)) (G.point i) (decide (i ∈ t.signers))
      else r.1 = none ⦄ := by
  have hfl := first_lists ht laws hL hc hl hT hx₁ (fun hm => by rw [hv hm, hs])
    (fun hm m hm' => by rw [hq hm m hm', hs]) eo₁ hk1 hk2 hck hyl hyl' ha hb hσ
  rw [ef] at hfl
  replace hfl := (spec_ok _).1 hfl
  cases member with
  | false =>
    have hn : lists = none := by simpa using hfl
    subst hn
    exact (spec_ok _).2 ⟨by simp [SumData, alloc.vec.Vec.new], by simp⟩
  | true =>
    rw [if_pos rfl] at hfl
    obtain ⟨ls, V, W, hls, hRd, hLI, hWg⟩ := hfl
    obtain rfl : lists = some ls := hls
    obtain ⟨o', eo', hiso⟩ := hL.link 15 x s hx
    rw [eo] at eo'
    obtain rfl : o' = o := (Result.ok_injective eo').symm
    cases o' with
    | none => simp at hiso
    | some L3 =>
      obtain ⟨cr, -, -, hpl, hseat⟩ := hL.party 15 x s L3 hx eo
      have hnews : t.receiverList = [] := by simp [Task.receiverList, ht.facts.new]
      have hold : i ∈ t.parties := by
        have hmemA : i ∈ allParties t := hseat ▸ List.getElem_mem hpl
        simpa [allParties, hnews, Task.partyList, Finset.mem_sort] using hmemA
      rw [show (true && decide (i ∈ t.parties)) = true by simp [hold], Bool.true_and] at hT
      obtain rfl := hv rfl
      exact spec_mono (second_core ht hL hl hT hx eo hk1 hyl hyl' hRd hLI hWg hsums hτ hw) fun r hr =>
        ⟨hr.1, by rw [if_pos rfl]; exact hr.2⟩

theorem sums15' (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x₁ : Self} {s₁ : S} (hx₁ : At 13 x₁ s₁) {o₁ : Option link.Link} (eo₁ : I.link x₁ = ok o₁) {k1 k2 ck : Usize}
    (hk1 : k1.val = (plan t).k1) (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course}
    (hyl : y.l = l) (hyl' : y.l' = l') {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0)
    {lists : Option packed.check.Lists} {data13 : alloc.vec.Vec (alloc.vec.Vec U8)} {packed3 : packed.program.Packed}
    (ef : packed.check.first_step o₁ packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 =
      ok ((lists, data13), packed3))
    {x : Self} {s : S} (hx : At 15 x s) (hs : p.own s = p.own s₁) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {sums : alloc.vec.Vec field.Fp} {τ : ℕ → Moulin.Fp}
    (hsums : Check.Tab Check.IsP sums.val (16 * (plan t).k1 - 16) τ) (hτ : ∀ e, y.τ₂ e = quad (ofP τ) (8 * e))
    {w : Kp} (hw : Check.Is4 w y.r₁) :
    packed.check.second_step o lists (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref pair) (alloc.vec.Vec.deref sums) w k1 ⦃ r =>
      SumData member r.2 [(false, 16 * (plan t).k2)] (cut (16 * (plan t).k2, 0)
        (ofP (flatten (field4 t y (vals t i (p.own s)) i)) + padOver i t.parties (p.own s).streams (.opening (.ofNat 32 15)))) ⦄ :=
  spec_mono (second_both ht laws hL hc hl hT hx₁ eo₁ hk1 hk2 hck hyl hyl' ha hb hσ ef hx hs hv hq eo hsums hτ hw)
    fun _ h => h.1

theorem second_left (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x₁ : Self} {s₁ : S} (hx₁ : At 13 x₁ s₁) {o₁ : Option link.Link} (eo₁ : I.link x₁ = ok o₁) {k1 k2 ck : Usize}
    (hk1 : k1.val = (plan t).k1) (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course}
    (hyl : y.l = l) (hyl' : y.l' = l') {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0)
    {lists : Option packed.check.Lists} {data13 : alloc.vec.Vec (alloc.vec.Vec U8)} {packed3 : packed.program.Packed}
    (ef : packed.check.first_step o₁ packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 =
      ok ((lists, data13), packed3))
    {x : Self} {s : S} (hx : At 15 x s) (hs : p.own s = p.own s₁) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {sums : alloc.vec.Vec field.Fp} {τ : ℕ → Moulin.Fp}
    (hsums : Check.Tab Check.IsP sums.val (16 * (plan t).k1 - 16) τ) (hτ : ∀ e, y.τ₂ e = quad (ofP τ) (8 * e))
    {w : Kp} (hw : Check.Is4 w y.r₁) :
    packed.check.second_step o lists (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref pair) (alloc.vec.Vec.deref sums) w k1 ⦃ r =>
      if member then ∃ fd, r.1 = some fd ∧ FoldedIs fd t y (vals t i (p.own s)) (G.point i) (decide (i ∈ t.signers))
      else r.1 = none ⦄ :=
  spec_mono (second_both ht laws hL hc hl hT hx₁ eo₁ hk1 hk2 hck hyl hyl' ha hb hσ ef hx hs hv hq eo hsums hτ hw)
    fun _ h => h.2
end Refine.MoulinMajorityFull.Packed
