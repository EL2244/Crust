import Refine.MoulinMajorityFull.Proof.PackedCheckBridgeSums
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedGame
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Bridge
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Plan
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Second
import Refine.MoulinMajorityFull.Proof.PackedRunCheckGateDefs
import MoulinMajority.Proof.Packed.SizeSized
open Common Moulin Moulin.Engine MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G}

omit X in
theorem tabP_of_words {x : alloc.vec.Vec field.Fp} {n : ℕ} {f : ℕ → Fp} (hok : OkP x)
    (hw : wordsP x = (List.range n).map f) : Check.Tab Check.IsP x.val n f := by
  have hl : x.val.length = n := by simpa [wordsP] using congrArg List.length hw
  refine ⟨hl, fun j hj => ⟨hok _ (List.getElem_mem hj), ?_⟩⟩
  have := congrArg (·[j]?) hw
  simp [wordsP, List.getElem?_map, List.getElem?_eq_getElem hj, hl ▸ hj] at this
  exact this

theorem second_core (ht : Ok t) (hL : CheckLaws I line p At t i true) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Fq} {l : List SlotRelation} {l' : List OpenedRelation} (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩)
    {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq} {packed2 : packed.program.Packed}
    (hT : Taken t c v vq true (decide (i ∈ t.signers)) own pair rq packed2)
    {x : Self} {s : S} (hx : At 15 x s) {L3 : link.Link} (eo : I.link x = ok (some L3))
    {k1 : Usize} (hk1 : k1.val = (plan t).k1) {y : Course} (hyl : y.l = l) (hyl' : y.l' = l')
    {ls : packed.check.Lists} {V : View} {W : (ℕ → Kp) × (ℕ → Fp) × Kp}
    (hRd : Reads V t v l (decide (i ∈ t.signers)))
    (hLI : ListsIs ls t ((plan t).k1 * (plan t).k2) (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V) y.r₀.1 y.σ (G.point i)
      (mu t i y.σ) (weightIn t.dealers.toFinset i).1 (decide (i ∈ t.signers)) W)
    (hWg : i ∈ t.signers → W.1 = (combined (MoulinMajority.read v) y.r₀.1 l').x ∧
      (∀ e, algebraMap Fp Kp (W.2.1 e) = (combined (MoulinMajority.read v) y.r₀.1 l').y e) ∧ W.2.2 = (combined (MoulinMajority.read v) y.r₀.1 l').z)
    {sums : alloc.vec.Vec field.Fp} {τ : ℕ → Fp}
    (hsums : Check.Tab Check.IsP sums.val (16 * (plan t).k1 - 16) τ) (hτ : ∀ e, y.τ₂ e = quad (ofP τ) (8 * e))
    {w : field.Kp} (hw : Check.Is4 w y.r₁) :
    packed.check.second_step (some L3) (some ls) (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref pair)
      (alloc.vec.Vec.deref sums) w k1 ⦃ r =>
      SumData true r.2 [(false, 16 * (plan t).k2)] (MoulinMajority.cut (16 * (plan t).k2, 0)
        (ofP (flatten (field4 t y v i)) + padOver i t.parties (p.own s).streams (.opening (.ofNat 32 15)))) ∧
      ∃ fd, r.1 = some fd ∧ FoldedIs fd t y v (G.point i) (decide (i ∈ t.signers)) ⦄ := by
  have hF := ht.facts
  obtain ⟨hp0, hp1⟩ := hF.products
  have hsz : Check.Sized (plan t) := ⟨hp0, by omega⟩
  obtain ⟨-, hk1l, -, hk2l⟩ := Plan.k_le (plan t) hp0 hp1
  obtain ⟨hkk, -, -, -⟩ := Plan.rounds_ok (plan t) hp0 hp1
  have hk0 : 0 < t.slots := by have := hF.k2; omega
  have hB : mixBase t + polysPerVector t ≤ l.length := hl.sizes.2.2
  obtain ⟨hxy, -, -, -, -⟩ := first_run hk0 hRd hB y.r₀.1 y.σ (G.point i)
  have hxl : (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).x.length = (l.map (·.pairs.length)).sum := by
    rw [run_x y.r₀.1 y.σ hRd, List.length_flatMap]; simpa using sum_zipIdx_fst l (·.pairs.length)
  have hs1 := hl.sizes.1
  have hlenR : (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).x.length + 1 + polysPerUnit t ≤ (plan t).k1 * (plan t).k2 := by
    rw [hxl]; simp only at hs1; omega
  have hck2 := c_le_k2 ht
  set keeps := decide (i ∈ t.signers) with hkeeps
  have hown : keeps = true → Check.Tab Check.IsP (alloc.vec.Vec.deref own).val (32 + 16 * (plan t).k1 + 16 * (plan t).k2)
      (ownW t v) := by
    intro hk
    obtain ⟨hok, hwd⟩ := hT.own
    rw [if_pos hk] at hwd
    exact Check.Tab.deref (tabP_of_words hok (by rw [hwd]; rfl))
  have hpair : Check.Tab Check.IsP (alloc.vec.Vec.deref pair).val 16 (pairW t v) := by
    obtain ⟨hok, hwd⟩ := hT.pair
    rw [if_pos rfl] at hwd
    exact Check.Tab.deref (tabP_of_words hok (by rw [hwd]; rfl))
  have hτ' : ∀ m < 2 * (plan t).k1 - 2, nth y.τ₂ m = quad4 τ m := by
    intro m hm
    have hm' : m < 6400 := by omega
    unfold nth
    rw [dif_pos hm', hτ ⟨m, hm'⟩, quad_eq]
    rfl
  have hss := second_sums_spec' hsz hLI hck2 hlenR hxy hown hpair (Check.Tab.deref hsums) hτ' hw k1 hk1
  have hc3 := c₃_code hk0 hRd hB hyl (G.point i)
  have hc3' : keeps = true → ((plan t).second.folded (secondClaim (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V) y.r₀.1 W)
      (fun m => quad4 (fun j => ownW t v (32 + j)) m) y.τ₂ y.r₁).cons
      (quad4 (ownW t v) (2 * (plan t).k1 + 2)) (quad4 (ownW t v) (2 * (plan t).k1 + 3)) = c₃' t y v := by
    intro hk
    have hmem : i ∈ t.signers := by simpa [hkeeps] using hk
    have hR : Reads V t v l true := by rw [← hk]; exact hRd
    exact c₃'_code hk0 hR hB hyl hyl' (hWg hmem)
  have hwk : keeps = false → (weightIn t.dealers.toFinset i).1 = 0 := by
    intro hk
    have hn : i ∉ t.signers := by simpa [hkeeps] using hk
    unfold weightIn
    rw [if_neg (fun hd => hn (hF.dealers hd))]
    rfl
  unfold packed.check.second_step
  simp only []
  step with hss as ⟨fd, sent, hQx, hQy, hQk, hQp, hsent⟩
  step with hL.pads 15 x s L3 sent _ _ hx eo hsent (by omega) as ⟨d, hvb⟩
  step as ⟨yv, eyv⟩
  have hd : (alloc.slice.Slice.into_vec yv).val = [d] := by rw [eyv]; rfl
  show SumData true (alloc.slice.Slice.into_vec yv) _ _ ∧ ∃ fd', some fd = some fd' ∧ _
  refine ⟨?_, fd, rfl, ?_⟩
  · unfold SumData
    rw [if_pos rfl]
    refine ⟨d, hd, hvb.trans ?_⟩
    rw [show 8 * (2 * (plan t).k2) = 16 * (plan t).k2 by ring]
    congr 1
    funext j
    simp only [MoulinMajority.cut]
    by_cases hj : j < 16 * (plan t).k2
    · rw [if_pos hj, if_pos hj]
      congr 1
      simp only [Pi.add_apply, Prod.fst_add, ofP]
      congr 1
      unfold flatten
      have hg := field4_code hc3 hc3' hwk (e := j / 8) (by omega)
      rw [← hg]
    · rw [if_neg hj, if_neg hj]
      simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hc3]; exact hQx
    · rw [← hc3]; exact hQy
    · intro hk; rw [← hc3' hk]; exact hQk hk
    · intro hk; exact (hQp hk).2.2
end Refine.MoulinMajorityFull.Packed
