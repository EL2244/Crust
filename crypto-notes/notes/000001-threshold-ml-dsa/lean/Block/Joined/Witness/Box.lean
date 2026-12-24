import Block.Joined.Proof.Path.Zero
import Block.Joined.Proof.Names.Long
/-! # The claim on the block speaks of real scripts, and a program that opens more fails it -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Witness
open Classical Finset Function Shared.Games MoulinUnaided.Box
open MoulinTracked.Lines (p18 Profile)
open Block.Witness (level equal value_zero nonce_zero)
variable {S S' : Type}

/-- The masks of the first 1,280 transformed coordinates of attempt 0. Their ties to these coordinates are open. -/
def masks [Zero S] (b : Box.Block S) (k : Fin (5 * 256)) : S := (b.attempts 0).elim 0 (·.test.mask (.inl (.inl k)))
/-- The program of a block, which then opens these masks. -/
def leaky [AddCommGroup S] [Module Fp S] [One S] (r : Proof.Row) (A : p18.Public) : Program S (Box.Block S) := do
  let b ← Box.block r A
  let _ ← open' (masks b)
  pure b
/-- **The premises of `BlockGives` can be met** for all public signs, with no void attempt. -/
def Scripted : Prop := ∀ r A, ∃ (G : Setup) (P : Finset (Party G)) (h : _) (x : Box.Long G) (o : _), h ∈ P ∧
  x.out (Box.block r A) = some o ∧ x.True P (Box.block r A) ∧ ∀ i, (o.attempts i).isSome
/-- **Control.** The claim of `BlockGives` fails for the program that opens a part of one nonce. -/
def Leaks : Prop := ∀ r, ∃ (G : Setup) (A : _) (P : Finset (Party G)) (h : _) (x : Box.Long G) (o : _), h ∈ P ∧
  x.out (leaky r A) = some o ∧ x.True P (leaky r A) ∧ (x.again P h (leaky r A) o).map (fun o' j => o'.map (share P j)) ≠
    (unif Box.Free).map fun d j => if j = h then (o.map (stand P h)).plus r A d else o.map (share P j)

open Block.Joined.Layout Block.Joined.Names Block.Joined.Path
open MoulinUnaided.Proof.Names (Replays Parts part parts total parts_one total_parts part_parts)
abbrev lone : Setup := ⟨1, 0, 0, 0, 0, ∅, 0, 1, fun _ => 2, fun _ => .c128, 0⟩
abbrev cellsAt := cellStates (placing .block) 0
/-- The one party holds each value. -/
def holds (ω : (MoulinBlock.Engine.Spot → Fp) × (Fin 127 → Moulin.Engine.Place → Fp)) : Lin →ₗ[Fp] Parts (G := lone) univ := (cellsAt.φ .block ω).smulRight 1
theorem holds_one (ω) : holds ω 1 = 1 := by rw [holds, LinearMap.smulRight_apply, φ_one, one_smul]
theorem total_holds (ω s) : cellsAt.φ .block ω s = total univ (holds ω s) := by
  rw [holds, LinearMap.smulRight_apply, map_smul, ← parts_one, total_parts (mem_univ 0), value_one, smul_eq_mul, mul_one]
theorem part_holds (ω s) : part univ (some 0) (holds ω s) = cellsAt.φ .block ω s := by
  rw [holds, LinearMap.smulRight_apply, map_smul, show part (G := lone) univ (some 0) 1 = 1 from if_pos fun _ _ => Fin.zero_le _,
    smul_eq_mul, mul_one]
theorem holds_off (ω ω' s) : ∀ o ≠ some 0, part univ o (holds ω s) = part univ o (holds ω' s) := by
  rintro (_ | j) h
  · rw [holds, holds, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, map_smul,
      show part (G := lone) univ none 1 = 0 from rfl, smul_zero, smul_zero]
  · exact absurd (congrArg some (Subsingleton.elim (α := Fin 1) j 0)) h
theorem true_view (r A) : ∃ V : View, V.k = .block ∧ V.r = r ∧ V.pub = A ∧ V.Squares ∧
    (fun _ => -1, 0) ∈ Aux cellsAt V ∩ Tr cellsAt V (Names.Open V) ∧ ∀ i, takenBy V.sh i = some 0 := by
  let V₀ : View := ⟨.block, r, fun _ => 1, 0, A, 0⟩
  let φ := cellsAt.φ .block (fun _ => -1, 0)
  obtain ⟨sh, es, -⟩ := far_re (P := placing .block) (φ := φ) 8 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := placing .block) (φ := φ) 8 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (Nat.lt_succ_of_le (flight_le hx).2)
  have s : Path.Signs cellsAt (V₀.re sh) (fun _ => -1, 0) fun _ => false :=
    ⟨fun m hm => all _ hm, fun _ _ => rfl, fun _ _ => by simp [Proof.sign, cellStates]⟩
  refine ⟨V₀.re sh, rfl, rfl, rfl, s.squares, ⟨s.aux, ?_⟩, fun i => if_pos ((all (.good (.try i 0)) rfl).trans
    (s.good (c := .try i 0) rfl fun _ _ => rfl))⟩
  rintro (x | y) hy
  exacts [s.holds hy, all y hy.1]
theorem some_of {b : Box.Block S} {φ : S → S'} {sh} {f : Layout.Out → Lin} {ψ : Lin → S'} (e : b.map φ = (blockFrom sh f).map ψ)
    (h : ∀ i, takenBy sh i = some 0) (i) : (b.attempts i).isSome := by
  have := congrArg (fun z => (z.attempts i).isSome) e
  simpa [Box.Block.map, blockFrom, h] using this
theorem scripted : Scripted := fun r A => by
  obtain ⟨V, hk, rfl, rfl, hq, hω, tk⟩ := true_view r A
  obtain ⟨t, b, o, e, -⟩ := replays_long (mem_univ 0) (r := cellsAt.reading V.k) holds (hk ▸ total_holds) holds_off
    (fun ω => Box.image_block (holds_one ω) _ _) (Box.image_block parts_one _ _) (Box.image_block (value_one _) _ _)
    (fun ω => Box.image_block (φ_one _ ω) _ _) (Box.takes_block _ _) (plays_block subset_rfl hq hk _ subset_rfl)
    (even _ (hk ▸ placed .block) _ V rfl) hω
  exact ⟨lone, univ, 0, _, b, mem_univ 0, o, t, some_of e tk⟩

section
variable [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup S'] [Module Fp S'] [One S'] {φ : S →ₗ[Fp] S'}
omit [One S] [One S'] in
theorem map_masks (b : Box.Block S) : φ ∘ masks b = masks (b.map φ) := funext fun k => by
  simp only [comp_apply, masks, Box.Block.map]
  cases b.attempts 0
  exacts [map_zero φ, rfl]
attribute [local irreducible] Box.block in
theorem image_leaky (h : φ 1 = 1) (r A) : Program.Image φ (Box.Block.map φ) (leaky r A) (leaky r A) :=
  image_bind (Box.image_block h r A) fun b => image_open (image_tell (map_masks b)) fun _ => image_pure rfl
end
/-- All signs are 1 but the second own sign of line 0. -/
def flipped : p18.Secret := (equal.1, equal.2.1, fun l => l.val ≠ 0, equal.2.2.2)
theorem nonce_flipped : (Profile.nonce level flipped 0).1 0 = -484 := by
  have zero : Profile.value level flipped ⟨0, by decide⟩ = -484 := by
    simp only [Profile.value, Profile.weight, Profile.read, level, flipped, equal]; decide +kernel
  have off (l : p18.Line) (h : l ≠ ⟨0, by decide⟩) : Profile.value level flipped l = 0 := by
    have : flipped.2.2.1 l = equal.2.2.1 l := decide_eq_true fun e => h (Fin.ext e)
    rw [← value_zero l, Profile.value, Profile.value, this]; rfl
  show Profile.mixed level flipped ⟨0, by decide⟩ = _
  rw [Profile.mixed, Fintype.sum_eq_single ⟨0, by decide⟩ fun l h => by rw [off l h, mul_zero], zero, Profile.mixer, if_pos (.inl rfl)]
  rfl
theorem plus_mask (y : Attempt Fp) (r m x gn gr mw n k) : (y.plus r m x gn gr mw n).test.mask (.inl (.inl k)) =
    y.test.mask (.inl (.inl k)) + (ntts (Proof.modP x).1 k - y.test.tie (.inl (.inl k))) := by
  rw [← Moulin.Proof.Wit.gateOn_low r m x gn gr]; rfl
theorem masks_plus {z : Box.Block Fp} {y} (hy : z.attempts 0 = some y) (r A d k) : masks (z.plus r A d) k =
    y.test.mask (.inl (.inl k)) + (ntts (Proof.modP (Profile.nonce A d.2.2.1 0)).1 k - y.test.tie (.inl (.inl k))) := by
  rw [masks, Box.Block.plus]
  dsimp only
  rw [hy, Option.map_some, Option.elim_some, plus_mask]
theorem mem_pick {α : Type} [Fintype α] {p : α → Prop} {d a : α} (hd : p d) (h : a ∈ (MoulinUnaided.Box.pick p d).support) : p a := by
  rw [MoulinUnaided.Box.pick, dif_pos ⟨d, hd⟩] at h
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact y.2
attribute [local irreducible] Box.block Profile.nonce ntts in
theorem leaks : Leaks := fun r => by
  obtain ⟨V, hk, rfl, hA, hq, hω, tk⟩ := true_view r level
  let o := blockFrom V.sh V.held
  let v (k) := cellsAt.φ V.k (fun _ => -1, 0) (masks o k)
  have play := (plays_block subset_rfl hq hk _ subset_rfl).bind (f := fun b => open' (masks b) >>= fun _ => pure b)
    (Replays.shown (r := cellsAt.reading V.k) (x := masks o) (k := fun _ => .ret o) v (.ret _ ∅ o)) (Set.disjoint_empty _)
  rw [Set.union_empty] at play
  obtain ⟨t, b, out, e, law⟩ := replays_long (mem_univ 0) (r := cellsAt.reading V.k) holds (hk ▸ total_holds) holds_off
    (fun ω => image_leaky (holds_one ω) _ _) (image_leaky parts_one _ _) (image_leaky (value_one _) _ _)
    (fun ω => image_leaky (φ_one _ ω) _ _) (takes_bind (m' := 0) (Box.takes_block _ _) fun _ _ => trivial) play
    (even _ (hk ▸ placed .block) _ V rfl) (ω₀ := (fun _ => -1, 0)) ⟨hω, fun _ => rfl⟩
  refine ⟨lone, V.pub, univ, 0, _, b, mem_univ 0, out, t, fun eq => ?_⟩
  have h1 := congrArg (PMF.map fun y => masks (y 0)) eq
  have h2 := congrArg (PMF.map fun z => part univ (some 0) ∘ masks z)
    (law (fun _ => True) _ trivial (fun _ h => h) fun _ _ h _ => iff_true_intro h)
  rw [Box.Long.again] at h1
  simp only [PMF.map_comp] at h1 h2
  have key := h1.symm.trans ((congrArg (PMF.map · _) (funext fun x' => by
    rw [comp_apply, comp_apply, comp_apply, comp_apply, ← map_masks, ← map_masks]; rfl)).trans h2)
  have same (d : Box.Free) : masks ((b.map (stand univ 0)).plus V.r V.pub d) = v := by
    have m := key ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨d, mem_support_unif d, rfl⟩
    obtain ⟨ω, hω', m⟩ := (PMF.mem_support_map_iff ..).1 m
    refine Eq.trans m.symm (funext fun k => ?_)
    rw [comp_apply, ← map_masks, comp_apply, comp_apply, part_holds, ← hk]
    exact ((mem_pick (d := (fun _ => -1, 0)) ⟨⟨hω, fun _ => rfl⟩, trivial⟩ hω').1.2 k).symm
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (some_of e tk 0)
  have hz : (b.map (stand univ 0)).attempts 0 = some (y.map (stand univ 0)) := congrArg (Option.map _) hy
  have two (d d' : Box.Free) : (Proof.modP (Profile.nonce V.pub d.2.2.1 0)).1 = (Proof.modP (Profile.nonce V.pub d'.2.2.1 0)).1 := by
    rw [← Alg.intts_ntts (Proof.modP _).1, ← Alg.intts_ntts (Proof.modP (Profile.nonce V.pub d'.2.2.1 0)).1]
    exact congrArg intts (funext fun k => sub_left_inj.1 (add_left_cancel ((masks_plus hz ..).symm.trans
      ((congrFun ((same d).trans (same d').symm) k).trans (masks_plus hz ..)))))
  obtain ⟨d⟩ : Nonempty Box.Free := inferInstance
  have := congrFun (two (d.1, d.2.1, flipped, d.2.2.2) (d.1, d.2.1, equal, d.2.2.2)) 0
  rw [hA] at this
  simp only [Proof.modP, nonce_flipped, nonce_zero] at this
  exact absurd this (by decide +kernel)
end Block.Joined.Witness
