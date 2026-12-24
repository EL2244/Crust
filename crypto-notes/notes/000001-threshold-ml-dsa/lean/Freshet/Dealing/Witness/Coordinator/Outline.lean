import Freshet.Dealing.Witness.Coordinator
import Freshet.Dealing.Witness.Design
import Freshet.Dealing.Proof.Agree
/-! # Outlines of plans, and the settings of the controls

An outline counts the honest parties in their order, keeps lot `k` for key `k` and the first nonce lots, and takes the first
`D` honest parties for each key. The settings `known` and `zero` meet `Setting.Fit` as the design does. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

/-! ## Outlines -/
theorem outline_of (G : Setting) (hG : G.Valid) (hK : G.K ≤ G.ks) (hy : 1 ≤ G.ny) (hΛ : G.ks + G.ny ≤ G.Λ) :
    ∃ π : Plan G, Outline π ∧ 1 ≤ π.size := by
  have h3 := hG.three
  have hD : G.D = G.f + 1 := rfl
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = G.N - G.f := ⟨G.N - G.f - 1, by omega⟩
  have hc : #(G.Cᶜ) = r + 1 := by rw [card_compl, Fintype.card_fin, hG.2.2.1, hr]
  have hDr : G.D ≤ r + 1 := by omega
  let P : Fin (r + 1) ↪ Party G := (G.Cᶜ.orderEmbOfFin hc).toEmbedding
  let d : Deal G := ⟨G.Cᶜ, 0, 0, fun _ k => ⟨k.val, by have := k.isLt; omega⟩,
    fun _ n => ⟨G.ks + min n.val (G.ny - 1), by omega⟩⟩
  refine ⟨⟨d, r, P, fun _ => (Fin.castLEEmb hDr).trans P, 0, 0⟩,
    ⟨⟨fun i => orderEmbOfFin_mem _ hc i, fun _ i => ⟨_, rfl⟩⟩, ⟨?_, fun i => ⟨fun k => ?_, fun k k' e => ?_, fun n => ?_,
      fun n hn n' hn' e => ?_⟩⟩, rfl⟩, ?_⟩
  · show G.N - G.f ≤ #(G.Cᶜ); omega
  · show k.val < G.ks; have := k.isLt; omega
  · exact Fin.ext (congrArg Fin.val e : _)
  · show G.ks ≤ G.ks + _; omega
  · have e' : G.ks + min (min n G.ny) (G.ny - 1) = G.ks + min (min n' G.ny) (G.ny - 1) := congrArg Fin.val e
    have h1 : n < G.ny := hn
    have h2 : n' < G.ny := hn'
    omega
  · show 1 ≤ min G.V ((r + 1) * G.ny / G.D)
    refine le_min (Nat.mul_pos hG.2.2.2.1 hG.2.2.2.2.2.2.2.1) ((Nat.le_div_iff_mul_le (by omega)).2 ?_)
    calc 1 * G.D = G.D * 1 := by ring
      _ ≤ (r + 1) * G.ny := Nat.mul_le_mul hDr hy

/-- A table with an entry for the first view alone passes under a plan that supplies a nonce. -/
theorem entries_first {G : Setting} (π : Plan G) (h : 1 ≤ π.size) (w : Vec 6 (ZMod 16)) :
    π.Entries fun v => if v.val = 0 then some (v, w) else none := by
  refine ⟨fun v n w' e => ?_, fun v v' n n' w₁ w₂ hv e e' => ?_⟩
  · dsimp only at e
    split at e
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨by omega, rfl⟩
    · cases e
  · dsimp only at e e'
    split at e
    · split at e'
      · have : v.val < v'.val := hv
        omega
      · cases e'
    · cases e

theorem outline_exists (h : CommitteeFit) : OutlineExists := by
  refine ⟨outline_of, fun N C U K pre h4 h128 hC hK => ?_⟩
  intro G κ
  have hG : G.Valid := (h.1 N C U K pre 1 (fun _ => 0) h4 h128 hC hK).2.1.1
  have hL : 1 ≤ (rowOf ((N - 1) / 3)).L := hG.2.2.2.2.2.2.2.1
  have hy : 1 ≤ keptAt N K := by
    unfold keptAt
    refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
    have : 1 ≤ K * (rowOf ((N - 1) / 3)).L * ((N - 1) / 3 + 1) := Nat.mul_pos (Nat.mul_pos hK hL) (Nat.succ_pos _)
    omega
  obtain ⟨π, ho, hs⟩ := outline_of G hG (show K ≤ keyLots K by unfold keyLots; omega) hy
    (show keyLots K + keptAt N K ≤ keyLots K + keptAt N K + 48 by omega)
  refine ⟨π, _, ⟨0, Nat.mul_pos hK hL⟩, [0, 0, 0, 0, 0, 0, 0, 1], ho, entries_first π hs 0, rfl, ?_⟩
  show numOf (([0, 0, 0, 0, 0, 0, 0, 1] : Bytes).take 8).reverse - 1 = 0 * _ + 0
  rw [Nat.zero_mul]
  decide

/-! ## The settings of the controls -/
theorem map_zero_blocks : (PMF.uniformOfFintype RangeKeys.Sampler.Blocks).map (fun _ => (0 : Pair)) = PMF.pure 0 := by
  rw [show (fun _ : RangeKeys.Sampler.Blocks => (0 : Pair)) = Function.const _ 0 from rfl, PMF.map_const]
theorem known_valid : known.Valid := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩ :=
    design_valid (U := 1) (K := 1) (pre := []) (first := fun _ => 0) le_rfl
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun a => ?_, a11⟩
  show (PMF.uniformOfFintype RangeKeys.Sampler.Blocks).map
    (if a.val < keyLots 1 then fun _ => (0 : Pair) else RangeKeys.Sampler.shapeOf row8.y1 row8.y2) =
      if a.val < keyLots 1 then PMF.pure 0 else Draw.pair row8.y1 row8.y2
  by_cases h : a.val < keyLots 1
  · rw [if_pos h, if_pos h]; exact map_zero_blocks
  · rw [if_neg h, if_neg h]; exact RangeKeys.Sampler.shape_law row8.y1 row8.y2 (by decide) (by decide)
theorem zero_valid : zero.Valid := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩ := known_valid
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun a => ?_, a11⟩
  show (unif RangeKeys.Sampler.Blocks).map (fun _ => (0 : Pair)) = if a.val < keyLots 1 then PMF.pure 0 else PMF.pure 0
  rw [ite_self]; exact map_zero_blocks
theorem known_fit : known.Fit := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩ := (joined_fit 1 1 [] (fun _ => 0) le_rfl).1
  exact ⟨known_valid, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩
theorem zero_fit : zero.Fit := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩ := known_fit
  exact ⟨zero_valid, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩
theorem known_calls : known.SchemeCalls 1 :=
  ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial⟩
theorem known_outline : ∃ π : Plan known, Outline π :=
  (outline_of known known_valid (show 1 ≤ keyLots 1 by decide) (show 1 ≤ keptLots 1 by decide)
    (show keyLots 1 + keptLots 1 ≤ keyLots 1 + keptLots 1 + 48 by omega)).imp fun _ h => h.1
theorem zero_outline : ∃ π : Plan zero, Outline π ∧ 1 ≤ π.size :=
  outline_of zero zero_valid (show 1 ≤ keyLots 1 by decide) (show 1 ≤ keptLots 1 by decide)
    (show keyLots 1 + keptLots 1 ≤ keyLots 1 + keptLots 1 + 48 by omega)

theorem known_f : known.f = 8 := design_f (U := 1) (K := 1) (pre := []) (first := fun _ => 0)
theorem known_D : known.D = 9 := design_D (U := 1) (K := 1) (pre := []) (first := fun _ => 0)
theorem known_perMove : known.perMove = 15149673 := by
  have hL : known.Λ = 433 := rfl
  have hV : known.V = 1 * 1024 := rfl
  have hK : known.K = 1 := rfl
  have hN : known.N = 25 := rfl
  unfold Setting.perMove
  rw [hV, known_D, hN, hL, hK]
theorem known_loss : lossDeal known (14 + 825 * known.perMove) ≤ 1 / 2 ^ 200 := by
  have hc : Nat.choose (25 - 8) (8 + 2) = 19448 := by norm_num [Nat.choose]
  have hL : known.Λ = 433 := rfl
  have hr : known.reps = 16 := rfl
  have hU : known.U = 1 := rfl
  have hN : known.N = 25 := rfl
  have hq : (Common.q : ℝ) = 8380417 := by norm_num [Common.q]
  unfold lossDeal
  rw [known_perMove, known_f, hN, hL, hr, hU, hc, hq]
  norm_num

/-- A card of the first nine parties, which lists the eight corrupt ones. -/
def knownWho : Fin known.D ↪ Party known := firstNine (U := 1) (K := 1) (pre := []) (first := fun _ => 0)
def zeroWho : Fin zero.D ↪ Party zero := knownWho
theorem known_lists : ∀ j ∈ known.C, j ∈ Set.range knownWho := fun j hj => by
  have h : j.val < 8 := (mem_filter.1 (show j ∈ univ.filter fun i : Fin 25 => i.val < 8 from hj)).2
  exact ⟨⟨j.val, by rw [known_D]; omega⟩, Fin.ext rfl⟩
/-- A block of view 0. -/
def M0 : Bytes := List.replicate 8 0
theorem numOf_M0 : numOf (M0.take 8).reverse = 0 := by decide
theorem known_covers : ∀ κ k (tab : Dig), known.covers (List.ofFn tab ++ known.terms κ k) (known.view M0) := by
  intro κ k tab
  have hk : k.val < 1 := k.isLt
  show numOf (M0.take 8).reverse / row8.L = numOf ((List.ofFn tab ++ bytesOf (0 + k.val)).drop 64)
  rw [List.drop_left' List.length_ofFn, numOf_bytesOf, numOf_M0, Nat.zero_div]
  omega
theorem zero_covers : ∀ κ k (tab : Dig), zero.covers (List.ofFn tab ++ zero.terms κ k) (zero.view M0) := known_covers
/-- The first view of the session. -/
def v0 : Fin zero.V := ⟨0, show 0 < 1 * 1024 by norm_num⟩
theorem zero_view : ∀ κ, zero.view M0 = zero.global κ v0 := fun _ => by
  show numOf (M0.take 8).reverse = 0 * _ + 0
  rw [numOf_M0, Nat.zero_mul]
theorem zero_card : #(zero.Cᶜ) = 17 := by
  rw [card_compl, Fintype.card_fin, zero_valid.2.2.1]
  exact (congrArg (25 - ·) known_f : _)
end Freshet.Dealing.Witness.Coordinator
