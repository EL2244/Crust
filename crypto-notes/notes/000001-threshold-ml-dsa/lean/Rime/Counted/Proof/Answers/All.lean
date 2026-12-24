import Rime.Counted.Proof.Answers.FlatShort
import Rime.Counted.Proof.Answers.FlatSize
import Rime.Counted.Proof.Answers.Join
import Rime.Counted.Proof.Answers.Law
open Cost Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Answers
open Classical Cost.Val Common Rime.Keygen Cost.Flat
open Cost.Circuit
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans moveString)
open Cost.Data (code)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} {c : ℕ → ℕ}

def thinAt (X : Chain x I' R' α') [Merges x X.V] (at₀ : X.σ → Option Key) (up sis : Bool) (seen : X.σ × Wide.Patch → Seen x) (below : Bytes → Low x R' Out)
    (t : X.σ × Wide.Patch) : (z : Hash) → Low x R' (Ans x.L z)
  | .inl y => fat x X at₀ t (.inl y) | .inr y => if (seen t).Inv up then thinOf up sis (seen t) below y else fat x X at₀ t (.inr y)
variable [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)]
theorem cert_of {X : Chain x I' R' α'} [Merges x X.V] {lay at₀} {view : X.σ × Wide.Patch → Val → Prop} {up sis : Bool} {seen : X.σ × Wide.Patch → Seen x}
    {below : Bytes → Low x R' Out} {i s k k' : ℕ} {k₀ : Code} {s₀ s₁ h₀ T₀}
    (h : Prints c (nums k' ([s₀, s₁, 8, 1] ++ shaSteps x.ρ sis k) h₀ [3 + 5 * sis.toNat, sis.toNat, 1 + sis.toNat, 0] T₀ (table x.ρ up sis k)))
    (hk : x.ρ ∈ Rime.rows → k = (if up then x.ρ.t - 1 else 0) ∧ 2 + k ≤ k') (hs : sis → up) (hi : sis → i = 4)
    (flat : ∀ t y, fat x X at₀ t (.inr y) = fatOf up (seen t) below y) (hb : up → ¬ sis → ∀ y, below y = own (oraWay x false (.f y)))
    (calm : ∀ t z, ¬ Shake.long z → Calm (fat x X at₀ t z)) (calm' : ∀ y : Bytes, y.length < 128 → Calm (below y))
    (hB : ∀ D π θ, sis → ∀ y, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (code y) (pb <$> below y) (numOf 2049) .ask ((code y).size + 100 + π.g * ((code y).size / 1088 + 2)))
    (sees : ∀ t v, view t v → (seen t).Inv up ∧ View up (seen t).d (seen t).gid (seen t).set v ∧ (up → CellView (seen t) v))
    (size : k₀.size + (if sis then 1040000 else 1) + 66006 ≤ s) (plain : ∀ m, _root_.Cost.Plain m k₀ 1) {a b : ℕ} (ha : a + 10 ≤ s₀) (hb' : b + 1 = s₁)
    (r₀ : ∀ D π θ t v, view t v → ∀ y : Bytes, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 0) (code y))) v) (fat x X at₀ t (.inl y))
      (sized (2 ^ 23)) k₀ (a + b * (code y).size + π.g * (((code y).size - 1) / 1088 + 8)))
    (l₀ : ∀ t v, view t v → Within x i 0 10753 1344 k₀ ((form x up).fill v) fun a g w p => units c a g 0 w p) :
    AnsCert x i s c X lay at₀ view (form x up) := fun r f _ => by
  have hn : progN (prog x.ρ.n up sis (pars x)) ≤ k := (hk r).1 ▸ cor_count f r
  refine ⟨thinAt X at₀ up sis seen below, ansC k₀ (shaC x.ρ.n up sis (pars x) (testOf x sis)), ?_, ?_, flat_same X lay fun t z => ?_, fun t z l => ?_,
    fun D π θ t v e => ?_⟩
  · have := size_sha (up := up) (sis := sis) (test := testOf x sis) r
    have : (testOf x sis).size ≤ if sis then 1040000 else 1 := by cases sis; exacts [le_rfl, typed_size r]
    simp only [Code.size]; omega
  · have := plain fun _ => i = 4
    have := plain_sha (n := x.ρ.n) (up := up) (P := pars x) (m := fun _ => i = 4) (test := testOf x sis) (fun u _ => decide_eq_true (hi u))
      (by cases sis; exacts [inferInstanceAs (_root_.Cost.Plain _ (.num 0) 0), typed_plain _])
    exact _root_.Cost.Plain.mono inferInstance (by have := (hk r).2; rw [calls_eq h]; omega)
  · cases z with
    | inl y => exact .inl rfl
    | inr y => rw [thinAt]; split_ifs with u; exacts [flat t y ▸ twin_sha r f u hs hb y, .inl rfl]
  · cases z with
    | inl y => have := calm t (.inl y) l; rw [thinAt]; generalize fat x X at₀ t (.inl y) = p at this ⊢; exact this.out
    | inr y => rw [thinAt]; split_ifs; exacts [(calm_thinOf (pars_ok r).row.1 (short_of l) (calm' y (short_of l))).out, (calm t (.inr y) l).out]
  · obtain ⟨u, V, C⟩ := sees t v e
    exact answers_of (n₀ := fun ℓ => a + b * ℓ + π.g * ((ℓ - 1) / 1088 + 8)) (n₁ := fun ℓ => 600001 + 517000 * sis.toNat + (104 + 16 * k) * longOf x.ρ + 3020 * k +
      (4 + 81 * sis.toNat) * ℓ + π.g * (5 + k + (2 + k) * wholeOf x.ρ + (1 + sis.toNat) * (ℓ / 1088))) (fun y => by rw [thinAt]; exact r₀ D π θ t v e y) (fun y => by rw [thinAt, if_pos u]; exact sha_run r V hs hn C (hB D π θ) y) (xof_steps h ha hb') (sha_steps h) (l₀ t v e)
      (sha_within r V hs hn hi h)
omit [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] in
theorem lat_sees {r} (t : ((latChain x r).σ × ℕ × Core.State) × Wide.Patch) (v) (h : LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2 v) :
    (latSeen t).Inv true ∧ View true (latSeen t).d (latSeen t).gid (latSeen t).set v ∧ (true → CellView (latSeen t) v) := by
  obtain ⟨i, j, l, t₁, t₂, t₃, h1, ⟨c1, c2, c3, c4⟩, h3, h4, rfl⟩ := h
  refine ⟨⟨h3, fun y => (h4.2 y).1, c3, fun u => absurd rfl u⟩, ⟨⟨i, h1⟩, c1, l, h4⟩, fun _ => ⟨c2.2.2.1, fun g hg => ?_⟩⟩
  obtain ⟨G, e, rfl⟩ := Option.map_eq_some_iff.1 hg
  exact c4 G e
theorem kem_ans (h : Prints c (kemNums x.ρ)) : KemAns x 24 c := fun r j m row f _ => by
  refine ⟨fun t z => match z with | .inl y => fat x _ (fun _ => none) t (.inl y) | .inr y => strN y, ansC ownC (.comp (.keep 3) strC), by decide,
    have := own_plain fun _ => 1 = 4; _root_.Cost.Plain.mono inferInstance (by rw [calls_eq h]; decide),
    flat_same _ _ fun t z => match z with | .inl _ => .inl rfl | .inr y => .inr fun F => ⟨_, kem_value row _ t y F, .own .ret⟩,
    fun t z l => ?_, fun D π θ t v _ => ?_⟩
  · cases z with
    | inl y => have := calm_kem (fun _ => none) t (.inl y) l; dsimp only; generalize fat x (kemChain x r j m) (fun _ => none) t (.inl y) = p at this ⊢; exact this.out
    | inr y => exact (calm_ask (calm_str (short_of l)) fun _ => calm_ret).out
  have l := long_facts row; have L := long_le (x := x)
  refine answers_of (n₀ := fun ℓ => 10760 + 2 * ℓ + π.g * ((ℓ - 1) / 1088 + 8)) (n₁ := fun ℓ => 8 * x.L + 2 * ℓ + π.g * ((ℓ - 1) / 1088 + whole x) + 6)
    (fun y => by dsimp only; rw [fat_xof, fatX_none]; exact own_run y) (fun y => ?_) (xof_steps h (by decide) rfl) (fun ℓ => ?_) (own_within h) fun a g w => ?_
  · exact (ex_from (To.now (c := strC) (w := code y) (j := 5) rfl) (ex_str (move_facts row y).1)).mono
      (fun o _ q => ⟨q.1.trans (code_pb o).symm, by rw [q.1, Val.size, pb_size]; omega⟩) (by omega)
  · have := Nat.mul_le_mul_left π.g (show (ℓ - 1) / 1088 + whole x ≤ wholeOf x.ρ + 1 * ((ℓ + 5) / 1088) by omega)
    rw [steps_eq h (by decide)]; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  · refine ⟨_, _, _, Nat.le_succ _, Rz.after gp_str (streams _ _ _ fun _ => Str.whole), fun n p a1 a2 => ?_⟩
    have s := spent_le (g := g) (z := max (w + 1) 3) a2
    rw [show (max (w + 1) 3 - 1) / 1088 = w / 1088 by omega, Nat.mul_add, Nat.mul_add] at s
    beta_reduce; rw [units_eq (j := 1) h (by decide) (by simp)]; simp [upto_cons, upto, Tier.at, Tier.add, Tier.zero, Nat.add_mul]; omega
theorem prf_ans (h : Prints c (prfNums x.ρ)) : PrfAns x 66020 c := fun r j =>
  cert_of (up := false) (sis := false) (seen := prfSeen) (below := fun _ => pure 0) (k₀ := ownC) h (fun _ => ⟨rfl, le_rfl⟩) nofun nofun (fun t y => fat_prf _ t y _) nofun
    (calm_prf _) (fun _ _ => calm_ret) (fun _ _ _ => nofun) (fun t v e => ⟨⟨rfl, fun _ u => absurd rfl u, fun _ _ _ u => absurd rfl u, fun _ => ⟨rfl, rfl⟩⟩, ⟨e, rfl, rfl⟩, nofun⟩)
    (by decide) own_plain (a := 10760) (b := 2) (by decide) rfl (fun _ _ _ t v _ y => by rw [fat_xof, fatX_none]; exact own_run y) fun _ _ _ => own_within h
theorem key_ans (h : Prints c (keyNums x.ρ)) : KeyAns x 68210 c := fun r =>
  cert_of (up := true) (sis := false) (seen := latSeen) (k₀ := patchC) h (fun r => ⟨rfl, by have := row_small r; omega⟩) nofun nofun (fat_key _) (fun _ _ _ => rfl)
    (calm_key _) calm_fips (fun _ _ _ => nofun) lat_sees (by have := patch_size; simp; omega) patch_plain (a := 13600) (b := 6) (by decide) rfl
    (fun _ _ _ t v e y => patch_run (LatView.kept e) y) fun _ _ e => patch_within (LatView.kept e) h
theorem sis_ans (h : Prints c (sisNums x.ρ)) : SisAns x 1108210 c := fun r =>
  cert_of (X := sisChain x r) (R' := fun _ : Bytes => Out) (view := fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (up := true) (sis := true) (seen := latSeen)
    (k₀ := patchC) h (fun r => ⟨rfl, by have := row_small r; omega⟩) id (fun _ => rfl) (fat_sis _)
    (fun _ u => absurd rfl u) (calm_sis _) (fun y _ => calm_down y) (fun D π θ _ y => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1.trans (code_pb o), (pb_size o).le⟩, by
      have : (port x (fun _ : Bytes => Out) D π 4 θ).fee (.inl y) = π.g * (((code y).size - 1) / 1088 + 2) := by
        change (library x D π 4).toll (.inl (code y)) = _; simp only [library, true_or, if_true]
        rw [show perms x 2 .all = 2 from (rfl : _ = (2049 + 1088 - 2) / 1088).trans (by norm_num)]
      have := Nat.mul_le_mul_left π.g (show ((code y).size - 1) / 1088 + 2 ≤ (code y).size / 1088 + 2 by omega)
      change (code y).size + (0 + (port x (fun _ : Bytes => Out) D π 4 θ).fee (.inl y)) ≤ _; omega⟩⟩)
    lat_sees (by have := patch_size; simp; omega) patch_plain (a := 13600) (b := 6) (by decide) rfl (fun _ _ _ t v e y => patch_run (LatView.kept e) y) fun _ _ e => patch_within (LatView.kept e) h
end Rime.Counted.Answers
