import Rime.Counted.Kept.Proof.Shake.Cover
import Rime.Counted.Kept.Proof.Shake.Link
import Rime.Counted.Proof.Answers.FlatSize
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Rime.Keygen Rime.Counted.Kept.Library.Sound
open Rime
open Common (Bytes)
open Cost.Kept (Table value)
open Cost.Data (code)
variable {x : Caps} {i k q u u' v₀ v₁ : ℕ} {up sis : Bool} {feed test : Code} {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {v : Val}
  {E : Library} {T : Table → Prop}

theorem no_tests : Tests (fun _ => 0) (.num 0) (.num 0) 1 1 0 1 0 :=
  ⟨fun _ _ => num 0, Answers.Is 0, fun _ => rfl, rfl, fun _ e => e ▸ le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => gp_num.gp fun _ => by omega,
    fun _ _ _ _ _ _ => (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => by omega⟩
theorem tests_used {want : Bytes → ℕ} (hs : sis → up) (hw : ¬ sis → ∀ y, want y = 0) (H : Tests want feed test q u u' v₀ v₁) :
    ∃ (K : ℕ → ℕ → Val) (P : Circuit.Shape → Prop), (∀ z, K z 0 = num 0) ∧ P (.known (num 0)) ∧ (∀ t, P t → t.whole ≤ q) ∧
    (∀ E w z m, value E w (if sis then feed else .num 0) (pair (pair (num m) (num (z / 2 ^ (1088 * m) % 2 ^ 1088))) (pair (num (firsts up z (m + 1))) (K z m))) =
      some (K z (m + 1))) ∧
    (∀ E w (y : Bytes) m r H, r < 136 → y.length = 136 * m + r → (sis → H = firsts up (code y).nat (m + 1)) → value E w (if sis then test else .num 0)
      (pair (pair (pair (num m) (num r)) (num ((code y).nat / 2 ^ (1088 * m)))) (pair (num H) (K (code y).nat m))) = some (num (want y))) ∧
    (∀ L a g m, Gp L a g (if sis then feed else .num 0) (Nd (Nd (Answers.Is m) (Reg 1088 1088)) (Nd (Reg 1 (1088 * blocks up)) P)) P (u + u' * m.size + 1)) ∧
    ∀ L a g m r, r < 136 → Gp L a g (if sis then test else .num 0) (Nd (Last m r) (Nd (Got sis) P)) (Answers.Num 1 1) (v₀ + v₁ * m.size + 1) := by
  obtain ⟨K, P, h1, h2, h3, h4, h5, h6, h7⟩ := H
  cases sis
  · exact ⟨fun _ _ => num 0, Answers.Is 0, fun _ => rfl, rfl, fun _ e => e ▸ h3 _ h2, fun _ _ _ _ => rfl, fun _ _ y _ _ _ _ _ _ => hw nofun y ▸ rfl,
      fun _ _ _ _ => gp_num.gp fun _ => by omega, fun _ _ _ _ _ _ => (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => by omega⟩
  obtain rfl := hs rfl
  exact ⟨K, P, h1, h2, h3, h4, fun E w y m r _ a b c => c rfl ▸ h5 E w y m r a b, fun L a g m => (h6 L a g m).gp fun _ => Nat.le_succ _,
    fun L a g m r c => ((h7 L a g m r c).from fun _ y => y.mono (fun _ => id) fun _ y => y.mono (fun _ y => y.2 rfl) fun _ => id).gp fun _ => Nat.le_succ _⟩
theorem sha_priced (r : x.ρ ∈ Rime.rows) (V : Answers.View up d gid set v) (hs : sis → up) (hi : sis → i = 4)
    (hn : progN (prog x.ρ.n up sis (pars x)) ≤ k) (H : Tests (fun y => if sis ∧ typed x y then 1 else 0) feed test q u u' v₀ v₁) :
    Priced x i 1 (shaChain x.ρ.n up sis (pars x) feed test) E T (shaC x.ρ.n up sis (pars x) (testOf x sis)) (form x up)
      (shaBill x.ρ up sis k q u u' v₀ v₁) v := fun a g => by
  obtain ⟨K, P, h1, h2, h3, h4, h5, h6, h7⟩ := tests_used hs (fun c y => if_neg fun e => c e.1) H
  have row := (pars_ok r).row; have bl := blocks_le (up := up)
  refine chained_of (fun m => Sp (Firsts up m) P) (carry up K) (.inl ⟨rfl, ⟨num_zero, fun c => by omega⟩, h2⟩) (fun m t => carry_whole h3)
    (fun m => gp_step (h6 _ a g m)) (fun m => ?_) (fun m l hl t ht => ?_) (fun _ => rfl) (fun z m => value_step h1 (h4 _ _ z m)) fun w _ m l hl z hz => ?_
  · change _ + (sis.toNat + 1) * _ ≤ u + 2176 * blocks up - 949 + (u' + 1) * m.size + (1 + sis.toNat) * _
    rw [Nat.add_mul u', Nat.add_comm 1]; omega
  · obtain ⟨b, Y, y1, y2, y3, y4⟩ := tiers_ge (k := k) row hs (136 * m + l)
    obtain ⟨Φ, f1, f2⟩ := pz_fin (C := shaChain x.ρ.n up sis (pars x) feed test) (a := a) (g := g) r V hi rfl id hl y1 y2 y3 (h7 _ a g m l hl) hn
    obtain ⟨z, e1, e2⟩ := Pz.ends (ρ := 1088) (W := 8 * x.L + 1) (t := endIn m l t ((form x up).fill v)) f1
      ⟨trivial, ⟨trivial, ⟨trivial, rfl, rfl⟩, _, ⟨by omega, le_rfl⟩, le_rfl, rfl⟩, trivial, ht, rfl⟩ le_rfl (by decide)
    exact ⟨z, e1, fun d => let ⟨n, a1, a2, a3⟩ := e2 d; a3.trans ((f2 n _ a1 a2).trans (ends_ge row hs hl (y4 a g _)))⟩
  · refine sha_link row h1 hl hz (want := if sis ∧ typed x z then 1 else 0) ?_ fun w H e => h5 _ w z m l H hl hz e
    cases sis
    · rw [if_neg (by simp)]; rfl
    · obtain ⟨_, -, e⟩ := typed_run (E := E) (v := v) r z
      simp only [true_and]; rw [testOf, if_pos rfl, value, e]; rfl
theorem sha_text (r : x.ρ ∈ Rime.rows) : let C := shaChain x.ρ.n up sis (pars x) feed test
    C.step.size + C.fin.size ≤ feed.size + test.size + 66300 := by
  have h := size_sha (up := up) (sis := sis) (test := .num 0) r
  have c := cut_facts (pars_ok r).row; have bl := blocks_le (up := up)
  have s : Nat.size 1088 = 11 ∧ Nat.size 832 = 10 ∧ Nat.size 136 = 8 ∧ Nat.size 8 = 4 ∧ Nat.size 17 = 5 ∧ Nat.size 6657 = 13 ∧ Nat.size 3 = 2 := by decide +kernel
  have s1 : (blocks up - 1).size ≤ 3 := Nat.size_le.2 (by omega)
  have s2 : (1088 * blocks up).size ≤ 13 := Nat.size_le.2 (by omega)
  have s3 : (cutBytes x.ρ.n).size ≤ 9 := Nat.size_le.2 (by omega)
  have s4 : (setC up).size ≤ 15 := by cases up <;> decide +kernel
  have s5 (f : Code) : (if sis then f else .num 0).size ≤ f.size + 1 := by cases sis; exacts [Nat.le_add_left .., Nat.le_succ _]
  have s6 : (if sis then Code.num 1 else .comp .fst .fst).size ≤ 3 := by cases sis <;> decide
  have s7 : (ctrlC x.ρ.n up sis (pars x)).size = (progC (cx up) 0 (prog x.ρ.n up sis (pars x))).size + 13 := by
    change _ = (Code.comp (progC (cx up) 1 (prog x.ρ.n up sis (pars x)).tail) (.pair (((prog x.ρ.n up sis (pars x)).headD off).code (cx up) 0) .id)).size + 13
    simp only [ctrlC, Code.size, Nat.size_zero]; omega
  have s8 : (altBy x.ρ.n up (pars x) (restBy x.ρ.n up (pars x) (laneC sis))).size ≤ (altOf x.ρ.n up sis (pars x)).size + 5 := by
    have : (laneC sis).size ≤ (if sis then askC else .num 0).size + 5 := by cases sis <;> decide +kernel
    unfold altBy altOf restBy Answers.restOf; generalize (if sis then askC else .num 0) = c at *; split_ifs <;> simp only [Code.size] <;> omega
  have := s5 feed; have := s5 test
  simp only [shaC, shaChain, shaStep, shaFin, headC, midC, gotC, flagsC, frontC, partC, Code.size, Nat.size_zero, Nat.size_one, s] at *
  omega
end Rime.Counted.Kept
