import Graupel.Adaptive.Keys.Proof.All
import Graupel.Adaptive.Keys.Proof.HiddenLift
import Graupel.Adaptive.Keys.Proof.Wider
/-! # Hidden keys: the counts and the bound -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof Real
open Common.Hop (leaves_map)
open Graupel.Falls.Mirror (New leaves_fixed leaves_fmap new_mono)
open Graupel.Tamper.Release (Test Opens Clear Answered)
attribute [local irreducible] Tamper.Short

set_option exponentiation.threshold 600 in
/-- The sum of the terms of all hops lies below the bound, for q oracle calls and M other moves. -/
theorem numbers {p ε all core S q M : ℝ} (one : p ≤ 1) (e0 : 0 ≤ ε) (a0 : 0 ≤ all) (k0 : 0 ≤ core) (S0 : 0 ≤ S)
    (q0 : 0 ≤ q) (M0 : 0 ≤ M) {n q₁ m k k' s : ℝ} (hn : n = 2 * q + 2 ^ 32 * M + 2 ^ 68) (h1 : q₁ = q + 2 ^ 14 * M + 3) (hm : m = 2 ^ 21 * M)
    (hk : k = q + 2 ^ 15 * (M + 2)) (hk' : k' = q₁ + 2 ^ 8 * (m + 2)) (hs : s = q₁ + 408 * m + 6)
    (inner : s ≤ 2 ^ 256 → S ≤ splitFactor * (all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core))
    (main : p ≤ 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 + (ε + 1 / 2 ^ 193 + (1.04 * S) ^ (4095 / 4096 : ℝ) + (q₁ + m) / 2 ^ 441 +
      (k' / 2 ^ 319 + 1 / 2 ^ 250 + k' * (k' - 1) / 2 / 2 ^ 512) + (q₁ + 56 * m) / 2 ^ 256)) :
    p ≤ bound n ε (n / 2 ^ 257) all core := by
  have j := rejection_nonneg k0
  have n0 : 2 ^ 68 ≤ n := by linarith
  unfold bound
  rcases le_total (2 ^ 256) n with top | top
  · have : 1 ≤ n / 2 ^ 255 := (one_le_div (by positivity)).2 (by linarith)
    have := one_le_rpow (x := 1.048 * (all + n / 2 ^ 255 + rejection core)) (by linarith) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
    have : 0 ≤ n / 2 ^ 257 := by positivity
    linarith
  have square {x : ℝ} (x0 : 0 ≤ x) (l : x ≤ n / 2) : x * (x - 1) / 2 / 2 ^ 512 ≤ n / 2 ^ 259 := by
    have : x * (x - 1) ≤ n / 2 * 2 ^ 255 :=
      (mul_le_mul_of_nonneg_left (by linarith) x0).trans (mul_le_mul_of_nonneg_right l (by positivity))
    linarith
  have s0 : 0 ≤ s := by linarith
  have Z0 : 0 ≤ all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core := by positivity
  have f : 1.04 * splitFactor ≤ 1.048 := by norm_num [splitFactor]
  have u := rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_left (inner (by linarith)) (by norm_num)).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right f Z0))) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have v := square (x := k) (by linarith) (by linarith)
  have v' := square (x := k') (by linarith) (by linarith)
  generalize k * (k - 1) / 2 / 2 ^ 512 = a at main v
  generalize k' * (k' - 1) / 2 / 2 ^ 512 = a' at main v'
  generalize (1.04 * S) ^ (4095 / 4096 : ℝ) = b at main u
  refine (fold (δ := n / 2 ^ 257) (c := 1.048) (θ := 4095 / 4096) one (by positivity) (by positivity) Z0 (by norm_num) (by norm_num)
    (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by positivity) ?_ (by norm_num)) _)
  all_goals linarith
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary S F T N} {q M : ℕ}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs Leaves Rare in
theorem limited {D : Drift S} {table} (pos : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool) {ε : ℝ}
    (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right S E ε) (b : Bounded F T N A q M) :
    (event S F T N (Wins F T N rel)).chance A ≤ limit F T N A D table rel ε q M := by
  have h := hops
  obtain ⟨c1, c2⟩ := h.fronted S E F T N A q M t l l' b
  have all (i) : Law.Calls (fun _ => true) ((front S F T N).run A i) (1 * (q + 2 ^ 14 * M + 3) + 1 * (2 ^ 21 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs h.fronted h.imitated h.paid t l l' b 1 1 1 i).calls (c := fun _ => true)
    (by rintro ((x | _) | _); exacts [Signer.le_rate x, le_rfl, le_rfl])
  have m0 := wins_le F T N rel A b
  have m1 := (lifted S F T N rel A t).trans (key_entry S F T N rel _ t)
  have m2 := h.gates S E F T N rel _ t l l' _ _ c1 c2
  have m3 := h.seals S E F T N rel _ t l l' _ _ c1 c2
  have m4 := h.waits S E F T N rel ((front S F T N).run A) t l l'
  have m5 := h.tosses S E F T N rel _ t l l' _ all
  have m6 := h.pads S E F T N rel ((front S F T N).run A) t l l'
  have m7 := h.joins S E F T N rel ((front S F T N).run A) t l l'
  have m8 := h.smudged S E T (ε + 1 / 2 ^ 193) rel ((imitate S F T N).run ((front S F T N).run A)) t (l.trans l') (by positivity)
    (h.ranged S E T ε t (l.trans l') e0 right)
  have m9 := chain rel (central F T N A) _ low (h.hinted S E F T N A)
  have one : (event S F T N (Wins F T N rel)).chance A ≤ 1 :=
    (Hop.chance_eq ..).trans_le (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one ..))
  have core : 0 ≤ (if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D (central F T N A) :=
    mul_nonneg (by split_ifs <;> positivity) ENNReal.toReal_nonneg
  refine numbers one e0 (add_nonneg (add_nonneg (pos ..) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) core (Hop.chance_nonneg (sign S rel) (central F T N A))
    (Nat.cast_nonneg q) (Nat.cast_nonneg M) rfl rfl rfl rfl rfl rfl (fun top => (m9 ?_).trans_eq ?_) ?_
  · have : ((3 * 1 + (max 1 1 * (q + 2 ^ 14 * M + 3) + (40 * 1 + 260 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 21 * M) + 3 * 1 + 0) : ℕ) : ℝ) ≤ 2 ^ 256 := by
      push_cast; rw [max_self]; linarith
    exact_mod_cast this
  · push_cast; rw [max_self]; congr 5; ring
  · beta_reduce at m4 m6 m7
    dsimp only at m0 m3
    push_cast at m2 m3 m5
    unfold central
    linarith

/-! ## The counts -/
variable (A)
/-- A test that Opens implies keeps a larger record. -/
theorem wide_le (rel : Bool) (test : Test E) (wide : ∀ κ p a k v, Opens κ p a k v → test κ p a k v) (new)
    (fin : ∀ l (s : Falls.Mirror.Real F T N) f, s.entries ⊆ l → new l s.g.log f → New F T N rel s f) :
    chance S F T N test new A ≤ (event S F T N (Wins F T N rel)).chance A := by
  refine (chance_le F T N rel A test new (fun _ => False) (fun p l => l ⊆ p.record) le_rfl (by simp) (fun _ _ _ _ => List.Subset.refl _)
    (fun x ⟨a, b, κ, g, l₀⟩ l sub t => leaves_fixed t ?_) fun p s f sub e _ u => fin _ s f sub (e ▸ u)).trans_eq (add_zero _)
  rcases x with (x | d) | c
  · cases b
    · exact leaves_map _ fun _ => sub
    · exact leaves_map _ fun r => List.append_subset.2 ⟨List.Subset.trans (Order.entries_sub F T N wide _ _ _ _) (List.subset_append_left ..),
        List.Subset.trans sub (List.subset_append_right ..)⟩
  · cases a <;> cases b <;> exact sub
  · cases a; exacts [fun _ => sub, sub]
theorem by_le (test : Test E) (wide : ∀ κ p a k v, Opens κ p a k v → test κ p a k v) :
    forgeBy S F T N test A ≤ (event S F T N (Wins F T N true)).chance A := wide_le A true test wide _ fun _ _ f sub n y z =>
  new_mono _ _ (fun _ _ u => ⟨u.1, u.2.imp fun _ w => ⟨w.1, sub w.2⟩⟩) f (n y z)
theorem clear_le {ε : ℝ} (e0 : 0 ≤ ε) (right : Right S E ε) :
    forgeBy S F T N Clear A ≤ (event S F T N (Wins F T N true)).chance A + ε := by
  refine chance_le F T N true A Clear _ _ (Agree S F T N) e0 right (fun κ g h idle => .inr ⟨rfl, idle, fun c y m d ok =>
    by_contra fun u => h ⟨c, y, m, d, ok, u⟩⟩) (fun x ⟨a, b, κ, g, l₀⟩ l h t => ?_) ?_
  swap
  · rintro p s f (⟨-, -, long⟩ | ⟨e, -⟩) e' ok n
    · exact (long ok).elim
    · rw [e, e'] at n; exact n
  rcases x with (x | d) | c
  · refine leaves_fixed t ?_
    cases b
    · obtain ⟨-, u, -⟩ | ⟨rfl, h⟩ := h
      · cases u
      refine leaves_fmap (P := fun r => r.2.state = g.state) ?_ fun r m => .inr ⟨rfl, (if_neg nofun).mpr
        ⟨m ▸ ((if_neg nofun).mp h).1, ((if_neg nofun).mp h).2⟩⟩
      rcases x with z | _ | _ | ⟨_, x⟩
      exacts [fun _ => rfl, rfl, by simp only [early, Model.answer]; split_ifs <;> rfl, x.elim]
    · obtain dead | ⟨rfl, ch, right, p, h⟩ := h
      · exact leaves_map _ fun _ => .inl dead
      refine leaves_fmap (stays F T N x g fun i => (h i).2) fun r m => .inr ⟨?_, ch, right, p, fun i => ⟨(h i).1, m i⟩⟩
      exact congrArg (· ++ _) (same_entries F T N (fun i _ _ _ _ _ e => Tamper.Release.Reading.reads right (h i).1 (h i).2 e) x r.1)
  · refine leaves_fixed t ?_
    by_cases c : a ∧ ¬ b
    swap; · exact (congrArg (Agree S F T N · l) (if_neg c)).mpr h
    refine (congrArg (Agree S F T N · l) (if_pos c)).mpr ?_
    obtain ⟨-, u, -⟩ | ⟨e, h⟩ := h
    · exact (c.2 u).elim
    by_cases ok : Short (d.moved κ)
    swap; · exact .inl ⟨c.1, rfl, ok⟩
    replace h := (if_neg c.2).mp h
    refine .inr ⟨e, c.1, (if_pos c.1).mp h.2 d ok, fun i => ((changed F T N d κ g).state i).1.secrets, fun i => ⟨rfl, ?_⟩⟩
    obtain ⟨p, e⟩ := h.1 i
    simp only [changed]
    erw [e]; exact .start
  · cases a
    swap; · exact leaves_fixed t h
    intro r m
    obtain ⟨y, u, v⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 v
    obtain ⟨u, -⟩ | ⟨e, h⟩ := h
    · cases u
    cases b
    · exact .inr ⟨e, h.1, h.2 c y u⟩
    · cases h.1
attribute [local irreducible] Chain Rows Ends Hop12 Hop8 Hop9 Hop10 Right Bounded Dealt.table Ideal.table Law.Calls Leaves
set_option exponentiation.threshold 600 in
theorem bounds {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (rows : Rows D table) (ends : Ends D)
    (right : ∀ E ε, Correct E ε → Right S E ε) : Bounds D table Correct := fun E F T N A ε q M t l l' e ok b => by
  have h (rel) := limited pos (chained hop12 hop8 hop9 hop10 S D table rows ends) rel t l l' e (right E ε ok) b
  refine ⟨(wide_le A false _ (fun _ _ _ _ _ _ => trivial) _ fun _ _ _ _ n => n).trans (h false),
    (wide_le A true _ (fun _ _ _ _ _ _ => trivial) _ fun _ _ f _ n y _ => new_mono _ _ (fun _ _ u => u.1) f (n y)).trans (h true),
    (by_le A _ fun _ _ _ _ _ _ => trivial).trans (h true), (by_le A _ fun _ _ _ _ _ => id).trans (h true),
    (clear_le A e (right E ε ok)).trans ?_⟩
  have := h true
  unfold limit bound at *
  linarith
theorem afterIdeal : AfterIdeal := by unfold AfterIdeal; exact bounds ideal_nonneg rows_drawn ends_drawn premises.2
end Graupel.Adaptive.After.Hidden
