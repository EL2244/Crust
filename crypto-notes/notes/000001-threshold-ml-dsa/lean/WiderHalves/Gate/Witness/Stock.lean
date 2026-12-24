import WiderHalves.Gate.Witness.Statement
import WiderHalves.Gate.Proof.Counts
/-! # The stock signer behind the gate -/
noncomputable section
namespace WiderHalves.Gate.Witness
open Classical Finset Function Common
open scoped ENNReal
variable {m : ℕ} (a₀ : Fin m) (L : ℕ)

/-- The states of the two games agree, and each signed message was approved at a₀. -/
def Agree (sk : (Rho × Mat) × Pair) (g : (stock m a₀ L).Config) (u : (Option (Option (Msg × Dig)) × List Dig) × List (Bytes × Option Sig)) : Prop :=
  g.state = (sk, u.1.2) ∧ g.fallen = (stock m a₀ L).corrupt.toList ∧ g.waiting.map (·.2.2) = u.1.1 ∧
  (∀ w ∈ g.waiting, w.1 = a₀ ∧ ∀ y ∈ w.2.2, y = w.2.1) ∧ ∀ y ∈ u.2.map Prod.fst, ∃ x sid, x.format = y ∧ (a₀, x, sid) ∈ g.approved
/-- The stock scheme, written on the oracles of the gate. -/
abbrev plain : SigScheme (Bytes ⊕ Empty) (Base Bare) where
  PK := (Rho × Mat) × Vec 6 Fq
  SK := (Rho × Mat) × Pair
  Sig := Sig
  keygen := do let a ← sample (unif (Rho × Mat)); let s ← sample Stock.key; pure ((a, shown false (image a.2 s)), a, s)
  sign k := Stock.sign fips 55 L k.1 k.2
  verify k := accepts fips 55 (.of k.1 k.2)
theorem stockBound : StockBound := fun m a₀ L B => by
  have env : (World.romWith bare).euf65 false L (forger a₀ L B) = (plain L).euf (.random (Base.law bare))
      fun k => (fun r => (r.1.1.format, r.1.2)) <$> (B k).serve (relay a₀ L) (none, []) :=
    congrArg (fun ν => (plain L).euf (.random ν) (forger a₀ L B)) (funext fun | .inl _ => rfl | .inr e => e.elim)
  rw [env, Signer.chance, SigScheme.euf, pr_random, pr_random]
  refine ENNReal.toReal_mono (odds_ne_top _ _) ?_
  simp only [bind_assoc, pure_bind, odds_sample]
  refine mean_mono _ fun a _ => mean_mono _ fun s _ => ?_
  rw [odds, odds, mean_lawWith_seq, mean_lawWith_seq, serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map]
  refine (simulates (Rel := Agree a₀ L (a, s)) (fun x g u T h => ?_) _ (t := ((none, []), [])) ⟨rfl, rfl, rfl, by simp [Signer.first], by simp⟩ _ _ _
    (fun _ => mean_ind_le_one ..) fun r r' ⟨e, e', h⟩ => ?_).trans (le_of_eq ((add_zero _).trans (one_mul _)))
  · obtain ⟨st, w, ap, fa⟩ := g
    obtain ⟨⟨w', used⟩, log⟩ := u
    dsimp only [Agree] at h
    obtain ⟨rfl, rfl, rfl, h₁, h₂⟩ := h
    rcases x with z | x | ⟨a', r⟩ | b | a'
    · simp only [Signer.answer, relay, serve_map, serve_call, SigScheme.oracle, Functor.map_map, lawWith_map]
      exact .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, rfl, h₁, h₂⟩) le_rfl le_rfl)
    · exact x.elim
    · have c : (w.isNone ∧ a' ∉ (stock m a₀ L).corrupt.toList) ↔ ((w.map (·.2.2)).isNone ∧ a' = a₀) := by simp
      simp only [Signer.answer, relay, c]
      split_ifs with c₁ c₂
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, fun _ m => by cases m; exact ⟨c₁.2, nofun⟩, h₂⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, fun _ m => by cases m; exact ⟨c₁.2, fun _ m => by cases m; rfl⟩, h₂⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, h₁, h₂⟩
    · rcases w with _ | ⟨a', r, y⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, h₁, h₂⟩
      obtain ⟨e, h₃⟩ : a' = a₀ ∧ ∀ y' ∈ y, y' = r := h₁ _ rfl
      subst a'
      rcases hy : y.filter fun _ => b with _ | y'
      · simp only [Signer.answer, relay, Option.elim, Option.map, hy]
        exact .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun, h₂⟩
      · obtain rfl : y' = r := h₃ y' (Option.filter_eq_some_iff.1 hy).1
        simp only [Signer.answer, relay, Option.elim, Option.map, hy, Option.isSome_some, if_true, serve_map, serve_call,
          SigScheme.oracle, Functor.map_map, lawWith_map]
        refine .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, rfl, nofun, fun z m => ?_⟩) le_rfl le_rfl)
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨_, _, rfl, List.mem_cons_self⟩
        · obtain ⟨x, sid, a, b⟩ := h₂ z m; exact ⟨x, sid, a, List.mem_cons_of_mem _ b⟩
    · simp only [Signer.answer, relay, false_and, if_false]
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, h₁, h₂⟩
  · obtain ⟨⟨⟨x, σ⟩, g⟩, T⟩ := r
    obtain ⟨⟨_, u⟩, T'⟩ := r'
    obtain rfl : (x, σ) = _ := e
    obtain rfl : T = T' := e'
    simp only [Signer.unapproved, Functor.map_map, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun v _ => ind_mono fun ⟨ok, a', n, no⟩ => ⟨ok, fun mem => ?_⟩
    obtain ⟨x', sid, c, d⟩ := h.2.2.2.2 _ mem
    obtain rfl : a' = a₀ := by simpa using (h.2.1 ▸ n : a' ∉ (stock m a₀ L).corrupt.toList)
    exact no sid (format_inj c ▸ d)

set_option exponentiation.threshold 600 in
theorem atSizes : AtSizes := fun m a₀ L G A q n hq hn => by
  have up1 {β} {p : Code Bare β} {k} (h : p.Calls (fun _ => true) k) : (up (P := stock m a₀ L) (G := G) p).Calls Sum.isLeft k :=
    (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (by simp)
  have a : (play (stock m a₀ L).unapproved A).Calls Sum.isLeft (q + (4 * L + 6 + m + G.T) * n + 4) := by
    let c : Bool → Ask (stock m a₀ L) G → Bool
      | true, .signer (.decide _) => true | false, .signer (.oracle _) => true | false, .hash _ => true | _, _ => false
    refine .bind_le (a := 0) (up1 (.sample_bind fun _ => .sample_bind fun _ => .pure _ _)) (fun y => .bind_le
      (.serve_sum univ c (fun b => if b then 2 * L + 2 else 1) (m := fun b => if b then 0 * q + 2 * n else 1 * q + (2 + m + G.T) * n)
        (fun x g => ?_) (fun b _ => ?_) _) (fun r => .map (up1 (.map (.accepts (k := 1) (fun _ => .call_one _) ..)))) le_rfl) ?_
    · rcases x with (z | x | ⟨a, r⟩ | b | a) | p | y
      · exact up1 (.map ((Prog.Calls.call_one _).mono (by simp [c])))
      · exact x.elim
      · exact up1 (.ite (.pure _ _) (.pure _ _))
      · refine up1 ?_
        rw [Signer.answer]
        rcases g.waiting with _ | w
        exacts [.pure _ _, .map (.ite (.map ((Prog.Calls.sign (k := 1) (fun _ => .call_one _) ..).mono (by simp [c]))) (.pure _ _))]
      · exact up1 (.pure _ _)
      · exact .map ((Prog.Calls.call_one _).mono (by simp [c]))
      · exact .map (.call_zero rfl _)
    · cases b
      · refine calls_front (o := 1) (h := 1) (s := 0) (g := fun _ => 0) (t := fun _ => 0) ⟨fun _ => le_rfl, fun _ => le_rfl, fun x h => ?_,
          fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ A _ (fun x => ?_) hq hn
        · cases x <;> first | rfl | exact (h rfl).elim
        · rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp [weight, Move.isOracle]
          split_ifs <;> omega
      · refine calls_front (o := 0) (h := 0) (s := 1) (g := fun _ => 0) (t := fun _ => 0) ⟨fun _ => le_rfl, fun _ => le_rfl,
          fun _ _ => Bool.toNat_le _, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ A _ (fun x => ?_) hq hn
        rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, v⟩ | a | i <;> simp [weight, Move.isOracle]
    · simp; ring_nf; omega
  have b := (counts _ _ _ _ G (stock m a₀ L).unapproved A q n n hq hn fun i => .of_le (fun x h => by cases x <;> simp_all [Move.isRequest, Move.isOracle])
    (hn i)).1
  refine ⟨a.law, b, ?_⟩
  rintro rfl rfl hG hq' hn'
  have r := reads _ _ (stock 2 a₀ 814) G
  have s := stockBound 2 a₀ 814 (reduction A)
  have c := r.2.2.1 a₀ rfl
  have c' : (#(known (stock 2 a₀ 814) G)ᶜ : ℝ) ≤ 100 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hG; exact_mod_cast (by omega : _ ≤ 100)
  have t : G.T ≤ 67 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hG; omega
  have t₁ : ((G.T * n : ℕ) : ℝ) ≤ 67 * 2 ^ 64 := by exact_mod_cast Nat.mul_le_mul t hn'
  have t₂ : ((q + (4 * 814 + 6 + 2 + G.T) * n + 4 : ℕ) : ℝ) ≤ 2 ^ 129 := by
    have : (4 * 814 + 6 + 2 + G.T) * n ≤ 3331 * 2 ^ 64 := Nat.mul_le_mul (by omega) hn'
    exact_mod_cast (by omega : q + (4 * 814 + 6 + 2 + G.T) * n + 4 ≤ 2 ^ 129)
  have t₃ : ((G.T * n : ℕ) : ℝ) / 2 ^ 256 + ((q + (4 * 814 + 6 + 2 + G.T) * n + 4 : ℕ) : ℝ) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 184 :=
    (add_le_add (div_le_div_of_nonneg_right t₁ (by positivity)) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) t₂ 2)
      (by positivity))).trans (by norm_num)
  have t₄ : #(known (stock 2 a₀ 814) G)ᶜ * (((G.T * n : ℕ) : ℝ) / 2 ^ 256) +
      ((q + (4 * 814 + 6 + 2 + G.T) * n + 4 : ℕ) : ℝ) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 178 :=
    (add_le_add (mul_le_mul c' (div_le_div_of_nonneg_right t₁ (by positivity)) (by positivity) (by norm_num))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) t₂ 2) (by positivity))).trans (by norm_num)
  refine ⟨c, fun h => (static _ _ _ bare _ G _ A _ _ r.1 a.law b id h).trans (by linarith),
    (adaptive _ _ _ bare _ G _ A _ _ r.1 a.law b).trans ?_⟩
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]; linarith
end WiderHalves.Gate.Witness
