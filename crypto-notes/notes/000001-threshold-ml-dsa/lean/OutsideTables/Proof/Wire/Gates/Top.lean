import OutsideTables.Proof.Wire.Gates.Steps
import SeedEngine.Proof.CheckTools
import MoulinCores.Proof.Join.Figures

/-! # The gates on the two tests cost second preimages and collisions of commitments -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs costs_iff coupled_maps bits)
open scoped ENNReal
namespace Gates
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}

abbrev host (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (g : Prop) := under (ro (Cell.law R)) (board C Cs cap (lockForm C Cs g))
theorem mem_host {g x s r} (h : r ∈ (host (R := R) C Cs cap g x s).support) :
    ((r.1, r.2.1), r.2.2) ∈ ends (board C Cs cap (lockForm C Cs g) x s.1) s.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact hy
theorem agree (ok : p.Ok) (few : #C ≤ p.h) (x : Post R) (s : Board R × Cells R) (i : Inv C Cs s.1 s.2) :
    Coupled (fun r r' => r.2 = r'.2 ∧ Inv C Cs r'.2.1 r'.2.2 ∧ (r.1 = r'.1 ∨ Bad C Cs r'.2)) 1 0 (host C Cs cap False x s) (host C Cs cap True x s) := by
  obtain ⟨B, T⟩ := s
  have same (e : board C Cs cap (lockForm C Cs False) x B = board C Cs cap (lockForm C Cs True) x B) :
      Coupled (fun r r' => r.2 = r'.2 ∧ Inv C Cs r'.2.1 r'.2.2 ∧ (r.1 = r'.1 ∨ Bad C Cs r'.2)) 1 0 (host C Cs cap False x (B, T)) (host C Cs cap True x (B, T)) := by
    simp only [host, under, e]
    exact coupled_maps _ fun r hr => ⟨rfl, inv_board ok i hr, .inl rfl⟩
  by_cases al : B.Allows C Cs cap x
  swap
  · exact same (by simp only [board, if_neg al])
  cases x with
  | seeds j l e =>
    have inv := fun r => inv_board (g := True) (cap := cap) (x := .seeds j l e) (r := r) ok i
    simp only [host, under, board, if_pos al, Notes.reads, Functor.map_map, lawWith_map, PMF.map_comp, ends] at inv ⊢
    refine coupled_maps _ fun r hr => ⟨rfl, inv _ ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩), ?_⟩
    by_cases c : r.1 = l.sealed ∧ B.settled l ≠ some e
    · obtain ⟨got, -⟩ := reads_ends (f := fun _ v => v) (z := fun t => .commit l.coin (p.keeper (.coin l.coin) t) (e t)) (fun _ => (id_map _).symm) hr
      have := seeds_bad ok few i al (grows hr) (fun t => (got t).imp_right fun ⟨v, a, b⟩ => by rw [← c.1, b]; exact a) c.2
      simp only [fold_hears]
      exact .inr this
    · exact .inl (propext ⟨fun k => ⟨k.1, fun _ => not_not.1 fun n => c ⟨k.1, n⟩⟩, fun k => ⟨k.1, nofun⟩⟩)
  | «show» j l n b κ c' =>
    have inv := fun r => inv_board (g := True) (cap := cap) (x := .show j l n b κ c') (r := r) ok i
    simp only [host, under, board, if_pos al, lawWith_map, PMF.map_comp, ends] at inv ⊢
    refine coupled_maps _ fun r hr => ⟨rfl, inv _ ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩), ?_⟩
    by_cases c : r.1 = c' ∧ (l, n, b) ∉ B.released
    · obtain ⟨got, -⟩ := reads_ends (f := fun _ v => v) (z := fun t => .show (l.at n).attempt (p.keeper (.attempt (l.at n).attempt) t) b (κ t))
        (fun _ => (id_map _).symm) hr
      exact .inr (.inl (show_bad ok few i al (grows (r := r) hr) (fun t => (got t).imp_right fun ⟨v, a, b⟩ => by rw [← c.1, b]; exact a) c.2))
    · exact .inl (propext ⟨fun k => ⟨k.1, fun _ => not_not.1 fun n => c ⟨k.1, n⟩⟩, fun k => ⟨k.1, nofun⟩⟩)
  | _ => exact same rfl

/-! ## The chances -/
theorem unif_hit {A : Type} [Fintype A] [Nonempty A] (y : A) : mean (unif A) (fun v => ind (v = y)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [mean_ind_eq, unif_apply]
theorem hom_hit {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (φ : A →+ B) (h : Surjective φ) (y : B) :
    mean (unif A) (fun a => ind (y = φ a)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [← unif_hit y, ← SeedEngine.Proof.Check.unif_map_onto φ h, mean_map]; simp only [eq_comm]
theorem card_long : (Fintype.card Long : ℝ≥0∞) = 2 ^ 512 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem card_word : (Fintype.card Word : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem long_le : ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ (2 ^ 256)⁻¹ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
theorem met_le {α : Type} (q : Work R α) {n} (h : Costs weight q n) :
    mean (lawWith (ro (Cell.law R)) q fun _ => none) (fun r => ind (Met r.2)) ≤ n * (2 ^ 256)⁻¹ := by
  refine ro_partner (Cell.law R) mark partner ?_ Hit ?_ ?_ q h
  · rintro (z | (_ | _ | _ | _) | _ | _ | _ | _ | _) <;> rfl
  · rintro (z | (_ | _ | _ | _) | _ | _ | _ | _ | _) w
    case inr.oracle.commit => exact (unif_hit (A := Long) _).trans_le (by rw [card_long]; exact long_le)
    case inr.oracle.show => exact (unif_hit (A := Word) _).trans_le (by rw [card_word])
    all_goals simp [Hit]
  · rintro (z | (⟨n, a, x⟩ | ⟨n, a, b, x⟩ | _ | _) | _ | _ | _ | _ | _) v
    case inr.oracle.commit =>
      exact (hom_hit (Pi.evalAddMonoidHom (fun _ : p.Helper => Long) a) (fun y => ⟨fun _ => y, rfl⟩) v).trans_le (by rw [card_long]; exact long_le)
    case inr.oracle.show =>
      exact (hom_hit (A := p.Helper → Vec 5 Fq × Wrap R × (Bool → Word)) (B := Word) ⟨⟨fun w => (w a).2.2 b, rfl⟩, fun _ _ => rfl⟩
        (fun y => ⟨fun _ => (0, 0, fun _ => y), rfl⟩) v).trans_le (by rw [card_word])
    all_goals simp [Hit]
theorem twice_le {α : Type} (q : Work R α) {n} (h : Costs weight q n) :
    mean (lawWith (ro (Cell.law R)) q fun _ => none) (fun r => ind (Twice r.2)) ≤ n * (n * (2 ^ 512)⁻¹) := by
  refine ro_collide (Cell.law R) mark long IsCommit ?_ ?_ q h
  · rintro (z | (_ | _ | _ | _) | _ | _ | _ | _ | _) k <;> first | rfl | exact k.elim
  · rintro (z | (_ | _ | _ | _) | _ | _ | _ | _ | _) y k
    case inr.oracle.commit => exact (unif_hit (A := Long) _).trans_le (by rw [card_long])
    all_goals exact k.elim
/-- A new cell fills a list with no seeds only by the one value that this list asks of it. -/
theorem after_cell (ok : p.Ok) {B : Board R} {T₀ : Cells R} (i : Inv C Cs B T₀) (z : Cell R) (T : Cells R) :
    mean (ro (Cell.law R) z T) (fun r => ind (After C Cs B r.2)) ≤ ind (After C Cs B T) + weight z * (2 ^ 512)⁻¹ := by
  rcases h : T z with _ | w
  swap
  · rw [ro_some _ h, mean_pure]; exact le_self_add
  rw [ro_none _ h, mean_map]
  by_cases old : After C Cs B T
  · rw [ind_pos old]; exact (mean_le_one _ fun _ => ind_le_one _).trans le_self_add
  have new' {T' : Cells R} {v} (val : T' z = some v) (same : ∀ y, y ≠ z → T' y = T y) (a : After C Cs B T') :
      ∃ l t x, Void Cs B l ∧ z = cell (.commit l.coin (p.keeper (.coin l.coin) t) x) ∧ long z v = l.sealed t := by
    obtain ⟨l, a, f⟩ := a
    by_contra no
    refine old ⟨l, a, fun t ht => (f t ht).imp fun x hx => ?_⟩
    by_cases e : cell (.commit l.coin (p.keeper (.coin l.coin) t) x) = z
    · subst e; exact (no ⟨l, t, x, a, rfl, Option.some.inj (val.symm.trans hx)⟩).elim
    · rwa [same _ e] at hx
  have new {v} := new' (T' := @update _ _ (fun _ _ => propDecidable _) T z (some v)) (v := v) (by simp) fun y hy => by simp [hy]
  by_cases ex : ∃ l t x, Void Cs B l ∧ z = cell (.commit l.coin (p.keeper (.coin l.coin) t) x)
  swap
  · exact (mean_le _ fun v _ => (ind_neg fun a => let ⟨l, t, x, a, b, _⟩ := new (v := v) a; ex ⟨l, t, x, a, b⟩).le).trans zero_le
  obtain ⟨l, t, x, a, rfl⟩ := ex
  refine (mean_mono _ (g' := fun v : Long => ind (v = l.sealed t)) fun v _ => ind_mono fun k => ?_).trans
    ((unif_hit (A := Long) _).trans_le (by rw [card_long]; exact le_add_self.trans' (by simp only [weight, mark, Bool.toNat_true, Nat.cast_one, one_mul, le_refl])))
  obtain ⟨l', t', x', a', e, k⟩ := new (v := v) k
  injection e with e; injection e with e; injection e with e₁ e₂ e₃
  obtain ⟨j, hj⟩ := a.1.2
  cases i.one hj a'.1 e₁.symm
  cases ok.keepers.1 _ e₂
  exact k
theorem after_le (ok : p.Ok) (E : Caller R Prop) {n} (h : Costs price E n) :
    mean (lawWith (host C Cs cap True) E ({}, fun _ => none)) (fun r => ind (After C Cs r.2.1 r.2.2)) ≤ n * (2 ^ 512)⁻¹ := by
  have := mean_le_costs (h := host C Cs cap True) (Ψ := fun s => ind (After C Cs s.1 s.2)) (δ := (2 ^ 512)⁻¹) (Inv := fun s => Inv C Cs s.1 s.2)
    (fun x s i r hr => inv_board ok i (mem_host hr)) (fun x s i => ?_) h (s := ({}, fun _ => none)) Inv.first
  · exact this.trans (by rw [ind_neg fun ⟨_, v, _⟩ => by simpa using v.1.2, zero_add])
  rw [host, under, mean_map]
  exact (mean_mono _ fun r hr => ind_mono (after_board ok i hr)).trans (mean_le_costs (h := ro (Cell.law R)) (Ψ := fun T => ind (After C Cs s.1 T))
    (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun z T _ => after_cell ok i z T) (costs_board True x s.1) trivial)
theorem odds_eq (g : Prop) (E : Caller R Prop) :
    odds (board C Cs cap (lockForm C Cs g)) E = (mean (lawWith (host C Cs cap g) E ({}, fun _ => none)) fun r => ind r.1).toReal := by
  rw [odds, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve]
theorem bad_le (ok : p.Ok) (E : Caller R Prop) {n} (cost : Costs price E n) :
    mean (lawWith (host C Cs cap True) E ({}, fun _ => none)) (fun r => ind (Bad C Cs r.2)) ≤
      n * (2 ^ 256)⁻¹ + (n * (n * (2 ^ 512)⁻¹) + n * (2 ^ 512)⁻¹) := by
  have cells : Costs weight (E.serve (board C Cs cap (lockForm C Cs True)) {}) n := Costs.serve (costs_board True) cost {}
  have a := met_le _ cells; have b := twice_le _ cells
  rw [mean_lawWith_serve] at a b
  exact (mean_ind_or_le _ (fun r => Met r.2.2) _).trans (add_le_add a ((mean_ind_or_le _ (fun r => Twice r.2.2) _).trans
    (add_le_add b (after_le ok E cost))))
theorem until_le (ok : p.Ok) (few : #C ≤ p.h) (E : Caller R Prop) :
    mean (lawWith (host C Cs cap False) E ({}, fun _ => none)) (fun r => ind r.1) ≤ mean (lawWith (host C Cs cap True) E ({}, fun _ => none)) (fun r => ind r.1) +
      mean (lawWith (host C Cs cap True) E ({}, fun _ => none)) (fun r => ind (Bad C Cs r.2)) :=
  until_bad (h := host C Cs cap False) (h' := host C Cs cap True) (Inv := fun s => Inv C Cs s.1 s.2) (Bad := Bad C Cs) (agree ok few)
    (fun _ _ k _ hr => bad_board ok k (mem_host hr)) E Inv.first ind_le_one
theorem sum_le {n : ℕ} {ε : ℝ} (k : 1 / 2 ^ 256 ≤ ε) :
    ((n : ℝ≥0∞) * (2 ^ 256)⁻¹ + (n * (n * (2 ^ 512)⁻¹) + n * (2 ^ 512)⁻¹)).toReal ≤ n * ε + (n + 1) ^ 2 * bits 511 := by
  rw [MoulinCores.Join.bits_ofNat 511, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s : ((2 : ℝ) ^ 512)⁻¹ ≤ 1 / 2 ^ 511 := by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have s0 : (0 : ℝ) ≤ ((2 : ℝ) ^ 512)⁻¹ := by positivity
  generalize ((2 : ℝ) ^ 512)⁻¹ = x at s s0
  generalize (1 : ℝ) / 2 ^ 511 = y at s
  refine add_le_add (mul_le_mul_of_nonneg_left (by rwa [← one_div]) n0) ?_
  nlinarith [mul_nonneg n0 s0, mul_nonneg n0 (mul_nonneg n0 (sub_nonneg.2 s)), mul_nonneg n0 (sub_nonneg.2 s)]
end Gates
open Gates

theorem stepGates : StepGates := fun p R C C' Cs cap ε ε' E g u fine calls => by
  have few : #C ≤ p.h := fine.card ▸ card_le_card fine.sub
  have cost : Costs price E (g + (p.h + 1) * u) := ((costs_iff.2 calls.1).add ((costs_iff.2 calls.2).times (p.h + 1))).mono
    (by intro x; cases x <;> simp [price]) le_rfl
  have := (until_le (Cs := Cs) (cap := cap) fine.ok few E).trans (add_le_add le_rfl (bad_le fine.ok E cost))
  have b := sum_le (n := g + (p.h + 1) * u) fine.rings.large.2.2.1
  dsimp only
  rw [odds_eq, odds_eq]
  refine (toReal_le_add (mean_ind_ne_top _ _) (by finiteness) this).trans (add_le_add le_rfl (b.trans_eq ?_))
  push_cast; rfl

end OutsideTables.Wire
