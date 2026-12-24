import Graupel.Proof.Resharing.KeyHybrid
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: one hybrid step by the problem with one capsule, and the sum -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Function Common Graupel.Proof.Hops.Tool
open Common (avg avg_pure)
open Common (Game Layer Closed Nothing odds)
open Graupel.Proof.Text (map_then then_assoc)
open scoped ENNReal
variable {L : Line} {kem : Kem} {β : Type} (x : kem.EK × kem.DK) (s : Seat L) (j : ℕ)

/-- The problem's oracle, which holds the key x and refuses the capsule of y. -/
def opening (y : kem.CT × Key) : (c : kem.CT ⊕ Empty) → Closed (Two (fun _ => Option Key) Nothing c)
  | .inl c => pure (if c = y.1 then none else some (kem.decaps x.2 c))
  | .inr e => e.elim
def placing (y : kem.CT × Key) (c : KemCall L kem.CT) (t : (kem.EK × kem.CT × Key) × Placing L kem) :
    Closed (c.Ans × (kem.EK × kem.CT × Key) × Placing L kem) := ((toCca s j).host c t).via (opening x y)
def placed (y : kem.CT × Key) (p : Ask L kem) (t : Placing L kem) : ℝ≥0∞ :=
  sure (ran (placing x s j y) (fun b t => b && t.2.placed && !t.2.lost) p ((x.1, y), t))
theorem sure_aside {Q : Type} {R : Q → Type} (r : (z : Q) → Closed (R z)) (r' : (c : Q ⊕ Empty) → Closed (Two R Nothing c))
    (e : ∀ z, r' (.inl z) = r z) (ν) (p : Prog (Q ⊕ Empty) (Two R Nothing) Bool) : sure ((aside ν p).via r) = sure (p.via r') := by
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  change (sure _).toReal = (sure _).toReal
  rw [← odds_eq, via_aside, chance_closed, Text.via_twice, Subsingleton.elim ν fun e => e.elim]
  congr 3; funext c
  rcases c with z | z
  · rw [e, beneath, Text.via_twice]
    exact (congrArg (Prog.via · (r z)) (funext fun e : Empty => e.elim)).trans (via_self (r z))
  · exact z.elim
theorem placed_run (y : kem.CT × Key) (B : (Seat L → kem.EK) → Ask L kem) :
    sure (((toCca s j).run B (x.1, y)).via fun c => pure (if c = y.1 then none else some (kem.decaps x.2 c))) =
      avg (pairsLaw L kem) fun k => placed x s j y (B fun d => if d = s then x.1 else (k d.1 d.2).1) ⟨k, [], 0, false, false⟩ := by
  refine (sure_aside _ (opening x y) (fun _ => rfl) _ _).trans ?_
  unfold toCca
  dsimp only
  rw [map_then, Hop.via_bind, via_each]
  simp only [via_each, via_sample]
  refine (sure_first ..).trans (congrArg _ (funext fun k => congrArg sure ?_))
  exact ran_via (opening x y) (toCca s j).host (fun b t => b && t.2.placed && !t.2.lost) _ _
variable {x s j} {y : kem.CT × Key} {k₁ : Pairs L kem} {l : Made L kem.CT} {c : ℕ} {a b : Bool}
theorem rank_iff {d : Seat L} : rank d = rank s ↔ d = s := ⟨rank_inj, fun e => e ▸ rfl⟩
theorem placed_ret (r : Bool) (t) : placed x s j y (.ret r) t = indB (r && t.placed && !t.lost) := wins_pure ..
theorem placed_draw (q : PMF β) (f : β → Ask L kem) (t) : placed x s j y (.draw q f) t = avg q fun b => placed x s j y (f b) t :=
  sure_sample ..
theorem placed_enc (d) (f : kem.CT × Key → Ask L kem) : placed x s j y (.ask (.enc d) f) ⟨k₁, l, c, a, b⟩ =
    if d = s ∧ c = j then placed x s j y (f y) ⟨k₁, l ++ [((s, y.1), y.2)], j + 1, true, b⟩ else
    avg (unif Key) fun u => avg (unif Key) fun w => let e := kem.encaps (if d = s then x.1 else (k₁ d.1 d.2).1) u
      let key := if rank d < rank s ∨ d = s ∧ c < j then w else e.2
      placed x s j y (f (e.1, key)) ⟨k₁, l ++ [((d, e.1), key)], if d = s then c + 1 else c, a, b⟩ := by
  rw [placed, ran_ask, placing]
  by_cases h : d = s ∧ c = j
  · rw [if_pos h]; simp only [toCca, if_pos h]; rfl
  rw [if_neg h]; simp only [toCca, if_neg h]
  exact (sure_sample ..).trans (congrArg _ (funext fun u => sure_sample ..))
theorem placed_dec (d e) (f : Key → Ask L kem) : placed x s j y (.ask (.dec d e) f) ⟨k₁, l, c, a, b⟩ =
    if l.lookup (d, e) = none ∧ d = s ∧ e = y.1 then placed x s j y (f 0) ⟨k₁, l, c, a, true⟩ else
    placed x s j y (f ((l.lookup (d, e)).getD (kem.decaps (if d = s then x.2 else (k₁ d.1 d.2).2) e))) ⟨k₁, l, c, a, b⟩ := by
  rw [placed, ran_ask, placing]
  simp only [toCca]
  cases l.lookup (d, e) with
  | some w => rw [if_neg (c := _ ∧ _) (by simp)]; rfl
  | none =>
    dsimp only
    by_cases h : d = s
    · rw [if_pos h, if_pos h, Hop.via_map, via_call, opening]
      by_cases i : e = y.1
      · rw [if_pos i, if_pos ⟨rfl, h, i⟩]; cases b <;> rfl
      · rw [if_neg i, if_neg fun u => i u.2.2]; cases b <;> rfl
    · rw [if_neg h, if_neg h, if_neg fun u => h u.2.1]; rfl
theorem placed_zero (p : Ask L kem) : ∀ l c a, placed x s j y p ⟨k₁, l, c, a, true⟩ = 0 := by
  induction p with
  | ret r => intro l c a; simp [placed_ret, indB]
  | draw q f ih => intro l c a; rw [placed_draw]; exact (congrArg _ (funext fun v => ih v l c a)).trans (avg_const ..)
  | ask z f ih =>
    intro l c a
    cases z with
    | enc d =>
      rw [placed_enc]
      refine ite_eq_iff'.2 ⟨fun _ => ih .., fun _ => ?_⟩
      exact (congrArg _ (funext fun u => (congrArg _ (funext fun w => ih ..)).trans (avg_const _ 0))).trans (avg_const ..)
    | dec d e => rw [placed_dec]; split_ifs <;> exact ih ..
variable {k : Pairs L kem} (mix : ∀ d : Seat L, k d.1 d.2 = if d = s then x else k₁ d.1 d.2)
include mix
theorem mix_fst (d : Seat L) : (if d = s then x.1 else (k₁ d.1 d.2).1) = (k d.1 d.2).1 := by rw [mix]; split_ifs <;> rfl
theorem mix_snd (d : Seat L) : (if d = s then x.2 else (k₁ d.1 d.2).2) = (k d.1 d.2).2 := by rw [mix]; split_ifs <;> rfl
/-- After the problem's capsule, which is listed, the reduction runs the hybrid. -/
theorem late {t} (ht : t ≤ j + 1) (hj : j ≤ t) (p : Ask L kem) : ∀ l c, l.lookup (s, y.1) ≠ none → j < c →
    placed x s j y p ⟨k₁, l, c, true, false⟩ = hyb k (rank s) t (j < ·) p (l, c) := by
  induction p with
  | ret r => intro l c _ h; simp [hyb_ret, placed_ret, h]
  | draw q f ih => intro l c e h; rw [hyb_draw, placed_draw]; exact congrArg _ (funext fun v => ih v l c e h)
  | ask z f ih =>
    intro l c e h
    cases z with
    | enc d =>
      rw [hyb_enc, placed_enc, if_neg (c := d = s ∧ c = j) (by omega), mix_fst mix]
      refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
      simp only [rank_iff, show ¬ c < j by omega, show ¬ c < t by omega]
      refine ih _ _ _ (fun z => e ?_) (by split_ifs <;> omega)
      rw [List.lookup_append] at z; exact (Option.or_eq_none_iff.1 z).1
    | dec d v =>
      rw [hyb_dec, placed_dec, mix_snd mix, if_neg (by rintro ⟨i, rfl, rfl⟩; exact e i)]
      exact ih _ _ _ e h
omit mix in
theorem listed (l : Made L kem.CT) : (l ++ [((s, y.1), y.2)]).lookup (s, y.1) ≠ none := by simp [List.lookup_append]
/-- Before the problem's capsule, whose key is uniform. -/
theorem early_ideal (p : Ask L kem) : ∀ l c, c ≤ j → avg (unif Key) (fun u => avg (unif Key) fun w =>
    placed x s j ((kem.encaps x.1 u).1, w) p ⟨k₁, l, c, false, false⟩) ≤ hyb k (rank s) (j + 1) (j < ·) p (l, c) := by
  induction p with
  | ret r => intro l c _; simp [placed_ret, indB, avg_const]
  | draw q f ih =>
    intro l c h; simp only [hyb_draw, placed_draw]
    rw [funext fun u => Hyb.avg_comm (unif Key) q _, Hyb.avg_comm]; exact avg_le_avg fun v _ => ih v l c h
  | ask z f ih =>
    intro l c h
    cases z with
    | enc d =>
      simp only [hyb_enc, placed_enc, mix_fst mix, rank_iff]
      by_cases e : d = s ∧ c = j
      · obtain ⟨rfl, rfl⟩ := e
        simp only [and_self, if_true, Nat.lt_succ_self, or_true, show k d.1 d.2 = x from (mix d).trans (if_pos rfl)]
        exact avg_le_avg fun u _ => avg_le_avg fun w _ =>
          (late mix le_rfl (Nat.le_succ _) _ _ _ (listed (y := (_, w)) l) (Nat.lt_succ_self _)).le
      have same : (d = s ∧ c < j + 1) ↔ (d = s ∧ c < j) := and_congr_right fun i => by have := not_and.1 e i; omega
      simp only [e, if_false, same]
      rw [funext fun u => Hyb.avg_comm (unif Key) (unif Key) _, Hyb.avg_comm]
      refine avg_le_avg fun u' _ => ?_
      rw [funext fun u => Hyb.avg_comm (unif Key) (unif Key) _, Hyb.avg_comm]
      exact avg_le_avg fun w' _ => ih _ _ _ (by split_ifs with i; exacts [by have := not_and.1 e i; omega, h])
    | dec d e =>
      rw [hyb_dec]
      refine le_trans (avg_le_avg fun u _ => avg_le_avg fun w _ => ?_) (ih _ l c h)
      rw [placed_dec, mix_snd mix]
      split_ifs; exacts [(placed_zero ..).trans_le zero_le, le_rfl]
/-- Before the problem's capsule, whose key is its own. -/
theorem early_real {γ : ℝ≥0∞} (spread : ∀ e, avg (unif Key) (fun u => indB (decide ((kem.encaps x.1 u).1 = e))) ≤ γ) (p : Ask L kem) :
    ∀ (m : ℕ) l c, Law.Calls (· matches .dec ..) p m → c ≤ j → hyb k (rank s) j (j < ·) p (l, c) ≤
      avg (unif Key) (fun u => placed x s j (kem.encaps x.1 u) p ⟨k₁, l, c, false, false⟩) + m * γ := by
  induction p with
  | ret r => intro m l c _ h; simp [hyb_ret, indB, Nat.not_lt.2 h]
  | draw q f ih =>
    intro m l c n h; simp only [hyb_draw, placed_draw]
    rw [Hyb.avg_comm]
    exact (avg_le_avg fun v i => ih v m l c (n v i) h).trans_eq (by simp only [Hyb.avg_add, avg_const])
  | ask z f ih =>
    intro m l c n h
    cases z with
    | enc d =>
      simp only [hyb_enc, placed_enc, mix_fst mix, rank_iff]
      by_cases e : d = s ∧ c = j
      · obtain ⟨rfl, rfl⟩ := e
        simp only [and_self, if_true, lt_irrefl, and_false, or_false, if_false, avg_const,
          show k d.1 d.2 = x from (mix d).trans (if_pos rfl)]
        exact (avg_le_avg fun u _ => (late mix (Nat.le_succ _) le_rfl _ _ _ (listed l) (Nat.lt_succ_self _)).ge).trans le_self_add
      simp only [e, if_false]
      rw [Hyb.avg_comm (unif Key) (unif Key) fun u u' => avg _ _, funext fun u' => Hyb.avg_comm (unif Key) (unif Key) _]
      refine (avg_le_avg fun u' _ => avg_le_avg fun w' _ => ih _ m _ _ (n.2 _)
        (by split_ifs with i; exacts [by have := not_and.1 e i; omega, h])).trans_eq ?_
      simp only [Hyb.avg_add, avg_const]
    | dec d e =>
      obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := n.1; simp at this; omega⟩
      rw [hyb_dec, Nat.cast_succ, add_mul, one_mul]
      refine (ih _ m l c (n.2 _) h).trans ?_
      rw [add_comm _ γ, ← add_assoc]
      refine add_le_add_left (le_trans ?_ (add_le_add_right (spread e) _)) _
      rw [← Hyb.avg_add]
      refine avg_le_avg fun u _ => ?_
      rw [placed_dec, mix_snd mix]
      split_ifs with i
      · rw [decide_eq_true i.2.2.symm]; exact (sure_le_one _).trans le_add_self
      · exact le_self_add
omit mix
theorem avg_ne_top {α} (q : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg q f ≠ ⊤ := ((avg_le_one q h).trans_lt ENNReal.one_lt_top).ne
theorem ind_le_one (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
variable (B : (Seat L → kem.EK) → Ask L kem)
def allHyb (R t : ℕ) (P : ℕ → Prop) : ℝ≥0∞ :=
  avg (pairsLaw L kem) fun k => hyb k R t P (B fun d => (k d.1 d.2).1) ([], 0)
theorem allHyb_ne (R t P) : allHyb B R t P ≠ ⊤ := avg_ne_top _ fun _ => sure_le_one _
variable (s j) in
def allPlaced (b : Bool) : ℝ≥0∞ := avg kem.keygen fun x => avg (unif Key) fun u => avg (unif Key) fun w => avg (pairsLaw L kem) fun k =>
  placed x s j ((kem.encaps x.1 u).1, if b then (kem.encaps x.1 u).2 else w) (B fun d => if d = s then x.1 else (k d.1 d.2).1)
    ⟨k, [], 0, false, false⟩
theorem cca_eq : kem.cca ((toCca s j).run B) = (allPlaced s j B true).toReal - (allPlaced s j B false).toReal := by
  have one (b : Bool) : sure (sample kem.keygen >>= fun k => sample (unif Key) >>= fun u => sample (unif Key) >>= fun w =>
      ((toCca s j).run B (k.1, (kem.encaps k.1 u).1, if b then (kem.encaps k.1 u).2 else w)).via
        fun c => pure (if c = (kem.encaps k.1 u).1 then none else some (kem.decaps k.2 c))) = allPlaced s j B b :=
    (sure_sample ..).trans (congrArg _ (funext fun k => (sure_sample ..).trans (congrArg _ (funext fun u => (sure_sample ..).trans
      (congrArg _ (funext fun w => placed_run k s j ((kem.encaps k.1 u).1, if b then (kem.encaps k.1 u).2 else w) B))))))
  rw [← one, ← one, ← odds_eq, ← odds_eq]; rfl
theorem allHyb_apart (R t P) : allHyb B R t P = avg kem.keygen fun x => avg (pairsLaw L kem) fun k =>
    hyb (fun p i => if (p, i) = s then x else k p i) R t P (B fun d => if d = s then x.1 else (k d.1 d.2).1) ([], 0) := by
  refine (avg_apart s _).symm.trans (congrArg _ (funext fun x => congrArg _ (funext fun k => congrArg (hyb _ R t P · _) ?_)))
  exact congrArg B (funext fun d => apply_ite Prod.fst ..)
theorem one_real {γ : ℝ≥0∞} {q : ℕ} (calls : ∀ x, Law.Calls (· matches .dec ..) (B x) q)
    (wide : ∀ x ∈ kem.keygen.support, ∀ e, avg (unif Key) (fun u => indB (decide ((kem.encaps x.1 u).1 = e))) ≤ γ) :
    allHyb B (rank s) j (j < ·) ≤ allPlaced s j B true + q * γ := by
  rw [allHyb_apart (s := s), allPlaced, ← avg_const kem.keygen (q * γ), ← Hyb.avg_add]
  refine avg_le_avg fun x m => (avg_le_avg fun k _ => early_real (fun _ => rfl) (wide x m) _ q _ _ (calls _) (Nat.zero_le _)).trans_eq ?_
  rw [Hyb.avg_add, avg_const, Hyb.avg_comm]
  exact congrArg (· + _) (congrArg _ (funext fun u => (avg_const ..).symm))
theorem one_ideal : allPlaced s j B false ≤ allHyb B (rank s) (j + 1) (j < ·) := by
  rw [allHyb_apart (s := s), allPlaced]
  refine avg_le_avg fun x _ => ?_
  rw [funext fun u => Hyb.avg_comm (unif Key) (pairsLaw L kem) _, Hyb.avg_comm]
  exact avg_le_avg fun k _ => early_ideal (fun _ => rfl) _ _ _ (Nat.zero_le _)
theorem allHyb_split (R t j) : (allHyb B R t fun _ => True).toReal = (allHyb B R t (· ≤ j)).toReal + (allHyb B R t (j < ·)).toReal := by
  rw [← ENNReal.toReal_add (allHyb_ne B _ _ _) (allHyb_ne B _ _ _)]
  refine congrArg ENNReal.toReal ((congrArg (avg _) (funext fun k => hyb_split k (P := (· ≤ j)) _ _)).trans ?_)
  rw [Hyb.avg_add]
  exact congrArg (_ + ·) (congrArg _ (funext fun k => congrArg (hyb k R t · _ _) (funext fun c => propext Nat.not_le)))
theorem le_add_real {a b c : ℝ≥0∞} {x : ℝ} (hb : b ≠ ⊤) (pos : 0 ≤ x) (hc : c ≤ .ofReal x) (h : a ≤ b + c) : a.toReal ≤ b.toReal + x := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) (h.trans (add_le_add_right hc _))
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos] at this
theorem times_real (n : ℕ) (x : ℝ) : (n : ℝ≥0∞) * .ofReal x = .ofReal (n * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
theorem avg_times {α} (q : PMF α) (n : ℕ) (f : α → ℝ≥0∞) : avg q (fun a => n * f a) = n * avg q f := by
  induction n with
  | zero => simp [avg_const]
  | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul, Hyb.avg_add, ih]
theorem avg_seat (s : Seat L) (ψ : kem.EK × kem.DK → ℝ≥0∞) : avg (pairsLaw L kem) (fun k => ψ (k s.1 s.2)) = avg kem.keygen ψ := by
  rw [← avg_apart s]; exact congrArg _ (funext fun y => by simp only [if_true, avg_const])
theorem rates {δ δ' γ : ℝ} (fails : kem.Fails δ) (each : kem.FailsEach δ') (spread : kem.Spread γ) : 0 ≤ δ ∧ 0 ≤ δ' ∧ 0 ≤ γ := by
  obtain ⟨x, m⟩ := kem.keygen.support_nonempty
  exact ⟨ENNReal.toReal_nonneg.trans fails, ENNReal.toReal_nonneg.trans (each x m),
    ENNReal.toReal_nonneg.trans (spread x m (kem.encaps x.1 0).1)⟩
/-- A sum over the machines is a sum over their ranks. -/
theorem sum_ranks (g : Seat L → ℝ) : ∑ s : Seat L, g s =
    ∑ R ∈ range (128 * (L.last + 1)), if h : R < 128 * (L.last + 1) then g (seatOf R h) else 0 := by
  refine Finset.sum_nbij' rank (fun R => if h : R < 128 * (L.last + 1) then seatOf R h else (0, 0)) (fun s _ => mem_range.2 (rank_lt s))
    (fun _ _ => mem_univ _) (fun s _ => ?_) (fun R m => ?_) fun s _ => ?_
  · rw [dif_pos (rank_lt s)]; exact rank_inj (rank_seatOf _ _)
  · rw [dif_pos (mem_range.1 m)]; exact rank_seatOf _ _
  · rw [dif_pos (rank_lt s)]; congr; exact (rank_inj (rank_seatOf _ _)).symm
theorem ladder : Ladder := fun L kem δ δ' γ B cap n q fails each spread calls => by
  obtain ⟨p₁, p₂, pos⟩ := rates fails each spread
  have wide (x) (m : x ∈ kem.keygen.support) (e) : avg (unif Key) (fun u => indB (decide ((kem.encaps x.1 u).1 = e))) ≤ .ofReal γ := by
    refine (ENNReal.le_ofReal_iff_toReal_le (avg_ne_top _ fun _ => ind_le_one _) pos).2 (le_of_eq_of_le ?_ (spread x m e))
    exact ((odds_eq _).trans (congrArg _ ((sure_sample ..).trans (congrArg _ (funext fun u => wins_pure ..))))).symm
  have worst (x) (m : x ∈ kem.keygen.support) : failAt x ≤ .ofReal δ' := by
    refine (ENNReal.le_ofReal_iff_toReal_le (avg_ne_top _ fun _ => ind_le_one _) p₂).2 (le_of_eq_of_le ?_ (each x m))
    exact ((odds_eq _).trans (congrArg _ ((sure_sample ..).trans (congrArg _ (funext fun u => wins_pure ..))))).symm
  have mean : avg kem.keygen failAt ≤ .ofReal δ := by
    refine (ENNReal.le_ofReal_iff_toReal_le (avg_ne_top _ fun _ => avg_le_one _ fun _ => ind_le_one _) p₁).2 (le_of_eq_of_le ?_ fails)
    exact ((odds_eq _).trans (congrArg _ ((sure_sample ..).trans (congrArg _
      (funext fun x => (sure_sample ..).trans (congrArg _ (funext fun u => wins_pure ..))))))).symm
  have real : (kems L kem true).chance B ≤ (allHyb B 0 0 fun _ => True).toReal + min (∑ s, cap s * δ) (n * δ') := by
    rw [kems_chance, ← min_add_add_left]
    refine le_min (le_add_real (allHyb_ne B _ _ _) (by positivity) ?_ ((avg_le_avg fun k _ => real_hyb k KemCall.toward
      (fun s => failAt (k s.1 s.2)) (fun d => ⟨d, by simp [KemCall.toward], le_rfl⟩) _ cap [] [] 0 (calls _).2.2 nofun).trans_eq
        (Hyb.avg_add ..))) (le_add_real (allHyb_ne B _ _ _) (by positivity) ?_ ((avg_le_avg fun k m => real_hyb k (ι := Unit)
      (fun _ => (· matches .enc _)) (fun _ => .ofReal δ') (fun d => ⟨(), rfl, worst _ (pairs_support m d)⟩) _ (fun _ => n) [] [] 0
        (fun _ => (calls _).1) nofun).trans_eq (Hyb.avg_add ..)))
    · rw [Hyb.avg_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine sum_le_sum fun s _ => ?_
      rw [← times_real, avg_seat s fun x => cap s * failAt x, avg_times]
      exact mul_le_mul_right mean _
    · rw [avg_const, Fintype.sum_unique, times_real]
  let g (s : Seat L) (j : ℕ) : ℝ := |kem.cca ((toCca s j).run B)| + q * γ
  have one (s j) : (allHyb B (rank s) j (j < ·)).toReal ≤ (allHyb B (rank s) (j + 1) (j < ·)).toReal + g s j := by
    have a := le_add_real (avg_ne_top _ fun _ => avg_le_one _ fun _ => avg_le_one _ fun _ => avg_le_one _ fun _ => sure_le_one _)
      (by positivity) (times_real q γ).le (one_real (s := s) (j := j) B (fun x => (calls x).2.1) wide)
    have b := ENNReal.toReal_mono (allHyb_ne B _ _ _) (one_ideal (s := s) (j := j) B)
    have c := (cca_eq (s := s) (j := j) B).ge.trans (le_abs_self _)
    exact a.trans (by change (allPlaced s j B true).toReal + _ ≤ _ + (_ + _); linarith)
  have seat (s : Seat L) (m : ℕ) : (allHyb B (rank s) 0 fun _ => True).toReal ≤ (allHyb B (rank s) m fun _ => True).toReal +
      ∑ j ∈ range m, g s j := by
    induction m with
    | zero => rw [sum_range_zero, add_zero]
    | succ m ih =>
      have low : (allHyb B (rank s) m (· ≤ m)).toReal ≤ (allHyb B (rank s) (m + 1) (· ≤ m)).toReal :=
        ENNReal.toReal_mono (allHyb_ne B _ _ _) (avg_le_avg fun k _ => hyb_short k _ _ _ (Nat.zero_le _))
      have := one s m
      rw [sum_range_succ, allHyb_split B _ (m + 1) m]
      rw [allHyb_split B _ m m] at ih
      linarith
  have next (s : Seat L) : allHyb B (rank s) (cap s) (fun _ => True) = allHyb B (rank s + 1) 0 fun _ => True :=
    congrArg _ (funext fun k => hyb_next k s rfl _ (cap s) [] 0 0 ((calls _).2.2 s) (by omega))
  let G (R : ℕ) : ℝ := if h : R < 128 * (L.last + 1) then ∑ j ∈ range (cap (seatOf R h)), g (seatOf R h) j else 0
  have all (R) (hR : R ≤ 128 * (L.last + 1)) : (allHyb B 0 0 fun _ => True).toReal ≤ (allHyb B R 0 fun _ => True).toReal +
      ∑ r ∈ range R, G r := by
    induction R with
    | zero => rw [sum_range_zero, add_zero]
    | succ R ih =>
      have h : R < 128 * (L.last + 1) := by omega
      have := seat (seatOf R h) (cap (seatOf R h))
      rw [next, rank_seatOf] at this
      rw [sum_range_succ, show G R = _ from dif_pos h]
      have := ih (by omega)
      linarith
  have last := le_add_real (a := allHyb B (128 * (L.last + 1)) 0 fun _ => True) (x := n * (n * γ))
    (avg_ne_top (pairsLaw L kem) (f := fun k => kemWin k false (B fun d => (k d.1 d.2).1) []) fun _ => sure_le_one _) (by positivity)
    (by rw [← times_real, ← times_real]) ((avg_le_avg fun k m => hyb_ideal k (n := n) (fun d => wide _ (pairs_support m d)) rank_lt _ n
      [] [] 0 (calls _).1 (by simp) .nil .nil fun _ => rfl).trans_eq ((Hyb.avg_add ..).trans (congrArg _ (avg_const ..))))
  have := all _ le_rfl
  have sums : ∑ s : Seat L, ∑ j ∈ range (cap s), g s j = ∑ r ∈ range (128 * (L.last + 1)), G r := sum_ranks _
  rw [← kems_chance] at last
  unfold rungs
  linarith
end Graupel.Reshare.Keys
