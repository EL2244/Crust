import MoulinTables.Proof.Two.Wire.Locks.Rare.Couple

/-! # One guess at a shut key -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_off reads_each)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type} {ε : ℝ} {O : Offs R} {K : Cells' R}

/-- An event that holds at one shift at most is rare. -/
theorem one_shift {X W : Type} {i : Fintype X} [AddCommGroup X] [Fintype W] [Nonempty W] (s : W → X) {E : X → Prop}
    (h : ∀ x w w', E (x + s w) → E (x + s w') → w = w') (c : 1 / (Fintype.card W : ℝ) ≤ ε) : mean (unif X) (fun x => ind (E x)) ≤ .ofReal ε := by
  have e (w : W) : mean (unif X) (fun x => ind (E x)) = mean (unif X) fun x => ind (E (x + s w)) :=
    (mean_unif_equiv (Equiv.addRight (s w)) fun x => ind (E x)).symm
  rw [← mean_const (unif W) (mean _ _), mean_congr _ fun w _ => e w, mean_comm]
  refine mean_le _ fun x _ => ?_
  have u (w : W) : mean (unif W) (fun v => ind (v = w)) ≤ .ofReal ε := by
    rw [mean_ind_eq, unif_apply]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal c)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  by_cases a : ∃ w, E (x + s w)
  · obtain ⟨w, a⟩ := a
    exact (mean_ind_mono _ fun v _ b => h x v w b a).trans (u w)
  · exact (mean_ind_mono _ fun v _ b => (a ⟨v, b⟩).elim).trans (u (Classical.arbitrary W))

variable (C') in
/-- All that is shut is new. -/
def Shut (O : Offs R) (K : Cells' R) : Prop := (∀ s : Slope p, s.owner ∉ C' → K (.slope s) = none) ∧
  (∀ b : Base p, b.owner ∉ C' → O.move b = none → K (.base b) = none) ∧ ∀ c : Lone p, ¬ c.Free C' O → K (.lone c) = none
theorem owner_slope (b : Base p) : (b.slope R).owner = b.owner := by cases b <;> rfl
theorem lazy_test (q : Deep R α) (E : α → Prop) : lazy Fine.law (E <$> q) K True = mean (lawWith (ro Fine.law) q K) fun r => ind (E r.1) := by
  rw [Blur.lazy_ro, lawWith_map, ← mean_ind_true, mean_map, mean_map]
/-- A test on a slope and its base. -/
theorem both_le (h : Shut C' O K) (b : Base p) (hb : b.owner ∉ C') (f : (b.slope R).Val R × b.Val R → α) (k : α)
    (h₁ : O.move b = none → ∀ y, mean (unif (b.Val R)) (fun x => ind (f (y, x) = k)) ≤ .ofReal ε)
    (h₂ : O.move b ≠ none → ∀ x, mean (Fine.law (.slope (b.slope R))) (fun y => ind (f (y, x - O.add b y) = k)) ≤ .ofReal ε) :
    lazy Fine.law ((· = k) <$> f <$> both O b) K True ≤ .ofReal ε := by
  have n : ∀ y, update K (.slope (b.slope R)) (some y) (.base b) = K (.base b) := fun y =>
    update_of_ne (show Fine.base b ≠ (.slope (b.slope R) : Fine R) from nofun) ..
  rw [Functor.map_map, lazy_test, both, lawWith_seq, mean_bind, run_get, ro_none _ (h.1 _ (by rwa [owner_slope])), mean_map]
  have one (y : (b.slope R).Val R) (T : Cells' R) : mean (lawWith (ro Fine.law) ((fun x => (y, x - O.add b y)) <$> (get (.base b) : Deep R (b.Val R))) T)
      (fun r => ind (f r.1 = k)) = mean (ro Fine.law (.base b) T) fun r => ind (f (y, r.1 - O.add b y) = k) := by
    rw [lawWith_map, mean_map]; exact congrArg (mean · _) (run_get (.base b) T)
  refine le_of_eq_of_le (mean_congr _ fun y _ => one y _) ?_
  rcases e : K (.base b) with _ | x
  · have two (y : (b.slope R).Val R) : mean (ro Fine.law (.base b) (update K (.slope (b.slope R)) (some y))) (fun r => ind (f (y, r.1 - O.add b y) = k)) =
        mean (unif (b.Val R)) fun x => ind (f (y, x - O.add b y) = k) := by rw [ro_none _ ((n y).trans e), mean_map]; rfl
    refine le_of_eq_of_le (mean_congr _ fun y _ => two y) ?_
    by_cases c : O.move b = none
    · refine mean_le _ fun y _ => ?_
      rw [show O.add b y = 0 by rw [Offs.add, c]; rfl]
      simpa only [sub_zero] using h₁ c y
    · rw [mean_comm]; exact mean_le _ fun x _ => h₂ c x
  · refine le_of_eq_of_le (mean_congr _ fun y _ => by rw [ro_some _ ((n y).trans e), mean_pure]) (h₂ (fun c => ?_) x)
    rw [h.2.1 b hb c] at e; cases e
theorem lone_le (F : Locks.Fine (R := R) C C' ε) (h : Shut C' O K) (c : Lone p) (n : ¬ c.Free C' O) (k : R.K) :
    lazy Fine.law ((· = k) <$> (get (.lone c) : Deep R R.K)) K True ≤ .ofReal ε := by
  rw [lazy_test, run_get, ro_none _ (h.2.2 c n), mean_map]
  exact one_shift id (fun x w w' a b => add_left_cancel (a.trans b.symm)) F.rings.large.1
theorem prime_primes (m : ℕ) (i : Fin 5) : (primes m i).Prime := by unfold primes; split <;> fin_cases i <;> norm_num
theorem star_apart (F : Locks.Fine (R := R) C C' ε) (a : Name) (d : p.Party) : Apart C' (R.garblers a) (star R C' a d) := by
  have : ∃ g, Apart C' (R.garblers a) g := by
    have h : (R.garblers a \ C').Nonempty := by
      rw [← card_pos]; have := le_card_sdiff C' (R.garblers a); have := (F.rings.roles a).1; have := F.card; omega
    exact ⟨_, min'_mem _ h, fun l hl => min'_le _ l hl⟩
  rw [star, dif_pos this]; exact this.choose_spec

theorem guess_le (F : Locks.Fine (R := R) C C' ε) (h : Shut C' O K) (g : Guess R) (o : ¬ O.Opens g.1) (n : Named' (R := R) C' g.1) :
    lazy Fine.law ((· = g.2) <$> truth C' O g.1) K True ≤ .ofReal ε := by
  obtain ⟨c, k⟩ := g
  have shown {a x} (hx : O.xs a = some x) : ¬ c.Shown (R := R) a x.1 x.2 := fun s => o (.inr ⟨a, x, hx, s⟩)
  cases c with
  | seed a g b => exact lone_le F h (.seed a g b) (fun f => f.elim n fun ⟨x, hx, e⟩ => shown hx ⟨rfl, e.symm⟩) k
  | tie a j b =>
    exact lone_le F h (.pair a _ j b) (fun f => f.elim (· (star_apart F a j)) fun f => f.elim n.1 fun ⟨x, hx, e⟩ => shown hx ⟨rfl, e.symm⟩) k
  | turn a g t => exact lone_le F h (.turn a g t) (fun f => f.elim (· n) fun ⟨x, hx, e⟩ => shown hx ⟨rfl, e⟩) k
  | gate m j =>
    refine both_le h (.gate m j) n Prod.snd k
      (fun _ _ => one_shift (X := R.K) (W := R.K) id (fun x w w' a b => add_left_cancel (a.trans b.symm)) F.rings.large.1) fun c (x : R.K) => ?_
    obtain ⟨e, he⟩ : ∃ e, O.es m j = some e := Option.ne_none_iff_exists'.1 fun z => c (by rw [Offs.move, z]; rfl)
    have ne : e ≠ 0 := fun z => o (.inl ⟨m, j, rfl, z ▸ he⟩)
    have add (y : R.K × R.K) : O.add (.gate m j) y = y.1 * e.1 + y.2 * e.2 := by unfold Offs.add; rw [Offs.move, he]; rfl
    by_cases e₁ : e.1 = 0
    · have e₂ : e.2 ≠ 0 := fun z => ne (Prod.ext e₁ z)
      refine one_shift (X := R.K × R.K) (W := R.K) (fun w => (0, w)) (fun y w w' a b => mul_right_cancel₀ e₂ ?_) F.rings.large.1
      rw [add] at a b
      have : x - ((y.1 + 0) * e.1 + (y.2 + w) * e.2) = x - ((y.1 + 0) * e.1 + (y.2 + w') * e.2) := a.trans b.symm
      linear_combination -this
    · refine one_shift (X := R.K × R.K) (W := R.K) (fun w => (w, 0)) (fun y w w' a b => mul_right_cancel₀ e₁ ?_) F.rings.large.1
      rw [add] at a b
      have : x - ((y.1 + w) * e.1 + (y.2 + 0) * e.2) = x - ((y.1 + w') * e.1 + (y.2 + 0) * e.2) := a.trans b.symm
      linear_combination -this
  | label a g i x =>
    have card : 1 / (Fintype.card (Fin (R.len i) → Res p i) : ℝ) ≤ ε := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact_mod_cast F.rings.large.2.1 i
    have one (w : Fin (R.len i) → Res p i) : (Pi.single i w : Labels R) i = w := Pi.single_eq_same ..
    refine both_le h (.lab a g) n (fun r : Labels R × Labels R => fun e => r.2 i e + x * r.1 i e) k (fun _ (y : Labels R) =>
      one_shift (X := Labels R) (Pi.single i) (fun z w w' u v => funext fun e => ?_) card) fun c (z : Labels R) => ?_
    · have : z i e + (Pi.single i w : Labels R) i e + x * y i e = z i e + (Pi.single i w' : Labels R) i e + x * y i e := congrFun (u.trans v.symm) e
      rw [one, one] at this
      linear_combination this
    obtain ⟨y, hy⟩ : ∃ y, O.xs a = some y := Option.ne_none_iff_exists'.1 fun z => c (by rw [Offs.move, z]; rfl)
    have ne : x - y.1 i ≠ 0 := fun z => shown hy ⟨rfl, sub_eq_zero.1 z⟩
    have := Fact.mk (prime_primes p.seeds i)
    have add (d : Labels R) : O.add (.lab a g) d = fun i e => y.1 i * d i e := by unfold Offs.add; rw [Offs.move, hy]; rfl
    refine one_shift (X := Labels R) (Pi.single i) (fun d w w' u v => funext fun e => mul_left_cancel₀ ne ?_) card
    rw [add] at u v
    have : z i e - y.1 i * (d i e + (Pi.single i w : Labels R) i e) + x * (d i e + (Pi.single i w : Labels R) i e) =
      z i e - y.1 i * (d i e + (Pi.single i w' : Labels R) i e) + x * (d i e + (Pi.single i w' : Labels R) i e) := congrFun (u.trans v.symm) e
    rw [one, one] at this
    linear_combination this
  | exit a g d =>
    have card : 1 / (Fintype.card (Exit R) : ℝ) ≤ ε := by
      have := R.digit
      rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card R.Digit = p.digit from (Fintype.card_congr (.refl _)).trans (ZMod.card p.digit)]
      exact_mod_cast F.rings.large.2.2
    refine both_le h (.beta a g) n (fun r : Exit R × (Fin 5 → Exit R) => fun e => ∑ i, r.2 i e + (d : R.Digit) * r.1 e) k (fun _ (y : Exit R) =>
      one_shift (X := Fin 5 → Exit R) (fun w i => if i = 0 then w else 0) (fun z w w' u v => funext fun e => ?_) card) fun c (z : Fin 5 → Exit R) => ?_
    · have : ∑ i, (z i e + (if i = 0 then w else 0 : Exit R) e) + d * y e = ∑ i, (z i e + (if i = 0 then w' else 0 : Exit R) e) + d * y e :=
        congrFun (u.trans v.symm) e
      simpa [Fin.sum_univ_five] using this
    obtain ⟨y, hy⟩ : ∃ y, O.xs a = some y := Option.ne_none_iff_exists'.1 fun z => c (by rw [Offs.move, z]; rfl)
    have ne : (d : R.Digit) - ∑ i, stride R i (y.1 i) ≠ 0 := fun z => shown hy ⟨rfl, sub_eq_zero.1 z⟩
    have := Fact.mk F.rings.prime
    have add (t : Exit R) : O.add (.beta a g) t = fun i e => stride R i (y.1 i) * t e := by unfold Offs.add; rw [Offs.move, hy]; rfl
    refine one_shift (X := Exit R) id (fun t w w' u v => funext fun e => mul_left_cancel₀ ne ?_) card
    rw [add] at u v
    have : ∑ i, (z i e - stride R i (y.1 i) * (t e + w e)) + d * (t e + w e) = ∑ i, (z i e - stride R i (y.1 i) * (t e + w' e)) + d * (t e + w' e) :=
      congrFun (u.trans v.symm) e
    simp only [Fin.sum_univ_five] at this ⊢
    linear_combination this

/-! ## Code that reads nothing shut -/
variable (C') in
def Seen (O : Offs R) : Fine R → Prop
  | .slope s => s.owner ∈ C' | .base b => b.owner ∈ C' ∨ O.move b ≠ none | .lone c => c.Free C' O | _ => True
theorem reads_get {A : Fine R → Prop} {c : Fine R} (h : A c) : Reads A (get c) := ⟨h, fun _ => trivial⟩
theorem reads_every {A : Fine R → Prop} {ι : Type} [Fintype ι] {f : ι → Deep R α} (h : ∀ i, Reads A (f i)) : Reads A (every' f) :=
  (reads_each fun _ => h _).map _
theorem reads_free (x : Wide R α) : Reads (Seen C' O) (deep (masked C' .free O) x) := by
  have hb (b : Base p) : Reads (Seen C' O) (if b.owner ∈ C' then get (.base b) else if O.move b = none then pure 0 else shown O b .free) := by
    split_ifs with a n; exacts [reads_get (.inl a), trivial, reads_get (.inr n)]
  have hs (s : Slope p) : Reads (Seen C' O) (if s.owner ∈ C' then get (.slope s) else pure s.zero) := by
    split_ifs with a; exacts [reads_get a, trivial]
  have hl (c : Lone p) : Reads (Seen C' O) (if c.Free C' O then get (.lone c) else pure (0 : R.K)) := by
    split_ifs with a; exacts [reads_get a, trivial]
  have one (z : Table R) : Reads (Seen C' O) (masked C' .free O z) := by
    cases z with
    | coinKeys n => simp only [masked, build]; exact reads_every (ι := p.Party) fun l => (hb (.gate n l)).bind fun _ => (hs (.blind n l)).bind fun _ => trivial
    | deltas n => simp only [masked, build]; exact reads_every (ι := p.Party) fun l => hs (.delta n l)
    | keys a =>
      simp only [masked, build]
      exact reads_every (ι := p.Party) fun g => (hl _).bind fun _ => (hl _).bind fun _ => (hb (.lab a g)).bind fun _ =>
        (reads_every fun l => reads_every fun b => hl (.pair a g l b)).bind fun _ => (hb (.beta a g)).bind fun _ => (hs (.tilt a g)).bind fun _ =>
          (reads_every fun t => hl (.turn a g t)).bind fun _ => trivial
    | _ => exact reads_get trivial
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => cases z; exacts [(reads_get (c := .slot _) trivial).bind ih, (one _).bind ih]
theorem Shut.free (h : Shut C' O K) (x : Wide R α) : ∀ r ∈ (lawWith (ro Fine.law) (deep (masked C' .free O) x) K).support, Shut C' O r.2 := fun r hr =>
  ⟨fun s a => (reads_off (reads_free x) hr (z := .slope s) a).trans (h.1 s a),
    fun b a n => (reads_off (reads_free x) hr (z := .base b) fun c => c.elim a (· n)).trans (h.2.1 b a n),
    fun c a => (reads_off (reads_free x) hr (z := .lone c) a).trans (h.2.2 c a)⟩
theorem Shut.next {O' : Offs R} (h : Shut C' O K) (s : ∀ b : Base p, b.owner ∉ C' → O.move b ≠ none → O'.move b = O.move b)
    (g : ∀ c : Lone p, c.Free C' O → c.Free C' O') : Shut C' O' K ∧ Moved C' O' O K K := by
  refine ⟨⟨h.1, fun b a n => h.2.1 b a (by_contra fun c => c ((s b a c).symm.trans n)), fun c a => h.2.2 c fun f => a (g c f)⟩, fun _ _ => rfl, fun b a => ?_⟩
  by_cases c : O.move b = none
  · exact .inr (.inl ⟨h.2.1 b a c, h.2.1 b a c⟩)
  · exact .inl ⟨by funext y; rw [Offs.add, Offs.add, s b a c], rfl⟩

end MoulinTables.Two.Wire.Locks.Rare
