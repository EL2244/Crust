import Faest.Proof.IdealBase
/-! Two keys that agree on a window of blocks. -/
namespace Faest.Ideal.Inj
open Prog hiding pure bind
variable {κ n : Nat} {S : Sig} {α σ : Type}

/-- Windows of `b` points, each point in at most `b` windows; a key is heavy from `T` entries on. -/
structure Win (n : Nat) where
  win : BitVec n → List (BitVec n)
  bases : BitVec n → List (BitVec n)
  b : Nat
  T : Nat
  nodup : ∀ X, (win X).Nodup
  len : ∀ X, (win X).length = b
  blen : ∀ x, (bases x).length = b
  mem : ∀ X x, x ∈ win X → X ∈ bases x
  T_pos : 0 < T
  lt : T + b < 2 ^ n

variable (W : Win n)

def val (E : Cipher κ n) (k : BitVec κ) (X : BitVec n) : List (BitVec n) := (W.win X).map (E.enc k)
def Touched (t : Tab κ n) (k : BitVec κ) (X : BitVec n) : Prop := W.T ≤ cnt k t ∨ ∃ e ∈ t, e.k = k ∧ e.x ∈ W.win X
def Coll (t : Tab κ n) (E : Cipher κ n) : Prop :=
  ∃ X k k', k ≠ k' ∧ Touched W t k X ∧ Touched W t k' X ∧ val W E k X = val W E k' X
def pi0 : Rat := 1 / (2 ^ n - ((W.T + W.b : Nat) : Rat)) ^ W.b
noncomputable def heavy (t : Tab κ n) : Rat := lsum Enum.elems fun k : BitVec κ => ind (W.T ≤ cnt k t)

variable {W}

theorem pi0_nonneg : 0 ≤ pi0 W := by
  have h : ((W.T + W.b : Nat) : Rat) < ((2 ^ n : Nat) : Rat) := Rat.natCast_lt_natCast.2 W.lt
  rw [Rat.natCast_pow] at h
  have h2 : (0 : Rat) < (2 ^ n - ((W.T + W.b : Nat) : Rat)) ^ W.b := Rat.pow_pos (by simp at h ⊢; grind)
  unfold pi0
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.2 h2)

theorem fresh_le {t : Tab κ n} (ht : WF t) {k X} (h : ¬Touched W t k X) (ys) :
    cexp t (fun E => ind (val W E k X = ys)) ≤ pi0 W := by
  have := cexp_window ht (k := k) (W.nodup X) (fun e he hk hx => h (.inr ⟨e, he, hk, hx⟩)) (m := W.T + W.b)
    (by have : ¬W.T ≤ cnt k t := fun h' => h (.inl h'); rw [W.len]; omega) W.lt ys
  rwa [W.len] at this

theorem cnt_append (k : BitVec κ) (u t : Tab κ n) : cnt k (u ++ t) = cnt k u + cnt k t := List.countP_append

theorem pair_le {t : Tab κ n} (ht : WF t) {k c X} (hk : k ≠ c) (h : ¬Touched W t c X) (A : List (BitVec n) → Prop) :
    cexp t (fun E => ind (A (val W E k X) ∧ val W E k X = val W E c X)) ≤
      pi0 W * cexp t fun E => ind (A (val W E k X)) := by
  have e1 := cexp_reveal ht k (W.win X) fun ys E => ind (A ys ∧ ys = val W E c X)
  have e2 := cexp_reveal ht k (W.win X) fun ys _ => ind (A ys)
  unfold val at *
  rw [e1, e2, ← expect_mul_left]
  refine expect_mono_on (all_reveal ht k _) ?_
  rintro ⟨ys, t'⟩ ⟨hw, -, u, rfl, -, hu⟩
  dsimp only at *
  rw [cexp_const hw]
  by_cases hA : A ys
  · rw [ind_true hA, Rat.mul_one]
    refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => h.2.symm) (fresh_le hw ?_ ys)
    rintro (h' | ⟨e, he, h1, h2⟩)
    · have : cnt c u = 0 := List.countP_eq_zero.2 fun e he h1 => hk ((hu e he).1.symm.trans (by simpa using h1))
      rw [cnt_append, this, Nat.zero_add] at h'
      exact h (.inl h')
    · rcases List.mem_append.1 he with he | he
      · exact hk ((hu e he).1.symm.trans h1)
      · exact h (.inr ⟨e, he, h1, h2⟩)
  · rw [ind_false hA, Rat.mul_zero]
    exact cexp_le hw fun E _ _ => by rw [ind_false fun h => hA h.1]; exact Rat.le_refl

theorem pair_le' {t : Tab κ n} (ht : WF t) (k c X) (P : Prop) :
    cexp t (fun E => ind (P ∧ k ≠ c ∧ ¬Touched W t c X ∧ val W E k X = val W E c X)) ≤ ind P * pi0 W := by
  by_cases h : P ∧ k ≠ c ∧ ¬Touched W t c X
  · have := pair_le ht h.2.1 h.2.2 fun _ => True
    rw [ind_true trivial, cexp_const ht, Rat.mul_one] at this
    rw [ind_true h.1, Rat.one_mul]
    exact Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => ⟨trivial, h.2.2.2⟩) this
  · refine cexp_le ht fun E _ _ => ?_
    rw [ind_false fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩]
    exact Rat.mul_nonneg (ind_nonneg _) pi0_nonneg

/-- A collision with a window of key `c` that was not touched, on bases in `Q`. -/
def New (W : Win n) (t : Tab κ n) (c : BitVec κ) (Q : BitVec n → Prop) (E : Cipher κ n) : Prop :=
  ∃ X k, Q X ∧ k ≠ c ∧ Touched W t k X ∧ ¬Touched W t c X ∧ val W E k X = val W E c X

theorem touched_key {t : Tab κ n} {k X} (h : Touched W t k X) : ∃ e ∈ t, e.k = k := by
  rcases h with h | ⟨e, he, h, -⟩
  · obtain ⟨e, he, h⟩ := List.countP_pos_iff.1 (Nat.lt_of_lt_of_le W.T_pos h)
    exact ⟨e, he, by simpa using h⟩
  · exact ⟨e, he, h⟩

theorem two_sum {β γ : Type} {t : Tab κ n} (l : List β) (m : β → List γ) (P : β → γ → Cipher κ n → Prop)
    {Q : Cipher κ n → Prop} (h : ∀ E, Valid E → Agrees E t → Q E → ∃ a ∈ l, ∃ x ∈ m a, P a x E) :
    cexp t (fun E => ind (Q E)) ≤ lsum l fun a => lsum (m a) fun x => cexp t fun E => ind (P a x E) := by
  simp only [← cexp_lsum]
  refine cexp_mono fun E h1 h2 => Rat.le_trans (ind_mono (h E h1 h2)) (Rat.le_trans (ind_exists_le _ _) ?_)
  exact lsum_mono fun a _ => ind_exists_le _ _

theorem new_fwd {t : Tab κ n} (ht : WF t) (c x) :
    cexp t (fun E => ind (New W t c (x ∈ W.win ·) E)) ≤ t.length * (W.b * pi0 W) := by
  refine Rat.le_trans (two_sum t (fun _ => W.bases x)
    (fun e X E => True ∧ e.k ≠ c ∧ ¬Touched W t c X ∧ val W E e.k X = val W E c X) ?_) ?_
  · rintro E - - ⟨X, k, h1, h2, h3, h4, h5⟩
    obtain ⟨e, he, rfl⟩ := touched_key h3
    exact ⟨e, he, X, W.mem _ _ h1, trivial, h2, h4, h5⟩
  · refine lsum_le_length_mul fun e _ => ?_
    rw [← W.blen x]
    refine lsum_le_length_mul fun X _ => ?_
    simpa [ind_true] using pair_le' (W := W) ht e.k c X True

theorem new_inv {t : Tab κ n} (ht : WF t) (c y) :
    cexp t (fun E => ind (New W t c (E.dec c y ∈ W.win ·) E)) ≤ t.length * (W.b * pi0 W) := by
  refine Rat.le_trans (two_sum t (fun _ => Enum.elems)
    (fun e X E => e.k ≠ c ∧ ¬Touched W t c X ∧ y ∈ val W E e.k X ∧ val W E e.k X = val W E c X) ?_) ?_
  · rintro E hE - ⟨X, k, h1, h2, h3, h4, h5⟩
    obtain ⟨e, he, rfl⟩ := touched_key h3
    refine ⟨e, he, X, Enum.complete _, h2, h4, ?_, h5⟩
    rw [h5]
    exact List.mem_map.2 ⟨_, h1, (hE c y).2⟩
  · refine lsum_le_length_mul fun e _ => ?_
    refine Rat.le_trans (lsum_mono (g := fun X => pi0 W * cexp t fun E => ind (y ∈ val W E e.k X)) fun X _ => ?_) ?_
    · by_cases h : e.k ≠ c ∧ ¬Touched W t c X
      · exact Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => h.2.2) (pair_le ht h.1 h.2 (y ∈ ·))
      · refine cexp_le ht fun E _ _ => ?_
        rw [ind_false fun h' => h ⟨h'.1, h'.2.1⟩]
        exact Rat.mul_nonneg pi0_nonneg (cexp_nonneg fun _ => ind_nonneg _)
    · rw [lsum_mul_left, ← cexp_lsum, Rat.mul_comm]
      refine Rat.mul_le_mul_of_nonneg_right (cexp_le ht fun E hE _ => ?_) pi0_nonneg
      rw [← W.blen (E.dec e.k y)]
      refine lsum_ind_le_length Enum.nodup fun X _ h => W.mem _ _ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      rwa [(hE _ _).1]

theorem new_all {t : Tab κ n} (ht : WF t) (c) :
    cexp t (fun E => ind (New W t c (fun _ => True) E)) ≤ t.length * (W.b * pi0 W) + heavy W t * (2 ^ n * pi0 W) := by
  have h1 := two_sum (t := t) t (fun e => W.bases e.x)
    (fun e X E => True ∧ e.k ≠ c ∧ ¬Touched W t c X ∧ val W E e.k X = val W E c X) fun _ _ _ h => h
  have h2 := two_sum (t := t) (Enum.elems : List (BitVec κ)) (fun _ => Enum.elems)
    (fun k X E => W.T ≤ cnt k t ∧ k ≠ c ∧ ¬Touched W t c X ∧ val W E k X = val W E c X) fun _ _ _ h => h
  have h3 : _ ≤ t.length * (W.b * pi0 W) := Rat.le_trans h1 (lsum_le_length_mul fun e _ => by
    rw [← W.blen e.x]
    refine lsum_le_length_mul fun X _ => ?_
    simpa [ind_true] using pair_le' (W := W) ht e.k c X True)
  have h4 : _ ≤ heavy W t * (2 ^ n * pi0 W) := Rat.le_trans h2 (by
    rw [heavy, ← lsum_mul_right]
    refine lsum_mono fun k _ => Rat.le_trans (lsum_le_length_mul fun X _ => pair_le' ht k c X _) ?_
    have : (Enum.elems : List (BitVec n)).length = 2 ^ n := card_bitVec n
    rw [this, Rat.natCast_pow]; simp; grind)
  refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.2 h3) (Rat.add_le_add_left.2 h4))
  rw [← cexp_add]
  refine cexp_mono fun E _ _ => Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
  rintro ⟨X, k, -, h2, h3 | ⟨e, he, rfl, hx⟩, h4, h5⟩
  · exact .inr ⟨k, Enum.complete _, X, Enum.complete _, h3, h2, h4, h5⟩
  · exact .inl ⟨e, he, X, W.mem _ _ hx, trivial, h2, h4, h5⟩

theorem cnt_cons (k : BitVec κ) (e) (t : Tab κ n) : cnt k (e :: t) = cnt k t + if e.k = k then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem touched_cons {t : Tab κ n} {e k X} (h : Touched W (e :: t) k X) (h' : ¬Touched W t k X) :
    k = e.k ∧ (W.T = cnt e.k t + 1 ∨ e.x ∈ W.win X) := by
  rcases h with h | ⟨e', he, h1, h2⟩
  · have : ¬W.T ≤ cnt k t := fun h => h' (.inl h)
    rw [cnt_cons] at h
    split at h
    · subst k; exact ⟨rfl, .inl (by omega)⟩
    · omega
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1.symm, .inr h2⟩
    · exact absurd (.inr ⟨e', he, h1, h2⟩) h'

theorem coll_cons {t : Tab κ n} {e E} (h : Coll W (e :: t) E) :
    Coll W t E ∨ New W t e.k (fun X => W.T = cnt e.k t + 1 ∨ e.x ∈ W.win X) E := by
  obtain ⟨X, k, k', h0, h1, h2, h3⟩ := h
  by_cases a : Touched W t k X <;> by_cases b : Touched W t k' X
  · exact .inl ⟨X, k, k', h0, a, b, h3⟩
  · obtain ⟨rfl, h⟩ := touched_cons h2 b
    exact .inr ⟨X, k, h, h0, a, b, h3⟩
  · obtain ⟨rfl, h⟩ := touched_cons h1 a
    exact .inr ⟨X, k', h, Ne.symm h0, b, a, h3.symm⟩
  · exact absurd ((touched_cons h1 a).1.trans (touched_cons h2 b).1.symm) h0

theorem heavy_nonneg (t : Tab κ n) : 0 ≤ heavy W t := lsum_nonneg fun _ _ => ind_nonneg _

theorem heavy_cons (e) (t : Tab κ n) : heavy W (e :: t) = heavy W t + ind (W.T = cnt e.k t + 1) := by
  have := lsum_ind_eq_of_nodup (Enum.nodup (α := BitVec κ)) e.k
  rw [ind_true (Enum.complete _)] at this
  rw [← Rat.one_mul (ind _), ← this, ← lsum_mul_right, heavy, heavy, ← lsum_add]
  refine lsum_congr fun k _ => ?_
  rw [cnt_cons]
  by_cases h : e.k = k
  · subst h
    rw [ite_eq_left rfl, ind_true rfl, Rat.one_mul]
    by_cases a : W.T ≤ cnt e.k t
    · rw [ind_true a, ind_true (by omega), ind_false (by omega), Rat.add_zero]
    · by_cases b : W.T = cnt e.k t + 1
      · rw [ind_false a, ind_true (by omega), ind_true b, Rat.zero_add]
      · rw [ind_false a, ind_false (by omega), ind_false b, Rat.zero_add]
  · rw [ite_eq_right h, ind_false (Ne.symm h), Rat.zero_mul, Rat.add_zero, Nat.add_zero]

theorem sum_cnt (t : Tab κ n) : lsum Enum.elems (fun k : BitVec κ => (cnt k t : Rat)) = t.length := by
  induction t with
  | nil => simp [cnt, lsum_zero]
  | cons e t ih =>
    have := lsum_ind_eq_of_nodup (Enum.nodup (α := BitVec κ)) e.k
    rw [ind_true (Enum.complete _)] at this
    rw [List.length_cons, Rat.natCast_add, ← ih, show ((1 : Nat) : Rat) = 1 from rfl, ← this, ← lsum_add]
    refine lsum_congr fun k _ => ?_
    rw [cnt_cons]
    by_cases h : e.k = k
    · rw [ite_eq_left h, ind_true h.symm, Rat.natCast_add]; rfl
    · rw [ite_eq_right h, ind_false (Ne.symm h), Nat.add_zero, Rat.add_zero]

theorem heavy_le {t : Tab κ n} {p : Nat} (h : t.length ≤ p) : heavy W t ≤ p / W.T := by
  have hT : (0 : Rat) < W.T := Rat.natCast_pos.2 W.T_pos
  have h1 : heavy W t * W.T ≤ p := by
    rw [heavy, ← lsum_mul_right]
    refine Rat.le_trans (lsum_mono fun k _ => ?_) (sum_cnt t ▸ Rat.natCast_le_natCast.2 h)
    by_cases a : W.T ≤ cnt k t
    · rw [ind_true a, Rat.one_mul]; exact Rat.natCast_le_natCast.2 a
    · rw [ind_false a, Rat.zero_mul]; exact Rat.natCast_nonneg
  have := div_le_div_right' (Rat.le_of_lt hT) h1
  rwa [Rat.mul_div_cancel (by grind)] at this

noncomputable def phi (W : Win n) (t : Tab κ n) : Rat := cexp t fun E => ind (Coll W t E)

/-- What the entries so far may have added. -/
noncomputable def spent (W : Win n) (p : Nat) (t : Tab κ n) : Rat :=
  t.length * t.length / 2 * (W.b * pi0 W) + heavy W t * (p / W.T * (2 ^ n * pi0 W))

theorem mk_k (c : CipherQ κ n) (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl

theorem step {t : Tab κ n} (ht : WF t) {p : Nat} (hp : t.length ≤ p) (c : CipherQ κ n) :
    (lazyE c t).expect (fun r => phi W r.2 - spent W p r.2) ≤ phi W t - spent W p t := by
  cases hc : find c t with
  | some a => rw [lazyE_hit hc]; exact Rat.le_refl
  | none =>
    let Q (a : BitVec n) (X) := W.T = cnt c.key t + 1 ∨ (mk c a).x ∈ W.win X
    let d := t.length * (W.b * pi0 W) + ind (W.T = cnt c.key t + 1) * (p / W.T * (2 ^ n * pi0 W))
    have N : (0 : Rat) ≤ 2 ^ n * pi0 W := Rat.mul_nonneg (Rat.pow_nonneg (by decide)) pi0_nonneg
    have h1 : cexp t (fun E => ind (New W t c.key (Q (E.answer c)) E)) ≤ d := by
      by_cases a : W.T = cnt c.key t + 1
      · refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun ⟨X, k, _, h⟩ => ⟨X, k, trivial, h⟩)
          (Rat.le_trans (new_all ht c.key) ?_)
        have := Rat.mul_le_mul_of_nonneg_right (heavy_le (W := W) hp) N
        simp only [d, ind_true a]; grind
      · simp only [d, ind_false a, Rat.zero_mul, Rat.add_zero]
        obtain ⟨_ | _, k, z⟩ := c
        · exact Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun ⟨X, k, h0, h⟩ => ⟨X, k, h0.resolve_left a, h⟩)
            (new_inv ht k z)
        · exact Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun ⟨X, k, h0, h⟩ => ⟨X, k, h0.resolve_left a, h⟩)
            (new_fwd ht k z)
    have h2 := cexp_step ht c fun a E => ind (Coll W t E) + ind (New W t c.key (Q a) E)
    rw [cexp_add] at h2
    have h3 : (lazyE c t).expect (fun r => phi W r.2 - spent W p r.2) ≤ (lazyE c t).expect fun r =>
        cexp r.2 (fun E => ind (Coll W t E) + ind (New W t c.key (Q r.1) E)) + (-d - spent W p t) := by
      refine expect_mono_on (all_lazyE ht c) ?_
      rintro ⟨a, t'⟩ ⟨-, h, h' | ⟨-, -, h'⟩⟩ <;> dsimp only at * <;> subst h'
      · rw [hc] at h; cases h
      · have a1 : phi W (mk c a :: t) ≤ _ := cexp_mono fun E _ _ =>
          Rat.le_trans (ind_mono coll_cons) (ind_or_le _ _)
        rw [mk_k] at a1
        have bp : (0 : Rat) ≤ W.b * pi0 W := Rat.mul_nonneg Rat.natCast_nonneg pi0_nonneg
        have a2 : spent W p t + d ≤ spent W p (mk c a :: t) := by
          simp only [spent, d, heavy_cons, mk_k, List.length_cons, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
          grind
        simp only [Q]
        grind
    rw [expect_add, expect_const, ← h2] at h3
    unfold phi at *
    grind

theorem phi_nil : phi W ([] : Tab κ n) = 0 := by
  refine (cexp_congr fun E _ _ => ind_false ?_).trans (cexp_zero _)
  rintro ⟨X, k, k', -, h, -⟩
  obtain ⟨e, he, -⟩ := touched_key h
  cases he

theorem run_bound (h : Handler S Sig.empty σ) {B : Prog (S.cipher κ n) α} {p : Nat} (hB : B.Calls p) (s : σ) :
    (B.simulate (withLazy h) (s, [])).expect (fun r => phi W r.2.2) ≤
      p * p / 2 * (W.b * pi0 W) + p / W.T * (p / W.T * (2 ^ n * pi0 W)) := by
  have N : (0 : Rat) ≤ p / W.T * (2 ^ n * pi0 W) := Rat.mul_nonneg (Rat.le_trans (heavy_nonneg (W := W) (κ := κ) []) (heavy_le (Nat.zero_le _)))
    (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) pi0_nonneg)
  have bp : (0 : Rat) ≤ W.b * pi0 W := Rat.mul_nonneg Rat.natCast_nonneg pi0_nonneg
  have h1 := potential_simulate (S := S.cipher κ n) (h := withLazy h) ([] : List Unit) (fun _ => Sum.isRight) (fun _ => 0)
    (fun _ => Rat.le_refl) (fun s m => WF s.2 ∧ s.2.length + m () ≤ p) (fun s => phi W s.2 - spent W p s.2)
    (by
      rintro (q | c) ⟨s, t⟩ m ⟨h1, h2⟩ h3
      · exact all_bind.2 (all_of_forall (fun _ => ⟨h1, h2⟩) _)
      · have := h3 () rfl
        refine (all_lazyE h1 c).bind fun r ⟨a, _, b⟩ => ⟨a, ?_⟩
        show r.2.length + (m () - 1) ≤ p
        rcases b with b | ⟨-, -, b⟩ <;> rw [b] <;> simp at * <;> omega)
    (by
      rintro (q | c) ⟨s, t⟩ m ⟨h1, h2⟩ h3
      · simp only [withLazy, expect_bind, expect_pure, expect_const, lsum, Rat.add_zero, Rat.le_refl]
      · simp only [withLazy, expect_bind, expect_pure, lsum, Rat.add_zero]
        exact step h1 (Nat.le_trans (Nat.le_add_right _ _) h2) c)
    (A := B) (n := fun _ => p) (fun _ => hB) (s := (s, [])) ⟨WF.nil, by simp⟩
  have h2 := expect_mono_on (withLazy_length h hB s []) (f := fun r => phi W r.2.2) (g := fun r =>
    (phi W r.2.2 - spent W p r.2.2) + (p * p / 2 * (W.b * pi0 W) + p / W.T * (p / W.T * (2 ^ n * pi0 W)))) fun r hr => by
      have hl : r.2.2.length ≤ p := by simpa using hr
      have a := Rat.mul_le_mul_of_nonneg_right (heavy_le (W := W) hl) N
      have b : ((r.2.2.length * r.2.2.length : Nat) : Rat) ≤ (p * p : Nat) := Rat.natCast_le_natCast.2 (Nat.mul_le_mul hl hl)
      have b := Rat.mul_le_mul_of_nonneg_right b bp
      simp only [Rat.natCast_mul] at b
      unfold spent; grind
  rw [expect_add, expect_const] at h2
  have h3 : 0 ≤ spent W p ([] : Tab κ n) := by
    have := Rat.mul_nonneg (heavy_nonneg (W := W) (κ := κ) []) N
    simp [spent, Rat.div_def] at *; grind
  simp only [phi_nil, lsum] at h1
  grind

/-- A listed value has two preimages. -/
theorem final_le {t : Tab κ n} (ht : WF t) (l : List (BitVec n × List (BitVec n))) {Q : Cipher κ n → Prop}
    (h : ∀ E, Q E → ∃ a ∈ l, ∃ k k', k ≠ k' ∧ val W E k a.1 = a.2 ∧ val W E k' a.1 = a.2) :
    cexp t (fun E => ind (Q E)) ≤ phi W t + l.length * (2 ^ κ * pi0 W) := by
  have h1 := two_sum (t := t) l (fun _ => (Enum.elems : List (BitVec κ)))
    (fun a k E => ¬Touched W t k a.1 ∧ val W E k a.1 = a.2) fun _ _ _ h => h
  have h2 : _ ≤ l.length * (2 ^ κ * pi0 W) := Rat.le_trans h1 (lsum_le_length_mul fun a _ => by
    have : (Enum.elems : List (BitVec κ)).length = 2 ^ κ := card_bitVec κ
    refine Rat.le_trans (lsum_le_length_mul (c := pi0 W) fun k _ => ?_) (by rw [this, Rat.natCast_pow]; simp)
    by_cases b : Touched W t k a.1
    · exact cexp_le ht fun E _ _ => by rw [ind_false fun h => h.1 b]; exact pi0_nonneg
    · exact Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => h.2) (fresh_le ht b _))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 h2)
  rw [phi, ← cexp_add]
  refine cexp_mono fun E _ _ => Rat.le_trans (ind_mono fun hQ => ?_) (ind_or_le _ _)
  obtain ⟨a, ha, k, k', h0, h1, h2⟩ := h E hQ
  by_cases b : Touched W t k a.1
  · by_cases b' : Touched W t k' a.1
    · exact .inl ⟨a.1, k, k', h0, b, b', h1.trans h2.symm⟩
    · exact .inr ⟨a, ha, k', Enum.complete _, b', h2⟩
  · exact .inr ⟨a, ha, k, Enum.complete _, b, h1⟩

end Faest.Ideal.Inj
