import Channels.Proof.Hops
/-! Secrecy: a sum over pairs of sessions, and three hops for each pair. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable (G : Setting) (n m N : ℕ) (A : Adversary) (b : Bool) (J d k : ℕ)

def fk (b : Bool) (r : Key) : Option Key := if b then none else some r
/-- The probability of an event in the game with the bit b. -/
def inGame (P : Prop × State → Prop) : ℝ≥0∞ :=
  ∑' r, unif Key r * ex ((run G n m (fk b r) A).serve (store G.toSuite N) ([], [])) fun x => Consensus.ind (P x.1)
/-- The probability that the game with a planted challenge outputs true on the pair. -/
def inGuess (ek ct : Bytes) (get : Bytes → Keyed Keys) : ℝ≥0∞ :=
  ∑' r, unif Key r * ex ((A.serve (fun c st =>
    answer G n m call (planted G d (target G d k c st) ek ct (fk b r) get) none c st) start).serve
    (store G.toSuite N) ([], [])) fun x => Consensus.ind (x.1.1 ∧ PairAt d k x.1.2)
theorem ex_guess (ek ct : Bytes) (get : Bytes → Keyed Keys) :
    ex (close G N (guess G n m call A b d k ek ct get)) Consensus.ind = inGuess G n m N A b d k ek ct get := by
  simp only [close, guess, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, serve_draw, ex_draw, serve_bind, ex_bind,
    serve_ret, ex_ret]
  rfl
theorem tsum_le_one {β : Type} (μ : PMF β) {f : β → ℝ≥0∞} (h : ∀ x, f x ≤ 1) : ∑' x, μ x * f x ≤ 1 :=
  (ENNReal.tsum_le_tsum fun x => by gcongr; exact h x).trans (tsum_const μ 1).le
theorem inGame_le (P) : inGame G n m N A b P ≤ 1 := tsum_le_one _ fun _ => ex_le_const fun _ => Consensus.ind_le_one _
theorem inGuess_le (ek ct get) : inGuess G n m N A b d k ek ct get ≤ 1 :=
  tsum_le_one _ fun _ => ex_le_const fun _ => Consensus.ind_le_one _

/-- The mean over a seed and coins. -/
def both (f : Bytes → Bytes → ℝ≥0∞) : ℝ≥0∞ := ∑' seed, G.seeds seed * ∑' c, G.coins c * f seed c
theorem both_le {f : Bytes → Bytes → ℝ≥0∞} (h : ∀ x y, f x y ≤ 1) : both G f ≤ 1 :=
  tsum_le_one _ fun x => tsum_le_one _ (h x)
theorem both_add {f g e : Bytes → Bytes → ℝ≥0∞} (h : ∀ x y, f x y ≤ g x y + e x y) : both G f ≤ both G g + both G e := by
  simp only [both, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun x => by gcongr with y; exact h x y
def withKey (seed c : Bytes) (u : Key) : ℝ≥0∞ :=
  inGuess G n m N A b d k (G.pub seed) (G.enc (G.pub seed) c).1 fun x => pure (G.kdf u x)
def first : ℝ≥0∞ := inGame G n m N A b fun x => x.1 ∧ PairAt d k x.2
def second : ℝ≥0∞ := both G fun seed c => withKey G n m N A b d k seed c (G.enc (G.pub seed) c).2
def third : ℝ≥0∞ := both G fun seed c => ∑' u, unif Key u * withKey G n m N A b d k seed c u
def fourth : ℝ≥0∞ := both G fun seed c =>
  inGuess G n m N A b d k (G.pub seed) (G.enc (G.pub seed) c).1 fun _ => sample (unif Keys)

theorem abs_le_of {a c e : ℝ≥0∞} (ha : a ≤ 1) (hc : c ≤ 1) (he : e ≤ 1) (h1 : a ≤ c + e) (h2 : c ≤ a + e) :
    |a.toReal - c.toReal| ≤ e.toReal := by
  have f : ∀ {x : ℝ≥0∞}, x ≤ 1 → x ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have := toReal_le_add (f hc) (f he) h1
  have := toReal_le_add (f ha) (f he) h2
  rw [abs_le]; constructor <;> linarith

theorem hop_failure : |(first G n m N A b d k).toReal - (second G n m N A b d k).toReal| ≤ G.failure := by
  let early (seed c : Bytes) : ℝ≥0∞ := ∑' r, unif Key r *
    ex ((A.serve (fun x s => answer G n m call (given G d (target G d k x s) (some seed) (some c)) (fk b r) x s) start).serve
      (store G.toSuite N) ([], []))
      fun x => Consensus.ind (x.1.1 ∧ PairAt d k x.1.2)
  let bad (seed c : Bytes) : ℝ≥0∞ := Consensus.ind (G.dec seed (G.enc (G.pub seed) c).1 ≠ (G.enc (G.pub seed) c).2)
  have e1 : first G n m N A b d k = both G early := by
    simp only [first, inGame, run, seed_early (d := d), both, early]
    simp only [coins_early (k := k)]
    rw [tsum_swap]
    exact tsum_congr fun seed => by rw [tsum_swap]
  have e2 : G.failure = (both G bad).toReal := by rw [Kem.failure, chance_eq]; rfl
  have le1 : ∀ x y, early x y ≤ 1 := fun _ _ => tsum_le_one _ fun _ => ex_le_const fun _ => Consensus.ind_le_one _
  have eq : ∀ seed c, G.dec seed (G.enc (G.pub seed) c).1 = (G.enc (G.pub seed) c).2 →
      early seed c = withKey G n m N A b d k seed c (G.enc (G.pub seed) c).2 := fun seed c ok => by
    refine tsum_congr fun r => congrArg (unif Key r * ·) ?_
    exact twins (f := fun x => x.1 ∧ PairAt d k x.2) _ (twin_at ok) (fun x s => deadAt_stays _ _ _ x s)
      (fun x s => deadAt_stays _ _ _ x s) (fun _ z y => y.2.alive z)
      (fun a s s' ⟨_, l, f, h⟩ => h.1 ▸ and_congr_right fun _ => (pairAt_mask f).symm) A start start
      ⟨⟨by simp [start], by simp [start]⟩, _, target_fits (G := G) .draw start, rfl, by simp [start], by simp [start]⟩ _
  rw [e1, e2]
  refine abs_le_of (both_le G le1) (both_le G fun _ _ => inGuess_le ..) (both_le G fun _ _ => Consensus.ind_le_one _)
    (both_add G fun x y => ?_) (both_add G fun x y => ?_) <;>
    by_cases ok : G.dec x (G.enc (G.pub x) y).1 = (G.enc (G.pub x) y).2
  · exact (eq x y ok).le.trans le_self_add
  · exact (le1 x y).trans (le_add_left (ind_true ok).ge)
  · exact (eq x y ok).ge.trans le_self_add
  · exact (inGuess_le ..).trans (le_add_left (ind_true ok).ge)

theorem hop_cpa : G.cpa (toCpa G n m N A b d k) = (second G n m N A b d k).toReal - (third G n m N A b d k).toReal := by
  simp only [Kem.cpa, chance_eq, toCpa, bind_eq, sample_eq, draw_bind, ret_bind, ex_draw, ex_guess, if_true,
    Bool.false_eq_true, if_false, tsum_const]
  rfl

theorem prf_eq {K V : Type} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V] (F : K → Bytes → V) (D : Asking V Prop) :
    prf .closed (fun k x => pure (F k x)) D = chance (.draw (unif K) fun k => D.via (outer fun x => pure (F k x))) -
      chance (aside (fun _ => unif V) D) := by
  unfold prf chance
  refine congrArg (· - _) (congrArg _ (congrArg (Prog.draw _) (funext fun k => congrArg (Prog.via · D) ?_)))
  funext c; cases c <;> rfl

theorem hop_prf : prfOf G.kdf (toPrf G n m N A b d k) = (third G n m N A b d k).toReal - (fourth G n m N A b d k).toReal := by
  have e1 : ∀ u : Key, ex ((toPrf G n m N A b d k).via (outer fun x => pure (G.kdf u x))) Consensus.ind =
      both G fun seed c => withKey G n m N A b d k seed c u := fun u => by
    simp only [toPrf_via, ex_draw, ex_guess]; rfl
  have e2 : ex (aside (fun _ => unif Keys) (toPrf G n m N A b d k)) Consensus.ind = fourth G n m N A b d k := by
    have : fresh (X := Bytes) (unif Keys) = outer fun _ => sample (unif Keys) := by
      funext c; cases c with
      | inl e => exact e.elim
      | inr x => rfl
    rw [once _ _ (one_call G N n m A b d k), this]
    simp only [toPrf_via, ex_draw, ex_guess]; rfl
  have e3 := prf_eq G.kdf (toPrf G n m N A b d k)
  rw [prfOf, e3, chance_eq, chance_eq, e2, ex_draw]
  simp only [e1, both, third]
  rw [tsum_swap]
  exact congrArg (ENNReal.toReal · - _) (tsum_congr fun seed => by rw [tsum_swap])

theorem fourth_eq : fourth G n m N A true d k = fourth G n m N A false d k := by
  simp only [fourth, inGuess, fk, if_true, Bool.false_eq_true, if_false, tsum_const]
  congr 1; ext seed c
  exact fake_early ..

theorem pair_le : |(first G n m N A true d k).toReal - (first G n m N A false d k).toReal| ≤
    ∑ b : Bool, (G.failure + |G.cpa (toCpa G n m N A b d k)| + |prfOf G.kdf (toPrf G n m N A b d k)|) := by
  have h1 := abs_le.1 (hop_failure G n m N A true d k)
  have h2 := abs_le.1 (hop_failure G n m N A false d k)
  have h3 := fourth_eq G n m N A d k
  simp only [Fintype.sum_bool, hop_cpa, hop_prf, h3]
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((second G n m N A true d k).toReal - (third G n m N A true d k).toReal),
    neg_abs_le ((second G n m N A true d k).toReal - (third G n m N A true d k).toReal),
    le_abs_self ((second G n m N A false d k).toReal - (third G n m N A false d k).toReal),
    neg_abs_le ((second G n m N A false d k).toReal - (third G n m N A false d k).toReal),
    le_abs_self ((third G n m N A true d k).toReal - (fourth G n m N A false d k).toReal),
    neg_abs_le ((third G n m N A true d k).toReal - (fourth G n m N A false d k).toReal),
    le_abs_self ((third G n m N A false d k).toReal - (fourth G n m N A false d k).toReal),
    neg_abs_le ((third G n m N A false d k).toReal - (fourth G n m N A false d k).toReal)]

/-! ## The sum over pairs -/

theorem answer_few {Q : Type} {R : Q → Type} (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (f : Option Key)
    (x : Call) (st : State) (h : st.sessions.length ≤ n) :
    Leaves (fun r => r.2.sessions.length ≤ n) (answer G n m ask box f x st) := by
  cases x <;> simp only [answer] <;>
    repeat' first
      | exact h
      | split
      | refine leaves_bind (leaves_true _) fun _ _ => ?_
      | exact (put_length _).le.trans h
      | exact (spoil_length _).le.trans h
      | (refine (add_length _).le.trans ?_; omega)

variable {d} in
theorem Pair.unique {st : State} {l d' l' : ℕ} (h : Pair d l st) (h' : Pair d' l' st) : d = d' ∧ l = l' := by
  obtain ⟨-, ⟨s, t, _, hs, ht, sd, p, -⟩, w⟩ := h
  obtain ⟨-, ⟨s', t', _, hs', ht', sd', p', -⟩, w'⟩ := h'
  rcases w with ⟨w, u⟩ | ⟨w, u⟩ <;> rcases w' with ⟨w', -⟩ | ⟨w', -⟩ <;> cases w.symm.trans w'
  · cases hs.symm.trans hs'; exact ⟨rfl, (u.2 _ _ _ hs ht' p').symm⟩
  · cases hs.symm.trans ht'; exact absurd (sd'.trans sd.symm) p'.1
  · cases ht.symm.trans hs'; exact absurd (sd.trans sd'.symm) p.1
  · cases ht.symm.trans ht'; exact ⟨(u.2 _ _ _ ht hs' p'.symm).symm, rfl⟩

variable {d k} in
theorem PairAt.unique {st : State} {d' k' : ℕ} (h : PairAt d k st) (h' : PairAt d' k' st) : d = d' ∧ k = k' := by
  obtain ⟨l, p, rfl⟩ := h
  obtain ⟨l', p', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := p.unique p'
  exact ⟨rfl, rfl⟩
/-- The tested session with a link is that pair. -/
theorem pair_of_link {st : State} {a l d' l' : ℕ} (h : Pair a l st) (y : Link st d' l')
    (t : st.tested = some d' ∨ st.tested = some l') : Pair d' l' st := by
  obtain ⟨f, ⟨s, u, _, hs, hu, sd, p, -⟩, w⟩ := h
  obtain ⟨s', u', _, hs', hu', sd', p', -⟩ := id y
  refine ⟨f, y, ?_⟩
  rcases w with ⟨w, m⟩ | ⟨w, m⟩ <;> rcases t with t | t <;> cases w.symm.trans t
  · cases m.2 _ _ _ hs' hu' p'; exact .inl ⟨w, m⟩
  · cases hs.symm.trans hu'; exact absurd (sd'.trans sd.symm) p'.1
  · cases hu.symm.trans hs'; exact absurd (sd.trans sd'.symm) p.1
  · cases m.2 _ _ _ hu' hs' p'.symm; exact .inr ⟨w, m⟩

theorem sum_pairs_le (x : Prop × State) :
    ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, Consensus.ind (x.1 ∧ PairAt d k x.2) ≤ Consensus.ind (Wins J x) := by
  by_cases e : ∃ d k, k < J ∧ x.1 ∧ PairAt d k x.2
  · obtain ⟨d, k, lt, h⟩ := e
    obtain ⟨l, p, q⟩ := id h.2
    rw [Consensus.ind_true (show Wins J x from ⟨h.1, fun d' l' y t => by
      obtain ⟨rfl, rfl⟩ := p.unique (pair_of_link p y t); exact q ▸ lt, p.1⟩)]
    refine (Finset.sum_le_sum (g := fun d' => if d' = d then 1 else 0) fun d' _ => ?_).trans ?_
    · refine (Finset.sum_le_sum (g := fun k' => if k' = k then if d' = d then 1 else 0 else 0) fun k' _ => ?_).trans ?_
      · by_cases z : x.1 ∧ PairAt d' k' x.2
        · rw [if_pos (z.2.unique h.2).2, if_pos (z.2.unique h.2).1]; exact Consensus.ind_le_one _
        · exact (ind_false z).le.trans zero_le
      · rw [Finset.sum_ite_eq']; split <;> simp
    · rw [Finset.sum_ite_eq']; split <;> simp
  · exact (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun k hk =>
      ind_false fun z => e ⟨d, k, Finset.mem_range.1 hk, z⟩).le.trans zero_le
theorem le_sum_pairs (x : Prop × State) (hn : x.2.sessions.length ≤ n) : Consensus.ind (Wins J x) ≤
    ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, Consensus.ind (x.1 ∧ PairAt d k x.2) + Consensus.ind (Broken x.2) := by
  by_cases e : Wins J x
  swap
  · exact (ind_false e).le.trans zero_le
  refine (Consensus.ind_le_one _).trans ?_
  by_cases y : Broken x.2
  · exact le_add_left (ind_true y).ge
  obtain ⟨d, l, h⟩ : ∃ d l, Pair d l x.2 := by
    obtain ⟨a, s, ta, ca, -⟩ := id e.2.2
    obtain ⟨c, hc⟩ : ∃ c, Matched x.2 a c := by_contra fun z => y (.inr ⟨a, ca, z⟩)
    rcases hc.1 with z | z
    exacts [⟨a, c, e.2.2, z, .inl ⟨ta, hc⟩⟩, ⟨c, a, e.2.2, z, .inr ⟨ta, hc⟩⟩]
  obtain ⟨s, t, en, hs, -⟩ := id h.2.1
  refine le_add_right ?_
  rw [← ind_true (⟨e.1, l, h, rfl⟩ : x.1 ∧ PairAt d (rank x.2 d l) x.2)]
  refine le_trans (Finset.single_le_sum (f := fun k => Consensus.ind (x.1 ∧ PairAt d k x.2)) (fun _ _ => zero_le)
    (Finset.mem_range.2 (e.2.1 d l h.2.1 (h.2.2.imp (·.1) (·.1))))) ?_
  exact Finset.single_le_sum (f := fun d => ∑ k ∈ Finset.range J, Consensus.ind (x.1 ∧ PairAt d k x.2)) (fun _ _ => zero_le)
    (Finset.mem_range.2 ((lt_of_get hs).trans_le hn))

theorem sum_tsum {β ι : Type} (μ : PMF β) (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    ∑ i ∈ s, ∑' r, μ r * f i r = ∑' r, μ r * ∑ i ∈ s, f i r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, ih, mul_add, ENNReal.tsum_add]
theorem unif_le {β : Type} [Fintype β] [Nonempty β] {f : β → ℝ≥0∞} {g : β → ℝ} (hf : ∀ x, f x ≠ ⊤)
    (h : ∀ x, (f x).toReal ≤ g x) : (∑' x, unif β x * f x).toReal ≤ (∑ x, g x) / Fintype.card β := by
  simp only [tsum_fintype, unif_apply]
  rw [ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (by simp) (hf r), Finset.sum_div]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  gcongr; exact h _

theorem sum_first : ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, first G n m N A b d k =
    ∑' r, unif Key r * ex ((run G n m (fk b r) A).serve (store G.toSuite N) ([], [])) fun x =>
      ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, Consensus.ind (x.1.1 ∧ PairAt d k x.1.2) := by
  simp only [first, inGame, ex_sum, sum_tsum]

theorem split_pairs : |wins G n m N J b A - ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, (first G n m N A b d k).toReal| ≤
    (inGame G n m N A b fun x => Broken x.2).toReal := by
  have e : wins G n m N J b A = (inGame G n m N A b (Wins J)).toReal := by
    simp only [wins, chance_eq, close, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, ex_draw, ex_bind, ex_ret]
    rfl
  have f : ∀ d k, first G n m N A b d k ≠ ⊤ := fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (inGame_le ..)
  have lo : ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, first G n m N A b d k ≤
      inGame G n m N A b (Wins J) := by
    rw [sum_first]
    exact ENNReal.tsum_le_tsum fun r => by gcongr; exact ex_mono _ fun x => sum_pairs_le n J x.1
  simp only [e, ← ENNReal.toReal_sum fun l _ => f _ l]
  rw [← ENNReal.toReal_sum fun d _ => ENNReal.sum_ne_top.2 fun l _ => f d l]
  refine abs_le_of (inGame_le ..) (lo.trans (inGame_le ..)) (inGame_le ..) ?_ (lo.trans le_self_add)
  rw [sum_first, inGame, inGame, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add, ← ex_add]
  gcongr
  exact ex_le_of_leaves (leaves_serve_fst (leaves_serve (answer_few G n m _ _ _) A start (Nat.zero_le _)) _ _)
    fun x hx => le_sum_pairs n J x.1 hx

theorem secrecy : Secrecy := fun G N n m J γ A sp => by
  unfold secrecyBound
  have au : ∀ f, (ex ((run G n m f A).serve (store G.toSuite N) ([], [])) fun x => Consensus.ind (Broken x.1.2)).toReal ≤
      authBound G n m N γ f A := fun f => by
    have := authentication G N n m γ f A sp
    rwa [chance_map, close, map_eq, ex_bind] at this
  have b1 : (inGame G n m N A true fun x => Broken x.2).toReal ≤ authBound G n m N γ none A := by
    simp only [inGame, fk, if_true, tsum_const]; exact au none
  have b2 : (inGame G n m N A false fun x => Broken x.2).toReal ≤
      (∑ r : Key, authBound G n m N γ (some r) A) / Fintype.card Key :=
    unif_le (fun _ => ex_ind_ne_top _ _) fun r => au (some r)
  have s1 := abs_le.1 ((split_pairs G n m N A true J).trans b1)
  have s2 := abs_le.1 ((split_pairs G n m N A false J).trans b2)
  have s3 : |∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, (first G n m N A true d k).toReal -
      ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, (first G n m N A false d k).toReal| ≤
      ∑ d ∈ Finset.range n, ∑ k ∈ Finset.range J, ∑ b : Bool,
        (G.failure + |G.cpa (toCpa G n m N A b d k)| + |prfOf G.kdf (toPrf G n m N A b d k)|) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => pair_le G n m N A d k)
  have s3 := abs_le.1 s3
  rw [abs_le]; constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

end Channels
