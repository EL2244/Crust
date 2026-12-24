import MoulinHelped.Adaptive.OnBytes.Proof.RingPlan
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.On
/-! # The secrets of one pair of hosts, drawn anew -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg.Guess
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (indB)
open Common.Hop.Key (avg_redraw avg_mono avg_const avg_add)
open scoped ENNReal
variable {G : Setup} (p : Party G × Party G) {r : ℕ}

def Of (c : Capsule G) : Bool := decide ((c.sender, c.host) = p)
def keyNo (κ : Fin r → MoulinMajority.Coins) (j : ℕ) : Bytes := if h : j < r then List.ofFn (κ ⟨j, h⟩) else []
def fill (κ : Fin r → MoulinMajority.Coins) (j : ℕ) (c : Capsule G) : Capsule G := if Of p c then { c with key := keyNo κ j } else c
def rek (κ : Fin r → MoulinMajority.Coins) (M : List (Capsule G)) : List (Capsule G) := M.mapIdx fun n c => fill p κ ((M.take n).countP (Of p)) c
variable {p} {κ : Fin r → MoulinMajority.Coins} {M : List (Capsule G)} {c : Capsule G} {j n n' : ℕ}
@[simp] theorem fill_sender : (fill p κ j c).sender = c.sender := by unfold fill; split <;> rfl
@[simp] theorem fill_host : (fill p κ j c).host = c.host := by unfold fill; split <;> rfl
@[simp] theorem fill_ct : (fill p κ j c).ct = c.ct := by unfold fill; split <;> rfl
@[simp] theorem fill_coins : (fill p κ j c).coins = c.coins := by unfold fill; split <;> rfl
theorem fill_other (h : Of p c = false) : fill p κ j c = c := by simp [fill, h]
theorem rek_get : (rek p κ M)[n]? = M[n]?.map (fill p κ ((M.take n).countP (Of p))) := by simp [rek, List.getElem?_mapIdx]
@[simp] theorem rek_length : (rek p κ M).length = M.length := by simp [rek]
theorem rek_map {β : Type} (f : Capsule G → β) (h : ∀ j c, f (fill p κ j c) = f c) : (rek p κ M).map f = M.map f := by
  refine List.ext_getElem? fun n => ?_
  simp only [List.getElem?_map, rek_get, Option.map_map]; congr 1; funext c; exact h _ c
theorem rek_countP (f : Capsule G → Bool) (h : ∀ j c, f (fill p κ j c) = f c) : (rek p κ M).countP f = M.countP f := by
  have := congrArg (List.countP id) (rek_map (p := p) (κ := κ) (M := M) f h)
  simpa [List.countP_map] using this
theorem rek_findIdx (f : Capsule G → Bool) (h : ∀ j c, f (fill p κ j c) = f c) : (rek p κ M).findIdx? f = M.findIdx? f := by
  have := congrArg (List.findIdx? id) (rek_map (p := p) (κ := κ) (M := M) f h)
  simpa [List.findIdx?_map] using this
theorem rek_concat : rek p κ (M ++ [c]) = rek p κ M ++ [fill p κ (M.countP (Of p)) c] := by
  refine List.ext_getElem? fun n => ?_
  rcases lt_trichotomy n M.length with h | rfl | h
  · rw [rek_get, List.getElem?_append_left h, List.getElem?_append_left (by simpa using h), rek_get, List.take_append_of_le_length h.le]
  · rw [rek_get]; simp
  · rw [rek_get, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
theorem count_lt (h : M[n]? = some c) (o : Of p c) (l : n < n') : (M.take n).countP (Of p) < (M.take n').countP (Of p) := by
  have a : (M.take (n + 1)).countP (Of p) = (M.take n).countP (Of p) + 1 := by rw [List.take_add_one, h]; simp [List.countP_append, o]
  have b : (M.take (n + 1)).countP (Of p) ≤ (M.take n').countP (Of p) := (List.take_sublist_take_left (by omega)).countP_le
  omega
theorem count_lt_all (h : M[n]? = some c) (o : Of p c) : (M.take n).countP (Of p) < M.countP (Of p) := by
  have := count_lt h o (n' := M.length) (List.getElem?_eq_some_iff.1 h).1
  rwa [List.take_length] at this
theorem keyNo_update {i : Fin r} (h : j ≠ i) (x : MoulinMajority.Coins) : keyNo (update κ i x) j = keyNo κ j := by
  unfold keyNo; split_ifs with u
  · rw [update_of_ne fun e => h (by rw [← e])]
  · rfl
theorem rek_update {i : Fin r} (h : M.countP (Of p) ≤ i) (x : MoulinMajority.Coins) : rek p (update κ i x) M = rek p κ M := by
  refine List.ext_getElem? fun n => ?_
  rw [rek_get, rek_get]
  cases e : M[n]? with
  | none => rfl
  | some c =>
    simp only [Option.map_some, fill]; split_ifs with o
    · rw [keyNo_update (by have := count_lt_all e o; omega)]
    · rfl
/-- The secret at number n. -/
def keyAt (p : Party G × Party G) (κ : Fin r → MoulinMajority.Coins) (M : List (Capsule G)) (n : ℕ) : Bytes := (rek p κ M)[n]?.elim [] (·.key)
theorem card_coins : (Fintype.card MoulinMajority.Coins : ℝ≥0∞) = 2 ^ 256 := by
  simp only [MoulinMajority.Coins, Fintype.card_fun, Fintype.card_fin]; norm_num
theorem redraw (i : Fin r) (F : (Fin r → MoulinMajority.Coins) → ℝ≥0∞) : avg (unif (Fin r → MoulinMajority.Coins)) F =
    avg (unif MoulinMajority.Coins) fun x => avg (unif (Fin r → MoulinMajority.Coins)) fun κ => F (update κ i x) := by convert avg_redraw i F
theorem unif_two {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by
    rw [PMF.map_apply]; simp [show ∀ b, x ≠ (a, b) from fun b h => ha (by simp [h])]]
  rw [PMF.map_apply, tsum_eq_single x.2 fun b hb => by rw [if_neg fun h => hb (congrArg Prod.snd h).symm]]
  simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
/-- A value that does not read the secret at n meets it with chance 2^-256. -/
theorem hit (h : M[n]? = some c) (o : Of p c) (hr : M.countP (Of p) ≤ r) (e : Bytes ⊕ ℕ) (ne : e ≠ .inr n) :
    avg (unif (Fin r → MoulinMajority.Coins)) (fun κ => indB (decide (e.elim id (keyAt p κ M) = keyAt p κ M n))) ≤ 1 / 2 ^ 256 := by
  have lt : (M.take n).countP (Of p) < r := (count_lt_all h o).trans_le hr
  rw [redraw ⟨_, lt⟩, Hop.Key.avg_comm]
  refine (avg_mono _ fun κ => ?_).trans_eq (avg_const ..)
  have a (x : MoulinMajority.Coins) : keyAt p (update κ ⟨_, lt⟩ x) M n = List.ofFn x := by
    simp [keyAt, rek_get, h, fill, o, keyNo, lt]
  have b (x : MoulinMajority.Coins) : e.elim id (keyAt p (update κ ⟨_, lt⟩ x) M) = e.elim id (keyAt p κ M) := by
    rcases e with y | m
    · rfl
    · have ne' : m ≠ n := fun u => ne (by rw [u])
      simp only [Sum.elim_inr, keyAt, rek_get]
      cases u : M[m]? with
      | none => rfl
      | some d =>
        simp only [Option.map_some, fill]; split_ifs with o'
        · rw [keyNo_update]
          rcases lt_or_gt_of_ne ne' with l | l
          exacts [(count_lt u o' l).ne, (count_lt h o l).ne']
        · rfl
  simp only [a, b]
  generalize e.elim id (keyAt p κ M) = y
  unfold avg; beta_reduce
  by_cases u : ∃ x : MoulinMajority.Coins, y = List.ofFn x
  · obtain ⟨x, rfl⟩ := u
    rw [tsum_eq_single x fun x' ne => by rw [decide_eq_false fun e => ne (List.ofFn_injective e).symm]; exact mul_zero _,
      decide_eq_true rfl, PMF.uniformOfFintype_apply, card_coins, one_div]
    exact (mul_one _).le
  · exact (ENNReal.tsum_eq_zero.2 fun x => by rw [decide_eq_false (not_exists.1 u x)]; exact mul_zero _).trans_le zero_le
theorem ind_le {E : Prop} [Decidable E] {a : ℝ≥0∞} (h : E → 1 ≤ a) : indB (decide E) ≤ a := by
  unfold indB; split_ifs with u
  exacts [h (by simpa using u), zero_le]
/-- The two events for one read and one of the two ciphertexts in its input. -/
def Meets (p : Party G × Party G) (κ : Fin r → MoulinMajority.Coins) (M : List (Capsule G)) (e : Bytes ⊕ ℕ) (t : Bytes) : Prop :=
  ∃ n c, M[n]? = some c ∧ Of p c ∧ c.ct = t ∧ e ≠ .inr n ∧ e.elim id (keyAt p κ M) = keyAt p κ M n
def Twins (p : Party G × Party G) (κ : Fin r → MoulinMajority.Coins) (M : List (Capsule G)) (e : Bytes ⊕ ℕ) (t : Bytes) : Prop :=
  ∃ n c n' c', e = .inr n ∧ M[n]? = some c ∧ Of p c ∧ M[n']? = some c' ∧ c'.ct = t ∧ n' ≠ n ∧ keyAt p κ M n' = keyAt p κ M n
theorem one_place (s : (M.map (·.ct)).Nodup) {c' : Capsule G} (h : M[n]? = some c) (h' : M[n']? = some c') (e : c.ct = c'.ct) : n = n' := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  exact (List.Nodup.getElem_inj_iff s (i := n) (j := n') (hi := by simpa using l) (hj := by simpa using l')).1 (by simpa using e)
theorem meets_le (s : (M.map (·.ct)).Nodup) (hr : M.countP (Of p) ≤ r) (e t) :
    avg (unif (Fin r → MoulinMajority.Coins)) (fun κ => indB (decide (Meets p κ M e t))) ≤ 1 / 2 ^ 256 := by
  by_cases u : ∃ n c, M[n]? = some c ∧ Of p c ∧ c.ct = t ∧ e ≠ .inr n
  · obtain ⟨n, c, h, o, ct, ne⟩ := u
    refine (avg_mono _ fun κ => ind_le fun ⟨n', c', h', _, ct', _, q⟩ => ?_).trans (hit h o hr e ne)
    obtain rfl := one_place s h h' (ct.trans ct'.symm)
    simp [indB, q]
  · exact ((avg_mono _ fun κ => ind_le fun ⟨n, c, h, o, ct, ne, _⟩ => (u ⟨n, c, h, o, ct, ne⟩).elim).trans_eq (avg_const _ 0)).trans zero_le
theorem twins_le (s : (M.map (·.ct)).Nodup) (hr : M.countP (Of p) ≤ r) (e t) :
    avg (unif (Fin r → MoulinMajority.Coins)) (fun κ => indB (decide (Twins p κ M e t))) ≤ 1 / 2 ^ 256 := by
  by_cases u : ∃ n c n' c', e = .inr n ∧ M[n]? = some c ∧ Of p c ∧ M[n']? = some c' ∧ c'.ct = t ∧ n' ≠ n
  · obtain ⟨n, c, n', c', rfl, h, o, h', ct, ne⟩ := u
    refine (avg_mono _ fun κ => ind_le fun ⟨m, d, m', d', e, _, _, g', ct', _, q⟩ => ?_).trans (hit h o hr (.inr n') (by simpa using ne))
    obtain rfl := Sum.inr.inj e
    obtain rfl := one_place s h' g' (ct.trans ct'.symm)
    simp [indB, q]
  · exact ((avg_mono _ fun κ => ind_le fun ⟨n, c, n', c', e, h, o, h', ct, ne, _⟩ => (u ⟨n, c, n', c', e, h, o, h', ct, ne⟩).elim).trans_eq
      (avg_const _ 0)).trans zero_le
/-- One read meets a secret of the pair. -/
def Reads (p : Party G × Party G) (κ : Fin r → MoulinMajority.Coins) (M : List (Capsule G)) (x : PairPoint) : Prop :=
  ∃ t ∈ tails x.2, Meets p κ M x.1 t ∨ Twins p κ M x.1 t
theorem reads_le (s : (M.map (·.ct)).Nodup) (hr : M.countP (Of p) ≤ r) (x : PairPoint) :
    avg (unif (Fin r → MoulinMajority.Coins)) (fun κ => indB (decide (Reads p κ M x))) ≤ 4 / 2 ^ 256 := by
  let a := x.2.rtake 1568; let b := (x.2.rdrop 1571).rtake 1568
  refine (avg_mono _ (F' := fun κ => (indB (decide (Meets p κ M x.1 a)) + indB (decide (Twins p κ M x.1 a))) +
    (indB (decide (Meets p κ M x.1 b)) + indB (decide (Twins p κ M x.1 b)))) fun κ => ind_le fun ⟨t, m, q⟩ => ?one).trans ?two
  case one =>
    have m' : t = a ∨ t = b := (List.mem_cons.1 m).imp id List.mem_singleton.1
    clear_value a b
    rcases m' with rfl | rfl <;> rcases q with q | q
    · exact le_add_right (le_add_right (by rw [decide_eq_true q]; exact le_rfl))
    · exact le_add_right (le_add_left (by rw [decide_eq_true q]; exact le_rfl))
    · exact le_add_left (le_add_right (by rw [decide_eq_true q]; exact le_rfl))
    · exact le_add_left (le_add_left (by rw [decide_eq_true q]; exact le_rfl))
  case two =>
    rw [avg_add, avg_add, avg_add]
    refine (add_le_add (add_le_add (meets_le s hr ..) (twins_le s hr ..)) (add_le_add (meets_le s hr ..) (twins_le s hr ..))).trans_eq ?_
    simp only [← ENNReal.add_div]; norm_num
theorem any_le (s : (M.map (·.ct)).Nodup) (hr : M.countP (Of p) ≤ r) (l : List PairPoint) :
    avg (unif (Fin r → MoulinMajority.Coins)) (fun κ => indB (decide (∃ x ∈ l, Reads p κ M x))) ≤ 4 * l.length / 2 ^ 256 := by
  induction l with
  | nil => simp [indB, avg]
  | cons x l ih =>
    refine (avg_mono _ (F' := fun κ => indB (decide (Reads p κ M x)) + indB (decide (∃ x ∈ l, Reads p κ M x)))
      fun κ => ind_le fun ⟨y, m, q⟩ => ?one).trans ?two
    case one =>
      rcases List.mem_cons.1 m with rfl | m
      · exact le_add_right (by simp [indB, q])
      · exact le_add_left (by rw [decide_eq_true ⟨y, m, q⟩]; exact le_rfl)
    case two =>
      rw [avg_add]
      refine (add_le_add (reads_le s hr x) ih).trans_eq ?_
      rw [← ENNReal.add_div, List.length_cons]; push_cast; ring_nf
/-- The ring with the secrets of the pair drawn anew. -/
def ringAt (p : Party G × Party G) (κ : Fin r → MoulinMajority.Coins) (s : Ring G) : Ring G := { s with made := rek p κ s.made }
theorem met_reads {s : Ring G} {l : List PairPoint} (h : ∃ n, (∃ c ∈ (ringAt p κ s).made[n]?, (c.sender, c.host) = p) ∧ (ringAt p κ s).Met l n) :
    ∃ x ∈ l, Reads p κ s.made x := by
  obtain ⟨n, ⟨c₀, h₀, o⟩, c, h, x, m, t, q⟩ := h
  obtain rfl : c₀ = c := Option.some.inj ((Option.mem_def.1 h₀).symm.trans h)
  have kn : keyAt p κ s.made n = c₀.key := by unfold keyAt; rw [show (rek p κ s.made)[n]? = some c₀ from h]; rfl
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 (rek_get.symm.trans h)
  have od : Of p d := by simpa [Of] using o
  split_ifs at q with e
  · obtain ⟨n', ne, c', h', t', q⟩ := q
    have kn' : keyAt p κ s.made n' = c'.key := by unfold keyAt; rw [show (rek p κ s.made)[n']? = some c' from h']; rfl
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 (rek_get.symm.trans h')
    exact ⟨x, m, d'.ct, by simpa using t', .inr ⟨n, d, n', d', e, hd, od, hd', rfl, ne, by rw [kn, kn', q]⟩⟩
  · exact ⟨x, m, d.ct, by simpa using t, .inl ⟨n, d, hd, od, rfl, e, by rw [kn]; exact q⟩⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Rg.Guess
