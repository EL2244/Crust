import Freshet.Proof.Late.UnsetsAhead
import Freshet.Proof.Late.Binding
/-! # The guessed slot leaves its point to the hash

At the binding of the guessed slot the salt is fresh, so the point is new except with a small chance. Then a fresh value set
there and the answer of `H` there have one distribution. A win whose point belongs to that slot alone is a win at a point that no
other slot set. -/
noncomputable section
namespace Freshet.Core.Late.Unsetting
open Common Common.Ladder ShortLived ShortLived.Steps ShortLived.Plan Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type}

/-- The digest and the high part to which each slot is bound. -/
def pointOf (sl : ℕ → Option Held) (k : ℕ) : Option (Bytes × Vec 6 (ZMod 16)) := (sl k).bind (·.bound)
theorem pointOf_update (sl : ℕ → Option Held) (k : ℕ) (e : Held) :
    pointOf (update sl k (some e)) = update (pointOf sl) k e.bound := by
  funext j
  by_cases c : j = k
  · subst c; simp [pointOf]
  · simp [pointOf, c]
theorem pointOf_same {sl : ℕ → Option Held} {k : ℕ} {e : Held} (h : e.bound = pointOf sl k) :
    pointOf (update sl k (some e)) = pointOf sl := by rw [pointOf_update, h, update_eq_self]
/-- The slots below the cap that are not bound. -/
def unbound (S : Signer) (pt : ℕ → Option (Bytes × Vec 6 (ZMod 16))) : ℕ := #{k ∈ range S.cap | pt k = none}
theorem unbound_update {pt : ℕ → Option (Bytes × Vec 6 (ZMod 16))} {k : ℕ} (hk : k < S.cap) (h : pt k = none) (b) :
    unbound S pt = unbound S (update pt k (some b)) + 1 := by
  have : ({i ∈ range S.cap | update pt k (some b) i = none} : Finset ℕ) = ({i ∈ range S.cap | pt i = none} : Finset ℕ).erase k := by
    ext i; by_cases c : i = k
    · subst c; simp
    · simp [c]
  unfold unbound
  rw [this, card_erase_add_one (by simp [hk, h])]
theorem room {U U' : Tb} {a a' j N : ℕ} (h : Tab.size U + a ≤ N) (g : Tab.size U' ≤ Tab.size U + j) (l : j + a' ≤ a) :
    Tab.size U' + a' ≤ N :=
  (add_le_add g le_rfl).trans (by rw [add_assoc, ← Nat.cast_add]; exact (add_le_add le_rfl (Nat.cast_le.2 l)).trans h)

/-- The two runs have one key, the same slots and one laid table. Each point that the right run set belongs to a slot other
than `n`, and the laid table leaves room under `N` for `m` calls and the bindings to come. -/
structure Near (S : Signer) (n N m : ℕ) (st : Sim) (T : Tb) (st' : Sim) (T' : Tb) : Prop where
  key : st.t = st'.t
  slots : st.slots = st'.slots
  laid : atop st.table T = atop st'.table T'
  low : ∀ k, st.slots k ≠ none → k < S.cap
  owned : ∀ x, st'.table x ≠ none → ∃ k b, k ≠ n ∧ pointOf st.slots k = some b ∧ x = b.1 ++ w1Encode b.2
  size : Tab.size (atop st.table T) + (m + 3 * unbound S (pointOf st.slots) : ℕ) ≤ N
theorem low_update {sl : ℕ → Option Held} (h : ∀ k, sl k ≠ none → k < S.cap) {k : ℕ} (hk : k < S.cap) (e) (j : ℕ)
    (hj : update sl k e j ≠ none) : j < S.cap := by
  by_cases c : j = k
  · exact c ▸ hk
  · exact h j (by rwa [update_of_ne c] at hj)
/-- A step that changes a slot but not its binding. -/
theorem Near.touch {n N m : ℕ} {st st' : Sim} {T T' : Tb} (h : Near S n N m st T st' T') {k : ℕ} (hk : k < S.cap) {e : Held}
    (he : e.bound = pointOf st.slots k) : Near S n N m { st with slots := update st.slots k (some e) } T
      { st' with slots := update st'.slots k (some e) } T' :=
  ⟨h.key, by rw [h.slots], h.laid, low_update h.low hk _, by rw [pointOf_same he]; exact h.owned,
    by rw [pointOf_same he]; exact h.size⟩
theorem owned_update {n k : ℕ} {pt : ℕ → Option (Bytes × Vec 6 (ZMod 16))} (h : pt k = none) (b') {x : Bytes}
    (o : ∃ j b, j ≠ n ∧ pt j = some b ∧ x = b.1 ++ w1Encode b.2) :
    ∃ j b, j ≠ n ∧ update pt k b' j = some b ∧ x = b.1 ++ w1Encode b.2 := by
  obtain ⟨j, b, h1, h2, h3⟩ := o
  exact ⟨j, b, h1, by rwa [update_of_ne fun c => by rw [c, h] at h2; cases h2], h3⟩

/-- A fresh value on the left is the answer of the hash on the right, at a point that the laid table lacks. -/
theorem rc_leave {tb tb' : Bytes → Option Out} {T T' : Tb} (h : atop tb T = atop tb' T') {x : Bytes} (hx : atop tb T x = none) :
    RC (fun r r' => atop (update tb x (some r.1)) r.2 = atop tb' r'.2 ∧ r.2 = T) (sample (unif Out)) (look tb' x) T T' := by
  obtain ⟨h1, h2⟩ := over_eq_none.1 (h ▸ hx)
  rw [look, h1, Option.elim_none]
  refine rc_mono (rc_sample_call x T T') fun r r' ⟨e, c⟩ => ⟨?_, e⟩
  rcases c with ⟨-, -, c⟩ | c
  · rw [e, c, over_set, over_read h1, h]
  · exact absurd h2 c.1

/-- The chance that the point of slot `n` is not new, which is due until the slot is bound. -/
def due (n N : ℕ) (st : Sim) : ℝ≥0∞ := if pointOf st.slots n = none then (N : ℝ≥0∞) / 2 ^ 384 + 2 * (N / 2 ^ 512) else 0
theorem due_same {n N : ℕ} {s st : Sim} (e : pointOf s.slots n = pointOf st.slots n) : due n N s ≤ due n N st := by
  rw [due, due, e]
/-- Equal replies, near states, and no more due than `Φ`. -/
def Next (S : Signer) (n N m : ℕ) (Φ : ℝ≥0∞) {β : Type} (r r' : (β × Sim) × Tb) : Prop :=
  False ∨ (r.1.1 = r'.1.1 ∧ Near S n N m r.1.2 r.2 r'.1.2 r'.2 ∧ due n N r.1.2 ≤ Φ)
theorem size_bind {pk : PK} {msg : Bytes} {U U' : Tb} {r : Salt × Bytes}
    (h : (r, U') ∈ (lawWith roH (salted call pk msg) U).support) (x : Bytes) (v : Out) :
    Tab.size (update U' x (some v) : Tb) ≤ Tab.size U + (3 : ℕ) := by
  have one := Tab.size_update_le U' x v
  rw [Sets.upd] at one
  refine one.trans ((add_le_add (size_run (calls_salted pk msg) h) le_rfl).trans ?_)
  rw [add_assoc]; exact add_le_add le_rfl (by norm_cast)

section Steps
variable (a : Rho × Mat) (p : Fixed) {n N m : ℕ} {st st' : Sim} {T T' : Tb} (h : Near S n N m st T st' T')
include h
theorem near_idle {β : Type} (b : β) : RC (Next S n N m (due n N st)) (pure (b, st)) (pure (b, st')) T T' :=
  rc_pure (.inr ⟨rfl, h, le_rfl⟩)
theorem near_hash (l : 1 ≤ m) (x : Bytes) : RC (Next S n N (m - 1) (due n N st))
    (simStep S a p (some n) (.hash x) st) (simStep S a p (some n) (.hash x) st') T T' := by
  have c := rc_over h.laid (call x)
  rw [via_look_call, via_look_call] at c
  refine rc_map (rc_mono c fun r r' ⟨e1, e2, e3⟩ => .inr ⟨e1, ⟨h.key, h.slots, e2, h.low, h.owned, ?_⟩, le_rfl⟩)
  exact room h.size (size_run (Sets.calls_call x) e3) (by dsimp only; omega)
theorem near_key (r o) : RC (Next S n N m (due n N st))
    (simStep S a p (some n) (.key r o) st) (simStep S a p (some n) (.key r o) st') T T' := by
  simp only [simStep, ← h.key]
  rcases ht : st.t with _ | t
  · exact rc_pure (.inr ⟨rfl, ⟨rfl, h.slots, h.laid, h.low, h.owned, h.size⟩, due_same rfl⟩)
  · exact near_idle h _
theorem near_show (k r) : RC (Next S n N m (due n N st))
    (simStep S a p (some n) (.show k r) st) (simStep S a p (some n) (.show k r) st') T T' := by
  simp only [simStep, ← h.key, ← h.slots]
  split
  swap
  · exact near_idle h _
  rename_i t ht hs
  split
  swap
  · exact near_idle h _
  rename_i hk
  have fill : ∀ z, Near S n N m { st with slots := update st.slots k (some ⟨z, none, false⟩) } T
      { st' with slots := update st'.slots k (some ⟨z, none, false⟩) } T' ∧
      due n N { st with slots := update st.slots k (some ⟨z, none, false⟩) } ≤ due n N st := fun z =>
    have e : (⟨z, none, false⟩ : Held).bound = pointOf st.slots k := by rw [pointOf, hs]; rfl
    ⟨h.touch hk e, due_same (congrFun (pointOf_same e) n)⟩
  rw [← h.key, ← h.slots] at fill
  split
  · exact rc_bind (rc_sample _ T T') fun r r' ⟨e1, e2, e3⟩ => rc_pure (.inr ⟨by rw [e1], by rw [e2, e3]; exact fill _⟩)
  · exact rc_pure (.inr ⟨rfl, fill _⟩)
theorem near_answer (k) : RC (Next S n N m (due n N st))
    (simStep S a p (some n) (.answer k) st) (simStep S a p (some n) (.answer k) st') T T' := by
  simp only [simStep, ← h.key, ← h.slots]
  split
  swap
  · exact near_idle h _
  rename_i z b c hs
  split
  swap
  · exact near_idle h _
  have e : (⟨z, some b, true⟩ : Held).bound = pointOf st.slots k := by rw [pointOf, hs]; rfl
  have fill := h.touch (h.low k (by rw [hs]; nofun)) e
  rw [← h.key, ← h.slots] at fill
  exact rc_pure (.inr ⟨rfl, fill, due_same (congrFun (pointOf_same e) n)⟩)
/-- The binding of another slot sets the same point to the same value on both sides. -/
theorem near_other {k : ℕ} (c : k ≠ n) (msg w1) {t : Vec 6 Fq} {z b} (hs : st.slots k = some ⟨z, none, b⟩) (v : Out) :
    RC (Next S n N m (due n N st)) (setting a k msg w1 st t z b v) (setting a k msg w1 st' t z b v) T T' := by
  have hk := h.low k (by rw [hs]; nofun)
  have free : pointOf st.slots k = none := by rw [pointOf, hs]; rfl
  rw [setting, setting, salted_seq, salted_seq, ← via_salted (look st.table), ← via_salted (look st'.table)]
  refine rc_bind (rc_over h.laid (salted call (PK.of a t) msg)) fun r r' ⟨e1, e2, e3⟩ => ?_
  rw [← e1]
  refine rc_pure (.inr ⟨rfl, ⟨h.key, by rw [h.slots], by rw [over_set, over_set, e2], low_update h.low hk _, ?_, ?_⟩, ?_⟩)
  · rw [pointOf_update]
    intro x hx
    by_cases e : x = r.1.2 ++ w1Encode w1
    · exact ⟨k, _, c, update_self .., e⟩
    · exact owned_update free _ (h.owned x (by dsimp only at hx; rwa [update_of_ne e] at hx))
  · rw [pointOf_update, over_set]
    exact room h.size (size_bind e3 _ _) (by rw [unbound_update hk free (r.1.2, w1)]; dsimp only; omega)
  · exact due_same (by rw [pointOf_update, update_of_ne c.symm])
/-- The binding of slot `n` sets a fresh value on the left and reads the hash on the right. -/
theorem near_guess (msg w1) {t z b} (ht : st.t = some t) (hs : st.slots n = some ⟨z, none, b⟩) :
    RCe (Next S n N m 0) (due n N st) (freshStep a n p (.bind n msg w1) st) (simStep S a p (some n) (.bind n msg w1) st') T T' := by
  have hk := h.low n (by rw [hs]; nofun)
  have free : pointOf st.slots n = none := by rw [pointOf, hs]; rfl
  have two : Tab.size (atop st.table T) + 2 ≤ N :=
    room (a' := 2) (j := 0) h.size (by simp) (by rw [unbound_update hk free ([], 0)]; omega)
  simp only [freshStep, simStep, ← h.key, ← h.slots, ht, hs, if_true]
  rw [salted_seq, salted_seq, due, if_pos free, ← add_zero (_ + 2 * _)]
  refine rce_bind (rce_salted h.laid (PK.of a t.1) msg w1 two) fun r r' ⟨e1, e2, e3, e4⟩ => ?_
  rw [← e1, bind_map_left]
  refine rc_bind (rc_leave e2 e4.1) fun u u' ⟨g1, g2⟩ => rc_pure (.inr ⟨rfl, ⟨rfl, rfl, g1, low_update h.low hk _, ?_, ?_⟩, ?_⟩)
  · rw [pointOf_update]
    exact fun x hx => owned_update free _ (h.owned x hx)
  · rw [pointOf_update, g2, over_set]
    exact room h.size (size_bind e3 _ _) (by rw [unbound_update hk free (r.1.2, w1)]; dsimp only; omega)
  · rw [due, pointOf_update, update_self, if_neg (Option.some_ne_none _)]
theorem near_step (x : Move S.X S.Off) (l : x.isHash.toNat ≤ m) : ∃ ε Φ, ε + Φ ≤ due n N st ∧
    RCe (Next S n N (m - x.isHash.toNat) Φ) ε (freshStep a n p x st) (simStep S a p (some n) x st') T T' := by
  cases x with
  | hash x => exact ⟨0, _, (zero_add _).le, near_hash a p h l x⟩
  | key r o => exact ⟨0, _, (zero_add _).le, near_key a p h r o⟩
  | «show» k r => exact ⟨0, _, (zero_add _).le, near_show a p h k r⟩
  | answer k => exact ⟨0, _, (zero_add _).le, near_answer a p h k⟩
  | bind k msg w1 =>
    by_cases f : ∃ t z b, st.t = some t ∧ st.slots k = some ⟨z, none, b⟩
    · obtain ⟨t, z, b, ht, hs⟩ := f
      by_cases c : k = n
      · subst c
        exact ⟨_, 0, (add_zero _).le, near_guess a p h msg w1 ht hs⟩
      · have g : some n ≠ some k := fun e => c (Option.some.inj e).symm
        refine ⟨0, _, (zero_add _).le, ?_⟩
        rw [freshStep, if_neg c, simStep_bind a p g msg w1 ht hs, simStep_bind a p g msg w1 (h.key ▸ ht) (h.slots ▸ hs)]
        exact near_other a h c msg w1 hs _
    · refine ⟨0, _, (zero_add _).le, ?_⟩
      rw [simStep_refused a p _ k msg w1 (st := st') (by rwa [← h.key, ← h.slots])]
      simp only [freshStep, simStep_refused a p _ k msg w1 f]
      split
      · split
        · exact absurd ⟨_, _, _, ‹_›, ‹_›⟩ f
        · exact near_idle h _
      · exact near_idle h _
end Steps

/-- At the end, a point that belongs to slot `n` alone was not set on the right. -/
theorem near_last (a : Rho × Mat) {n N m : ℕ} (out : Bytes × Salt × Sig) {st st' : Sim} {T T' : Tb}
    (h : Near S n N m st T st' T') : oddsAt (passes a (Only n) out st) T ≤ oddsAt (passes a Unset out st') T' := by
  simp only [passes, ← h.key]
  rcases st.t with _ | t
  · simp [oddsAt, ind_neg]
  refine (oddsAt_of_rce (ε := 0) ?_).trans_eq (add_zero _)
  have c := rc_over h.laid (accepts call 55 (PK.of a t.1) (formatted out.2.1 out.1) out.2.2)
  rw [Sets.via_accepts, Sets.via_accepts] at c
  refine rc_bind c fun r r' ⟨e1, e2, _⟩ => ?_
  have c' := rc_over e2 (recompute call (PK.of a t.1) (formatted out.2.1 out.1) out.2.2)
  rw [Sets.via_recompute, Sets.via_recompute] at c'
  refine rc_bind c' fun u u' ⟨g1, _⟩ => rc_pure fun ⟨ok, only⟩ => ⟨e1 ▸ ok, ?_⟩
  rw [← g1]
  by_contra set
  obtain ⟨k, b, ne, hb, e⟩ := h.owned _ set
  obtain ⟨⟨z, _, d⟩, hs, rfl⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨x1, x2⟩ := commitment_inj e
  exact ne (only.2 k z d (hs.trans (by rw [show (u.1.1, u.1.2.1) = b from Prod.ext x1 x2])))

theorem calls_reads : ∀ (N : ℕ) (z : Fin N → Bytes),
    Law.Calls (fun _ => true) (each N fun k => sampleInBall <$> (call (z k) : Prg Out)) N
  | 0, _ => trivial
  | N + 1, z => ⟨by simp, fun o => Sets.calls_bind_le (n := 0) (f := fun v => pure (Fin.cons (sampleInBall o) v : Fin (N + 1) → _))
      (calls_reads N fun k => z k.succ) fun _ => trivial⟩

/-- **The guessed slot may leave its point to the hash.** -/
theorem unsets : Unsets := by
  intro S W 𝒜 q hq a n hn
  have pay : ((q + 5 * S.cap + 8 : ℕ) : ℝ≥0∞) / 2 ^ 384 + 2 * ((q + 5 * S.cap + 8 : ℕ) / 2 ^ 512) ≤
      .ofReal ((q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512)) := by
    have e : ((q + 5 * S.cap + 8 : ℝ)) = (q + 5 * S.cap + 8 : ℕ) := by push_cast; rfl
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, mul_add, mul_one_div,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm _ (3 : ℝ≥0∞)]
    gcongr
    norm_num
  rw [mid_eq_fresh W 𝒜 a hn, idealAt_eq, idealAt_eq, ← mean_add_const]
  refine mean_mono _ fun v _ => ?_
  rw [oddsAt_seq, oddsAt_seq, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  simp only [after, oddsAt_sample]
  rw [← mean_add_const]
  refine mean_mono _ fun t _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun y _ => ?_
  refine (oddsAt_potential (fin := fun r => passes a (Only n) r.1 r.2) (fin' := fun r => passes a Unset r.1 r.2)
    (Near S n (q + 5 * S.cap + 8)) (fun _ => due n (q + 5 * S.cap + 8)) (fun _ => False)
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun x m s T s' T' l h _ => near_step a _ h x l)
    (fun out m s T s' T' h _ => (near_last a out h).trans le_self_add) (𝒜 a) (hq a)
    ⟨rfl, rfl, rfl, fun _ h => absurd rfl h, fun _ h => absurd rfl h, ?_⟩).trans (add_le_add le_rfl ?_)
  · refine room (U := fun _ => none) (a := q + 5 * S.cap + 8) (by simp [Tab.size, Tab.dom]) (size_run (calls_reads _ _) hr) ?_
    have : unbound S (pointOf Sim.empty.slots) ≤ S.cap := (card_filter_le _ _).trans (card_range _).le
    omega
  · exact (if_pos rfl).trans_le pay
end Freshet.Core.Late.Unsetting
