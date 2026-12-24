import MoulinHelped.Adaptive.Proof.SplitPlan
/-! # Each run tries each step of the tag test once -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
open scoped ENNReal
variable {G : Setup} {α β : Type} (g : Oracles) (k : ℕ)

def IsTag (x : Step) : Prop := ∃ of y sm, x = .tag k of y sm
/-- 1 if the steps can come to step k of a test. -/
def may : PostCommit G β → ℝ≥0∞
  | .send f q => if IsTag k f.step then 1 else ⨆ r, ⨆ l, may (q r l)
  | .ask x q => may (q (x.ans g))
  | _ => 0
def Spent (a : OnlineRun G) : Prop := ∃ of x sm, Sent a k of x sm
/-- What run a may still cost if it goes on with p. -/
def bid (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : ℝ≥0∞ := if Spent k a then 0 else may g k p
def stake (a : OnlineRun G) : ℝ≥0∞ := a.wait.elim 0 fun q => ⨆ r, ⨆ l, bid g k a (q r l)
def stakes (s : State G) : ℝ≥0∞ := (s.runs.map (stake g k)).sum
/-- 1 if the steps p send step k at a run that has not sent it. -/
def due (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : ℝ≥0∞ :=
  if ¬ Spent k a ∧ ∃ f q, p.head g = .send f q ∧ IsTag k f.step then 1 else 0
variable {g k}

theorem may_head (p : PostCommit G β) : may g k (p.head g) = may g k p := by
  induction p with
  | ask x q ih => exact ih _
  | _ => rfl
theorem may_le (p : PostCommit G β) : may g k p ≤ 1 := by
  induction p with
  | ask x q ih => exact ih _
  | send f q ih => unfold may; split_ifs; exacts [le_rfl, iSup₂_le ih]
  | _ => exact zero_le
theorem may_bind {p : PostCommit G α} {f : α → PostCommit G β} (h : may g k p = 0) (h' : ∀ a, may g k (f a) = 0) : may g k (p >>= f) = 0 := by
  induction p with
  | done a => exact h' a
  | fail => rfl
  | ask x q ih => exact ih _ h
  | send m q ih =>
    show may g k (.send m fun r l => q r l >>= f) = 0
    unfold may at h ⊢
    split_ifs at h ⊢
    · exact absurd h one_ne_zero
    · exact le_antisymm (iSup₂_le fun r l => (ih r l (le_antisymm ((le_iSup₂ (f := fun r l => may g k (q r l)) r l).trans h.le) zero_le)).le) zero_le
theorem may_map {p : PostCommit G α} (f : α → β) (h : may g k p = 0) : may g k (f <$> p) = 0 := may_bind h fun _ => rfl
theorem may_send {m : Outgoing G OutputShares} {q : Broadcast G → (Party G → Vals) → PostCommit G β} (h : ¬ IsTag k m.step)
    (h' : ∀ r l, may g k (q r l) = 0) : may g k (.send m q) = 0 := by
  unfold may; rw [if_neg h]; simp [h']
theorem may_exchange {m : Outgoing G OutputShares} (h : ¬ IsTag k m.step) : may g k (exchange m : PostCommit G _) = 0 := may_send h fun _ _ => rfl
theorem may_require (p : Prop) : may g k (require p : PostCommit G Unit) = 0 := by unfold require; split_ifs <;> rfl
theorem may_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : may g k (fitted s f l : PostCommit G _) = 0 := by
  unfold fitted; cases fit G.point s f l <;> rfl
theorem may_listing (i : Party G) (s e : Finset (Party G)) (x) {y : Step} (h : ¬ IsTag k y) : may g k (listing i s e x y : PostCommit G _) = 0 :=
  may_map _ (may_exchange h)
theorem may_checked (t : Task G) (i : Party G) (x) {y : Step} (h : ¬ IsTag k y) : may g k (openChecked t i x y) = 0 :=
  may_bind (may_listing _ _ _ _ h) fun _ => may_bind (may_fitted ..) fun _ => rfl
theorem may_batched (t : Task G) (i : Party G) (n x m) {y : Step} (h : ¬ IsTag k y) : may g k (openBatched t i n x m y) = 0 :=
  may_bind (may_exchange h) fun _ => may_bind (may_fitted ..) fun _ =>
    may_bind (may_listing _ _ _ _ (by rintro ⟨_, _, _, e⟩; cases e)) fun _ => may_bind (may_fitted ..) fun _ => rfl
theorem may_signing (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : may g k (signing t i p ts m) = 0 := by
  refine may_bind rfl fun _ => may_bind (may_exchange ?_) fun _ => may_bind (may_batched _ _ _ _ _ ?_) fun _ => may_bind rfl fun _ =>
    may_bind (may_require _) fun _ => may_bind (may_checked _ _ _ ?_) fun _ => may_bind (may_checked _ _ _ ?_) fun _ =>
      may_bind (may_require _) fun _ => may_send ?_ fun _ _ => rfl
  all_goals rintro ⟨_, _, _, e⟩; cases e

theorem sum_set_le {f : β → ℝ≥0∞} {a a' : β} {x y : ℝ≥0∞} (e : f a' + x ≤ f a + y) : ∀ {l : List β} {c : ℕ}, l[c]? = some a →
    ((l.set c a').map f).sum + x ≤ (l.map f).sum + y
  | b :: l, 0, h => by
    obtain rfl : b = a := Option.some.inj h
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
    rw [add_right_comm, add_right_comm (f b)]
    exact add_le_add_left e _
  | b :: l, c + 1, h => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, add_assoc]
    exact add_le_add_right (sum_set_le e (l := l) (c := c) h) _
variable {s s' : State G} {c : ℕ} {a a' : OnlineRun G} {x y : ℝ≥0∞}
theorem Spent.mono (h : Spent k a) (sub : a.log ⊆ a'.log) : Spent k a' := let ⟨of, x, sm, y, hy, e⟩ := h; ⟨of, x, sm, y, sub hy, e⟩
theorem bid_mono (sub : a.log ⊆ a'.log) (p) : bid g k a' p ≤ bid g k a p := by
  unfold bid; split_ifs with h h' h'
  exacts [le_rfl, zero_le, absurd (h'.mono sub) h, le_rfl]
theorem stake_mono (w : a'.wait = a.wait) (sub : a.log ⊆ a'.log) : stake g k a' ≤ stake g k a := by
  unfold stake; rw [w]; cases a.wait
  exacts [le_rfl, iSup₂_mono fun _ _ => bid_mono sub _]
theorem bid_le (p) : bid g k a p ≤ 1 := by unfold bid; split_ifs; exacts [zero_le, may_le p]
theorem due_le (p) : due g k a p ≤ bid g k a p := by
  unfold due; split_ifs with h
  · obtain ⟨n, f, q, e, t⟩ := h
    rw [bid, if_neg n, ← may_head, e, may, if_pos t]
  · exact zero_le
theorem stakes_set (h : s.runs[c]? = some a) (e : stake g k a' + x ≤ stake g k a + y) (r : s'.runs = s.runs.set c a') :
    stakes g k s' + x ≤ stakes g k s + y := by
  rw [stakes, stakes, r]; exact sum_set_le e h
theorem stakes_put (h : s.runs[c]? = some a) (e : stake g k a' ≤ stake g k a) (r : s'.runs = s.runs.set c a') : stakes g k s' ≤ stakes g k s := by
  simpa only [add_zero] using stakes_set (x := 0) (y := 0) h (add_le_add_left e 0) r
theorem stakes_add (h : a.wait = none) (r : s'.runs = s.runs ++ [a]) : stakes g k s' = stakes g k s := by simp [stakes, r, stake, h]
theorem stakes_ends (h : s.runs[c]? = some a) (idle : a.wait = none) (p : PostCommit G (Option ReadyBatch)) :
    stakes g k (s.ends g c a p).2 + due g k a p ≤ stakes g k s + bid g k a p := by
  let _ : Bad := ⟨fun _ => False⟩
  have r := called_runs g s a p
  have zero : stake g k a = 0 := by rw [stake, idle]; rfl
  unfold State.ends; dsimp only; split
  · rename_i f q e
    refine stakes_set (a' := (a.send f (f.body a.own.2) q (s.called g a p).tags).1) h ?_ (congrArg (List.set · c _) r)
    rw [zero, zero_add]
    by_cases t : IsTag k f.step
    · obtain ⟨of, y, sm, t'⟩ := id t
      have sp : Spent k (a.send f (f.body a.own.2) q (s.called g a p).tags).1 := ⟨of, y, sm, _, List.mem_cons_self, t'⟩
      refine le_trans (le_of_eq ?_) (due_le p)
      exact (congrArg (· + _) (le_antisymm (iSup₂_le fun _ _ => (if_pos sp).le) zero_le)).trans (zero_add _)
    · have nil : due g k a p = 0 := if_neg fun ⟨_, _, _, e', t'⟩ => by cases e.symm.trans e'; exact t t'
      rw [nil, add_zero]
      refine iSup₂_le fun r l => (bid_mono (a := a) (List.subset_cons_self ..) _).trans ?_
      unfold bid; split_ifs
      · exact le_rfl
      · rw [← may_head p, e, may, if_neg t]; exact le_iSup₂ (f := fun r l => may g k (q r l)) r l
  · rename_i b e
    refine add_le_add (stakes_put (a' := a.ready b) h (stake_mono rfl fun _ => id) ?_) (due_le p)
    simp only [r]; rw [List.modify_eq_set_getElem?, h]; rfl
  · exact add_le_add (by rw [stakes, r]; rfl) (due_le p)
theorem stakes_briefly {p : PostCommit G Unit} {v} (h : s.runs[c]? = some a) (hv : s.Briefly g c a p v) : stakes g k v.2 ≤ stakes g k s := by
  let _ : Bad := ⟨fun _ => False⟩
  have r := called_runs g s a p
  unfold State.Briefly at hv
  split at hv
  · rename_i f q _
    obtain ⟨u, _, ⟨pads, notes, extra, m, -, rfl⟩, rfl⟩ := hv
    exact stakes_put (a' := { a with log := (f, { sum := u }) :: a.log }) h (stake_mono rfl (List.subset_cons_self ..)) (congrArg (List.set · c _) r)
  · subst hv; rw [stakes, r]; rfl
theorem stakes_next [Bad] (c r p) :
    stakes g k (nextOf g s c r p).2 + (if ∃ I, Tries g s k I (c, r, p) then 1 else 0) ≤ stakes g k s := by
  have key (h : ∃ I, Tries g s k I (c, r, p)) : ∃ a q y, s.runs[c]? = some a ∧ a.wait = some q ∧ a.log.head? = some y ∧
      due g k a (q r (if y.1.spread then p.received false else r.list)) = 1 := by
    obtain ⟨I, a, ha, -, -, n, of, x, sm, e⟩ := h
    obtain ⟨q, hq, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    refine ⟨a, q, y, ha, hq, hy, if_pos ⟨fun ⟨of, x, sm, t⟩ => n of x sm t, ?_⟩⟩
    split at e
    · rename_i f q' e'; exact ⟨f, q', e', of, x, sm, Option.some.inj e⟩
    · cases e
  have up {a : OnlineRun G} {q} (hq : a.wait = some q) (l) : bid g k a (q r l) ≤ stake g k a := by
    rw [stake, hq]; exact le_iSup₂ (f := fun r l => bid g k a (q r l)) r l
  have idle (a : OnlineRun G) : stake g k (a.took r) = 0 := rfl
  unfold nextOf
  rcases hc : s.runs[c]? with _ | a
  · rw [if_neg fun h => by obtain ⟨_, _, _, e, -⟩ := key h; cases hc.symm.trans e]; exact (add_zero _).le
  dsimp only
  rcases ht : a.take s.tags (fun _ => False) r p with _ | x | P
  · rw [if_neg fun h => ?_]
    · exact (add_zero _).le
    obtain ⟨b, q, y, e, hq, hy, -⟩ := key h
    cases hc.symm.trans e
    simp [Run.take, hq, hy] at ht
  · refine (stakes_set (s' := s.put c (a.took r)) (a' := a.took r) (y := 0) hc ?_ rfl).trans_eq (add_zero _)
    rw [idle, zero_add, add_zero]
    split_ifs with h
    · obtain ⟨b, q, y, e, hq, -, d⟩ := key h
      cases hc.symm.trans e
      exact d.ge.trans ((due_le _).trans (up hq _))
    · exact zero_le
  · obtain ⟨q, f, b, hq, hl, -, rfl⟩ := take_inr.1 ht
    refine le_trans (add_le_add_right ?_ _) ((stakes_ends (put_get hc _) rfl _).trans
      ((stakes_set (s' := s.put c (a.took r)) (a' := a.took r) (y := 0) hc ?_ rfl).trans_eq (add_zero _)))
    · by_cases h : ∃ I, Tries g s k I (c, r, p)
      · obtain ⟨b', q', y, e, hq', hy, d⟩ := key h
        cases hc.symm.trans e
        cases hq.symm.trans hq'
        cases hl.symm.trans hy
        exact (if_pos h).le.trans d.ge
      · exact (if_neg h).le.trans zero_le
    · rw [idle, zero_add, add_zero]; exact up hq _
theorem stakes_left {pool ts} {b : OnlineRun G} (hc : s.runs[c]? = some a) (hb : b.wait = none) :
    stakes g k { s with runs := s.runs.set c (a.left pool ts) ++ [b] } ≤ stakes g k s :=
  (stakes_add (s := s.put c (a.left pool ts)) hb rfl).trans_le (stakes_put (a' := a.left pool ts) hc le_rfl rfl)
theorem stakes_open (c ts msg) : stakes g k (openOf g s c ts msg).2 ≤ stakes g k s := by
  unfold openOf
  rcases hc : s.runs[c]? with _ | a
  · exact le_rfl
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact le_rfl
  · exact le_rfl
  dsimp only
  split_ifs
  · refine le_self_add.trans ((stakes_ends (a := a.wave ts msg) (by simp) rfl _).trans ?_)
    rw [bid, may_map _ (may_signing ..), ite_self, add_zero]
    exact stakes_left hc rfl
  · exact le_rfl
theorem stakes_enter (e : Entry G) (u : Vals) : stakes g k (enterOf g e s u).2 ≤ stakes g k s + 1 := by
  let _ : Bad := ⟨fun _ => False⟩
  exact le_self_add.trans ((stakes_ends (add_get ..) rfl _).trans
    (add_le_add (stakes_add (s' := s.add (e.run s u)) (a := e.run s u) rfl rfl).le (bid_le _)))
theorem stakes_short (h : Short g s s') : stakes g k s' ≤ stakes g k s := by
  let _ : Bad := ⟨fun _ => False⟩
  cases h with
  | opens c a pool ts msg y ha _ h => exact (stakes_briefly (shortened_get ..) h).trans (stakes_left ha rfl)
  | goes c a q r y ha _ h => exact (stakes_briefly (onward_get ha r) h).trans (stakes_put (a' := a.on r) ha le_rfl rfl)
variable {z z' : Stand G}
theorem stakes_without (j : Party G) : stakes g k (z.without j).s ≤ stakes g k z.s := by
  show (List.map _ (List.map _ _)).sum ≤ _
  rw [List.map_map]
  refine List.sum_le_sum fun a _ => ?_
  dsimp only [comp]
  split_ifs
  · exact zero_le
  · exact le_rfl

/-- The runs that may still start, and those that may still pass their commit point. -/
def spare (w : World G) : ℕ := G.maxRuns - w.runs.length + w.runs.countP (·.wait.isSome)
theorem spare_set {w w' : World G} {c : ℕ} {a a' : PrepRun G} (h : w.runs[c]? = some a) (e : w'.runs = w.runs.set c a') :
    spare w' + (if a.wait.isSome then 1 else 0) = spare w + if a'.wait.isSome then 1 else 0 := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.boole_getElem_le_countP (p := fun a : PrepRun G => a.wait.isSome) lt
  rw [spare, spare, e, List.length_set, List.countP_set lt]
  omega
variable (g k) in
/-- The runs that may still pass their commit point, and those that may still try the step. -/
def purse (z : Stand G) : ℝ≥0∞ := spare z.w + stakes g k z.s
theorem purse_le (h : spare z'.w ≤ spare z.w) (h' : stakes g k z'.s ≤ stakes g k z.s) : purse g k z' ≤ purse g k z :=
  add_le_add (Nat.cast_le.2 h) h'
theorem purse_landed {w : World G} {a b q y} (h : z.w.runs[c]? = some a) (live : a.wait.isSome) (e : w.runs = z.w.runs) (idle : b.wait = none)
    (hy : y ∈ (landed g z w c b q).support) : purse g k y.2 ≤ purse g k z := by
  have set {w' : World G} {b' : PrepRun G} (e' : w'.runs = w.runs.set c b') : spare w' + 1 = spare z.w + if b'.wait.isSome then 1 else 0 := by
    have := spare_set h (e ▸ e')
    rwa [if_pos live] at this
  have most {w' : World G} {b' : PrepRun G} (e' : w'.runs = w.runs.set c b') : spare w' ≤ spare z.w := by
    have := set e'
    split_ifs at this <;> omega
  cases q with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact purse_le (most rfl) le_rfl
  | send f q => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact purse_le (most rfl) le_rfl
  | done κ =>
    unfold landed at hy
    dsimp only at hy
    rcases hI : b.transcript.sid with _ | I <;> rw [hI] at hy
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact purse_le (most rfl) le_rfl
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have := set (passed_runs { w with runs := w.runs.set c { b with result := some κ } } I)
      rw [if_neg (by simp [idle]), add_zero] at this
      unfold purse
      rw [← this, Nat.cast_add, Nat.cast_one, add_assoc]
      exact add_le_add_right ((stakes_enter ..).trans_eq (add_comm ..)) _
theorem purse_went (h : Went g z z') : purse g k z' ≤ purse g k z := by
  let _ := Bad.of z.fallen
  cases h with
  | same => exact le_rfl
  | fall j _ =>
    refine purse_le (add_le_add (le_of_eq (congrArg _ (List.length_map ..))) ?_) (stakes_without j)
    show List.countP _ (List.map _ _) ≤ _
    rw [List.countP_map]
    refine List.countP_mono_left fun a _ m => ?_
    dsimp only [comp] at m
    split_ifs at m
    · cases m
    · exact m
  | start j t m =>
    refine purse_le ?_ le_rfl
    have := m.2.2.1
    simp only [spare, World.begun, List.length_append, List.length_singleton, List.countP_append, List.countP_singleton]
    split_ifs <;> omega
  | stop c a h =>
    have := spare_set (w' := (stopped z c a).w) h rfl
    refine purse_le ?_ le_rfl
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at this
    omega
  | reply c r p a q w v y ha hk hw _ hy =>
    obtain ⟨a', ha', ht, -⟩ := hears_inr.1 hk
    cases ha'.symm.trans ha
    refine purse_landed ha (Option.isSome_iff_ne_none.2 (take_waits ht)) ?_ rfl hy
    rcases draw_tables hw with rfl | ⟨_, _, -, -, rfl⟩ <;> rfl
  | next c r p => exact purse_le le_rfl (le_self_add.trans (stakes_next c r p))
  | sign c ts msg => exact purse_le le_rfl (stakes_open ..)
  | three s o π h => exact purse_le le_rfl (stakes_short h)

theorem tolls : Tolls := fun G g k _ => by
  refine ⟨purse g k, le_of_eq ?_, fun x z _ r hr => ?_⟩
  · simp [purse, spare, stakes, Stand.init, GameState.init]
  split_ifs with h
  swap
  · exact (add_zero _).trans_le (purse_went (went_of hr))
  obtain ⟨I, m, hm, t⟩ := h
  obtain ⟨c, r', p, rfl, rfl⟩ : ∃ c r' p, x = .move (.online (.next c r' p)) ∧ m = (c, r', p) := by
    unfold shotOf at hm
    split at hm
    · exact ⟨_, _, _, rfl, (Option.some.inj hm).symm⟩
    · cases hm
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  have := @stakes_next G g k z.s (Bad.of z.fallen) c r' p
  rw [if_pos ⟨I, t⟩] at this
  rw [purse, purse, add_assoc]
  exact add_le_add_right this _
end MoulinHelped.Adaptive.Rift
