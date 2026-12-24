import Refine.Yedoma.Proof.Layout.Facts
import Refine.Yedoma.Proof.Basics
/-! # The shape of what the replies show -/
namespace Refine.Yedoma
open Deal (Lines)
variable {α γ : Type} {y : Replies} {l : Lines} {lots : List Lot}

theorem opt_foldlM_keeps {f : α → γ → Option α} (P : α → Prop) {L : List γ} {a b : α} (run : L.foldlM f a = some b) (h0 : P a)
    (hs : ∀ x ∈ L, ∀ a b, P a → f a x = some b → P b) : P b := by
  induction L generalizing a with
  | nil => cases run; exact h0
  | cons x L ih =>
    obtain ⟨c, e, r⟩ := Option.bind_eq_some_iff.1 run
    exact ih r (hs x (by simp) _ _ h0 e) fun z m => hs z (by simp [m])
theorem opt_foldlM_returns {f : α → γ → Option α} {L : List γ} (hs : ∀ x ∈ L, ∀ a, ∃ b, f a x = some b) (a : α) :
    ∃ b, L.foldlM f a = some b := by
  induction L generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons x L ih =>
    obtain ⟨c, e⟩ := hs x (by simp) a
    obtain ⟨b, r⟩ := ih (fun z m => hs z (by simp [m])) c
    exact ⟨b, by simp [List.foldlM_cons, e, r]⟩

/-- One turn of kept. -/
noncomputable def keptStep (y : Replies) (l : Lines) (top : List Aeneas.Std.Usize) (pool count : ℕ) (out : List ℕ) (i : ℕ) : Option (List ℕ) :=
  if out.length < count then (fun n => if n = 0 then out else out ++ [l.lane pool i]) <$> Pieces.number y top (l.lane pool i) else pure out
theorem kept_iff {top pool count out} : y.kept l top pool count = some out ↔
    ∃ z, (List.range (l.pools[pool]!.2 * l.each)).foldlM (keptStep y l top pool count) [] = some z ∧
      out = z ++ .replicate (count - z.length) noLane := by
  unfold Replies.kept
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact exists_congr fun z => and_congr Iff.rfl eq_comm
theorem keptStep_shape {top pool count out i z} (e : keptStep y l top pool count out i = some z) :
    z = out ∨ out.length < count ∧ z = out ++ [l.lane pool i] := by
  unfold keptStep at e
  split at e
  · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> simp [*]
  · cases e; exact .inl rfl
theorem Deal.Lines.Sized.lane (h : l.Sized) {k i : ℕ} (hk : k < l.pools.length) (hi : i < l.pools[k]!.2 * l.each) : l.lane k i < l.count :=
  lane_lt hk (h.2.2 _ (by simp [hk])) hi
theorem kept_shape {top pool count out} (hs : l.Sized) (hp : pool < l.pools.length) (e : y.kept l top pool count = some out) :
    out.length = count ∧ Within l out := by
  obtain ⟨z, run, rfl⟩ := kept_iff.1 e
  have h := opt_foldlM_keeps (fun z => z.length ≤ count ∧ Within l z) run ⟨by simp, nofun⟩ fun i m a b ha e => by
    rcases keptStep_shape e with rfl | ⟨c, rfl⟩
    · exact ha
    · refine ⟨by simp; omega, fun k hk => ?_⟩
      rcases List.mem_append.1 hk with hk | hk
      · exact ha.2 k hk
      · rw [List.mem_singleton.1 hk]; exact .inr (hs.lane hp (List.mem_range.1 m))
  refine ⟨by simp; omega, fun k hk => ?_⟩
  rcases List.mem_append.1 hk with hk | hk
  · exact h.2 k hk
  · exact .inl (List.eq_of_mem_replicate hk)
theorem kept_returns {top pool count} (hs : l.Sized) (hp : pool < l.pools.length)
    (h : ∀ k < l.count, ∃ n, Pieces.number y top k = some n) : ∃ out, y.kept l top pool count = some out := by
  obtain ⟨z, run⟩ := opt_foldlM_returns (f := keptStep y l top pool count) (L := List.range (l.pools[pool]!.2 * l.each)) (fun i m a => by
    unfold keptStep
    split
    · obtain ⟨n, e⟩ := h _ (hs.lane hp (List.mem_range.1 m))
      exact ⟨_, by rw [e]; rfl⟩
    · exact ⟨_, rfl⟩) []
  exact ⟨_, kept_iff.2 ⟨z, run, rfl⟩⟩

/-! ## Places -/
/-- One part takes its lines. -/
def handStep (lots : List Lot) (z : List (List ℕ) × List ℕ) (x : ℕ × ℕ) : List (List ℕ) × List ℕ :=
  let n := lots[x.1]!.size
  (z.1.modify x.1 fun row => row.take (x.2 * n) ++ z.2.take n ++ row.drop ((x.2 + 1) * n), z.2.drop n)
noncomputable def placesStep (l : Slot) (y : Replies) (out : List (List ℕ)) (x : List (ℕ × ℕ) × ℕ) : Option (List (List ℕ)) := do
  let list ← y.kept l.nonces l.top x.2 (placesOf l.lots x.1)
  pure (x.1.foldl (handStep l.lots) (out, list)).1
def roomOf (x : Lot) : ℕ := if x.places = none then 0 else x.count * x.size
theorem places_eq (s : Slot) :
    s.places y = s.pools.zipIdx.foldlM (placesStep s y) (s.lots.map fun x => .replicate (roomOf x) noLane) := rfl
/-- The rows have these lengths, and their entries meet P. -/
def RowLists (P : ℕ → Prop) (sizes : List ℕ) (rows : List (List ℕ)) : Prop := rows.map List.length = sizes ∧ ∀ row ∈ rows, ∀ k ∈ row, P k
theorem RowLists.modify {P sizes rows} (h : RowLists P sizes rows) {g : ℕ} {f : List ℕ → List ℕ}
    (hf : ∀ row, rows[g]? = some row → (f row).length = row.length ∧ ∀ k ∈ f row, P k) : RowLists P sizes (rows.modify g f) := by
  constructor
  · rw [← h.1]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    rcases e : rows[i]? with _ | row
    · rfl
    · by_cases c : g = i
      · subst c; simp [(hf row e).1]
      · simp [c]
  · intro row hr
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hr
    rw [List.getElem?_modify] at e
    obtain ⟨old, e', rfl⟩ := Option.map_eq_some_iff.1 e
    split
    · subst g; exact (hf old e').2
    · exact h.2 old (List.mem_of_getElem? e')
theorem RowLists.length {P sizes rows} (h : RowLists P sizes rows) {g : ℕ} {row : List ℕ} (e : rows[g]? = some row) : sizes[g]! = row.length := by
  rw [← h.1]; simp [e]
theorem handStep_rows {P sizes z} {x : ℕ × ℕ} (h : RowLists P sizes z.1) (hz : ∀ k ∈ z.2, P k) (hn : lots[x.1]!.size ≤ z.2.length)
    (hx : (x.2 + 1) * lots[x.1]!.size ≤ sizes[x.1]!) : RowLists P sizes (handStep lots z x).1 := by
  refine h.modify fun row e => ⟨?_, fun k hk => ?_⟩
  · have := h.length e
    simp only [List.length_append, List.length_take, List.length_drop]
    rw [Nat.add_mul] at hx ⊢
    omega
  · have hr := h.2 row (List.mem_of_getElem? e)
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    exacts [hr k (List.mem_of_mem_take hk), hz k (List.mem_of_mem_take hk), hr k (List.mem_of_mem_drop hk)]
theorem hand_rows {P sizes} {k : List (ℕ × ℕ)} {z} (h : RowLists P sizes z.1) (hz : ∀ k ∈ z.2, P k) (hn : placesOf lots k ≤ z.2.length)
    (hx : ∀ x ∈ k, (x.2 + 1) * lots[x.1]!.size ≤ sizes[x.1]!) : RowLists P sizes (k.foldl (handStep lots) z).1 := by
  induction k generalizing z with
  | nil => exact h
  | cons x k ih =>
    simp only [placesOf, List.map_cons, List.sum_cons] at hn
    refine ih (handStep_rows h hz (by omega) (hx x (by simp))) (fun a m => hz a (List.mem_of_mem_drop m)) ?_ fun z m => hx z (by simp [m])
    simp only [handStep, List.length_drop, placesOf]; omega
theorem rows_replicate {P : ℕ → Prop} {β : Type} {L : List β} {f : β → ℕ} (h : P noLane) :
    RowLists P (L.map f) (L.map fun x => .replicate (f x) noLane) := by
  refine ⟨by simp, fun row hr k hk => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  rwa [List.eq_of_mem_replicate hk]
theorem Slot.Formed.part {p} {s : Slot} (h : s.Formed p) {k} (hk : k ∈ s.pools) {x} (hx : x ∈ k) :
    (x.2 + 1) * s.lots[x.1]!.size ≤ (s.lots.map roomOf)[x.1]! := by
  obtain ⟨h1, h2, h3⟩ := (h.pools.2.2 k hk).2 x hx
  have : (s.lots.map roomOf)[x.1]! = roomOf s.lots[x.1]! := by simp [h1]
  rw [this, roomOf, if_neg h2]
  exact Nat.mul_le_mul_right _ h3
theorem placesStep_rows {p} {s : Slot} (h : s.Formed p) {x} (hx : x ∈ s.pools.zipIdx) {a b}
    (ha : RowLists (fun k => k = noLane ∨ k < s.nonces.count) (s.lots.map roomOf) a) (e : placesStep s y a x = some b) :
    RowLists (fun k => k = noLane ∨ k < s.nonces.count) (s.lots.map roomOf) b := by
  obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases e2
  have hi := List.snd_lt_of_mem_zipIdx hx
  obtain ⟨h1, h2⟩ := kept_shape h.pools.1 (by rw [← h.pools.2.1]; simpa using hi) e1
  exact hand_rows ha h2 h1.ge fun z m => h.part (List.fst_mem_of_mem_zipIdx hx) m
theorem places_rows {p} {s : Slot} (h : s.Formed p) {out} (e : s.places y = some out) :
    RowLists (fun k => k = noLane ∨ k < s.nonces.count) (s.lots.map roomOf) out :=
  opt_foldlM_keeps _ (places_eq s ▸ e) (rows_replicate (.inl rfl)) fun _ m _ _ ha e => placesStep_rows h m ha e

/-! ## Digits -/
def digitStep (list : List (ℕ × ℕ)) (out : List (List (List ℕ))) (x : ℕ × ℕ) : List (List (List ℕ)) :=
  out.modify list[x.2 / 2]!.1 (·.modify (x.2 % 2) (·.set list[x.2 / 2]!.2 x.1))
noncomputable def pickedStep (l : Slot) (p : Profile) (o : Order) (y : Replies) (out : List (List (List ℕ))) (r : ℕ) :
    Option (List (List (List ℕ))) := do
  let list := needs p o l.lots r
  pure ((← y.kept l.digits l.digitTop r (2 * list.length)).zipIdx.foldl (digitStep list) out)
theorem picked_eq (s : Slot) (p o) : s.picked p o y =
    (List.range p.slots).foldlM (pickedStep s p o y) (s.lots.map fun x => .replicate 2 (.replicate x.lanes noLane)) := rfl
/-- For each lot two rows on its lanes. -/
def Pairs (P : ℕ → Prop) (lots : List Lot) (out : List (List (List ℕ))) : Prop :=
  out.length = lots.length ∧ ∀ (g : ℕ) rows, out[g]? = some rows → RowLists P [lots[g]!.lanes, lots[g]!.lanes] rows
theorem digitStep_pairs {P list out} {x : ℕ × ℕ} (h : Pairs P lots out) (hx : P x.1) : Pairs P lots (digitStep list out x) := by
  refine ⟨by simpa [digitStep] using h.1, fun g rows e => ?_⟩
  rw [digitStep, List.getElem?_modify] at e
  obtain ⟨old, e', rfl⟩ := Option.map_eq_some_iff.1 e
  split
  · refine (h.2 g old e').modify fun row er => ⟨by simp, fun k hk => ?_⟩
    rcases List.mem_or_eq_of_mem_set hk with hk | rfl
    exacts [(h.2 g old e').2 row (List.mem_of_getElem? er) k hk, hx]
  · exact h.2 g old e'
theorem digits_pairs {P list out} {L : List (ℕ × ℕ)} (h : Pairs P lots out) (hx : ∀ x ∈ L, P x.1) :
    Pairs P lots (L.foldl (digitStep list) out) := by
  induction L generalizing out with
  | nil => exact h
  | cons x L ih => exact ih (digitStep_pairs h (hx x (by simp))) fun z m => hx z (by simp [m])
theorem pairs_replicate {P : ℕ → Prop} (h : P noLane) : Pairs P lots (lots.map fun x => .replicate 2 (.replicate x.lanes noLane)) := by
  refine ⟨by simp, fun g rows e => ?_⟩
  rw [List.getElem?_map] at e
  obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have : lots[g]! = x := by simp [e']
  rw [this]
  refine ⟨by simp, fun row hr k hk => ?_⟩
  rw [List.eq_of_mem_replicate hr] at hk
  rwa [List.eq_of_mem_replicate hk]
theorem pickedStep_pairs {p o} {s : Slot} (h : s.Formed p) {r} (hr : r < p.slots) {a b}
    (ha : Pairs (fun k => k = noLane ∨ k < s.digits.count) s.lots a) (e : pickedStep s p o y a r = some b) :
    Pairs (fun k => k = noLane ∨ k < s.digits.count) s.lots b := by
  obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases e2
  have h2 := (kept_shape h.digits.1 (by rw [h.digits.2]; exact hr) e1).2
  exact digits_pairs ha fun x m => h2 _ (List.fst_mem_of_mem_zipIdx m)
theorem picked_pairs {p o} {s : Slot} (h : s.Formed p) {out} (e : s.picked p o y = some out) :
    Pairs (fun k => k = noLane ∨ k < s.digits.count) s.lots out :=
  opt_foldlM_keeps _ (picked_eq s p o ▸ e) (pairs_replicate (.inl rfl)) fun _ m _ _ ha e =>
    pickedStep_pairs h (List.mem_range.1 m) ha e

/-! ## Whole parts -/
/-- A lot with the lines of its places and of its digits. -/
abbrev Read := Lot × List ℕ × List (List ℕ)
noncomputable def slotRead (L : Layout) (y : Replies) (l : ℕ × Slot) : Option (List Read) := do
  pure (l.2.lots.zip ((← l.2.places y).zip (← l.2.picked L.profile L.order y)))
def Placed (x : Lot) (row : List ℕ) (i : ℕ) : Prop := ∀ n < row.length, x.first + n / x.size = i → row[n]! ≠ noLane
def Digited (x : Lot) (rows : List (List ℕ)) (i : ℕ) : Prop :=
  ∀ lane < x.lanes, x.first + lane % x.count = i → (rows[0]!)[lane]! ≠ noLane ∧ (rows[1]!)[lane]! ≠ noLane
def AllPlaced (l : List Read) (k : yedoma.profile.Kind) (i : ℕ) : Prop := ∀ x ∈ l, x.1.kind = k → Placed x.1 x.2.1 i ∧ Digited x.1 x.2.2 i
open Classical in
noncomputable def good (all : List (List Read)) (k : yedoma.profile.Kind) (i : ℕ) : Bool := decide (∀ l ∈ all, AllPlaced l k i)
def standsOf (g : ℕ → Bool) : Named → Bool | .new i => g i | .carried _ => true
noncomputable def wholeOf (o : Order) (all : List (List Read)) : List Bool × List Bool × List Bool :=
  ((List.range o.kept.length).map (good all .Kept), (List.range o.fresh.length).map (good all .Fresh),
    o.attempts.zipIdx.map fun x => good all .Low x.2 && standsOf (good all .Kept) x.1.1 && standsOf (good all .Fresh) x.1.2)
theorem whole_eq (L : Layout) : L.whole y = (L.slots.mapM (slotRead L y)).map (wholeOf L.order) := by
  unfold Layout.whole
  change (L.slots.mapM (slotRead L y)).bind _ = _
  rcases L.slots.mapM (slotRead L y) with _ | all
  · rfl
  · simp only [Option.bind_some, Option.map_some, Option.pure_def, Option.some.injEq, wholeOf, Prod.mk.injEq]
    have e {k i} {d : Decidable (∀ l ∈ all, AllPlaced l k i)} : @decide _ d = good all k i := by unfold good; congr
    refine ⟨List.map_congr_left fun i _ => e, List.map_congr_left fun i _ => e, List.map_congr_left fun ⟨⟨a, b⟩, i⟩ _ => ?_⟩
    congr 1
    · congr 1
      · exact e
      · cases a
        exacts [e, rfl]
    · cases b
      exacts [e, rfl]

end Refine.Yedoma
