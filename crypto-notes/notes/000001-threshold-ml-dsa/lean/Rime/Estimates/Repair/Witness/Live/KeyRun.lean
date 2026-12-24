import Rime.Estimates.Repair.Witness.Live.KeySteps
import Rime.Estimates.Witness.Live.KeyRun
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (honest vk0 mem_honest goes_one Calm)
variable {y : Toy} (T : Signer y.G)
abbrev KPlay := Play (Call.Reply (T := T))
section
variable [M : Caps]
def more0 : ℕ → Key := fun k => if h : k < M.devices then (unif (Fin M.devices → Key)).support_nonempty.some ⟨k, h⟩ else 0
def st0 : State T := ⟨toySeed y.n, vk0 y, none, [], [], [], fun _ => T.empty, [], more0, [], [], [], [], 0⟩
def st (a : List (Party y.G × Option (Run y.G))) (b : List (Group y.G × Held y.G)) : State T :=
  ⟨toySeed y.n, vk0 y, some (p0 y), [], a, b, fun _ => T.empty, [], more0, b.map fun x => .inl x.2.i, [], [], [], 0⟩
def stage (a : Party y.G → Option (Run y.G)) : List (Party y.G × Option (Run y.G)) := (honest y).map fun i => (i, a i)
def starts (l : List (Party y.G)) : KPlay T := l.map fun i => ⟨.start i, some (.one (e1 y i))⟩
def steps (r : Party y.G → Reply y.G) (m : Party y.G → Message y.G) (l : List (Party y.G)) (k : ℕ) : KPlay T :=
  (l.zipIdx k).map fun x => ⟨.step x.2 (r x.1), some (m x.1)⟩
def recovers (l : List (Party y.G)) : KPlay T := l.map fun i => ⟨.recover i (rec0 y), (true, [])⟩
def play1 : KPlay T := ⟨.name (p0 y), ()⟩ :: starts T (honest y)
def play2 : KPlay T := play1 T ++ steps T (fun _ => .one (e1 y)) (fun i => .two (e2 y i)) (honest y) 0
def play3 : KPlay T := play2 T ++ steps T (fun _ => .two (e2 y)) (m3 y) (honest y) 0
def play4 : KPlay T := play3 T ++ steps T (fun i => .three (e3 y) (parcel0 y i)) (fun i => .four (e4 y i)) (honest y) 0
def play5 : KPlay T := play4 T ++ steps T (fun _ => .four (e4 y)) (fun i => .certification 0 (pub0 y) (cert0 y i)) (honest y) 0
def keyPlay : KPlay T := play5 T ++ recovers T (honest y)
def keyState : State T := st T (stage fun _ => none) ((honest y).map fun i => (group0 y, held0 y i))
variable {T} {cd : Dig → Party y.G → Key → Coin} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem first_mem (c) : (vk0 y, st0 T) ∈ (fixed (onGame (coinTable T cd sess fips)) ((game T c).first ())).support := by
  refine (congrArg PMF.support (fixed_lower _ _)).symm ▸ (PMF.mem_support_bind_iff _ _ _).2
    ⟨toySeed y.n, PMF.mem_support_uniformOfFintype _, ?_⟩
  have e : (fun i => (ev (coinTable T cd sess fips) (if Honest i then (H (T := T) (.identity (toySeed y.n i))).run else pure none)).map
      fun x => (y.G.W.identity.gen x).1) = vk0 y := by funext i; unfold vk0; split <;> rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (coinTable T cd sess fips) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [ev_bind, ev_each, st0, ← e]; rfl
theorem ev_name (hy : y.Fit) : ev (coinTable T cd sess fips) (answer (.name (p0 y)) (st0 T)) = ((), st T [] []) := by
  have := toySeed_inj (n := y.n) (hy.few.trans (by decide))
  rw [answer.eq_def]; simp +contextual [st0, st, p0, vk0, this]
theorem goes_starts (hy : y.Fit) (hc : Calm cd) (l₁ l₂ : List (Party y.G)) (h : ∀ i ∈ l₂, Honest i) (hl : (l₁ ++ l₂).length ≤ y.n) :
    Goes (coinTable T cd sess fips) answer (st T (l₁.map fun i => (i, some (in1 y i))) []) (starts T l₂)
      (st T ((l₁ ++ l₂).map fun i => (i, some (in1 y i))) []) := by
  induction l₂ generalizing l₁ with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (l₁ ++ [i]) (fun j hj => h j (by simp [hj])) (by simpa using hl)
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have h₁ : l₁.length < 99 := by have := hy.few; simp at hl; omega
    have h₂ := (List.countP_le_length (p := fun x => decide (x.1 = i)) (l := l₁.map fun i => (i, some (in1 y i)))).trans_lt
      (by simpa using h₁)
    have := val_start (T := T) (sess := sess) (fips := fips) (p0 y) (toySeed y.n i) i (hc i (h i (by simp)))
    rw [val] at this
    refine (congrArg (ev _) (if_pos ⟨h i (by simp), by simpa [st] using h₁, fun _ => h₂⟩)).trans ((ev_map ..).trans ?_)
    simp [st, this]
theorem ev_step {l b k i a r o} (h : l[k]? = some (i, some a))
    (e : val (coinTable T cd sess fips) (a.step (p0 y) (toySeed y.n i) i r) = o) :
    ev (coinTable T cd sess fips) (answer (.step k r) (st T l b)) =
      (o.elim (val (coinTable T cd sess fips) (a.spill i r)) (some ·.1), st T (l.set k (i, o.bind (·.2))) b) := by
  rw [answer.eq_def]; simp only [st, h, ev_map, ev_bind]; rw [val] at e; rw [e]; cases o <;> rfl
theorem goes_steps {a : Party y.G → Run y.G} {a' : Party y.G → Option (Run y.G)} {r : Party y.G → Reply y.G} {m : Party y.G → Message y.G}
    (l₁ l₂ : List (Party y.G)) (l₃) (h : ∀ i ∈ l₂, val (coinTable T cd sess fips)
      ((a i).step (p0 y) (toySeed y.n i) i (r i)) = some (m i, a' i)) :
    Goes (coinTable T cd sess fips) answer (st T (l₁.map (fun i => (i, a' i)) ++ l₂.map (fun i => (i, some (a i))) ++ l₃) [])
      (steps T r m l₂ l₁.length) (st T ((l₁ ++ l₂).map (fun i => (i, a' i)) ++ l₃) []) := by
  induction l₂ generalizing l₁ with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (l₁ ++ [i]) fun j hj => h j (by simp [hj])
    rw [List.append_assoc l₁, List.length_append] at this
    refine goes_one ((ev_step (i := i) (by simp) (h i (by simp))).trans ?_) this
    simp
theorem goes_stage {a : Party y.G → Run y.G} {a' r m} (h : ∀ i, Honest i → val (coinTable T cd sess fips)
      ((a i).step (p0 y) (toySeed y.n i) i (r i)) = some (m i, a' i)) :
    Goes (coinTable T cd sess fips) answer (st T (stage fun i => some (a i)) []) (steps T r m (honest y) 0) (st T (stage a') []) := by
  simpa [stage] using goes_steps [] (honest y) [] fun i hi => h i (mem_honest.1 hi)
theorem goes_recovers (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) (a) (b) (l : List (Party y.G)) (h : ∀ i ∈ l, Honest i) :
    Goes (coinTable T cd sess fips) answer (st T a b) (recovers T l) (st T a (b ++ l.map fun i => (group0 y, held0 y i))) := by
  induction l generalizing b with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (b ++ [(group0 y, held0 y i)]) fun j hj => h j (by simp [hj])
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have := val_recover (T := T) (cd := cd) (sess := sess) (fips := fips) hy i (hr i (h i (by simp)))
    rw [val] at this; rw [answer.eq_def]; simp [st, h i, this, held0]
theorem goes1 (hy : y.Fit) (hc : Calm cd) :
    Goes (coinTable T cd sess fips) answer (st0 T) (play1 T) (st T (stage fun i => some (in1 y i)) []) :=
  goes_one (ev_name hy) (goes_starts hy hc [] _ (fun _ => mem_honest.1)
    ((List.length_filter_le _ _).trans (List.length_finRange).le))
theorem goes2 (hy : y.Fit) (hc : Calm cd) :
    Goes (coinTable T cd sess fips) answer (st0 T) (play2 T) (st T (stage fun i => some (in2 y i)) []) :=
  (goes1 hy hc).append (goes_stage fun i _ => val_one i)
theorem goes3 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play3 T) (st T (stage fun i => some (in3 y i)) []) :=
  (goes2 hy fun _ _ => rfl).append (goes_stage fun i _ => val_two hy (fun _ => rfl) i)
theorem goes4 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play4 T) (st T (stage fun i => some (in4 y i)) []) :=
  (goes3 hy).append (goes_stage fun i _ => val_three i)
theorem goes5 (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) :
    Goes (toyTable T sess fips) answer (st0 T) (play5 T) (st T (stage fun _ => none) []) :=
  (goes4 hy).append (goes_stage fun i hi => val_four hy i (hr i hi))
theorem goes_key (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) :
    Goes (toyTable T sess fips) answer (st0 T) (keyPlay T) (keyState T) :=
  (goes5 hy hr).append (goes_recovers hy hr _ [] _ fun _ => mem_honest.1)
theorem goes_game {g : (z : Ora T) → z.Ans} {s l s'} (c) (h : Goes g answer s l s') : Goes (onGame g) (game T c).host s l s' := by
  induction h with
  | nil s => exact .nil s
  | cons h _ ih => exact .cons ((congrArg PMF.support (fixed_lower _ _)).symm ▸ h) ih
theorem ends_key (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) (hs : ∀ x, sess x ∈ (T.law x).support) (c) {l s}
    (h : Goes (toyTable T sess fips) answer (keyState T) l s) : Ends (game T c) (keyPlay T ++ l) s :=
  ends_of _ _ (toyTable_support T sess fips hs) (first_mem c) (goes_game c ((goes_key hy hr).append h))
end
theorem started_append (a b : KPlay T) : started (a ++ b) = started a ++ started b := List.filterMap_append
theorem made_append (a b : KPlay T) : made (a ++ b) = made a ++ made b := List.filterMap_append
theorem started_steps (r m l k) : started (steps T r m l k) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem made_steps (r m l k) : made (steps T r m l k) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem started_recovers (l) : started (recovers T l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem made_recovers (l) : made (recovers T l) = l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (i :: ·) ih
theorem started_starts (l) : started (starts T l) = l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (i :: ·) ih
theorem made_starts (l) : made (starts T l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem started_name (p : Description y.G) (l : KPlay T) : started (⟨.name p, ()⟩ :: l) = started l := rfl
theorem made_name (p : Description y.G) (l : KPlay T) : made (⟨.name p, ()⟩ :: l) = made l := rfl
theorem started_keyPlay : started (keyPlay T) = honest y := by
  simp only [keyPlay, play5, play4, play3, play2, play1, List.cons_append, started_name, started_append,
    started_steps, started_recovers, started_starts, List.append_nil]
theorem made_keyPlay : made (keyPlay T) = honest y := by
  simp only [keyPlay, play5, play4, play3, play2, play1, List.cons_append, made_name, made_append,
    made_steps, made_recovers, made_starts, List.append_nil, List.nil_append]
theorem keyed_key : KeyedAt (keyPlay T) (rec0 y) := by
  refine fun i hi => ⟨⟨(honest y).idxOf i, .four (e4 y), ?_, ?_⟩, ?_⟩
  · rw [started_keyPlay]; exact List.getElem?_idxOf (mem_honest.2 hi)
  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(i, (honest y).idxOf i), ?_, rfl⟩))
    exact List.mem_zipIdx_iff_getElem?.2 (by simpa using List.getElem?_idxOf (mem_honest.2 hi))
  · exact List.mem_append_right _ (List.mem_map.2 ⟨i, mem_honest.2 hi, rfl⟩)
section
variable [M : Caps]
theorem key_signers (i : Party y.G) (hi : Honest i) : (keyState T).signers[(honest y).idxOf i]? = some (group0 y, held0 y i) ∧
    (made (keyPlay T))[(honest y).idxOf i]? = some i ∧ (keyState T).homes[(honest y).idxOf i]? = some (.inl i) := by
  have e := List.getElem?_idxOf (mem_honest.2 hi)
  refine ⟨by simp only [keyState, st, List.getElem?_map, e, Option.map_some], by rw [made_keyPlay]; exact e, ?_⟩
  simp only [keyState, st, List.map_map, List.getElem?_map, e, Option.map_some]; rfl
end
end Rime.Estimates.Repair.Live
