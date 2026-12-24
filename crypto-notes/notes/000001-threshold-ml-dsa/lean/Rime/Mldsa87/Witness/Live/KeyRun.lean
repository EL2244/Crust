import Rime.Mldsa87.Witness.Live.KeySteps
import Rime.Mldsa87.Witness.Live.Spec
import Rime.Witness.Live.Base
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live
variable {y : Toy} (T : Signer y.G)
abbrev KPlay := Play (Call.Reply (T := T))
def honest (y : Toy) : List (Party y.G) := (parties y.G).filter (Honest ·)
def vk0 (y : Toy) (i : Party y.G) : Option y.G.W.identity.VK := if Honest i then some (toySeed y.n i) else none
def st0 : State T := ⟨toySeed y.n, vk0 y, none, [], [], [], fun _ => T.empty, []⟩
def st (a : List (Party y.G × Option (Run y.G))) (b : List (Group y.G × Held y.G)) : State T :=
  ⟨toySeed y.n, vk0 y, some (p0 y), [], a, b, fun _ => T.empty, []⟩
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
variable {T} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem mem_honest {i : Party y.G} : i ∈ honest y ↔ Honest i := by simp [honest, mem_parties]
theorem goes_one {Z Q σ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {s s' s'' x r l} (e : ev g (h x s) = (r, s')) (t : Goes g h s' l s'') : Goes g h s (⟨x, r⟩ :: l) s'' :=
  .cons (e ▸ ev_mem g _) t
theorem first_mem (c) : (vk0 y, st0 T) ∈ (fixed (onGame (toyTable T sess fips)) ((game T c).first ())).support := by
  have h : ∀ (n : ℕ) (f : Fin n → X T (Option Key)), ev (toyTable T sess fips) (each n f) = fun i => ev (toyTable T sess fips) (f i) := by
    intro n; induction n with
    | zero => intro f; funext i; exact i.elim0
    | succ n ih => intro f; simp only [each, ev_bind, ev_pure, ih]; funext i; refine i.cases rfl fun _ => rfl
  refine (congrArg PMF.support (fixed_lower _ _)).symm ▸ (PMF.mem_support_bind_iff _ _ _).2
    ⟨toySeed y.n, PMF.mem_support_uniformOfFintype _, ?_⟩
  have e : (fun i => (ev (toyTable T sess fips) (if Honest i then (H (T := T) (.identity (toySeed y.n i))).run else pure none)).map
      fun x => (y.G.W.identity.gen x).1) = vk0 y := by funext i; unfold vk0; split <;> rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (toyTable T sess fips) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [h, st0, ← e]; rfl
theorem ev_name (hy : y.Fit) : ev (toyTable T sess fips) (answer (.name (p0 y)) (st0 T)) = ((), st T [] []) := by
  have := toySeed_inj (n := y.n) (hy.few.trans (by decide))
  simp +contextual [answer, st0, st, p0, vk0, this]
theorem goes_starts (hy : y.Fit) (l₁ l₂ : List (Party y.G)) (h : ∀ i ∈ l₂, Honest i) (hl : (l₁ ++ l₂).length ≤ y.n) :
    Goes (toyTable T sess fips) answer (st T (l₁.map fun i => (i, some (in1 y i))) []) (starts T l₂)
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
    have := val_start (T := T) (sess := sess) (fips := fips) (p0 y) (toySeed y.n i) i
    rw [val] at this
    refine (congrArg (ev _) (if_pos ⟨h i (by simp), by simpa [st] using h₁, fun _ => h₂⟩)).trans ((ev_map ..).trans ?_)
    simp [st, this]
theorem ev_step {l b k i a r o} (h : l[k]? = some (i, some a))
    (e : val (toyTable T sess fips) (a.step (p0 y) (toySeed y.n i) i r) = o) :
    ev (toyTable T sess fips) (answer (.step k r) (st T l b)) =
      (o.elim (val (toyTable T sess fips) (a.spill i r)) (some ·.1), st T (l.set k (i, o.bind (·.2))) b) := by
  simp only [answer, st, h, ev_map, ev_bind]; rw [val] at e; rw [e]; cases o <;> rfl
theorem goes_steps {a : Party y.G → Run y.G} {a' : Party y.G → Option (Run y.G)} {r : Party y.G → Reply y.G} {m : Party y.G → Message y.G}
    (h : ∀ i, val (toyTable T sess fips)
      ((a i).step (p0 y) (toySeed y.n i) i (r i)) = some (m i, a' i)) (l₁ l₂ : List (Party y.G)) (l₃) :
    Goes (toyTable T sess fips) answer (st T (l₁.map (fun i => (i, a' i)) ++ l₂.map (fun i => (i, some (a i))) ++ l₃) [])
      (steps T r m l₂ l₁.length) (st T ((l₁ ++ l₂).map (fun i => (i, a' i)) ++ l₃) []) := by
  induction l₂ generalizing l₁ with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (l₁ ++ [i])
    rw [List.append_assoc l₁, List.length_append] at this
    refine goes_one ((ev_step (i := i) (by simp) (h i)).trans ?_) this
    simp
theorem goes_stage {a : Party y.G → Run y.G} {a' r m} (h : ∀ i, val (toyTable T sess fips)
      ((a i).step (p0 y) (toySeed y.n i) i (r i)) = some (m i, a' i)) :
    Goes (toyTable T sess fips) answer (st T (stage fun i => some (a i)) []) (steps T r m (honest y) 0) (st T (stage a') []) := by
  simpa [stage] using goes_steps h [] (honest y) []
theorem goes_recovers (hy : y.Fit) (a) (b) (l : List (Party y.G)) (h : ∀ i ∈ l, Honest i) :
    Goes (toyTable T sess fips) answer (st T a b) (recovers T l) (st T a (b ++ l.map fun i => (group0 y, held0 y i))) := by
  induction l generalizing b with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (b ++ [(group0 y, held0 y i)]) fun j hj => h j (by simp [hj])
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have := val_recover (T := T) (sess := sess) (fips := fips) hy i
    rw [val] at this; simp [answer, st, h i, this]
theorem goes1 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play1 T) (st T (stage fun i => some (in1 y i)) []) :=
  goes_one (ev_name hy) (goes_starts hy [] _ (fun _ => mem_honest.1)
    ((List.length_filter_le _ _).trans (List.length_finRange).le))
theorem goes2 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play2 T) (st T (stage fun i => some (in2 y i)) []) :=
  (goes1 hy).append (goes_stage val_one)
theorem goes3 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play3 T) (st T (stage fun i => some (in3 y i)) []) :=
  (goes2 hy).append (goes_stage (val_two hy))
theorem goes4 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play4 T) (st T (stage fun i => some (in4 y i)) []) :=
  (goes3 hy).append (goes_stage val_three)
theorem goes5 (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (play5 T) (st T (stage fun _ => none) []) :=
  (goes4 hy).append (goes_stage (val_four hy))
theorem goes_key (hy : y.Fit) : Goes (toyTable T sess fips) answer (st0 T) (keyPlay T) (keyState T) :=
  (goes5 hy).append (goes_recovers hy _ [] _ fun _ => mem_honest.1)
theorem Goes.game {g : (z : Ora T) → z.Ans} {s l s'} (c) (h : Goes g answer s l s') : Goes (onGame g) (Mldsa87.game T c).host s l s' := by
  induction h with
  | nil s => exact .nil s
  | cons h _ ih => exact .cons ((congrArg PMF.support (fixed_lower _ _)).symm ▸ h) ih
theorem plays_key (hy : y.Fit) (hs : ∀ x, sess x ∈ (T.law x).support) (c) {l s}
    (h : Goes (toyTable T sess fips) answer (keyState T) l s) : Plays (game T c) (keyPlay T ++ l) :=
  plays_of _ _ (toyTable_support T sess fips hs) (first_mem c) (Goes.game c ((goes_key hy).append h))
def Requests (l : KPlay T) : Prop := ∀ c ∈ l, ∃ s k x, c.1 = .request s k x
theorem started_append (a b : KPlay T) : started (a ++ b) = started a ++ started b := List.filterMap_append
theorem recovered_append (a b : KPlay T) : recovered (a ++ b) = recovered a ++ recovered b := List.filterMap_append
theorem started_req {l : KPlay T} (h : Requests l) : started l = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨s, k, x, e⟩ := h c hc; obtain ⟨c, r⟩ := c; subst e; rfl
theorem recovered_req {l : KPlay T} (h : Requests l) : recovered l = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨s, k, x, e⟩ := h c hc; obtain ⟨c, r⟩ := c; subst e; rfl
theorem started_steps (r m l k) : started (steps T r m l k) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem recovered_steps (r m l k) : recovered (steps T r m l k) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem started_recovers (l) : started (recovers T l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem recovered_recovers (l) : recovered (recovers T l) = l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (i :: ·) ih
theorem started_starts (l) : started (starts T l) = l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (i :: ·) ih
theorem recovered_starts (l) : recovered (starts T l) = [] := List.filterMap_eq_nil_iff.2 fun c hc => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; rfl
theorem started_name (p : Description y.G) (l : KPlay T) : started (⟨.name p, ()⟩ :: l) = started l := rfl
theorem recovered_name (p : Description y.G) (l : KPlay T) : recovered (⟨.name p, ()⟩ :: l) = recovered l := rfl
theorem started_key (l : KPlay T) (h : Requests l) : started (keyPlay T ++ l) = honest y := by
  simp only [keyPlay, play5, play4, play3, play2, play1, List.cons_append, started_name, started_append, started_req h,
    started_steps, started_recovers, started_starts, List.append_nil]
theorem recovered_key (l : KPlay T) (h : Requests l) : recovered (keyPlay T ++ l) = honest y := by
  simp only [keyPlay, play5, play4, play3, play2, play1, List.cons_append, recovered_name, recovered_append, recovered_req h,
    recovered_steps, recovered_recovers, recovered_starts, List.append_nil, List.nil_append]
theorem keyed_key (l : KPlay T) (h : Requests l) : Keyed (keyPlay T ++ l) := by
  refine ⟨rec0 y, fun i hi => ⟨⟨(honest y).idxOf i, .four (e4 y), ?_, ?_⟩, ?_⟩⟩
  · rw [started_key l h]; exact List.getElem?_idxOf (mem_honest.2 hi)
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(i, (honest y).idxOf i), ?_, rfl⟩)))
    exact List.mem_zipIdx_iff_getElem?.2 (by simpa using List.getElem?_idxOf (mem_honest.2 hi))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, mem_honest.2 hi, rfl⟩))
end Rime.Mldsa87.Live
