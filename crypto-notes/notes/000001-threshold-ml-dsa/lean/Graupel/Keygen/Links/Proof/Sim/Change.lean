import Graupel.Keygen.Links.Proof.Sim.Frame
/-! # The changes of state that keep the relation: tables that grow, a stop, named keys, and a message -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open MoulinUnaided (shareBits)
open Whole.Order (Grows)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

/-- The streams and the classes that party i reads first when it sends in round κ, where 32 stands for the store. -/
def ReadAt (i : Party) (κ : ℕ) : Λ.Secret Λ.Name Λ.Hist → Prop
  | .inr (.masks _ j) => j = i ∧ κ = 23
  | .inr (.errors _ j _) | .inl (_, j, _, .point ..) | .inl (_, j, _, .encrypt ..) => j = i ∧ κ = 24
  | .inr (.coinKey j ..) => j = i ∧ κ = 32
  | .inl (_, j, k, .stored _) => (j = i ∨ k = i) ∧ κ = 32
  | _ => False
def UsedAt (i : Party) (κ : ℕ) : Class → Prop
  | .masks j => j = i ∧ κ = 23 | .errors j | .stream j _ | .sealed j _ => j = i ∧ κ = 24
  | .coin j => j = i ∧ κ = 32 | .stored j k => (j = i ∨ k = i) ∧ κ = 32
/-- From m to m', streams were read as i reads them in round κ, and nothing else changed. -/
structure Mid.Drew (i : Party) (κ : ℕ) (m m' : Mid Λ) : Prop where
  rest : m' = { m with read := m'.read, used := m'.used }
  read : Extends m.read m'.read
  due : ∀ x, m'.read x ≠ none → m.read x ≠ none ∨ ReadAt i κ x
  spent : ∀ n, m'.used n → m.used n ∨ UsedAt i κ n
theorem Mid.Drew.refl (i : Party) (κ : ℕ) (m : Mid Λ) : Mid.Drew i κ m m := ⟨rfl, .refl _, fun _ => .inl, fun _ => .inl⟩
theorem Mid.Drew.trans {i : Party} {κ : ℕ} {m m' m'' : Mid Λ} (h : Mid.Drew i κ m m') (h' : Mid.Drew i κ m' m'') : Mid.Drew i κ m m'' :=
  ⟨by rw [h'.rest, h.rest], h.read.trans h'.read, fun x e => (h'.due x e).elim (h.due x) .inr,
    fun x e => (h'.spent x e).elim (h.spent x) .inr⟩
/-- From t to t', the tables of tags and of G grew, and nothing else changed. -/
structure Tables.Grew (t t' : Tables Λ) : Prop where
  rest : t' = { t with tags := t'.tags, com := t'.com, prints := t'.prints, pads := t'.pads }
  tags : Extends t.tags t'.tags
  com : Extends t.com t'.com
  prints : Extends t.prints t'.prints
  pads : Extends t.pads t'.pads
theorem Tables.Grew.refl (t : Tables Λ) : t.Grew t := ⟨rfl, .refl _, .refl _, .refl _, .refl _⟩
theorem Tables.Grew.trans {t t' t'' : Tables Λ} (h : t.Grew t') (h' : t'.Grew t'') : t.Grew t'' :=
  ⟨by rw [h'.rest, h.rest], h.tags.trans h'.tags, h.com.trans h'.com, h.prints.trans h'.prints, h.pads.trans h'.pads⟩

namespace World
variable {W W' : World Λ} {i : Party} {κ : ℕ}
theorem due_of (x) (r : ReadAt i κ x) (a : κ ≤ 31 → (W.log i κ).isSome) (b : κ = 32 → (W.a i).round = 32) : W.Due x := by
  unfold ReadAt at r; unfold Due
  split at r <;> first | exact r.elim | (obtain ⟨rfl, rfl⟩ := r; first | exact a (by omega) | exact b rfl) | skip
  obtain ⟨rfl | rfl, e⟩ := r
  exacts [.inl (b e), .inr (b e)]
theorem spent_of (n) (r : UsedAt i κ n) (a : κ ≤ 31 → (W.log i κ).isSome) (b : κ = 32 → (W.a i).round = 32) : W.Spent n := by
  cases n <;> first | (obtain ⟨rfl, rfl⟩ := r; first | exact a (by omega) | exact b rfl) | skip
  obtain ⟨rfl | rfl, e⟩ := r
  exacts [.inl (b e), .inr (b e)]

/-! ## Tables that grow -/
theorem later_grow {o : Answers} {t : Tables Λ} {lost : Prop} (g : Grows W.o o) (h : W.m.t.Grew t) :
    Later W { W with o, m := { W.m with t, lost } } := by
  rw [h.rest]
  refine ⟨g, fun _ _ _ => id, fun j => ?_, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ => ⟨rfl, rfl, fun _ _ _ => h.com _ _⟩, .refl _, h.pads, h.prints⟩
  dsimp only; omega
theorem Core.grow (c : W.Core T N C v) {o : Answers} {t : Tables Λ} {lost : Prop} (g : Grows W.o o) (h : W.m.t.Grew t)
    (tags : ∀ x, t.tags x ≠ none → W.m.t.tags x ≠ none ∨ W.Tagged x)
    (prints : ∀ x c r r' f, t.prints (x, c, r) = some f → t.prints (x, c, r') = some f → r = r') (fine : ¬ lost) :
    Core T N C v { W with o, m := { W.m with t, lost } } :=
  c.step (later_grow g h) (fun _ => .inl ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, by rw [h.rest]⟩, rfl⟩) (fun _ _ _ => .inl)
    (fun _ => .inl) (fun x e => (tags x e).imp id ((later_grow g h).tagged c)) prints (fun _ => .inl) (fun _ => .inl)
    (.inl ⟨rfl, fun _ => id⟩) fine
theorem Core.oracle (c : W.Core T N C v) {o : Answers} (g : Grows W.o o) : Core T N C v { W with o } :=
  c.grow g (.refl _) (fun _ => .inl) c.prints c.fine

/-! ## A stop, and the named keys -/
theorem Core.stop (c : W.Core T N C v) (r : (W.a i).round ≠ 32) (n : Party → ℕ) (hn : ∀ j, j ≠ i → n j = W.s.round j) (hi : n i ≠ 32) :
    Core T N C v { W with a := update W.a i { W.a i with round := 0 }, s := { W.s with round := n } } := by
  have a : ∀ {β : Type} (f : Seat Λ → β) j, f { W.a i with round := 0 } = f (W.a i) →
      f (update W.a i { W.a i with round := 0 } j) = f (W.a j) := fun f j e => by
    by_cases h : j = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]
  have b : ∀ j, (update W.a i { W.a i with round := 0 } j).round = 32 → (W.a j).round = 32 := fun j e => by
    by_cases h : j = i
    · subst h; simp at e
    · rwa [update_of_ne h] at e
  refine c.step ⟨.refl _, fun _ _ _ => id, fun j => ?_, fun j e => update_of_ne (fun h : j = i => r (h ▸ e)) _ _, ⟨rfl, rfl, rfl, rfl⟩,
      fun j _ => ⟨rfl, rfl, a (·.hist.1) j rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
      fun j _ => ⟨rfl, a (·.dealt) j rfl⟩, fun j _ => ⟨rfl, a (·.sealed) j rfl⟩, fun j _ => a (·.vow) j rfl,
      fun j _ => ⟨a (·.vows) j rfl, a (·.opening) j rfl, fun _ _ _ => id⟩, .refl _, .refl _, .refl _⟩
    (fun j => ?_) (fun _ _ _ => .inl) (fun j e => .inl (b j e)) (fun _ => .inl) c.prints (fun _ => .inl) (fun _ => .inl)
    (.inl ⟨rfl, b⟩) c.fine
  · by_cases h : j = i
    · subst h; simp
    · simp only [update_of_ne h]; omega
  · by_cases h : j = i
    · subst h
      have x := c.now j
      refine .inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x.unsent, x.unfixed, fun _ q => by
        simpa only [Lists, update_self] using c.lists (j := j) (by simpa only [update_self] using q)⟩ <;> simp [x.me, x.held, hi]
    · exact .inl ⟨update_of_ne h _ _, rfl, ⟨hn j h, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
theorem Core.link (c : W.Core T N C v) (r : (W.a i).round = 22) (names : Party → Λ.KeyName) (keys : Party → Key) : Core T N C v
    { W with m := { W.m with t := { W.m.t with names := update W.m.t.names i names, keys := update W.m.t.keys i keys } } } := by
  have n : ∀ j, (W.log j 23).isSome → j ≠ i := fun j e h => by rw [h, c.unlogged (by omega) (by omega)] at e; cases e
  refine c.step ⟨.refl _, fun _ _ _ => id, fun j => ?_, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl⟩,
      fun j e => ⟨update_of_ne (n j e) _ _, update_of_ne (n j e) _ _, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl, fun _ _ _ => id⟩, .refl _, .refl _, .refl _⟩
    (fun _ => .inl ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩) (fun _ _ _ => .inl) (fun _ => .inl) (fun _ => .inl)
    c.prints (fun _ => .inl) (fun _ => .inl) (.inl ⟨rfl, fun _ => id⟩) c.fine
  dsimp only; omega

/-! ## A message -/
section
variable (T N C v W i κ) (a : Seat Λ) (w : View)
/-- The ideal run with the values that the simulator names before i sends in round κ. -/
def noted : Whole.Run := { W.s with
  named := if κ = 24 then update W.s.named i fun c => (W.m.t.known i c (i, c, .point a.hist.1 a.hist)).2.1 else W.s.named
  extra := if κ = 25 then update W.s.extra i (W.m.t.added T N C i a.dealt a.sealed) else W.s.extra }
/-- Party i has passed its tests and will send in round κ, from the state a and on the view w of the ideal run. -/
structure Ready : Prop where
  mem : i ∈ honest N C
  round : (W.a i).round + 1 = κ ∧ 23 ≤ κ ∧ κ ≤ 31
  me : a.me = i
  held : a.held = W.s.held i
  hist : (23 < κ → a.hist.back = (W.a i).hist) ∧ Views W.o a.hist.2 κ a.view
  view : (κ ≠ 31 → w = a.view) ∧ (κ = 31 → ∃ c, W.m.t.Commits N C a.hist a.vows c ∧ w = { a.view with commits := c })
  draw : i.val < T → a.draw = if κ ≤ 24 then masks (v (.masks i)).1 else drawOf v i
  points : a.points = if κ ≤ 24 then 0 else if κ < 29 then (if i.val < T then W.s.dealing T N C i i else 0) else W.s.points T N C i
  kept : a.vow = (W.a i).vow ∧ a.dealt = (if κ = 24 then a.hist else (W.a i).dealt) ∧ (κ ≠ 25 → a.sealed = (W.a i).sealed)
  weights : κ = 29 → ∀ k ∈ honest N C, W.log k 28 = some (W.a i).hist ∧ (k ≠ i → W.m.t.names k i = W.m.t.names i k)
  vows : κ = 31 → a.hist.2.head? = some (.inr (.vows a.vows)) ∧
    ∀ k ∈ honest N C, W.log k 30 = some (W.a i).hist ∧ a.vows k = (W.a k).vow
variable (x : Padded) (a' : Seat Λ) (m : Mid Λ)
/-- The party a' and the store m after the message, where the ideal run pads the value x. -/
structure Spoke : Prop where
  seat : a' = { a with round := κ, draw := a'.draw, points := a'.points, vow := a'.vow, opening := a'.opening }
  kept : (κ ≠ 24 → a'.draw = a.draw ∧ a'.points = a.points) ∧ (κ ≠ 30 → a'.vow = a.vow)
  dealer : κ = 24 → (i.val < T → a'.draw = drawOf v i) ∧ a'.points = if i.val < T then (W.noted T N C i κ a).dealing T N C i i else 0
  tables : m.t = { W.m.t with said := m.t.said, com := m.t.com } ∧ ¬ m.lost
  fixed : ∀ ι j, j ≠ i ∨ slot ι ≠ κ → m.fixed ι j = W.m.fixed ι j ∧ m.t.said ι j = W.m.t.said ι j ∧ m.more ι j = W.m.more ι j
  shown : ∀ ι j, j ≠ i ∨ ι ≠ κ → m.shown ι j = W.m.shown ι j
  vowed : (∀ j, j ≠ i ∨ κ < 30 → m.vowed j = W.m.vowed j) ∧
    (κ = 30 → m.vowed i = some (Λ.sid a.hist.1, a'.vow, W.m.t.sides N C i 31 a.hist, none))
  com : ∀ z j r y, j ≠ i → W.m.t.com (z, j, r) = some y → m.t.com (z, j, r) = some y
  read : Extends W.m.read m.read
  due : ∀ z, m.read z ≠ none → W.m.read z ≠ none ∨ ReadAt i κ z
  spent : ∀ n, m.used n → W.m.used n ∨ UsedAt i κ n
  pad : PadRound κ → m.fixed κ i = some (W.s.share T i w κ) ∧ m.t.said κ i = some (W.m.t.names i, a.hist) ∧
    ∃ y, m.shown κ i = some y ∧ (x = y ∨ ∀ k ∈ (honest N C).erase i, (W.log k κ).isSome)
  deal : κ = 24 → i.val < T → ∀ k ∈ (honest N C).erase i,
    if k ∈ follows T N i then m.read (.inl (W.m.t.at i k (i, k, .point a.hist.1 a.hist))) = some (v (.stream i k))
    else m.read (.inl (W.m.t.at i k (i, k, .encrypt a.hist.1 a.hist))) =
      some (less ((W.noted T N C i κ a).dealing T N C i k) (v (.sealed i k)))
  vow : κ = 30 → m.fixed 31 i = some (W.s.share T i w 31) ∧ m.t.said 31 i = some (W.m.t.names i, a.hist) ∧
    (m.more 31 i = 0 ∨ ∃ k ∈ honest N C, ∃ h' ∈ W.log k 30, h' ≠ a.hist)
  opening : κ = 31 → m.shown 31 i = some x ∧ m.t.com (Λ.sid a.hist.1, i, a'.opening) =
    some (a.vow.1, a.vow.2 - shareBits (x + W.m.t.sides N C i 31 a.hist.back).2.2.2)
/-- The state after the message, where u is the uniform string of the ideal run. -/
def sends (u : Padded) : World Λ :=
  ⟨W.o, update W.a i a', m, ((W.noted T N C i κ a).send T N C i κ w u).2, update W.log i (update (W.log i) κ a.hist)⟩
end
end World
end Graupel.Keygen.Links
