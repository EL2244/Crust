import RimeCapped.Witness.Any.ControlClaims
import RimeCapped.Witness.Base
import Common.Tools.Law
/-! # The chance of an event, from the results on given answers -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α β : Type} {D : Draws G}

abbrev Point (G : Sharing) := Bytes ⊕ Cell G ⊕ Keyed G
abbrev Ans (D : Draws G) : Point G → Type := Two (fun _ => Out) (Two (Cell.Ans D) Keyed.Ans)
/-- Answers of H, of the hash with labels, and of F for tags and masks, on the points in dom. F under the key of one holder may give any value. -/
structure Ora (D : Draws G) where
  (H : Bytes → Out) (C : (c : Cell G) → c.Ans D) (tag : Party G → Party G → Dig → Tag) (mask : Party G → Party G → Dig → Masked) (dom : Set (Point G))
def Ora.gives (O : Ora D) : (z : Point G) → Ans D z → Prop
  | .inl y, v => v = O.H y | .inr (.inl c), v => v = O.C c | .inr (.inr (.own ..)), _ => True
  | .inr (.inr (.tag i l x)), v => v = O.tag i l x | .inr (.inr (.mask i l x)), v => v = O.mask i l x
def Ora.rel (O : Ora D) (z : Point G) (v : Ans D z) : Prop := O.gives z v ∧ z ∈ O.dom
/-- The answers can be drawn. -/
def Ora.Fits (O : Ora D) : Prop := ∀ c, O.C c ∈ (c.law D).support
/-- The answers that the code of a corrupt party reads. -/
def Ora.crew (O : Ora D) : Ora D := { O with tag := 0, mask := 0, dom := .univ }
theorem can_hash {O : Ora D} {y v} : Can O.rel (Code.hash D y) v ↔ v = O.H y ∧ .inl y ∈ O.dom := can_call
theorem can_ask {O : Ora D} {c v} : Can O.rel (Code.ask D c) v ↔ v = O.C c ∧ .inr (.inl c) ∈ O.dom := can_call
theorem can_keyed {O : Ora D} {c v} : Can O.rel (Code.keyed D c) v ↔ O.gives (.inr (.inr c)) v ∧ .inr (.inr c) ∈ O.dom := can_call
theorem is_hash (O : Ora D) (y) : Is O.rel (Code.hash D y) (O.H y) := ⟨fun _ h => (can_hash.1 h).1⟩
theorem is_ask (O : Ora D) (c) : Is O.rel (Code.ask D c) (O.C c) := ⟨fun _ h => (can_ask.1 h).1⟩
theorem is_tag (O : Ora D) (i l x) : Is O.rel (Code.keyed D (.tag i l x)) (O.tag i l x) := ⟨fun _ h => (can_keyed.1 h).1⟩
theorem is_mask (O : Ora D) (i l x) : Is O.rel (Code.keyed D (.mask i l x)) (O.mask i l x) := ⟨fun _ h => (can_keyed.1 h).1⟩

/-- The program on H alone, with the other oracles drawn aside. -/
abbrev onH (p : Code D α) : P α := aside (V' := Two (Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) p
theorem law_onH (p : Code D α) : law (onH p) (fun _ => none) = (lawWith (ro fun _ => unif Out) (onH p) fun _ => none).map Prod.fst := by
  rw [law_eq_lazy, lazy_eq_lawWith]; rfl
theorem can_of_law {p : Code D α} {a} (h : a ∈ (law (onH p) fun _ => none).support) : ∃ O : Ora D, O.Fits ∧ Can O.rel p a := by
  rw [law_onH, PMF.mem_support_map_iff] at h
  obtain ⟨r, h, rfl⟩ := h
  obtain ⟨⟨a, U⟩, h', e⟩ := can_map.1 (can_of_ro h).2
  obtain ⟨g, h'⟩ := can_of_keeps h'
  refine ⟨⟨fun y => (r.2 y).getD 0, fun c => (U (.inl c)).getD (c.law D).support_nonempty.some,
    fun i l x => (U (.inr (.tag i l x))).getD 0, fun i l x => (U (.inr (.mask i l x))).getD 0, .univ⟩, fun c => ?_, e ▸ h'.mono ?_⟩
  · rcases k : U (.inl c) with _ | v <;> simp only [k, Option.getD_none, Option.getD_some]
    · exact Set.Nonempty.some_mem _
    · exact (g.2 _ v k).resolve_left nofun
  · rintro (y | c | _ | ⟨i, l, x⟩ | ⟨i, l, x⟩) v k <;> refine ⟨?_, trivial⟩
    · show v = (r.2 y).getD _
      rw [show r.2 y = some v from k]; rfl
    · show v = (U (.inl c)).getD _
      rw [show U (.inl c) = some v from k]; rfl
    · trivial
    · show v = (U (.inr (.tag i l x))).getD _
      rw [show U (.inr (.tag i l x)) = some v from k]; rfl
    · show v = (U (.inr (.mask i l x))).getD _
      rw [show U (.inr (.mask i l x)) = some v from k]; rfl
theorem pr_one {p : Code D Prop} (h : ∀ O : Ora D, O.Fits → ∀ b, Can O.rel p b → b) : Pr (onH p) = 1 := by
  have : law (onH p) (fun _ => none) True = 1 := (PMF.apply_eq_one_iff _ _).2 <|
    Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun b m => let ⟨O, f, k⟩ := can_of_law m; eq_true (h O f b k)⟩
  rw [Pr, this]; rfl
theorem pr_zero {p : Code D Prop} (h : ∀ O : Ora D, O.Fits → ¬ Can O.rel p True) : Pr (onH p) = 0 := by
  have : law (onH p) (fun _ => none) True = 0 := (PMF.apply_eq_zero_iff _ _).2 fun m => let ⟨O, f, k⟩ := can_of_law m; h O f k
  rw [Pr, this]; rfl
/-- The answers of O as functions, where F under the key of one holder gives 0. -/
def Ora.fixed (O : Ora D) : (z : Cell G ⊕ Keyed G) → Two (Cell.Ans D) Keyed.Ans z
  | .inl c => O.C c | .inr (.own ..) => 0 | .inr (.tag i l x) => O.tag i l x | .inr (.mask i l x) => O.mask i l x
def Ora.strict (O : Ora D) : (z : Point G) → Ans D z → Prop
  | .inl y, v => v = O.H y | .inr z, v => v = O.fixed z
theorem Ora.strict_total (O : Ora D) : ∀ z, ∃ v, O.strict z v | .inl _ => ⟨_, rfl⟩ | .inr _ => ⟨_, rfl⟩
theorem loosen {O : Ora D} (d : O.dom = .univ) {p : Code D α} {a} (h : Can O.strict p a) : Can O.rel p a := by
  refine h.mono fun z v k => ⟨?_, d ▸ trivial⟩
  rcases z with _ | _ | _ | _ | _
  exacts [k, k, trivial, k, k]
theorem pr_pos {p : Code D Prop} {O : Ora D} (f : O.Fits) (h : Can O.strict p True) : 0 < Pr (onH p) := by
  obtain ⟨U, k⟩ := keeps_of_can (G := fun y v => v = O.H y) (V' := Two (Cell.Ans D) Keyed.Ans)
    (ν := fun | .inl c => c.law D | .inr c => c.law) (g := O.fixed)
    (fun | .inl c => f c | .inr (.own ..) | .inr (.tag ..) | .inr (.mask ..) => PMF.mem_support_uniformOfFintype _) (p := p) (a := True)
    (h.mono fun | .inl _, _, k => k | .inr _, _, k => k) (U := fun _ => none) nofun
  have := mem_lazy_of_can (ν := fun _ => unif Out) (g := O.H) (fun _ => by simp) (p := onH p) (can_map.2 ⟨_, k, rfl⟩) (T := fun _ => none) nofun
  rw [← law_eq_lazy] at this
  exact ENNReal.toReal_pos this (PMF.apply_ne_top _ _)

/-! ## Runs of a caller -/
/-- The first state of the holders. -/
abbrev start : State G := ⟨none, none, [], fun _ => .empty, [], []⟩
variable {h : Host D} {𝒜 : Input G → Lead D α} {E : View G α → Code D Prop}
/-- The view v can end a run on the answers O. -/
def Ends (O : Ora D) (h : Host D) (𝒜 : Input G → Lead D α) (v : View G α) : Prop :=
  v.key ∈ D.key.support ∧ Can O.rel ((𝒜 (v.a, v.key.shown, v.checks)).serve (h v.a v.key) start) (v.out, v.state)
/-- The program whose chance odds is. -/
def watch (h : Host D) (𝒜 : Input G → Lead D α) (E : View G α → Code D Prop) : Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s) ← (𝒜 (a, key.shown, checks)).serve (h a key) start
  E ⟨a, key, checks, o, s⟩
theorem odds_eq : odds D h 𝒜 E = Pr (onH (watch h 𝒜 E)) := rfl
theorem can_watch {O : Ora D} {b} (c : Can O.rel (watch h 𝒜 E) b) : ∃ v, Ends O h 𝒜 v ∧ Can O.rel (E v) b := by
  simp only [watch, can_bind, can_sample] at c
  obtain ⟨a, -, k, m, s, -, ⟨o, u⟩, c, c'⟩ := c
  exact ⟨⟨a, k, s, o, u⟩, ⟨m, c⟩, c'⟩
theorem odds_one (k : ∀ O : Ora D, O.Fits → ∀ v, Ends O h 𝒜 v → ∀ b, Can O.rel (E v) b → b) : odds D h 𝒜 E = 1 :=
  pr_one fun O f b c => let ⟨v, e, c⟩ := can_watch c; k O f v e b c
theorem odds_zero (k : ∀ O : Ora D, O.Fits → ∀ v, Ends O h 𝒜 v → ¬ Can O.rel (E v) True) : odds D h 𝒜 E = 0 :=
  pr_zero fun O f c => let ⟨v, e, c⟩ := can_watch c; k O f v e c
/-- An event has positive chance if it holds at the end of each run on the answers O, for one matrix and one key. -/
theorem odds_pos {O : Ora D} (f : O.Fits) (d : O.dom = .univ) (a : Rho × Mat) {key : Key G} (m : key ∈ D.key.support)
    (k : ∀ v, v.a = a → v.key = key → Ends O h 𝒜 v → ∀ b, Can O.rel (E v) b → b) : 0 < odds D h 𝒜 E := by
  obtain ⟨s, ms⟩ := D.checks.support_nonempty
  obtain ⟨u, c⟩ := can_exists O.strict_total ((𝒜 (a, key.shown, s)).serve (h a key) start)
  obtain ⟨b, c'⟩ := can_exists O.strict_total (E ⟨a, key, s, u.1, u.2⟩)
  refine pr_pos (p := watch h 𝒜 E) f ?_
  simp only [watch, can_bind, can_sample]
  exact ⟨a, by simp, key, m, s, ms, u, c, eq_true (k ⟨a, key, s, u.1, u.2⟩ rfl rfl ⟨m, loosen d c⟩ b (loosen d c')) ▸ c'⟩
theorem tied : Tied := fun G D w 𝒜 => by
  rw [odds_eq, chance, watch, play]
  congr 3; funext a; congr 1; funext key; congr 1; funext s; congr 1; funext r
  obtain ⟨o, u⟩ := r
  simp only [Verified]
  cases u.key
  · rfl
  · simp only [Option.elim, forged, map_bind, map_pure, and_left_comm]

/-! ## Holders that lack a rule -/
/-- The answers that the rewired code reads. -/
def Ora.wire (O : Ora D) (r : Rule) : Ora D :=
  { O with
    C := fun | .mask vw j ct c => if r = .labels then O.C (.mask 0 j [] 0) else O.C (.mask vw j ct c) | c => O.C c
    tag := if r = .tags then 0 else O.tag, mask := if r = .masks then 0 else O.mask, dom := .univ }
theorem Ora.Fits.wire {O : Ora D} (f : O.Fits) (r : Rule) : (O.wire r).Fits :=
  fun c => by cases c <;> first | exact PMF.mem_support_uniformOfFintype _ | exact f _
theorem can_rewire {O : Ora D} {r} {p : Code D α} {a} (c : Can O.rel (rewire D r p) a) : Can (O.wire r).rel p a := by
  rw [rewire, can_via] at c
  refine c.mono fun z v k => ⟨?_, trivial⟩
  rcases z with y | c | _ | _ | _
  · exact (can_call (G := O.rel).1 k).1
  · cases c <;> first | exact (can_call (G := O.rel).1 k).1 | skip
    simp only [Ora.gives, Ora.wire] at k ⊢
    split_ifs at k ⊢ <;> exact (can_ask.1 k).1
  · trivial
  all_goals
    simp only [Ora.gives, Ora.wire] at k ⊢
    split_ifs at k ⊢
    exacts [k, (can_keyed.1 k).1]
theorem Ends.wire {O : Ora D} {r v} (e : Ends O (without D r) 𝒜 v) : Ends (O.wire r) (answer D) 𝒜 v := by
  refine ⟨e.1, ?_⟩
  have := e.2
  generalize 𝒜 _ = p, (start : State G) = u at this ⊢
  induction p generalizing u with
  | ret b => exact this
  | draw μ k ih => exact this.imp fun b c => ⟨c.1, ih b _ c.2⟩
  | ask m k ih =>
    obtain ⟨w, d, c⟩ := can_bind.1 this
    exact can_bind.2 ⟨w, can_rewire d, ih _ _ c⟩
end RimeCapped.Any.Wit
