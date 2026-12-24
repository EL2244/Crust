import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayGet
/-! # Disclosures as groups of points -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}

def grouped (c : ℕ) : Disclosure → List Group
  | .draws x v => x.input.toList.map fun y => .draws (2, c, label y.1, encode y.2) x.2.1 v
  | .dither y r d => [.dither c (encode y) r d] | .wide v => [.wide c v]
theorem encode_append (x y : List Bytes) : encode (x ++ y) = encode x ++ encode y := List.flatMap_append
theorem points_eq (c : ℕ) (d : Disclosure) : d.points c = (grouped c d).flatMap Group.points := by
  rcases d with ⟨x, v⟩ | ⟨y, r, d⟩ | v
  · simp only [Disclosure.points, grouped]; cases x.input <;> rfl
  · simp only [Disclosure.points, grouped, encode_append, List.flatMap_singleton]; rfl
  · exact (List.flatMap_singleton Group.points (.wide c v)).symm
theorem grouped_le (c : ℕ) (d : Disclosure) : (grouped c d).length ≤ 1 ∧ ∀ g ∈ grouped c d, g.isHead = false := by
  rcases d with ⟨x, v⟩ | _ | _ <;> simp only [grouped]
  · cases x.input <;> simp
  all_goals simp
/-- The label and the parts of a stream under a run key. -/
def spotted : Rep (String × List Bytes) := fun y u => Cost.both named (many (sized 98) 4) y u ∧ label y.1 ≠ label "dither" ∧ label y.1 ≠ label "draw"
theorem ev_input {x : StreamId} (h : Ev E v x (sized b) c m) : Ev E v x.input (maybe spotted) (.comp input_made.code c) (m + 2 ^ 13 + 1) :=
  (inferInstance : Ev E v x.input _ _ _).as fun u g => by
    obtain ⟨a, i, y⟩ := x
    rcases a with a | a | a | _ | _ <;> cases i <;> first | exact g | exact ⟨g.1, g.2, by dsimp only; decide +kernel⟩
abbrev drawish : Rep Place := fun x u => sized 25600 x u ∧ Drawish x
theorem ev_point {y : String × List Bytes} (h : Ev E v n hid c m) (h' : Ev E v y spotted c' m') :
    Ev E v ((2, n, label y.1, encode y.2) : Place) (fun x u => sized 1028 x u ∧ Drawish x)
      (.pair (.num 2) (.comp MoulinMajority.Counted.Programs.Relay.spot_made.code (.pair c c'))) (m + m' + 2 ^ 20) :=
  have ⟨_, _, _, q, _⟩ := h'.out
  ((ev_spot h (h'.as fun _ g => g.1)).tag 2 fun _ g => ⟨⟨by rw [g.1]; rfl, by have := g.2; change 3 + _ + 1 ≤ _; omega⟩, .inl ⟨rfl, q.2⟩⟩).le
    (by norm_num [size_lit]; omega)
theorem ev_draws {x : Place} {i : Bool} {d : Drawn} (h : Ev E v x drawish c m) (h' : Ev E v i (sized b) c' m') (h'' : Ev E v d (under i) c'' m'') :
    Ev E v (.draws x i d) (group β) (.pair (.num 0) (.pair c (.pair c' (.pair c'' (.num 0))))) (m + m' + m'' + 6) :=
  ((h.two (h'.two (h''.two (ev_num 0 1)))).tag 0 fun _ ⟨a, _, e, g, _, _, e', g', d, _, e'', g'', z⟩ =>
    ⟨a, d, by rw [e, e', e'', g'.1, z.1]; rfl, g.1, g'', g.2⟩).le (by simp; omega)
theorem ev_dither {y : Bytes} {r : Row} {d : Pair} (h : Ev E v n hid c m) (h' : Ev E v y (sized 24576) c' m') (h'' : Ev E v r thin c'' m'')
    (h₃ : Ev E v d (pairs 70) c₃ m₃) : Ev E v (.dither n y r d) (group β) (.pair (.num 1) (.pair c (.pair c' (.pair c'' (.pair c₃ (.num 0))))))
      (m + m' + m'' + m₃ + 8) :=
  ((h.two (h'.two (h''.two (h₃.two (ev_num 0 1))))).tag 1 fun _ ⟨a, _, e, g, a', _, e', g', a'', _, e'', g'', d, _, e₃, g₃, z⟩ =>
    ⟨a, a', a'', d, by rw [e, e', e'', e₃, z.1]; rfl, g, g', g'', g₃⟩).le (by simp; omega)
theorem ev_wide {x : Vals} (h : Ev E v n hid c m) (h' : Ev E v x vals c' m') :
    Ev E v (.wide n x) (group β) (.pair (.num 2) (.pair c (.pair c' (.num 0)))) (m + m' + 7) :=
  ((h.two (h'.two (ev_num 0 1))).tag 2 fun _ ⟨a, _, e, g, d, _, e', g', z⟩ => ⟨a, d, by rw [e, e', z.1]; rfl, g, g'⟩).le
    (by norm_num [size_lit]; omega)
theorem ev_one {g : Group} (h : Ev E v g (group β) c m) : Ev E v [g] (many (group β) 1) (.pair c (.num 0)) (m + 1 + 1) := inferInstance
theorem id_sized (x : StreamId) : sized 52 x (code x) := ⟨rfl, (Small.out x).trans (by decide +kernel)⟩
theorem groupDraws_made : Made 3500 fun g => ∀ E β (c : ℕ) (x : StreamId) d u a, hid c u → under x.2.1 d a →
    Ev E (pair (pair u (code x)) a) (grouped c (.draws x d)) (many (group β) 1) g (2 ^ 21) := by
  apply Exists.intro; refine ⟨fun E β c x d u a h h' => ?_, ?_⟩
  · have : Has _ c u := ⟨h⟩; have : Has _ x (code x) := ⟨id_sized x⟩; have : Has _ d a := ⟨h'⟩
    apply Ev.le
    · apply Ev.caseOption (fun o : Option (String × List Bytes) => o.toList.map fun y => Group.draws (2, c, label y.1, encode y.2) x.2.1 d)
        (ev_input inferInstance) evNil
      exact fun y => ev_one (ev_draws ((ev_point inferInstance (ev_snd y.ok)).as fun _ g => ⟨sized_le (by decide) g.1, g.2⟩) Ev.wantCode inferInstance)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem grouped_made : Made 5000 fun g => ∀ E β (c : ℕ) d u w, hid c u → fix d w → Ev E (pair u w) (grouped c d) (many (group β) 1) g (2 ^ 33) := by
  let a (i : ℕ) : Code := .comp (placeCode i) .snd
  refine ⟨Cost.pick (a 0) [.comp groupDraws_made.code (.pair (.pair .fst (a 1)) (a 2)),
    .pair (.pair (.num 1) (.pair .fst (.pair (.comp MoulinMajority.Counted.Programs.Relay.enc_made.code (a 1)) (.pair (a 2) (.pair (a 3) (.num 0)))))) (.num 0),
    .pair (.pair (.num 2) (.pair .fst (.pair (.comp .snd .snd) (.num 0)))) (.num 0)] 0, fun E β c d u w h h' => ?_, Sized.out.trans (by decide +kernel)⟩
  have C : Ev E (pair u w) c hid .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
  have A {γ : Type} {x : γ} {r : Rep γ} (i : ℕ) (g : r x (place i w)) : Ev E (pair u w) x r (a i) (2 * i + 3) :=
    evAfter (n := 2 * i + 1) (k := 1) ⟨_, _, Adaptive.Code.run_place i w, g, le_rfl⟩ rfl
  rcases d with ⟨x, d⟩ | ⟨y, r, d⟩ | x
  · obtain ⟨a, rfl, g⟩ := h'
    exact (Ev.pick (k := 0) rfl rfl (evAfter (k := 15) (groupDraws_made.spec E β c x d u a h g) rfl)).le (by decide +kernel)
  · obtain ⟨a, a', a'', rfl, g, g', g''⟩ := h'
    exact (Ev.pick (k := 1) rfl rfl (ev_one (ev_dither C (ev_encode (A 1 g)) (A 2 g') (A 3 g'')))).le (by decide +kernel)
  · have e : run E (a 0) (pair u w) = pure (num 2, 3) := congrArg (fun w => Prog.ret (w, 3)) h'.1
    exact (Ev.pick e rfl (ev_one (ev_wide C (m' := 3) ⟨_, _, rfl, h'.2, le_rfl⟩))).le (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
