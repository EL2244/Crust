import Common.Hops.Proof.Basic
import Rime.Estimates.Repair.Proof.KeyGeneration.DrawKeyed
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {S S' : Type}
def put {Z : Type} {V : Z → Type} (U : Tab V) (z : Z) (v : V z) : Tab V := update U z (some v)
@[simp] theorem put_self {Z : Type} {V : Z → Type} (U : Tab V) (z : Z) (v : V z) : put U z v z = some v := update_self ..
theorem put_ne {Z : Type} {V : Z → Type} {y z : Z} (n : y ≠ z) (U : Tab V) (v : V z) : put U z v y = U y := update_of_ne n ..
theorem tabled_new {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {U : Tab V} (e : U z = none) (F : V z × Tab V → ℝ≥0∞) :
    avg (tabled ν z U) F = avg (ν z) fun v => F (v, put U z v) := tabled_none e F
abbrev Addr (T : Signer G) := Ora T ⊕ Cell G
def Reads (view : S → Tab (Below T)) (ok : S → Prop) (z : Addr T) (E : (Below T z → S → ℝ≥0∞) → S → ℝ≥0∞) : Prop :=
  ∀ u, ok u → (∀ v, view u z = some v → ∀ F, E F u = F v u) ∧ (view u z = none → ∃ next : Below T z → S,
    (∀ v, ok (next v) ∧ view (next v) = put (view u) z v) ∧ ∀ F, E F u = avg (lawOf T z) fun v => F v (next v))
def Lift' (view : S → Tab (Below T)) (ok : S → Prop) (view' : S' → Tab (Below T)) (ok' : S' → Prop)
    (R : Tab (Below T) → Tab (Below T) → Prop) (u : S) (u' : S') : Prop := ok u ∧ ok' u' ∧ R (view u) (view' u')
def Ties (R R' : Tab (Below T) → Tab (Below T) → Prop) (z z' : Addr T) (c : Below T z → Below T z') : Prop :=
  ∀ W W', R W W' → (W z).map c = W' z' ∧ (W z ≠ none → R' W W') ∧ (W z = none → ∀ v, R' (put W z v) (put W' z' (c v)))
theorem reads_le {view : S → Tab (Below T)} {ok view'} {ok' : S' → Prop} {R R'} {z z' : Addr T} {E E'} {c : Below T z → Below T z'}
    (r : Reads view ok z E) (r' : Reads view' ok' z' E') (law : (lawOf T z).map c = lawOf T z') (t : Ties R R' z z' c) {u u' F F'}
    (a : Lift' view ok view' ok' R u u') (k : ∀ v u u', Lift' view ok view' ok' R' u u' → F v u ≤ F' (c v) u') : E F u ≤ E' F' u' := by
  obtain ⟨e, old, new⟩ := t _ _ a.2.2
  cases i : view u z with
  | some v =>
    rw [i] at e; rw [(r u a.1).1 v i, (r' u' a.2.1).1 _ e.symm]; exact k _ _ _ ⟨a.1, a.2.1, old (by simp [i])⟩
  | none =>
    rw [i] at e
    obtain ⟨n, p, q⟩ := (r u a.1).2 i; obtain ⟨n', p', q'⟩ := (r' u' a.2.1).2 e.symm
    rw [q, q', ← law, avg_map]
    exact avg_le_avg fun v _ => k _ _ _ ⟨(p v).1, (p' _).1, by rw [(p v).2, (p' _).2]; exact new i v⟩
theorem reads_tabled (z : Addr T) : Reads id (fun _ => True) z fun F u => val (tabled (lawOf T)) F (call z) u := fun u _ =>
  ⟨fun _ e _ => (val_call ..).trans (tabled_some e _), fun e => ⟨fun v => put u z v, fun _ => ⟨trivial, rfl⟩,
    fun _ => (val_call ..).trans (tabled_new e _)⟩⟩

abbrev Tags (G : Setting) := Fin G.W.qRun ↪ Dig
variable (e : Tags G)
def tag (m : ℕ) : Dig := if h : m < G.W.qRun then e ⟨m, h⟩ else 0
def asking : Route T (Deal.Ans (G := G))
  | .inl (.h (.dealDraw d x)) => toBox (.ask d x)
  | z => side z
def tagged : Route T (Deal.Ans (G := G))
  | .inl (.h (.dealDraw d x)) => if h : ∃ m, e m = d then toBox (.eval h.choose x trivial) else side _
  | .inr (.draw m _ .role) => pure (tag e m)
  | z => side z
def routes : Bool → Route T (Deal.Ans (G := G)) | true => asking | false => tagged e
theorem tagged_deal {m : ℕ} (l : m < G.W.qRun) (x : Deal G) :
    tagged (T := T) e (.inl (.h (.dealDraw (tag e m) x))) = id <$> toBox (.eval ⟨m, l⟩ x trivial) := by
  have h : ∃ n, e n = tag e m := ⟨⟨m, l⟩, by simp [tag, l]⟩
  have : h.choose = ⟨m, l⟩ := e.injective (h.choose_spec.trans (by simp [tag, l]))
  simp only [tagged, dif_pos h, id_map]; rw [this]
def Aside : Addr T → Prop | .inl (.h (.dealDraw ..)) => False | .inr (.draw _ _ .role) => False | _ => True
theorem routes_side (b : Bool) {z : Addr T} (a : Aside z) : routes e b z = side z := by
  rcases z with (x | _ | _ | _) | x
  · cases x <;> cases b <;> first | rfl | exact a.elim
  any_goals cases b <;> rfl
  cases x
  case draw _ _ x => cases x <;> cases b <;> first | rfl | exact a.elim
  all_goals cases b <;> rfl
theorem aside_base {z : Ora T} (n : ∀ d x, z ≠ .h (.dealDraw d x)) : Aside (.inl z) := by
  rcases z with x | _ | _ | _
  · cases x <;> first | trivial | exact (n _ _ rfl).elim
  all_goals trivial
theorem base_cases (z : Ora T) : (∃ d x, z = .h (.dealDraw d x)) ∨ Aside (.inl z) := by
  by_cases h : ∃ d x, z = .h (.dealDraw d x)
  · exact .inl h
  · exact .inr (aside_base fun d x i => h ⟨d, x, i⟩)
theorem routes_weigh (z : Ora T) (k : ℕ) : Weigh isAsk k (routes e true (.inl z)) (max k 1) := by
  rcases base_cases z with ⟨d, x, rfl⟩ | a
  · exact weigh_below rfl (le_max_left ..)
  · rw [routes_side e _ a]; exact weigh_side _ (le_max_right ..)
theorem routes_few (b : Bool) (z : Addr T) : Law.Calls (onBelow isAsk) (routes e b z) 1 := by
  by_cases a : Aside z
  · rw [routes_side e _ a]; exact calls_one _
  rcases z with z | x
  · rcases base_cases z with ⟨d, x, rfl⟩ | a'
    · cases b
      · exact (show Law.Calls _ (dite ..) 1 by split <;> exact calls_one _)
      · exact calls_one _
    · exact (a a').elim
  · cases x
    case draw _ _ x => cases x <;> cases b <;> first | exact calls_one _ | trivial
    all_goals exact (a trivial).elim

section
variable {σ : Type}
abbrev State' (T : Signer G) (σ : Type) := Tab (Below T) × σ × KTab G (Deal.Ans (G := G))
def seen' (u : State' T σ) : Tab (Below T)
  | .inl (.h (.dealDraw d x)) => u.2.2 (.base d x)
  | .inr (.deal m x) => if h : m < G.W.qRun then u.2.2 (.own ⟨m, h⟩ x) else none
  | .inr (.sigma m) => if h : m < G.W.qRun then u.2.2 (.name ⟨m, h⟩) else none
  | z => u.1 z
def Bare : Addr T → Prop | .inl (.h (.dealDraw ..)) => False | .inr (.deal ..) => False | .inr (.sigma _) => False | _ => True
theorem seen_bare {z : Addr T} (b : Bare z) (u : State' T σ) : seen' u z = u.1 z := by
  rcases z with (x | _ | _ | _) | x
  · cases x <;> first | rfl | exact b.elim
  any_goals rfl
  cases x <;> first | rfl | exact b.elim
theorem not_bare {z : Addr T} (b : ¬ Bare z) : (∃ d x, z = .inl (.h (.dealDraw d x))) ∨ (∃ m x, z = .inr (.deal m x)) ∨ ∃ m, z = .inr (.sigma m) := by
  rcases z with (x | _ | _ | _) | x
  · cases x <;> first | exact .inl ⟨_, _, rfl⟩ | exact (b trivial).elim
  iterate 3 exact (b trivial).elim
  cases x <;> first | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩) | exact (b trivial).elim
theorem seen_empty {s : σ} (z : Addr T) : seen' ((fun _ => none, s, fun _ => none) : State' T σ) z = none := by
  by_cases c : Bare z
  · exact seen_bare c _
  · rcases not_bare c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [seen']
variable {ok : State' T σ → Prop} (keep : ∀ u u', ok u → u'.2.1 = u.2.1 → ok u')
include keep
theorem reads_side {z : Addr T} (b : Bare z) :
    Reads seen' ok z fun F u => avg (tabled (lawOf T) z u.1) fun r => F r.1 (r.2, u.2) := fun u o => by
  rw [seen_bare b]
  refine ⟨fun v e F => tabled_some e _, fun e => ⟨fun v => (put u.1 z v, u.2), fun v => ⟨keep u _ o rfl, ?_⟩,
    fun F => tabled_new e _⟩⟩
  funext y
  by_cases i : y = z
  · subst i; rw [seen_bare b, put_self]; exact put_self ..
  rw [put_ne i]
  by_cases c : Bare y
  · rw [seen_bare c, seen_bare c]; exact put_ne i ..
  · rcases not_bare c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
abbrev inBox (k : Keyed.Cell Dig (Fin G.W.qRun) (Deal G)) (F : k.Ans Deal.Ans → State' T σ → ℝ≥0∞) (u : State' T σ) : ℝ≥0∞ :=
  avg (tabled (Keyed.Cell.law Deal.law) k u.2.2) fun r => F r.1 (u.1, u.2.1, r.2)
theorem reads_base (d x) : Reads seen' ok (.inl (.h (.dealDraw d x))) (inBox (.base d x)) := fun u o => by
  rw [show seen' u (.inl (.h (.dealDraw d x))) = u.2.2 (.base d x) from rfl]
  refine ⟨fun v e F => tabled_some e _, fun e => ⟨fun v => (u.1, u.2.1, put u.2.2 (.base d x) v), fun v => ⟨keep u _ o rfl, ?_⟩,
    fun F => tabled_new e _⟩⟩
  funext y
  by_cases i : y = .inl (.h (.dealDraw d x))
  · subst i; rw [put_self]; exact put_self ..
  rw [put_ne i]
  by_cases c : Bare y
  · rw [seen_bare c, seen_bare c]
  · rcases not_bare c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact put_ne (by simpa using i) ..
    all_goals simp [seen', put_ne]
theorem reads_own {m} (l : m < G.W.qRun) (x) : Reads seen' ok (.inr (.deal m x)) (inBox (.own ⟨m, l⟩ x)) := fun u o => by
  have s : seen' u (.inr (.deal m x)) = u.2.2 (.own ⟨m, l⟩ x) := dif_pos l
  rw [s]
  refine ⟨fun v e F => tabled_some e _, fun e => ⟨fun v => (u.1, u.2.1, put u.2.2 (.own ⟨m, l⟩ x) v), fun v => ⟨keep u _ o rfl, ?_⟩,
    fun F => tabled_new e _⟩⟩
  funext y
  by_cases i : y = .inr (.deal m x)
  · subst i; rw [put_self]; exact (dif_pos l).trans (put_self ..)
  rw [put_ne i]
  by_cases c : Bare y
  · rw [seen_bare c, seen_bare c]
  · rcases not_bare c with ⟨_, _, rfl⟩ | ⟨m', x', rfl⟩ | ⟨_, rfl⟩
    · simp [seen', put_ne]
    · simp only [seen']; split
      · exact put_ne (by simpa [Fin.ext_iff] using i) ..
      · rfl
    · simp [seen', put_ne]
theorem reads_name {m} (l : m < G.W.qRun) : Reads seen' ok (.inr (.sigma m)) (inBox (.name ⟨m, l⟩)) := fun u o => by
  have s : seen' u (.inr (.sigma m)) = u.2.2 (.name ⟨m, l⟩) := dif_pos l
  rw [s]
  refine ⟨fun v e F => tabled_some e _, fun e => ⟨fun v => (u.1, u.2.1, put u.2.2 (.name ⟨m, l⟩) v), fun v => ⟨keep u _ o rfl, ?_⟩,
    fun F => tabled_new e _⟩⟩
  funext y
  by_cases i : y = .inr (.sigma m)
  · subst i; rw [put_self]; exact (dif_pos l).trans (put_self ..)
  rw [put_ne i]
  by_cases c : Bare y
  · rw [seen_bare c, seen_bare c]
  · rcases not_bare c with ⟨_, _, rfl⟩ | ⟨m', x', rfl⟩ | ⟨_, rfl⟩
    · simp [seen', put_ne]
    · simp [seen', put_ne]
    · simp only [seen']; split
      · exact put_ne (by simpa [Fin.ext_iff] using i) ..
      · rfl
end
end Rime.Estimates.Repair.Still.Keygen.Couple
