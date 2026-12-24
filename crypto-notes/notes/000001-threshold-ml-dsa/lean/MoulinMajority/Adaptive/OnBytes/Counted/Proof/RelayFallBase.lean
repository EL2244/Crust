import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayDirect
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayGroup
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayHead
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayOps
/-! # The fall of a host, in parts -/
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
variable {Q : Type} {R : Q → Type} {J : Port Q R} {h : Party G} {l : List Fact} {n' : ℕ}

/-- A fold whose rounds have prices of their own. -/
theorem ex_rounds {γ : Type} {f : γ → α → Prog Q R γ} {x : γ} {l : List α} {r : Rep α} (e : α → ℕ) (I : List α → Rep γ)
    (h : Ev E v l (listOf r) c m) (h' : Ev E v x (I l) c' m') (few : l.length < 2 ^ 330) (step : ∀ (z : Held r) o, z.a :: o <:+ l →
      ∀ y : Held (I (z.a :: o)), Cost.Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (I o) c'' (m'' + e z.a)) :
    Cost.Ex E δ J v (l.foldlM f x) (I []) (foldCode c c' c'') (m + m' + l.length * (m'' + 353) + (l.map e).sum + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Cost.again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I [] b w.snd.snd) (left := fun i s => i * (m'' + 353) + (s.1.map e).sum + 1)
    (S := fun i s w => s.1 <:+ l ∧ s.1.length = i ∧ w.fst = v ∧ many r l.length s.1 w.snd.fst ∧ I s.1 s.2 w.snd.snd)
    (fun s w h => ⟨List.length_eq_zero_iff.1 h.2.1 ▸ h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨List.suffix_rfl, rfl, rfl, show many r l.length l x from h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, q, g6, g7⟩ := g4.split
    have := step ⟨a, w.snd.fst.fst, by rw [q]; exact g6⟩ l' g1 ⟨b, _, g5⟩
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le.2 ((g2.ge.trans g1.length_le).trans_lt few)
    refine ⟨by simp [Val.fst], ⟨(List.suffix_cons a l').trans g1, by simpa using g2, rfl,
      by change many r l.length l' w.snd.fst.snd; rw [q]; exact g7, k1⟩, ?_⟩
    simp only [Nat.size_one, Nat.succ_mul, List.map_cons, List.sum_cons] at *
    omega
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    exact ⟨k1, by simp only at *; omega⟩
/-- A list of a table, in the order of the model. -/
theorem ev_back {r : Rep α} {x : List α} (h : Ev E v x.reverse (listOf r) c m) (few : x.length < 2 ^ 330) :
    Ev E v x (listOf r) (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (m + x.length * 358 + 17) := by
  have h : Ev E v x.reverse (many r x.length) c m := h.as fun _ g => g.le (by simp)
  have := Nat.mul_le_mul_left x.length (Nat.size_le.2 few)
  exact ((inferInstance : Ev E v x.reverse.reverse _ _ _).as fun _ g => by simpa [listOf] using g).le (by simp only [Nat.mul_add]; omega)

/-- The store, with the groups stated after l so far, the last first. -/
def staged (β j p : ℕ) (l : List Fact) (n n' : ℕ) : Rep (HiddenStore G) := fun s w => store β j p s w.fst ∧ ∃ L : List Group,
  s.fixed = l ++ L.reverse.flatMap Group.points ∧ listOf (group β) L w.snd ∧ L.countP Group.isHead ≤ n ∧ L.countP (!·.isHead) ≤ n'
theorem staged.mono {a : ℕ} (g : staged β j p l n n' s w) (e : n ≤ a) : staged β j p l a n' s w :=
  let ⟨g, L, g₁, g₂, g₃, g₄⟩ := g; ⟨g, L, g₁, g₂, g₃.trans e, g₄⟩
theorem ev_store (g : Ev E v s (staged β j p l n n') c m) : Ev E v s (store β j p) (.comp .fst c) (m + 1 + 1) :=
  g.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
abbrev headCode (c c' c'' c₃ : Code) : Code := .pair c' (.pair (.pair (.num 3) (.pair c'' (.pair c₃ (.num 0)))) (.comp .snd c))
/-- The store becomes s', which states one more head. -/
theorem ev_head {s' : HiddenStore G} {p' : ℕ} {x : Place} {y : Bytes} (g : Ev E v s (staged β j p l n n') c m) (g' : Ev E v s' (store β j p') c' m')
    (g'' : Ev E v x (sized (big β + 2 ^ 13)) c'' m'') (g₃ : Ev E v y headAt c₃ m₃) (o : Headish x) (e : s'.fixed = s.fixed ++ [(x, .head y, 0)]) :
    Ev E v s' (staged β j p' l (n + 1) n') (headCode c c' c'' c₃) (m + m' + m'' + m₃ + 12) := by
  have A := g.comp (e' := s) (r' := fun s u => ∃ t, staged β j p l n n' s t ∧ u = t.snd) (c' := .snd) fun t u => ⟨_, _, rfl, ⟨t, u, rfl⟩, le_rfl⟩
  have B := (ev_num (E := E) (v := v) 3 3).two (g''.two (g₃.two (ev_num 0 1)))
  refine ((g'.two (B.two A)).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, a, _, _, rfl, ⟨_, _, rfl, ⟨rfl, -⟩, a₁, _, rfl, b₁, a₂, _, rfl, b₂, rfl, -⟩, t, ⟨-, L, q, u, k, k'⟩, rfl⟩
  refine ⟨a, .head x y :: L, by simp [e, show s.fixed = _ from q, Group.points], many.cons ⟨a₁, a₂, rfl, b₁, b₂, o⟩ u, ?_, ?_⟩ <;> simpa [List.countP_cons]
/-- The store changes, and the statements stay. -/
theorem ev_same {s' : HiddenStore G} {p' : ℕ} (g : Ev E v s (staged β j p l n n') c m) (g' : Ev E v s' (store β j p') c' m') (e : s'.fixed = s.fixed) :
    Ev E v s' (staged β j p' l n n') (.pair c' (.comp .snd c)) (m + m' + 3) :=
  ((g'.two (g.comp (e' := s) (r' := fun s u => ∃ t, staged β j p l n n' s t ∧ u = t.snd) (c' := .snd) fun t u =>
    ⟨_, _, rfl, ⟨t, u, rfl⟩, le_rfl⟩)).as fun _ ⟨_, _, q, a, t, ⟨_, L, u⟩, q'⟩ => q ▸ q' ▸ ⟨a, L, e ▸ u⟩).le (by omega)
/-- What the folds of a fall leave as it is. -/
def Kin (s s' : HiddenStore G) : Prop := s'.seeds = s.seeds ∧ s'.pairs = s.pairs ∧ s'.pairsOf = s.pairsOf ∧ s'.names = s.names ∧
  s'.namesOf = s.namesOf ∧ s'.down = s.down ∧ s'.pos = s.pos
theorem Kin.trans {s' s'' : HiddenStore G} (g : Kin s s') (g' : Kin s' s'') : Kin s s'' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := g; obtain ⟨_, _, _, _, _, _, _⟩ := g'; simp only [Kin, *, and_self]

variable (s h) in
def sunk : HiddenStore G := { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, pos := 2 ^ 25 }
variable (s h) in
def keysOf : List (ℕ × Bytes) := (edgesOf s h).filter (·.1 ∉ s.shownKems)
variable (s h) in
def runsOf : List ((ℕ × Bytes) × ℕ) := (madeOf s h).filter (·.1.1 ∉ s.shownKems)
def keyStep (s : HiddenStore G) (x : ℕ × Bytes) : Prog Q R (HiddenStore G) :=
  if x.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair (x, .inr [], []) <$> fresh 64
def named (runs : List ((ℕ × Bytes) × ℕ)) (calls : List (Source G × ℕ)) (own : List (ℕ ⊕ Bytes)) : List ℕ :=
  runs.map (·.2) ++ (calls.flatMap (·.1.items) ++ own).filterMap (·.getLeft?)
def runHeads (s : HiddenStore G) (runs : List ((ℕ × Bytes) × ℕ)) : HiddenStore G :=
  { s with fixed := s.fixed ++ runs.map fun x => ((1, x.1.1, label "run", x.1.2), .head (s.nameBytes (.inl x.2)), 0) }
def callStep (s : HiddenStore G) (x : Source G × ℕ) : Prog Q R (HiddenStore G) :=
  (s.showSource x.2 x.1 · (x.1.items.flatMap s.nameBytes)) <$> fresh 64
/-- The items that the calls have read. -/
def reads (calls : List (Source G × ℕ)) : ℕ := (calls.map (·.1.items.length)).sum
theorem mem_falling (e : s.caps.length = s.cts.length) (c : ℕ) : c ∈ s.falling h ↔ Ends s h c ∧ c ∉ s.shownKems := by
  simp only [HiddenStore.falling, List.mem_filter, List.mem_range, decide_eq_true_eq, Ends]
  refine ⟨fun g => ⟨g.2.2, g.2.1⟩, fun g => ⟨?_, g.2, g.1⟩⟩
  rcases g.1 with ⟨x, q, -⟩ | ⟨x, q, -⟩
  exacts [e ▸ (List.getElem?_eq_some_iff.1 q).1, (List.getElem?_eq_some_iff.1 q).1]
theorem fall_eq (e : s.caps.length = s.cts.length) (set pads) : (s.fall h set pads : Prog Q R _) =
    (keysOf s h).foldlM keyStep { sunk s h with fixed := s.fixed ++ s.stated set pads } >>= fun s₁ =>
    (named (runsOf s h) (s.unopened h) (ownedBy s.names s.namesOf h)).foldlM HiddenStore.name s₁ >>= fun s₂ =>
    (s.unopened h).foldlM callStep (runHeads s₂ (runsOf s h)) >>= fun s₃ =>
    pure (s₃.leak h ((ownedBy s₃.names s₃.namesOf h).map s₃.nameBytes), s₃) := by
  have a : keysOf s h = (s.edges.filter (·.1.1 ∈ s.falling h)).map (·.1) := by
    simp only [keysOf, edgesOf, List.filter_filter, List.filter_map, mem_falling e]
    congr 2; funext x; simp [and_comm]
  have b : runsOf s h = s.made.filter (·.1.1 ∈ s.falling h) := by
    simp only [runsOf, madeOf, List.filter_filter, mem_falling e]
    congr 1; funext x; simp [and_comm]
  rw [a, List.foldlM_map, b]; rfl
theorem ev_bytes {e : ℕ ⊕ Bytes} (g : Ev E v s (store β j p) c m) (g' : Ev E v e secret c' m') : Ev E v (s.nameBytes e) (sized 520)
    (onTag c' (onSome (ap .get (getCode 20 (.comp c .fst)) .snd) (.num 1) .snd) .snd) (m + m' + 700) := by
  refine (Ev.caseSum (r' := sized 520) s.nameBytes g' (fun z => ?_) (m' := m + 650) fun z => ev_snd z.ok).le (by omega)
  have := g.inRound (s := z.w)
  exact (Ev.caseOption (fun o : Option Bytes => o.getD []) (inferInstance : Ev E _ (s.disclosed.lookup z.a) _ _ _)
    ((inferInstance : Ev E _ ([] : Bytes) _ _ _).as fun _ => sized_le (by decide)) fun y => (ev_snd y.ok).as fun _ u => sized_le (by decide) u.1).le (by omega)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
