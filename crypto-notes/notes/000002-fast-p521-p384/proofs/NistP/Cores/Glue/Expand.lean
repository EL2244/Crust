import NistP.Word.NormSound
import NistP.Word.Table
import NistP.Word.Embed
import Mathlib.Tactic
/-!
# Routines that do the same in several lanes

A call of such a routine is replaced by one call of the function of a lane for each lane.  Arguments and results are
ordered by lanes, so that the nodes keep their numbers.
-/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Word

/-- Function `f` is `n` times function `g`, of `p` arguments and `w` results. -/
structure Split where
  f : Nat
  g : Nat
  n : Nat
  p : Nat
  w : Nat
  deriving Repr, Inhabited

def chunk {α : Type} (p l : Nat) (x : List α) : List α := (x.drop (l * p)).take p

def Split.calls (s : Split) (args : List Atom) : Nat → List Stmt
  | 0 => []
  | l + 1 => s.calls args l ++ [.app s.g (chunk s.p l args) s.w]

def expandBody (ss : List Split) : List Stmt → List Stmt
  | [] => []
  | .app f args k :: r =>
    match ss.find? fun s => s.f == f && s.n * s.w == k with
    | some s => s.calls args s.n ++ expandBody ss r
    | none => .app f args k :: expandBody ss r
  | t :: r => t :: expandBody ss r

def expand (ss : List Split) (g : Fn) : Fn := ⟨g.nIn, expandBody ss g.body, g.outs⟩

def Split.Holds (F : Calls) (s : Split) : Prop := ∀ x,
  (∀ l < s.n, ∀ j < s.w, (F.fn s.f x).getD (l * s.w + j) 0 = (F.fn s.g (chunk s.p l x)).getD j 0) ∧
  ((∀ l < s.n, F.pre s.g (chunk s.p l x)) → F.pre s.f x)

theorem chunk_map {α β : Type} (f : α → β) (p l : Nat) (x : List α) : (chunk p l x).map f = chunk p l (x.map f) := by
  simp [chunk, List.map_take, List.map_drop]

theorem calls_sat {F σ i} {s : Split} {args r} : ∀ l, Sat F σ i (s.calls args l ++ r) ↔
    (∀ t < l, ∀ j < s.w, σ (i + (t * s.w + j)) = (F.fn s.g (chunk s.p t (args.map (·.eval σ)))).getD j 0) ∧
      Sat F σ (i + l * s.w) r
  | 0 => by simp [Split.calls]
  | l + 1 => by
    rw [Split.calls, List.append_assoc, calls_sat l]
    simp only [List.singleton_append, Sat, Stmt.Sat, Stmt.width, chunk_map, Nat.add_assoc, Nat.succ_mul]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨fun t ht => (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (a t) fun e => e ▸ b, c⟩
    · rintro ⟨a, c⟩
      exact ⟨fun t ht => a t (by omega), a l (by omega), c⟩

theorem mem_calls {s : Split} {args} : ∀ {l t}, t < l → .app s.g (chunk s.p t args) s.w ∈ s.calls args l
  | l + 1, t, h => by
    rw [Split.calls, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact .inl (mem_calls h)
    · exact .inr (by simp)

theorem expandBody_sound {F σ ss} (hs : ∀ s ∈ ss, Split.Holds F s) : ∀ (b : List Stmt) (i : Nat),
    (Sat F σ i b → Sat F σ i (expandBody ss b)) ∧ (Ok F σ (expandBody ss b) → Ok F σ b)
  | [], _ => ⟨id, id⟩
  | t :: r, i => by
    have ih := expandBody_sound (σ := σ) hs r
    have keep : expandBody ss (t :: r) = t :: expandBody ss r →
        (Sat F σ i (t :: r) → Sat F σ i (expandBody ss (t :: r))) ∧ (Ok F σ (expandBody ss (t :: r)) → Ok F σ (t :: r)) := by
      intro e
      rw [e]
      exact ⟨fun h => ⟨h.1, (ih _).1 h.2⟩, fun h u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h _ (by simp))
        ((ih 0).2 (fun v hv => h v (by simp [hv])) u)⟩
    cases t with
    | app f args k =>
      cases e : ss.find? fun s => s.f == f && s.n * s.w == k with
      | none => exact keep (by rw [expandBody, e])
      | some s =>
        have c := List.find?_some e
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨rfl, rfl⟩ := c
        obtain ⟨h1, h2⟩ := hs s (List.mem_of_find?_eq_some e) (args.map (·.eval σ))
        rw [expandBody, e]
        refine ⟨fun h => (calls_sat _).2 ⟨fun t ht j hj => ?_, (ih _).1 h.2⟩, fun h u hu => ?_⟩
        · rw [← h1 t ht j hj]
          exact h.1 _ (by nlinarith)
        · rcases List.mem_cons.1 hu with rfl | hu
          · refine h2 fun l hl => ?_
            have := h _ (List.mem_append_left _ (mem_calls hl))
            rwa [Stmt.Ok, chunk_map] at this
          · exact (ih 0).2 (fun v hv => h v (List.mem_append_right _ hv)) u hu
    | _ => exact keep rfl

theorem ok_congr {F σ τ} : ∀ (b : List Stmt) (k : Nat), wfBody k b = true → (∀ i, i < k + bodyWidth b → σ i = τ i) →
    Ok F σ b → Ok F τ b
  | [], _, _, _, _ => fun _ h => nomatch h
  | t :: r, k, w, e, h => by
    simp only [wfBody, Bool.and_eq_true] at w
    simp only [bodyWidth] at e
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · have m := map_eval_congr (σ := σ) (τ := τ) (k := k) (fun i hi => e i (by omega)) w.1
      have := h u (by simp)
      cases u with
      | app f args n => simp only [Stmt.Ok, Stmt.atoms] at this m ⊢; rwa [← m]
      | assert a => simp only [Stmt.Ok, Stmt.atoms, List.map, List.cons.injEq, and_true] at this m ⊢; rwa [← m]
      | _ => trivial
    · exact ok_congr r _ w.2 (fun i hi => e i (by omega)) (fun v hv => h v (by simp [hv])) u hu

/-- STATUS: replacing the calls on vectors by calls for each lane keeps the values, and its assumptions imply the original ones.
It is stated for routines that act lane by lane (`Split.Holds`) and well-formed bodies. -/
theorem expand_sound {F ss} (hs : ∀ s ∈ ss, Split.Holds F s) {g : Fn}
    (w : (wfBody g.nIn g.body && (expand ss g).wf) = true) (x : List W) :
    g.eval F x = (expand ss g).eval F x ∧ ((expand ss g).Pre F x → g.Pre F x) := by
  simp only [Fn.wf, Bool.and_eq_true] at w
  obtain ⟨a, b⟩ := expandBody_sound (σ := g.nodes F.fn x) hs g.body g.nIn
  have e := Sat.unique (σ := (expand ss g).nodes F.fn x) (τ := g.nodes F.fn x) _ _ w.2.1
    (fun i hi => ((expand ss g).nodes_in F x i hi).trans (g.nodes_in F x i hi).symm)
    ((expand ss g).nodes_sat F x w.2.1) (a (g.nodes_sat F x w.1))
  exact ⟨(map_eval_congr e w.2.2).symm, fun h => b (ok_congr _ _ w.2.1 e h)⟩

/-! ## From the code of the two functions -/

def assertsOf : List Stmt → List Atom
  | [] => []
  | .assert a :: r => a :: assertsOf r
  | _ :: r => assertsOf r

/-- The values that the function assumes to be other than zero. -/
def asserted (f : Fn) : Fn := ⟨f.nIn, f.body, assertsOf f.body⟩

theorem ok_iff {F σ} : ∀ {b : List Stmt}, callsBelow 0 b = true → (Ok F σ b ↔ ∀ a ∈ assertsOf b, a.eval σ ≠ 0)
  | [], _ => by simp [Ok, assertsOf]
  | t :: r, h => by
    simp only [callsBelow, List.all_cons, Bool.and_eq_true] at h
    have ih := ok_iff (F := F) (σ := σ) (b := r) h.2
    simp only [Ok, List.forall_mem_cons] at ih ⊢
    cases t <;> simp_all [assertsOf, Stmt.Ok]

theorem pre_iff {F x} {f : Fn} (h : callsBelow 0 f.body = true) : f.Pre F x ↔ ∀ v ∈ (asserted f).eval F x, v ≠ 0 := by
  rw [Fn.Pre, ok_iff h]
  simp only [Fn.eval, asserted, List.forall_mem_map]
  rfl

/-- `n` calls of function 0 on the parts of the arguments, with the results numbered in `outs`. -/
def Split.model (s : Split) (w : Nat) (outs : List Nat) : Fn :=
  ⟨s.n * s.p, Split.calls ⟨0, 0, s.n, s.p, w⟩ ((List.range (s.n * s.p)).map .n) s.n, outs.map fun j => .n (s.n * s.p + j)⟩

def only (h : Fn) : Trie Fn := Trie.nil.set 0 h

/-- `f` is the wide function, `g` that of a lane; `perm` numbers the assumptions of `f` among those of the lanes. -/
def Split.check (s : Split) (f g : Fn) (perm : List Nat) : Bool :=
  let m := (assertsOf g.body).length
  callsBelow 0 f.body && callsBelow 0 g.body && g.nIn == s.p && 0 < s.w &&
  (s.model s.w []).wf && (s.model m []).wf && perm.all (· < s.n * m) &&
  sameFn (only g) 1 f (s.model s.w (List.range (s.n * s.w))) && sameFn (only (asserted g)) 1 (asserted f) (s.model m perm)

theorem getD_chunk_range (p n l : Nat) (hl : l < n) (x : List W) (j : Nat) (hj : j < p) :
    (chunk p l ((List.range (n * p)).map (x.getD · 0))).getD j 0 = (chunk p l x).getD j 0 := by
  have : l * p + j < n * p := by nlinarith
  simp [chunk, List.getD_eq_getElem?_getD, hj, this]

theorem eval_congr_in {F : Calls} (g : Fn) {x y : List W} (h : ∀ j < g.nIn, x.getD j 0 = y.getD j 0) : g.eval F x = g.eval F y := by
  have : (List.range g.nIn).map (x.getD · 0) = (List.range g.nIn).map (y.getD · 0) :=
    List.map_congr_left fun j hj => h j (List.mem_range.1 hj)
  simp only [Fn.eval, Fn.nodes, this]

theorem model_eval {F : Calls} {s : Split} {f g : Fn} {w outs} (hf : callsBelow 0 f.body = true) (hg : callsBelow 0 g.body = true)
    (hp : g.nIn = s.p) (hw : (s.model w []).wf = true) (ho : ∀ j ∈ outs, j < s.n * w)
    (h : sameFn (only g) 1 f (s.model w outs) = true) (x : List W) :
    f.eval F x = outs.map fun j => (g.eval F (chunk s.p (j / w) x)).getD (j % w) 0 := by
  let G : Calls := ⟨fun _ => g.eval F, fun _ _ => True⟩
  have none {k : Fn} (hk : callsBelow 0 k.body = true) (y) : k.eval G y = k.eval F y :=
    (eval_congr hk (fun _ h => nomatch h) y).1
  have i : Inlines G (only g) := fun i k hk y => by
    rw [only, Trie.get_set] at hk
    split at hk
    · cases hk; exact (none hg y).symm
    · simp at hk
  rw [← none hf, sameFn_sound i h]
  simp only [Fn.wf, Bool.and_eq_true] at hw
  have sat := (s.model w outs).nodes_sat G x hw.1
  have inp := (s.model w outs).nodes_in G x
  have ev : (s.model w outs).eval G x = outs.map fun j => (s.model w outs).nodes G.fn x (s.n * s.p + j) := by
    rw [Fn.eval]; exact List.map_map
  rw [ev]
  generalize (s.model w outs).nodes G.fn x = τ at sat inp
  have sat' : Sat G τ (s.n * s.p) (Split.calls ⟨0, 0, s.n, s.p, w⟩ ((List.range (s.n * s.p)).map .n) s.n ++ []) := by
    rw [List.append_nil]; exact sat
  have this := ((calls_sat s.n).1 sat').1
  have a : ((List.range (s.n * s.p)).map Atom.n).map (·.eval τ) = (List.range (s.n * s.p)).map (x.getD · 0) := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => inp i (List.mem_range.1 hi)
  rw [a] at this
  refine List.map_congr_left fun j hj => ?_
  have lt := ho j hj
  have w0 : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  have hl : j / w < s.n := (Nat.div_lt_iff_lt_mul w0).2 lt
  have e := this (j / w) hl (j % w) (Nat.mod_lt _ w0)
  rw [Nat.div_add_mod'] at e
  rw [e, ← eval_congr_in g fun t ht => getD_chunk_range _ _ _ hl x t (hp ▸ ht)]

theorem Split.check_sound {F : Calls} {t : Table} (ht : Implements F t) {s : Split} {f g perm}
    (hf : t[s.f]? = some (some f)) (hg : t[s.g]? = some (some g)) (h : s.check f g perm = true) : s.Holds F := by
  simp only [Split.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := h
  intro x
  refine ⟨fun l hl j hj => ?_, fun hp => ?_⟩
  · have lt : l * s.w + j < s.n * s.w := by nlinarith
    rw [(ht _ _ hf x).1, (ht _ _ hg _).1, model_eval c1 c2 c3 c5 (fun _ h => List.mem_range.1 h) c8]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ c4, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  · rw [(ht _ _ hf x).2, pre_iff c1, model_eval (f := asserted f) (g := asserted g) c1 c2 c3 c6 c7 c9]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have lt := c7 j hj
    have m0 : 0 < (assertsOf g.body).length := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
    have := (pre_iff c2).1 ((ht _ _ hg _).2.1 (hp _ ((Nat.div_lt_iff_lt_mul m0).2 lt)))
    have hl : j % (assertsOf g.body).length < ((asserted g).eval F (chunk s.p (j / (assertsOf g.body).length) x)).length := by
      simpa [Fn.eval, asserted] using Nat.mod_lt _ m0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact this _ (List.getElem_mem hl)

def checkSplits (t : Table) (l : List (Split × List Nat)) : Bool :=
  l.all fun e => match t[e.1.f]?, t[e.1.g]? with
    | some (some f), some (some g) => e.1.check f g e.2
    | _, _ => false

theorem checkSplits_sound {F : Calls} {t : Table} (ht : Implements F t) {l} (h : checkSplits t l = true) :
    ∀ s ∈ l.map (·.1), s.Holds F := by
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
  have := List.all_eq_true.1 h e he
  split at this
  · exact Split.check_sound ht ‹_› ‹_› this
  · cases this

end NistP.Arith.Glue
