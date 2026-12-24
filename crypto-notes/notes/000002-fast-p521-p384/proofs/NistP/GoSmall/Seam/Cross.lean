import NistP.GoSmall.Seam.Text
import NistP.GoSmall.Seam.Met
import NistP.Arith.SlpEquivSound
/-! # A call crosses by way of a text -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Edge.Sym Classical

/-- `bind` for the function of this name, but for the number of results. -/
def bound (curve : String) (P : Package) (name : String) (static : Option String) (p : Prim) (k : Call) : Option (List Given × Option ℕ × ℕ) := do
  let d ← P.funcs.find? (·.name == name)
  guard (d.body != .none)
  let s ← site P d static k.name
  guard (k.name == "shape.digits" || (static.toList ++ s.forms.filterMap fun | .glob g _ => some g | _ => none).all fun g => g.toList.tails.any (curve.toList.isPrefixOf ·))
  let (gs, n) ← hand P p k s s.forms.zipIdx k.args k.first
  let result := s.into.isSome || s.value
  guard ((p.result == "dat") == result)
  let gs := gs ++ (s.into.map (·, { content := .nothing, size := some 72, back := some (n, .number) })).toList
  guard (gs.length == s.params.length && s.into.all (s.params[·]? matches some (.ptr (.array 9 (.int 64 _)))))
  pure (← (List.range s.params.length).mapM (gs.lookup ·), if s.value then some n else none, n + (result || p.result == "table").toNat)

def Bound (curve : String) (P : Package) (name : String) (static : Option String) (p : Prim) (k : Call) (gs : List Given) (r : Option ℕ) : Prop :=
  ∃ d ∈ P.funcs, d.name = name ∧ d.body ≠ .none ∧ bind curve P d static p k = some (gs, r)

theorem Bound.of {curve P name static p k gs r n} (e : bound curve P name static p k = some (gs, r, n)) (c : n = k.first + k.count) : Bound curve P name static p k gs r := by
  simp only [bound, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some_iff, guard, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.ite_none_right_eq_some, failure] at e
  obtain ⟨d, e1, _, ⟨e2, -⟩, s, e3, _, ⟨e4, -⟩, ⟨g, m⟩, e5, _, ⟨e6, -⟩, _, ⟨e7, -⟩, l, e8, rfl, rfl, e9⟩ := e
  refine ⟨d, List.mem_of_find?_eq_some e1, by simpa using List.find?_some e1, by simpa using e2, ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨s, e3, Option.bind_eq_some_iff.2 ⟨(), if_pos e4, Option.bind_eq_some_iff.2 ⟨(g, m), e5, Option.bind_eq_some_iff.2 ⟨(), if_pos (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (beq_iff_eq.1 e6), beq_iff_eq.2 (e9.trans c)⟩),
    Option.bind_eq_some_iff.2 ⟨(), if_pos e7, Option.bind_eq_some_iff.2 ⟨_, e8, rfl⟩⟩⟩⟩⟩⟩

variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool} {T : Target} {k : Call} {P : Link.Plan}

/-- What `BehavesAt` says of the state after the call. -/
def Post (k : Call) (P : Link.Plan) (s t : St (impl h lanes)) : Prop := ∃ res : List (List W),
  Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map (β := W) t.mem) ++ res) ∧
    (∀ a, a ∉ P.junk → a ∉ P.cells.flatten → t.mem a = s.mem a) ∧
    res.length = k.count ∧ (∀ j (h : j < res.length), res[j].length = (if j = 0 then P.width else 1) ∧ t.env (k.first + j) = P.rel.data res[j]) ∧
    ∀ i, i < k.first ∨ k.count = 0 → t.env i = s.env i

/-- The givens can be laid out. -/
def Layable (env : ℕ → Data) (gs : List Given) : Prop := (∃ N M pos base, Placed gs N M pos base) ∧ ∀ g ∈ gs, g.pointer → ∀ n ∈ g.length env, g.off + g.unit * n = g.bytes env

theorem crosses {pk : Package} {P0} (mem : pk ∈ T.packages) (prog : ∃ v c, P0 = pk.program v c) (sv : ∃ X, Serving T pk X) (name : (ℕ → Data) → String) (static : Option String) {p : Prim}
    (gs : (ℕ → Data) → List Given) (r : Option ℕ) (prim : F.prims.lookup k.name = some p) (met : ∀ env, Sized env (gs env) → Layable env (gs env))
    (H : ∀ R Q sh known a ι ν (s : St (impl h lanes)), (impl h lanes).act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) →
      Bound F.name pk (name s.env) static p k (gs s.env) r ∧ Sized s.env (gs s.env) ∧
        ∀ Φ e, e.package = pk → e.program = P0 → key e.decl.name e.static [] = key (name s.env) static [] → RunsText T Φ k s e (gs s.env) r → ∃ t, Φ k s = some t ∧ Post k P s t) :
    Crosses h lanes T k P := by
  obtain ⟨v, c, rfl⟩ := prog
  have pick (env) : ∃ e : Entry, e.package = pk ∧ e.program = pk.program v c ∧ e.static = static ∧
      (Bound F.name pk (name env) static p k (gs env) r → e.decl ∈ pk.funcs ∧ e.decl.name = name env) ∧
      (e.decl ∈ pk.funcs → e.decl.body ≠ .none ∧ bind F.name pk e.decl static p k = some (gs env, r) ∨ bind F.name pk e.decl static p k = none ∧ ¬ Bound F.name pk (name env) static p k (gs env) r) := by
    by_cases b : Bound F.name pk (name env) static p k (gs env) r
    · obtain ⟨d, m, n, x⟩ := b
      exact ⟨⟨pk, d, static, v, c, default⟩, rfl, rfl, rfl, fun _ => ⟨m, n⟩, fun _ => .inl x⟩
    · exact ⟨⟨pk, ⟨k.name, [], [], [.mk 0 (.ptr .void)], false, .none⟩, static, v, c, default⟩, rfl, rfl, rfl, fun x => absurd x b, fun _ => .inr ⟨by simp [bind, site, Words.T.refers, guard, failure], b⟩⟩
  choose E e1 e2 e3 e4 e5 using pick
  refine ⟨E, fun s => executes_met fun _ m p' g r' l b z => ?_, fun R Q sh known a ι ν s Φ x y ex pre => ?_⟩
  · cases prim.symm.trans l
    rw [e1] at m b; rw [e3] at b
    rcases e5 _ m with ⟨n, q⟩ | ⟨q, -⟩ <;> cases q.symm.trans b
    obtain ⟨⟨N, M, pos, base, pl⟩, sl⟩ := met _ z
    simp only [if_neg n]
    exact text_met pl (e1 s.env ▸ sv) z sl _
  · obtain ⟨b, z, go⟩ := H R Q sh known a ι ν s x y pre
    obtain ⟨m, n⟩ := e4 _ b
    rcases e5 _ m with ⟨nb, q⟩ | ⟨-, q⟩; swap; · exact absurd b q
    have := ex (e1 s.env ▸ mem) (e1 s.env ▸ m) p _ _ prim (by rw [e1, e3]; exact q) z
    rw [if_neg nb] at this
    obtain ⟨t, a, res, b⟩ := go Φ _ (e1 _) (e2 _) (by rw [n, e3]) this
    exact ⟨t, res, a, b⟩

/-- The call `nm` of a text acts on what is given, and what it does is what the plan says. -/
def Via (T : Target) (pk : Package) (P0 : Edge.Program) (nm : String) (k : Call) (P : Link.Plan) (s : St (impl h lanes)) (gs : List Given) (r : Option ℕ) : Prop :=
  ∃ (Q : List W → Prop) (R : List W → List W → Prop) (x : (ℕ → ℕ → W) → List W) (Y : (ℕ → List W) → List W) (W' : List ℕ), (∀ g ∈ gs, g.unit ≤ 8) ∧
    (∀ X, Serving T pk X → ∀ b, ∃ u : Sum, u.name = nm ∧ u.ret = r.isSome ∧ Acting P0 X u Q R ∧ Match s.env b u gs ∧
      (∀ z, inputs s.mem s.env z u (u.params.zip gs.zipIdx) = x z) ∧ (∀ o, outputs o (u.params.zip gs.zipIdx) = Y o) ∧ ∀ c ∈ changed (u.params.zip gs.zipIdx), c ∈ W') ∧
    (∀ z, Q (x z)) ∧ ∀ t z o v, R (x z) (Y o ++ (r.map fun _ => v).toList) → Outcome s t gs r W' o v → Post k P s t

theorem crosses_via {pk : Package} {P0} (mem : pk ∈ T.packages) (prog : ∃ v c, P0 = pk.program v c) (sv : ∃ X, Serving T pk X) (name : (ℕ → Data) → String) (static : Option String) {p : Prim}
    (gs : (ℕ → Data) → List Given) (r : Option ℕ) (prim : F.prims.lookup k.name = some p) (met : ∀ env, Sized env (gs env) → Layable env (gs env))
    (H : ∀ R Q sh known a ι ν (s : St (impl h lanes)), (impl h lanes).act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) →
      Bound F.name pk (name s.env) static p k (gs s.env) r ∧ Sized s.env (gs s.env) ∧ Via T pk P0 (key (name s.env) static []) k P s (gs s.env) r) :
    Crosses h lanes T k P :=
  crosses mem prog sv name static gs r prim met fun R Q sh known a ι ν s x y pre =>
    have ⟨b, z, _, _, _, _, _, sm, act, q, post⟩ := H R Q sh known a ι ν s x y pre
    ⟨b, z, fun _ e e1 e2 e3 run =>
      have ⟨t, z, o, v, a, b, c⟩ := text_acts run sm (by rw [e1, e2, e3]; exact act) q
      ⟨t, a, post t z o v b c⟩⟩

/-- The word code of an architecture. -/
def pkg (arm : Bool) : Package := if arm then Arm64.package else Amd64.package
theorem pkg_mem (arm b) : pkg arm ∈ (target arm b).packages := by cases arm <;> exact .head _
theorem pkg_serving (arm T) : ∃ X, Serving T (pkg arm) X := ⟨fun _ _ _ => none, fun _ => ⟨fun _ => none, fun _ => 0⟩, fun d m e => absurd e (by
  have : (pkg arm).funcs.all (·.body != .none) := by cases arm <;> decide +kernel
  simpa using List.all_eq_true.1 this d m)⟩
theorem text_prog (arm) (t : Tie.Text) : ∃ v c, t.program arm = (pkg arm).program v c := by
  cases t <;> cases arm
  exacts [⟨_, _, Elements.textOn_false⟩, ⟨_, _, Elements.textOn_true⟩, ⟨_, _, Modulus.textOn_false⟩, ⟨_, _, Modulus.textOn_true⟩, ⟨_, _, rfl⟩, ⟨_, _, Bits.arm.symm⟩]

/-! ## Givens -/

/-- n cells from a on; nine words with a number; room for a number. -/
def cellsAt (a n : ℕ) : Given := { content := .cells [(0, a, n)], size := some (8 * n) }
def numberOf (x : Trace.Arg) : Given := { content := .number x, size := some 72 }
def resultAt (n : ℕ) (o : Option ℕ := none) : Given := { content := .nothing, size := some 72, back := some (n, .number), «on» := o }

theorem input_cells (mem env z a n) : (cellsAt a n).input mem env z n = (Link.span a n).map mem := by
  simp only [Given.input, cellsAt, Link.span, List.map_map]
  exact List.map_congr_left fun t ht => by simp [List.find?, List.mem_range.1 ht]
theorem input_number (mem env z) (g : Given) {x} (e : g.content = .number x) (u : g.unit = 8) (o : g.off = 0) : g.input mem env z 9 = Link.nine (value env x).number := by
  simp only [Given.input, Given.elements, e, u, o, Nat.zero_div, List.drop_zero]
  rw [List.take_of_length_le (by simp [Link.nine]), List.map_map]
  exact List.map_id'' (fun w => by simp [Nat.mod_eq_of_lt w.isLt]) _

theorem input_numberOf (mem env z x) : (numberOf x).input mem env z 9 = Link.nine (value env x).number := input_number _ _ _ _ rfl rfl rfl

/-- Objects of cells that are single runs can be laid out. -/
theorem placed_runs {gs : List Given} (unit : ∀ g ∈ gs, g.unit = 1 ∨ g.unit = 2 ∨ g.unit = 4 ∨ g.unit = 8) (flat : ∀ g ∈ gs, g.pointer → ¬ g.data → ∃ a n, g.runs = [(0, a, n)] ∧ g.size = some (8 * n)) :
    ∃ N M pos base, Placed gs N M pos base := by
  have : ∃ N, ∀ g ∈ gs, ∀ r ∈ g.runs, r.2.1 + r.2.2 ≤ N := ⟨((gs.flatMap (·.runs)).map fun r => r.2.1 + r.2.2).sum, fun g hg r hr =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨r, List.mem_flatMap.2 ⟨g, hg, hr⟩, rfl⟩)⟩
  obtain ⟨N, hN⟩ := this
  obtain ⟨base, p⟩ := placed_flat (N := N) unit fun g hg a b =>
    have ⟨a, n, r, s⟩ := flat g hg a b
    ⟨a, Given.flat_one r s (hN g hg (0, a, n) (by simp [r]))⟩
  exact ⟨_, _, _, _, p⟩

open Tie in
/-- Unfolds `Match` and its neighbours on lists that are written out. -/
macro "matched" : tactic => `(tactic| (simp +contextual [Match, One, Two, Sep, Through, fn, cellsAt, numberOf, resultAt, Given.pointer, Given.data, Given.runs, Given.bytes, Given.elements, Link.nine, List.zipIdx_cons] <;> try omega))

end NistP.GoSmall.Seam
