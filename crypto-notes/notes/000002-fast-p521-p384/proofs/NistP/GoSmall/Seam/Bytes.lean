import NistP.GoSmall.Seam.Both
/-! # Bytes, lists and results by element -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
deriving instance DecidableEq for Form, Site

def sited (curve : String) (P : Package) (name target : String) (S : Site) (d : Decl) : Bool := d.name == name && d.body != .none && site P d none target == some S &&
  (target == "shape.digits" || (S.forms.filterMap fun | .glob g _ => some g | _ => none).all fun g => g.toList.tails.any (curve.toList.isPrefixOf ·))
def Sited (curve : String) (P : Package) (name target : String) (S : Site) : Prop := ∃ d ∈ P.funcs, sited curve P name target S d

/-- Functions that follow one another in the package. -/
def row (P : Package) (first : String) (l : List (Decl → Bool)) : Bool :=
  let r := P.funcs.dropWhile (·.name != first)
  l.length ≤ r.length && (l.zip r).all fun x => x.1 x.2
theorem row_spec {P first l} (h : row P first l) : ∀ f ∈ l, ∃ d ∈ P.funcs, f d := fun f hf => by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  exact ⟨_, (List.dropWhile_sublist _).subset (List.getElem_mem (hi.trans_le h.1)), h.2 (l[i], _) (List.mem_iff_getElem.2 ⟨i, by simp; omega, List.getElem_zip⟩)⟩

theorem Sited.bound {curve P name p} {k : Call} {S g n gs r} (s : Sited curve P name k.name S) (a : hand P p k S S.forms.zipIdx k.args k.first = some (g, n)) (i : S.into = none)
    (v : (p.result == "dat") = S.value) (t : (p.result == "table") = false) (c : n + S.value.toNat = k.first + k.count) (l : g.length = S.params.length)
    (m : (List.range S.params.length).mapM (g.lookup ·) = some gs) (hr : r = if S.value then some n else none) : Bound curve P name none p k gs r := by
  obtain ⟨d, md, s⟩ := s
  simp only [sited, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at s
  refine ⟨d, md, s.1.1.1, s.1.1.2, ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨S, s.1.2, Option.bind_eq_some_iff.2 ⟨(), if_pos s.2, Option.bind_eq_some_iff.2 ⟨(g, n), a, Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp [i, v, t, c]),
    Option.bind_eq_some_iff.2 ⟨(), if_pos (by simp [i, l]), Option.bind_eq_some_iff.2 ⟨gs, by simpa [i] using m, by simp [hr]⟩⟩⟩⟩⟩⟩

abbrev arr (n bits : ℕ) : T := .ptr (.array n (.int bits false))
abbrev cut (bits : ℕ) : T := .slice (.int bits false)
def bytesAt (a n : ℕ) : Given := { content := .bytes (.dat a), unit := 1, size := some n }
def itemsAt (l : List Trace.Arg) (u : ℕ) : Given := { content := .items l, unit := u, size := some (l.length * u) }
def eachAt (f n u : ℕ) : Given := { content := .nothing, unit := u, size := some (n * u), back := some (f, .each) }

theorem give_bytes {k a n r} : give false k (arr n 8) (cut 8) (.dat a :: r) = some (bytesAt a n, r) := 
  congrArg (fun x => some (({ content := .bytes (.dat a), unit := 1, size := some x } : Given), r)) (Nat.mul_one n)
theorem give_number {k a r} : give false k (arr 9 64) (arr 9 64) (.dat a :: r) = some (numberOf (.dat a), r) := rfl
theorem give_items {k bits} {l r : List Trace.Arg} (hb : bits = 8 ∨ bits = 16) (l0 : 0 < l.length) (s : l.all (· matches .int _ | .const _ | .dat _)) :
    give false k (arr l.length bits) (cut bits) (.items l.length :: (l ++ r)) = some (itemsAt l (bits / 8), r) := by
  have p : pieces (.array l.length (.int bits false)) 0 (.items l.length :: (l ++ r)) = ([], .items l.length :: (l ++ r)) := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos l0
    refine if_neg fun c => ?_
    have := c.2.1
    cases a <;> simp at this s
  rcases hb with rfl | rfl <;> (conv_lhs => whnf) <;> erw [p] <;>
    exact (if_pos ⟨by simp [T.unit, T.bytes], by simp, by simp [T.unit], by simp [T.unit], by rw [List.take_left']; exacts [s, rfl]⟩).trans (by simp [itemsAt, T.unit])

theorem input_bytes (mem env z a) {n} (l : (env a).asBytes.length = n) : (bytesAt a n).input mem env z n = byteWords (env a).asBytes := by
  simp only [Given.input, bytesAt, Given.elements, value, Nat.zero_div, List.drop_zero, byteWords]
  rw [List.take_of_length_le (by simp [l]), List.map_map]
  exact List.map_congr_left fun b _ => by simp [Nat.mod_eq_of_lt b.toNat_lt]
theorem input_items (mem env z l u) : (itemsAt l u).input mem env z l.length = l.map fun x => .ofNat 64 ((value env x).number % 256 ^ u) := by
  simp only [Given.input, itemsAt, Given.elements, Nat.zero_div, List.drop_zero]
  rw [List.take_of_length_le (by simp), List.map_map]; rfl

theorem key_none (f) : f = key f none [] := by simp [key]
theorem flat_single (y : List W) : (y.map ([·])).flatten = y := by induction y <;> simp_all

theorem lookup_each (l : List W) (f : ℕ) (rest : List (ℕ × Data)) : (∀ j (h : j < l.length), ((l.zipIdx.map fun x => (f + x.2, Data.num x.1.toNat)) ++ rest).lookup (f + j) = some (.num l[j].toNat)) ∧
    ∀ i < f, ((l.zipIdx.map fun x => (f + x.2, Data.num x.1.toNat)) ++ rest).lookup i = rest.lookup i := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    have e : ((a :: l).zipIdx.map fun x => (f + x.2, Data.num x.1.toNat)) = (f, .num a.toNat) :: l.zipIdx.map fun x => (f + 1 + x.2, Data.num x.1.toNat) := by
      rw [List.zipIdx_cons, List.map_cons, List.zipIdx_succ, List.map_map]
      exact congrArg _ (List.map_congr_left fun x _ => by simp; omega)
    rw [e]
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        rw [List.cons_append, List.lookup_cons, show (f + (j + 1) == f) = false by simp, show f + (j + 1) = f + 1 + j by omega]
        exact (ih (f + 1)).1 j (by simpa using hj)
    · rw [List.cons_append, List.lookup_cons, show (i == f) = false by simp; omega]
      exact (ih (f + 1)).2 i (by omega)

variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool}

theorem post_each {name args f n rel ins} {s t : St (impl h lanes)} {y : List W} (hr : ∀ y, rel.data y = .num (val 64 y)) (l : y.length = n) (m : ∀ c, t.mem c = s.mem c)
    (e : t.env = fun j => ((y.zipIdx.map fun x => (f + x.2, Data.num x.1.toNat)).lookup j).getD (s.env j))
    (r : Rel.holds C.toParams F rel (List.map (·.read s.mem s.env) ins) (y.map ([·]))) : Post ⟨name, args, f, n⟩ ⟨rel, ins, [], 1, []⟩ s t := by
  have k := lookup_each y f []
  rw [List.append_nil] at k
  refine ⟨y.map ([·]), r, fun a _ _ => m a, by simpa using l, fun j hj => ⟨by simp, ?_⟩, fun i hi => ?_⟩
  · simp only [e, hr, k.1 j (by simpa using hj)]; simp [val]
  · rcases hi with hi | hi
    · simp only [e, k.2 i hi]; rfl
    · obtain rfl : y = [] := List.length_eq_zero_iff.1 (l.trans hi)
      simp [e]

theorem post_one {name args f w rel ins} {s t : St (impl h lanes)} {y : List W} (l : y.length = w) (m : ∀ c, t.mem c = s.mem c)
    (e : t.env = fun j => ([(f, rel.data y)].lookup j).getD (s.env j))
    (r : Rel.holds C.toParams F rel (List.map (·.read s.mem s.env) ins) [y]) : Post ⟨name, args, f, 1⟩ ⟨rel, ins, [], w, []⟩ s t := by
  refine ⟨[y], r, fun a _ _ => m a, rfl, fun j hj => ?_, fun i hi => ?_⟩
  · obtain rfl : j = 0 := by simpa using hj
    simp [e, l]
  · simp [e, List.lookup, show (i == f) = false by simp at hi ⊢; omega]

theorem before_data {name args f n R Q sh known a ι ν} {s : St (impl h lanes)} (hn : name ∈ dataNames) (n0 : 0 < n) (e : (impl h lanes).act known ⟨name, args, f, n⟩ = some a)
    (b : Before (impl h lanes) (ideal C R Q sh) ⟨name, args, f, n⟩ a ι ν s) : Known F C.p lanes args ι s.env ∧ asks C Q sh name (args.map (·.ideal ι)) ∧
      (name ≠ "length" → ∀ h o len, .tab h o len ∈ args → (ι h)[1]? = some len) := by
  obtain ⟨-, l, j, o, nd⟩ := act_data h (.tail _ (.tail _ hn)) e
  rw [meant_data _ hn] at o
  exact ⟨b.data, b.outs name 0 args (o ▸ List.mem_map_of_mem (List.mem_range.2 n0)), fun ne h o len m => b.needs _ (nd ne h o len m)⟩

set_option exponentiation.threshold 600 in
set_option maxRecDepth 100000 in
/-- Members of a list of bytes are below 256. -/
theorem read_items {args ι} {mem : ℕ → W} {env} {x : List Trace.Arg} (K : Known F C.p lanes args ι env) (m : x ⊆ args) (s : x.all (fun | .dat _ => true | .const b => b < 256 | _ => false))
    (p : ∀ b ∈ x.map (·.ideal ι), ∃ n < 256, b = [n]) : (x.map fun a => BitVec.ofNat 64 ((value env a).number % 256 ^ 1)) = ((x.map In.word).map (·.read mem env)).flatten := by
  simp only [List.map_map, Function.comp_def, In.read, ← List.flatMap_def, List.flatMap_singleton', ← List.map_eq_flatMap]
  refine List.map_congr_left fun b hb => ?_
  obtain ⟨k, lt, e⟩ := p _ (List.mem_map_of_mem (f := (·.ideal ι)) hb)
  have := List.all_eq_true.1 s b hb
  rw [(number K (m hb) (by cases b <;> first | rfl | exact decide_eq_true ((of_decide_eq_true this).trans (by decide)) | cases this) e).1, Nat.pow_one, Nat.mod_eq_of_lt lt]

theorem plain_items {x : List Trace.Arg} (s : x.all (fun | .dat _ => true | .const b => b < 256 | _ => false)) : x.all (· matches .int _ | .const _ | .dat _) :=
  List.all_eq_true.2 fun a ha => by have := List.all_eq_true.1 s a ha; cases a <;> simp_all

open Tie in
macro "matched''" : tactic => `(tactic| (simp +contextual [Match, One, Two, Sep, Through, fn, numberOf, resultAt, bytesAt, itemsAt, eachAt, tableAt, Given.pointer, Given.data, Given.runs, Given.bytes, Given.elements, value, Link.nine, List.zipIdx_cons, -Prod.forall] <;> try omega))

end NistP.GoSmall.Seam
