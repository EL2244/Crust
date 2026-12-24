import NistP.GoSmall.Seam.Units.Fields
import NistP.GoSmall.Seam.Units.Six
import NistP.GoSmall.Seam.Units.Three
/-! # The calls of units are runs of their code -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
set_option maxRecDepth 100000

/-- The declarations of the units, with their numbers of arguments. -/
def declared (P : Package) (ty : Words.T) (name : String) (n : ℕ) : Bool := P.funcs.any fun d => d.name = name ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧
  d.params.map (·.2) = ty :: ((d.params.drop 1).map (·.2 matches .int _ true)).map (.int 64) ∧ d.params.length = n + 1

theorem decls_of {V : Trace.Vector} {P ty} (ar : String → ℕ) (a : V.units.all fun u => declared P ty (u ++ V.suffix) (ar u) && ar u ≤ 16) (b : ∀ u l t, V.task u (fun _ => 0) l = some t → l.length = ar u) :
    ∀ u ∈ V.units, ∃ d ∈ P.funcs, d.name = u ++ V.suffix ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧ ∃ ts : List Bool, d.params.map (·.2) = ty :: ts.map (.int 64) ∧ ts.length ≤ 16 ∧
      ∀ l t, V.task u (fun _ => 0) l = some t → l.length = ts.length := fun u hu => by
  have := List.all_eq_true.1 a u hu
  simp only [declared, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨d, hd, x1, x2, x3, x4, x5, x6⟩, y⟩ := this
  exact ⟨d, hd, x1, x2, x3, x4, _, x5, by simp; omega, fun l t e => by simp [b u l t e]; omega⟩

def planesArity (u : String) : ℕ := if u = "mul" ∨ u = "wide" then 6 else if u = "move" then 4 else if u = "double" then 3 else 5
def pairsArity (u : String) : ℕ := if u = "mul" ∨ u = "sum" then 5 else if u = "double" then 2 else 4
def triosArity (u : String) : ℕ := if u = "products" ∨ u = "sum" then 5 else if u = "double" then 2 else 4
theorem planes_arity (big) (u l t) (e : (planes big).task u (fun _ => 0) l = some t) : l.length = planesArity u := by
  simp only [planes, Planes.task, Planes.blocks] at e
  split at e <;> (try split_ifs at e) <;> cases e <;> first | contradiction | simp [planesArity, *]
theorem pairs_arity (big) (u l t) (e : (Trace.pairs big).task u (fun _ => 0) l = some t) : l.length = pairsArity u := by
  simp only [Trace.pairs, Pairs.task, Planes.blocks] at e
  split at e <;> (try split_ifs at e) <;> cases e <;> simp [pairsArity, *]
theorem trios_arity {c L w r} (u l t) (e : (Trios.vector c L w r).task u (fun _ => 0) l = some t) : l.length = triosArity u := by
  simp only [Trios.vector] at e
  split at e <;> (try split_ifs at e) <;> first | (cases e; done) | simp [triosArity, *]

theorem run_in {P i n} (hP : P ≤ 12) (r : Planes.room i n) : ∀ x ∈ Planes.run P i n, x.1 + x.2 ≤ 12 * 1032 := fun x hx => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hk; simp only [Planes.room, decide_eq_true_eq] at r; dsimp only; omega
theorem blocks_in {P w d a b n q f j t} (hP : P ≤ 12) (e : Planes.blocks P w d a b n q f j = some t) : ∀ x ∈ t.beside, x.1 + x.2 ≤ 12 * 1032 := by
  obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  simp only [List.forall_mem_append]; exact ⟨⟨run_in hP c.1, run_in hP c.2.1⟩, run_in hP c.2.2.1⟩
theorem planes_beside (big) (u l t) (e : (planes big).task u (fun _ => 0) l = some t) : ∀ x ∈ t.beside, x.1 + x.2 ≤ 12 * 1032 := by
  have hP : (if big then 11 else 8) ≤ 12 := by split <;> omega
  simp only [planes, Planes.task] at e
  generalize (if big then 11 else 8) = P at e hP
  split at e <;> (try split_ifs at e) <;> first | exact blocks_in hP e | (cases e; first | exact fun _ hx => absurd hx List.not_mem_nil | exact run_in hP (by simp_all only [Bool.and_eq_true, and_true, true_and]; done) | exact run_in hP (by tauto)) | cases e
theorem pairs_beside (big) (u l t) (e : (Trace.pairs big).task u (fun _ => 0) l = some t) : ∀ x ∈ t.beside, x.1 + x.2 ≤ 12 * 1032 := by
  have hP : (if big then 10 else 8) ≤ 12 := by split <;> omega
  simp only [Trace.pairs, Pairs.task] at e
  generalize (if big then 10 else 8) = P at e hP
  split at e <;> (try split_ifs at e) <;> first | exact blocks_in hP e | (cases e; nofun) | cases e
theorem around_in {L i n} (hL : L ≤ 9) (r : i + n ≤ 676) : ∀ x ∈ Trios.around L i n, x.1 + x.2 ≤ 192 + 9 * 680 := fun x hx => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hk; dsimp only; omega
theorem trios_beside {c L w r} (hL : L ≤ 9) (u l t) (e : (Trios.vector c L w r).task u (fun _ => 0) l = some t) : ∀ x ∈ t.beside, x.1 + x.2 ≤ 192 + 9 * 680 := by
  simp only [Trios.vector, Trios.products, Trios.sum, Trios.move, Trios.steps, Trios.double] at e
  split at e <;> (try split_ifs at e) <;> cases e <;> first | exact fun _ hx => absurd hx List.not_mem_nil | skip
  all_goals (try simp only [List.forall_mem_append]); (repeat' apply And.intro) <;> exact around_in hL (by omega)

theorem flat_ready {F : Forms} {p text abi b} (S : Served F.vec p text abi) (ht : text ∈ (amd64 b).texts) (v : F.vec.aside = 0 ∧ F.vec.first = 0 ∧ F.vec.size = 12 * 1032 ∧ F.vec.stride = 1032)
    (a : ∀ u, (abi u).a64 = false ∧ (abi u).below ≤ room ∧ (abi u).fixed = [])
    (pr : ∀ u ∈ F.vec.units ++ ["scan"], (F.prims.lookup (u ++ F.vec.suffix)).any (fun p => p.written = [] ∧ p.result = "" ∧ p.over = none) ∧ (text.labels.lookup ("Lgo_" ++ (u ++ F.vec.suffix).toLower)).isSome)
    (ar : String → ℕ) (d : F.vec.units.all fun u => declared X86.package flatType (u ++ F.vec.suffix) (ar u) && ar u ≤ 16) (n : ∀ u l t, F.vec.task u (fun _ => 0) l = some t → l.length = ar u)
    (bs : ∀ u l t, F.vec.task u (fun _ => 0) l = some t → ∀ x ∈ t.beside, x.1 + x.2 ≤ 12 * 1032) :
    Ready (amd64 b) F p flatType text abi X86.package :=
  ⟨S, ⟨ht, texts_sane false b _ ht⟩, .tail _ (.head _), ⟨by rw [v.1]; omega, fun u => by simp [(a u).2.2], v.2.2.1 ▸ bs⟩, fun u => ⟨(a u).1, (a u).2.1, fun _ => rfl, by simp [(a u).2.2]⟩, nofun, by rw [v.2.2.1]; decide,
    fun _ _ _ vs gr e => let ⟨g, _, x, y, _⟩ := flat_space v.1 v.2.1 v.2.2.1 v.2.2.2 vs gr e; ⟨g, x, y⟩, pr, decls_of ar d n⟩

theorem trio_ready {F : Forms} {p b} (S : Served F.vec p (Asm.armFor (Bool.toNat b)) (triosAbi b.toNat)) (v : F.vec.aside = 186 ∧ F.vec.first = 192 ∧ F.vec.size = 192 + 9 * 680 ∧ F.vec.stride = 680)
    (pr : ∀ u ∈ F.vec.units ++ ["scan"], (F.prims.lookup (u ++ F.vec.suffix)).any (fun p => p.written = [] ∧ p.result = "" ∧ p.over = none) ∧ ((Asm.armFor b.toNat).labels.lookup ("Lgo_" ++ (u ++ F.vec.suffix).toLower)).isSome)
    (d : F.vec.units.all fun u => declared A64.package trioType (u ++ F.vec.suffix) (triosArity u) && triosArity u ≤ 16) (n : ∀ u l t, F.vec.task u (fun _ => 0) l = some t → l.length = triosArity u)
    (bs : ∀ u l t, F.vec.task u (fun _ => 0) l = some t → ∀ x ∈ t.beside, x.1 + x.2 ≤ 192 + 9 * 680) :
    Ready (arm64 b) F p trioType (Asm.armFor b.toNat) (triosAbi b.toNat) A64.package :=
  ⟨S, ⟨.tail _ (.head _), texts_sane true b _ (.tail _ (.head _))⟩, .tail _ (.head _), ⟨by rw [v.1, v.2.2.1]; omega, fun u => by rw [v.2.2.1]; unfold triosAbi; split <;> simp, v.2.2.1 ▸ bs⟩,
    fun u => by unfold triosAbi; split <;> simp [arm64, room, trioType], fun _ _ _ => ⟨v.1, _, rfl⟩, by rw [v.2.2.1]; decide,
    fun _ _ _ vs gr e => let ⟨g, _, _, x, y, _⟩ := trio_space v.1 v.2.1 v.2.2.1 v.2.2.2 vs gr e; ⟨g, x, y⟩, pr, decls_of _ d n⟩

theorem planesAbi_ok (u) : (planesAbi u).a64 = false ∧ (planesAbi u).below ≤ room ∧ (planesAbi u).fixed = [] := by unfold planesAbi; split_ifs <;> simp [Asm.scanAbi, room]
theorem pairsAbi_ok (u) : (pairsAbi u).a64 = false ∧ (pairsAbi u).below ≤ room ∧ (pairsAbi u).fixed = [] := by unfold pairsAbi; split_ifs <;> simp [room]

/-- The relations of units and lookups. -/
abbrev spaced : Rel → Prop := (· matches .unit .. | .look ..)

theorem part_planes384 (h : Pair P384 (forms384 (planes false))) (b) : Part h true (amd64 b) spaced :=
  part_vector (flat_ready planes384_served (.head _) ⟨rfl, rfl, rfl, rfl⟩ planesAbi_ok (by decide +kernel) planesArity (by decide +kernel) (planes_arity false) (planes_beside false)) (planes_scanned rfl)
theorem part_planes521 (h : Pair P521 (forms521 (planes true))) (b) : Part h true (amd64 b) spaced :=
  part_vector (flat_ready planes521_served (.head _) ⟨rfl, rfl, rfl, rfl⟩ planesAbi_ok (by decide +kernel) planesArity (by decide +kernel) (planes_arity true) (planes_beside true)) (planes_scanned rfl)
theorem part_pairs384 (h : Pair P384 (forms384 (Trace.pairs false))) (b) : Part h true (amd64 b) spaced :=
  part_vector (flat_ready pairs384_served (.tail _ (.head _)) ⟨rfl, rfl, rfl, rfl⟩ pairsAbi_ok (by decide +kernel) pairsArity (by decide +kernel) (pairs_arity false) (pairs_beside false)) (pairs_scanned rfl)
theorem part_pairs521 (h : Pair P521 (forms521 (Trace.pairs true))) (b) : Part h true (amd64 b) spaced :=
  part_vector (flat_ready pairs521_served (.tail _ (.head _)) ⟨rfl, rfl, rfl, rfl⟩ pairsAbi_ok (by decide +kernel) pairsArity (by decide +kernel) (pairs_arity true) (pairs_beside true)) (pairs_scanned rfl)
theorem part_trios384 (h : Pair P384 (forms384 trios384)) (b) : Part h true (arm64 b) spaced :=
  part_vector (trio_ready (trios384_served _ (Bool.toNat_lt b)) ⟨rfl, rfl, rfl, rfl⟩ (by cases b <;> decide +kernel) (by decide +kernel) trios_arity (trios_beside (by decide))) (trios_scanned (d := A64.«scan384») rfl (by decide) ⟨by simp [A64.package], rfl, rfl, rfl, rfl, rfl⟩)
theorem part_trios521 (h : Pair P521 (forms521 trios521)) (b) : Part h true (arm64 b) spaced :=
  part_vector (trio_ready (trios521_served _ (Bool.toNat_lt b)) ⟨rfl, rfl, rfl, rfl⟩ (by cases b <;> decide +kernel) (by decide +kernel) trios_arity (trios_beside (by decide))) (trios_scanned (d := A64.«scan521») rfl (by decide) ⟨by simp [A64.package], rfl, rfl, rfl, rfl, rfl⟩)

variable {F : Forms} {C : Curve} (h : Pair C F) {lanes : Bool}

/-- Without lanes, no call has these relations. -/
theorem part_plain (T) : Part h false T spaced := fun k Q e _ _ r => by
  have n : k.name ∈ F.vec.names := by
    have := Tie.own_theorems e
    revert this r; cases Q.rel <;> simp [Vector.names] <;> intros <;> simp_all
  rw [plan, if_pos n] at e
  cases e

theorem part_six (arm b) : Part h lanes (target arm b) (· matches .six ..) := fun k Q e _ td r => by
  obtain ⟨u, p, n, hr⟩ : ∃ u p n, Q.rel = .six u p n := by revert r; cases Q.rel <;> simp
  cases arm <;> exact crosses_six e td hr

theorem part_three' (arm b) : Part h lanes (target arm b) (∃ g, · = .three g) := by cases arm; exacts [part_three_amd64 h b, part_three h b]

end NistP.GoSmall.Seam
