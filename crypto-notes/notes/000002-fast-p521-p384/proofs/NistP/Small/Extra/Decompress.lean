import NistP.Small.Extra.Paths
import NistP.Small.Check.ExtraDecompress
import NistP.Small.Extra.Lift
/-! # fastp_decompress (statement, and what its tree gives) -/
namespace NistP.Small.Extra
open Classical NistP.SmallBase NistP.SmallBase.Trace Expect

/-- The points of the compressed strings, each as x ‖ y -/
noncomputable def expanded (C : Curve) (cs : List Bytes) : Bytes := cs.flatMap fun c => ((C.decodeC c).map C.encodeXY).getD []
/-- All strings decode (SEC 1, 2.3.4), or the output is zero and the status 1. -/
def Decompressed (C : Curve) (cs : List Bytes) (out : List (List ℕ)) : Prop :=
  out = if ∀ c ∈ cs, (C.decodeC c).isSome then [0] :: shown (expanded C cs) else refusal (2 * C.bytes * cs.length)
/-- The same, with z after a failure -/
def Expanded (C : Curve) (cs : List Bytes) (z out : List (List ℕ)) : Prop := out = if ∀ c ∈ cs, (C.decodeC c).isSome then [0] :: shown (expanded C cs) else [1] :: z
/-- The inputs from h on are the strings cs. -/
def Packed (C : Curve) (ι : ℕ → List ℕ) (h : ℕ) (cs : List Bytes) : Prop := ∀ j (l : j < cs.length), ι (h + j) = values cs[j] ∧ cs[j].length = C.bytes + 1

section
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g) (K : Consts)
include H
theorem abscissa_map (j) : g (abscissa S K j) = abscissa T K j := by simp [abscissa, f_map H, H.call, H.inp, Function.comp_def]
theorem lifting_map {bad bad'} (hb : RTree.map g bad = bad') : ∀ l done, (lifting S K bad l done).map g = lifting T K bad' l (done.map g)
  | [], _ => by simp [lifting, RTree.map, H.num]
  | c :: r, done => by
    have a := run_map K H c.run (handed S K c.points) H.inp
    rw [show Expect.pairs g (handed S K c.points) = handed T K c.points by simp [Expect.pairs, handed, H.num, H.inp]] at a
    simp only [lifting, a, vals_map, needs_map, nth_map H]
    have fold : ∀ (l : List ℕ) {u v}, RTree.map g u = v → (l.foldr (fun j next => .fork [] (f S "below" [abscissa S K j, S.num K.p]) next bad) u).map g =
        l.foldr (fun j next => .fork [] (f T "below" [abscissa T K j, T.num K.p]) next bad') v := fun l _ _ e => by
      induction l with
      | nil => exact e
      | cons j l ih => simp only [List.foldr_cons, RTree.map, ih, hb, f_map H, abscissa_map H, H.num, List.map_cons, List.map_nil]
    exact fold _ (by simp [RTree.map, hb, lifting_map hb r, onNeeds])
end

def decompressing (K : Consts) (count : ℕ) (l : List Lot) : Trees :=
  ⟨fun _ _ _ S => decompress S K count l, fun _ _ _ _ _ _ _ _ _ H => lifting_map H K (by simp [RTree.map, H.num]) l [], rfl, fun _ _ => rfl⟩

variable [rt : Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- Run i lifts n points whose x are below p. -/
def Lifts (C : Curve) (R : C.S) (K : Consts) (i n : ℕ) : Prop := ∀ ι (cs : List Bytes), cs.length = n → Packed C ι 60 cs → ι 13 = [K.b] → (∀ c ∈ cs, beNat c.tail < C.p) →
  ∃ N v, program (real C.p (ideal C R) ι) K i = .ret N v ∧ (∀ x ∈ N, (ideal C R).pre x.1 x.2) ∧ Decompressed C cs v

/-- The lots take the points from first on in their order; the others that they are given repeat these. -/
def Deals (count : ℕ) : ℕ → List Lot → Bool
  | first, [] => first == count
  | first, c :: r => c.points.take c.kept == List.range' first c.kept && c.points.all (List.range' first c.kept).contains && first + c.kept ≤ count && Deals count (first + c.kept) r

omit rt in
theorem below_of {c : Bytes} (h : (C.decodeC c).isSome) : beNat c.tail < C.p ∧ (((C.decodeC c).map C.encodeXY).getD []).length = 2 * C.bytes := by
  obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ne, rfl⟩ := Curve.decodeC_eq_some_iff.1 e
  obtain ⟨x, y, a⟩ := exists_isAff ne
  rw [e, Curve.encodeC_of_isAff a, Option.map_some, Option.getD_some, Curve.encodeXY_of_isAff a]
  exact ⟨by rw [List.tail_cons, beNat_beBytes (Curve.val_lt_bytes x)]; exact x.val_lt, by simp; omega⟩

theorem abscissa_real (k : K.size = C.bytes) {cs j} (p : Packed C ι 200 cs) (l : j < cs.length) : abscissa (S) K j = [beNat cs[j].tail] := by
  obtain ⟨e, n⟩ := p j l
  have := load_real (C := C) (R := R) (K := K) (ι := fun _ => values cs[j].tail) (h := 0) rfl (by simp [n, k])
  refine Eq.trans (congrArg (fun l => ((D).fn "load" l).getD 0 []) (List.map_congr_left fun i _ => ?_)) this
  show ((ι (200 + j)).map ([·])).getD (1 + i) [] = ((values cs[j].tail).map ([·])).getD i []
  rw [e]; cases cs[j] <;> simp [values, Nat.add_comm 1]

theorem lifting_real (k : K.Of C R) {cs z} (p : Packed C ι 200 cs) : ∀ (l : List Lot) (first : ℕ), Deals cs.length first l = true → (∀ c ∈ l, Lifts C R K c.run c.points.length) →
    (∀ c ∈ cs.take first, (C.decodeC c).isSome) →
    ∃ out, (lifting (S) K (.ret [] ([1] :: z)) l (shown (expanded C (cs.take first)))).Holds (D) out ∧ Expanded C cs z out
  | [], first, d, _, ok => by
    obtain rfl : first = cs.length := by simpa [Deals] using d
    rw [List.take_length] at ok ⊢
    exact ⟨_, ⟨by simp, rfl⟩, (if_pos ok).symm⟩
  | c :: r, first, d, lifts, ok => by
    simp only [Deals, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem, List.mem_range'_1] at d
    obtain ⟨⟨⟨d1, d2⟩, d4⟩, d5⟩ := d
    have bad : (¬ ∀ c ∈ cs, (C.decodeC c).isSome) → ∃ out, RTree.Holds (D) (.ret [] ([1] :: z)) out ∧ Expanded C cs z out :=
      fun h => ⟨_, ⟨by simp, rfl⟩, (if_neg h).symm⟩
    have lt (j) (hj : j ∈ c.points) : j < cs.length := by have := d2 j hj; omega
    simp only [lifting]
    generalize hn : RTree.fork _ _ _ _ = next
    suffices h : (∀ j (hj : j ∈ c.points), beNat (cs[j]'(lt j hj)).tail < C.p) → ∃ out, next.Holds (D) out ∧ Expanded C cs z out by
      have go : ∀ u : List ℕ, (∀ j ∈ u, j ∈ c.points) → (∀ j (hj : j ∈ c.points), j ∈ u ∨ beNat (cs[j]'(lt j hj)).tail < C.p) →
          ∃ out, (u.foldr (fun j next => RTree.fork [] (f (S) "below" [abscissa (S) K j, (S).num K.p]) next (.ret [] ([1] :: z))) next).Holds (D) out ∧ Expanded C cs z out := by
        intro u
        induction u with
        | nil => exact fun _ a => h fun j hj => (a j hj).resolve_left nofun
        | cons j u ih =>
          intro a b
          have hj := a j (.head _)
          rw [List.foldr_cons, abscissa_real k.size p (lt j hj), num_real, k.p, show ∀ a b, f (S) "below" [[a], [b]] = [if a < b then 1 else 0] from fun _ _ => rfl]
          by_cases x : beNat (cs[j]'(lt j hj)).tail < C.p
          · obtain ⟨o, o1, o2⟩ := ih (fun i hi => a i (.tail _ hi)) fun i hi => (b i hi).elim (fun m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ x)) .inl) .inr
            rw [num_real, k.p] at o1
            exact ⟨o, fork_if (by simp) (fun _ => o1) fun c => absurd x c, o2⟩
          · obtain ⟨o, o1, o2⟩ := bad fun all => x (below_of (all _ (List.getElem_mem _))).1
            exact ⟨o, fork_if (by simp) (fun c => absurd c x) fun _ => o1, o2⟩
      exact go _ (fun _ => id) fun _ h => .inl h
    intro low
    let ds := c.points.map (cs.getD · [])
    have at' (j) (hj : j ∈ c.points) : cs.getD j [] = cs[j]'(lt j hj) := by simp [List.getD_eq_getElem?_getD, lt j hj]
    obtain ⟨N, v, e, n, q⟩ := lifts c (.head _) (laid (handed (S) K c.points) ι) ds (List.length_map _) (fun j l => by
        have l : j < c.points.length := by simpa [ds] using l
        have : laid (handed (S) K c.points) ι (60 + j) = ι (200 + c.points[j]) := by
          have e : c.points.zipIdx.map (fun x => (60 + x.2, ι (200 + x.1))) = (List.range c.points.length).map fun j => (60 + j, ι (200 + c.points.getD j 0)) :=
            List.ext_getElem (by simp) fun i a _ => by simp at a; simp [List.getD_eq_getElem?_getD, a]
          simp only [laid, handed, inp_real, List.lookup, show (60 + j == 13) = false by simp; omega, e, lookup_range _ 60 _ j l]
          simp [List.getD_eq_getElem?_getD, l]
        simp only [this, ds, List.getElem_map, at' _ (List.getElem_mem l)]
        exact p _ _) rfl (by simp only [ds, List.forall_mem_map]; exact fun j hj => at' j hj ▸ low j hj)
    have part : ds.take c.kept = (cs.drop first).take c.kept := by
      rw [← List.map_take, d1]
      exact List.ext_getElem (by simp; omega) fun i a _ => by simp at a; simp [List.getD_eq_getElem?_getD, show first + i < cs.length by omega]
    subst hn
    rw [with_real, show (S).inp = ι from rfl, e]
    simp only [needs, vals, nth_real]
    by_cases all : ∀ c ∈ ds, (C.decodeC c).isSome
    · rw [q, if_pos all]
      have len : ∀ (u : List Bytes) m, (∀ c ∈ u, (C.decodeC c).isSome) → (expanded C u).take (2 * C.bytes * m) = expanded C (u.take m) := by
        intro u
        induction u with
        | nil => simp [expanded]
        | cons a u ih =>
          rintro (_ | m) h
          · simp [expanded]
          · have := (below_of (h a (.head _))).2
            simp only [expanded, List.flatMap_cons, List.take_succ_cons] at ih ⊢
            rw [List.take_append, List.take_of_length_le (by rw [this]; nlinarith), this, show 2 * C.bytes * (m + 1) - 2 * C.bytes = 2 * C.bytes * m by rw [Nat.mul_succ]; omega, ih m fun c hc => h c (.tail _ hc)]
      obtain ⟨o, o1, o2⟩ := lifting_real k p r (first + c.kept) d5 (fun c hc => lifts c (.tail _ hc)) (by
        rw [List.take_add, List.forall_mem_append, ← part]; exact ⟨ok, fun c hc => all c (List.mem_of_mem_take hc)⟩)
      refine ⟨o, ⟨n, 0, rfl, ?_⟩, o2⟩
      rw [if_neg (by simp), List.tail_cons, shown, shown, ← List.map_take, k.size, len _ _ all, part, ← List.map_append, expanded, expanded, ← List.flatMap_append, ← List.take_add]
      exact o1
    · obtain ⟨o, o1, o2⟩ := bad fun a => all (by simp only [ds, List.forall_mem_map]; exact fun j hj => at' j hj ▸ a _ (List.getElem_mem _))
      rw [q, if_neg all]
      exact ⟨o, ⟨n, 1, rfl, by rwa [if_pos one_ne_zero]⟩, o2⟩

theorem decompress_decided {Dp : Dump} (k : K.Of C R) {cs l} (few : cs.length ≤ 1000) (p : Packed C ι 200 cs) (d : Deals cs.length 0 l = true) (lifts : ∀ c ∈ l, Lifts C R K c.run c.points.length) :
    Decided (decompressing K cs.length l) C Dp R ι (2 * K.size * cs.length) [] (Decompressed C cs) := fun ι' e =>
  .inl ((lifting_real (ι := ι') (z := .replicate (2 * K.size * cs.length) [0]) k (fun j h => by rw [e _ (by unfold rawBase; omega)]; exact p j h) l 0 d lifts (by simp)).imp fun _ h => ⟨h.1, by rw [Decompressed, ← k.size]; exact h.2⟩)

theorem lifts (k : K.Of C R) (r : Rooted C) {i n} (h : (i, n) ∈ [(38, 1), (39, 4), (44, 8), (45, 16)]) : Lifts C R K i n := fun ι cs l p b lt => by
  have e : program (real C.p (ideal C R) ι) K i = Lift.tree (real C.p (ideal C R) ι) K.size K.bits K.halfY n ∧ 0 < n := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩
  obtain ⟨v, t, q⟩ := Lift.tree_real (ι := ι) k r (List.ne_nil_of_length_pos (l ▸ e.2)) (fun j h => ⟨(p j h).1, (p j h).2, lt _ (List.getElem_mem h)⟩) (b.trans (congrArg ([·]) k.b))
  rw [l, ← e.1] at t
  obtain ⟨N, w, z⟩ : ∃ N w, program (real C.p (ideal C R) ι) K i = .ret N w := e.1 ▸ ⟨_, _, rfl⟩
  rw [z] at t
  refine ⟨N, w, z, t.1, t.2 ▸ ?_⟩
  unfold Lift.Lifts at q; unfold Decompressed
  split at q <;> rename_i c
  · rw [if_pos c, q, expanded]; congr 2
    exact List.flatMap_congr fun x hx => by obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 (c x hx); simp [e]
  · rw [if_neg c, q]; rfl

/-- The lots are in order and fit their runs. -/
def dealt (count : ℕ) (l : List Lot) : Bool := count ≤ 1000 && Deals count 0 l && l.all fun c => (c.run, c.points.length) ∈ [(38, 1), (39, 4), (44, 8), (45, 16)]

theorem decided' {Dp : Dump} (k : K.Of C R) (r : Rooted C) {cs l} (p : Packed C ι 200 cs) (d : dealt cs.length l = true) :
    Decided (decompressing K cs.length l) C Dp R ι (2 * K.size * cs.length) [] (Decompressed C cs) := by
  simp only [dealt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at d
  exact decompress_decided k d.1.1 p d.1.2 fun c hc => lifts k r (d.2 c hc)

end NistP.Small.Extra
