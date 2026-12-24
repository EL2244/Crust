import SeedEngine.Statement.Dots
import SeedEngine.Proof.PlainSeparates
import SeedEngine.Proof.PlainRun
/-! Joined products for dots. Each product of a slot gets a tag, its line and its number there, which no stream or view moves. -/
noncomputable section
namespace SeedEngine.Proof.Dots
open Common Finset Function Classical Setting

section Lists
variable {Λ τ ι β : Type} [CommRing Λ]

theorem sum_flatMap (L : List ι) (g : ι → List β) (h : β → Λ) :
    ((L.flatMap g).map h).sum = (L.map fun a => ((g a).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem sum_tags (T : List τ) (a : τ → Λ) (val : τ → β) (g : β → Λ) (z : β) :
    ∑ i ∈ range (T.map val).length, (T[i]?.map a).getD 0 * g ((T.map val).getD i z) = (T.map fun t => a t * g (val t)).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.map_cons, List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

/-- The joined product that takes the left factors at the tags `p i` and the right factors at the tags `q k`, with coefficients. -/
def byTags {κ : Type} [Fintype ι] [Fintype κ] (T : List τ) (p : ι → τ) (q : κ → τ) (b : κ → Λ) : JoinedProduct Λ :=
  ⟨fun n => (T[n]?.map fun t => ∑ i, if p i = t then 1 else 0).getD 0, fun n => (T[n]?.map fun t => ∑ k, if q k = t then b k else 0).getD 0⟩

theorem sum_pick [Fintype ι] {T : List τ} (hT : T.Nodup) {p : ι → τ} (hp : ∀ i, p i ∈ T) (a : ι → Λ) (g : τ → Λ) :
    (T.map fun t => (∑ i, if p i = t then a i else 0) * g t).sum = ∑ i, a i * g (p i) := by
  rw [← List.sum_toFinset _ hT]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_ite_eq ..).trans (if_pos (List.mem_toFinset.2 (hp i)))

theorem byTags_on {κ : Type} [Fintype ι] [Fintype κ] {T : List τ} (hT : T.Nodup) {p : ι → τ} {q : κ → τ} (hp : ∀ i, p i ∈ T)
    (hq : ∀ k, q k ∈ T) (b : κ → Λ) (val : τ → Λ × Λ) :
    (byTags T p q b).on (T.map val) = (∑ i, (val (p i)).1, ∑ k, b k * (val (q k)).2) := by
  refine Prod.ext ((sum_tags T _ val Prod.fst 0).trans ((sum_pick hT hp _ _).trans ?_)) ((sum_tags T _ val Prod.snd 0).trans (sum_pick hT hq _ _))
  simp only [one_mul]

/-- The tags of the lines `L`, where line `l` has `n l` products. -/
def tags (n : ι → ℕ) (L : List ι) : List (ι × ℕ) := L.flatMap fun l => (List.range (n l)).map (l, ·)

theorem mem_tags {n : ι → ℕ} {L : List ι} {t : ι × ℕ} : t ∈ tags n L ↔ t.1 ∈ L ∧ t.2 < n t.1 := by
  obtain ⟨l, k⟩ := t
  simp only [tags, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨_, a, _, b, rfl, rfl⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨l, a, k, b, rfl, rfl⟩⟩

theorem nodup_tags (n : ι → ℕ) {L : List ι} (h : L.Nodup) : (tags n L).Nodup :=
  List.nodup_flatMap.2 ⟨fun l _ => List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2, h.imp fun {a b} ne t ha hb => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb
    exact ne (Prod.mk.inj e).1.symm⟩

theorem map_tags {n : ι → ℕ} {f : ι → List β} (h : ∀ l, (f l).length = n l) (z : β) (L : List ι) :
    (tags n L).map (fun t => (f t.1).getD t.2 z) = L.flatMap f := by
  rw [tags, List.map_flatMap]
  refine List.flatMap_congr fun l _ => List.ext_getElem (by simp [h]) fun i a b => ?_
  simp [b]
end Lists

variable {G : Setting} (P : G.Program) (c : G.Rg) (s : G.σ)

/-- The products of a line in a slot, with the weight on their left factors. -/
def own (u : Option G.H) (W : G.World) (v : G.Seen) (l : G.Line) : List ((G.ring c).Λ × (G.ring c).Λ) :=
  ((P.row c u W v l).prods.filter fun t => t.1 = s).map fun t => (P.omega c v l * t.2.1, t.2.2)

theorem slots_eq (u W v u' W' v' l) : (P.row c u W v l).prods.map (·.1) = (P.row c u' W' v' l).prods.map (·.1) := by
  cases l with
  | place p =>
    simp only [Program.row]
    cases P.role p <;> cases P.into (G.sort p) c <;> simp only [Program.formRow, List.map_map, Function.comp_def]
  | claim n =>
    simp only [Program.row]
    cases P.claim n <;> cases P.into (G.claimSort n) c <;> simp only [Program.formRow, List.map_map, Function.comp_def]
  | layer j i =>
    cases c with
    | two =>
      simp only [Program.row, Program.linkRow, Program.stage, Plain.ends_iff]
      split_ifs <;> rfl
    | _ => rfl
  | _ => cases c <;> rfl

theorem own_length (u W v u' W' v' l) : (own P c s u W v l).length = (own P c s u' W' v' l).length := by
  have e (L : List (G.σ × (G.ring c).Λ × (G.ring c).Λ)) :
      (L.filter fun t => t.1 = s).length = ((L.map (·.1)).filter fun t => t = s).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [own, own, List.length_map, List.length_map, e, e, slots_eq P c u W v u' W' v']

/-- The number of products of a line in a slot. -/
def count (l : G.Line) : ℕ :=
  (own P c s none ⟨⟨fun _ => Classical.arbitrary _, fun _ _ => none, 0, 0⟩, fun _ => Classical.arbitrary _⟩ [] l).length

variable {P c s}

theorem own_dot (d : P.Dot c s) (u W v r k o) :
    own P c s u W v (d.line r k o) = List.ofFn fun b => (d.ω v r o * d.x ^ k.val * d.L u W v r b o, d.R u W v k b o) := by
  rw [own, d.prods, List.filter_eq_self.2 (by simp), List.map_ofFn, d.weight]
  rfl

theorem count_dot (d : P.Dot c s) (r k o) : count P c s (d.line r k o) = d.terms := by rw [count, own_dot, List.length_ofFn]

/-- The products of the lanes of a dot have the sum of its joined products. -/
theorem sum_dot (d : P.Dot c s) (u W v) : ((d.joined u W v).map fun a => a.1 * a.2).sum =
    ((d.lines.flatMap (own P c s u W v)).map fun a => a.1 * a.2).sum := by
  simp only [Program.Dot.joined, Program.Dot.lines, List.ofFn_eq_map, sum_flatMap, List.flatMap_assoc, List.flatMap_map, own_dot,
    List.map_map, Function.comp_def, ← Fin.sum_univ_def, sum_mul_sum]
  calc ∑ b, ∑ o, ∑ r, ∑ k, d.ω v r o * d.L u W v r b o * (d.x ^ k.val * d.R u W v k b o)
      = ∑ t : (Fin d.terms × Fin d.lanes) × Fin d.rows × Fin d.cols,
        d.ω v t.2.1 t.1.2 * d.x ^ t.2.2.val * d.L u W v t.2.1 t.1.1 t.1.2 * d.R u W v t.2.2 t.1.1 t.1.2 := by
        simp only [Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- The joined products of a dot, on the tags `T`. -/
def joins (d : P.Dot c s) (T : List (G.Line × ℕ)) : List (JoinedProduct (G.ring c).Λ) :=
  (List.finRange d.terms).flatMap fun b => List.ofFn fun o =>
    byTags T (fun r => (d.line r ⟨0, d.one.2⟩ o, b.val)) (fun k => (d.line ⟨0, d.one.1⟩ k o, b.val)) fun k => d.x ^ k.val

theorem dotsJoin : DotsJoin := fun G P nodup all D apart => by
  let T (c s) := tags (count P c s) P.lines
  let rest (c s) := P.lines.filter (· ∉ (D c s).flatMap (·.lines))
  let J (c : G.Rg) (s : G.σ) : List (JoinedProduct (G.ring c).Λ) :=
    (tags (count P c s) (rest c s)).map (fun t => byTags (T c s) (fun _ : Unit => t) (fun _ : Unit => t) 1) ++
      (D c s).flatMap (joins · (T c s))
  have list (c u W v s) : (J c s).map (·.on (P.entries c u W v s)) =
      (rest c s).flatMap (own P c s u W v) ++ (D c s).flatMap (·.joined u W v) := by
    have len (l) : (own P c s u W v l).length = count P c s l := own_length ..
    have nd : (T c s).Nodup := nodup_tags _ nodup
    rw [show P.entries c u W v s = _ from (map_tags len 0 P.lines).symm, ← map_tags len 0 (rest c s), List.map_append, List.map_map,
      List.map_flatMap]
    refine congrArg₂ _ (List.map_congr_left fun t ht => ?_) (List.flatMap_congr fun d _ => ?_)
    · have m : t ∈ T c s := mem_tags.2 ⟨all _, (mem_tags.1 ht).2⟩
      exact (byTags_on nd (fun _ => m) (fun _ => m) _ _).trans (by simp)
    · have m (r k o) (b : Fin d.terms) : (d.line r k o, b.val) ∈ T c s := mem_tags.2 ⟨all _, (count_dot d r k o).symm ▸ b.2⟩
      rw [joins, Program.Dot.joined, List.map_flatMap]
      refine List.flatMap_congr fun b _ => (List.map_ofFn ..).trans (congrArg _ (funext fun o => ?_))
      refine (byTags_on nd (fun r => m r _ o b) (fun k => m _ k o b) _ _).trans ?_
      simp [own_dot]
  have sums : Program.Joins { P with joins := fun c s => some (J c s) } := fun c u W v s => by
    have perm : (rest c s ++ (D c s).flatMap (·.lines)).Perm P.lines := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨nodup.filter _, apart c s, fun a ha b hb e => ?_⟩) nodup).2 fun l => ?_
      · exact of_decide_eq_true (List.mem_filter.1 ha).2 (e ▸ hb)
      · refine iff_of_true (List.mem_append.2 ?_) (all l)
        exact (Classical.em _).symm.imp_left fun n => List.mem_filter.2 ⟨all l, decide_eq_true n⟩
    refine (congrArg (fun L => (List.map _ L).sum) (list c u W v s)).trans (Eq.trans ?_ ((perm.flatMap_right (own P c s u W v)).map _).sum_eq)
    simp only [List.flatMap_append, List.map_append, List.sum_append, List.flatMap_assoc, sum_flatMap (D c s), sum_dot]
  exact ⟨_, sums, fun c u W v s => ⟨list c u W v s, fun n => by
    rw [sums c u W v s, Program.tested, if_neg (by exact n), if_pos rfl]⟩⟩

/-- The program with joined products, new levels and a new layout. -/
def redone (P : G.Program) (J : (c : G.Rg) → G.σ → Option (List (JoinedProduct (G.ring c).Λ))) (b : G.Rg → List ℕ)
    (l : G.Rg → G.σ → ℕ → Option ℕ) : G.Program := { P with joins := J, blocks := b, layout := l }

theorem row_eq (J b l c o W v x) : (redone P J b l).row c o W v x = P.row c o W v x := by
  cases x <;> cases c <;> rfl

theorem entries_eq (J b l c o W v s) : (redone P J b l).entries c o W v s = P.entries c o W v s := by
  simp only [Program.entries, row_eq]; rfl

theorem entries_eq' (J c o W v s) : Program.entries { P with joins := J } c o W v s = P.entries c o W v s :=
  entries_eq J P.blocks P.layout c o W v s

theorem products_eq (J b l c o W v s) : (redone P J b l).products c o W v s = Program.products { P with joins := J } c o W v s := by
  rw [Program.products, Program.products, entries_eq, entries_eq']; rfl

theorem run_eq [G.Chosen] (J b l h x named) : ∀ r, (redone P J b l).run h x named r = P.run h x named r
  | 0 => rfl
  | r + 1 => by
    funext p
    rw [Plain.run_succ, Plain.run_succ, run_eq J b l h x named r]
    rfl

theorem dotsKeep : DotsKeep := fun G _ X M P h D hD b l hf hb hl => by
  obtain ⟨J, hJ, hP⟩ := dotsJoin G P h.shape.lines.1 h.shape.lines.2 D hD
  have pr (c u W v s) := (products_eq (P := P) J b l c u W v s).trans (hP c u W v s).1
  have good : (redone P J b l).Good M X := { h with
    shape := { h.shape with
      blocks := fun c => ⟨(hb c).1, (hb c).2, fun e => (h.shape.blocks c).2.2 ((hf c).1 e)⟩
      folds := fun c o W v s => by
        by_cases e : b c ≠ []
        · rw [if_pos (show (redone P J b l).Folds c from e), pr]
          exact hl c o W v s e
        · rw [if_neg (show ¬ (redone P J b l).Folds c from e), entries_eq]
          have := h.shape.folds c o W v s
          rwa [if_neg fun k => e ((hf c).2 k)] at this
      rings := fun R e => let ⟨a, b', d⟩ := h.shape.rings R e
        ⟨a, b', fun c t => d c (t.imp_right fun t => t.imp_left fun t => (hf c).1 t)⟩
      joins := fun c o W v s => by
        rw [products_eq, entries_eq, hJ c o W v s, entries_eq'] }
    separates := fun c W v hv a => by
      simp only [row_eq]
      exact h.separates c W v hv a
    cancels := fun a b' x named r => by
      rw [run_eq, run_eq]
      exact h.cancels a b' x named r }
  exact ⟨J, good, pr⟩

end SeedEngine.Proof.Dots
