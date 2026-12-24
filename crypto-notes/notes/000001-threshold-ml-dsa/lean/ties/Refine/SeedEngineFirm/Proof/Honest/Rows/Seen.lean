import Refine.SeedEngineFirm.Proof.Honest.Rows.Parts
/-! # Claims of a run read their lines alone -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
variable {R T : Type} [CommRing R] {C : Field R T} {P Q : Plan} {t : Test} {x x' : Mem} {s : ℕ}

/-- Claims that read no points. -/
def still (cs : List (Check.Parts R)) : Claims R := cs.map fun c _ => c
/-- The plan P and the memory x' show the lines of the test t as Q and x do. No line has products. -/
structure Sees (Q P : Plan) (t : Test) (x x' : Mem) : Prop where
  terms : P.terms = Q.terms ∧ P.parties = Q.parties
  lines : ∀ i ∈ order t, (∃ u, line P i = { line Q i with rule := u }) ∧ (line Q i).form.products.val = [] ∧
    (∀ w ∈ rowWires (line Q i), x'.points w = x.points w) ∧ (∀ a ∈ (line Q i).parts.val, (node P a.val).slot = (node Q a.val).slot) ∧
    ∀ u ∈ (line Q i).public, x'.publics u.val = x.publics u.val
  masks : ∀ a ∈ t.lasts.val, x'.points a.mask.val = x.points a.mask.val
omit [CommRing R] in
theorem side_congr {β : Type} (I : List ℕ) {f g : ℕ → Line × List R} {F G : Line × List R → List β}
    (h : ∀ k ∈ I, inSlot s (f k) = inSlot s (g k) ∧ F (f k) = G (g k)) :
    ((I.map f).filter (inSlot s)).flatMap F = ((I.map g).filter (inSlot s)).flatMap G := by
  induction I with
  | nil => rfl
  | cons k I ih =>
    have := h k (by simp)
    simp only [List.map_cons, List.filter_cons, this.1]
    split <;> simp only [List.flatMap_cons, this.2, ih fun j hj => h j (by simp [hj])]
theorem row_linear {L : Line} {a} (h : a ∈ L.form.linear) : a.val ∈ rowWires L := by
  simp [rowWires, reads, formWires, show L.form.linear = some a from h]
theorem row_wire {L : Line} {a} (h : a ∈ L.wire) : a.val ∈ rowWires L := by simp [rowWires, nats, show L.wire = some a from h]
theorem row_part {L : Line} {a} (h : a ∈ L.parts.val) : a.val ∈ rowWires L :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ h)))
theorem row_star {L : Line} {a} (h : a ∈ L.form.star) : a.1.val ∈ rowWires L ∧ a.2.val ∈ rowWires L := by
  simp [rowWires, reads, starWires, show L.form.star = some a from h]
theorem row_dot {L : Line} {d} (h : d ∈ L.dot) (g : ℕ) : (asRead d g).left.wire.val ∈ rowWires L ∧ (asRead d g).right.wire.val ∈ rowWires L := by
  unfold asRead
  split <;> simp [rowWires, nats, show L.dot = some d from h, swapped]
theorem elim_congr {α β : Type} {o : Option α} {b : β} {f g : α → β} (h : ∀ a ∈ o, f a = g a) : o.elim b f = o.elim b g := by
  cases o
  exacts [rfl, h _ rfl]
section
variable {L : Line} {u : U64} {w : List R} (a : ∀ v ∈ rowWires L, x'.points v = x.points v) (b : ∀ v ∈ L.public, x'.publics v.val = x.publics v.val)
include a
theorem star_seen : starLefts C x'.points ({ L with rule := u }, w) = starLefts C x.points (L, w) ∧
    starRights C.toChecks x'.points ({ L with rule := u }, w) = starRights C.toChecks x.points (L, w) :=
  ⟨List.flatMap_congr fun c hc => by rw [a _ (row_star (by simpa using hc)).1, a _ (row_star (by simpa using hc)).2]; rfl,
    List.flatMap_congr fun c hc => by rw [a _ (row_star (by simpa using hc)).2]⟩
theorem dot_seen : dotLefts C.toChecks x'.points ({ L with rule := u }, w) = dotLefts C.toChecks x.points (L, w) ∧
    dotRights C.toChecks x'.points ({ L with rule := u }, w) = dotRights C.toChecks x.points (L, w) :=
  ⟨List.flatMap_congr fun c hc => by rw [a _ (row_dot (by simpa using hc) _).1],
    List.flatMap_congr fun c hc => by rw [a _ (row_dot (by simpa using hc) _).2]⟩
include b
theorem plain_seen (D : Checks R) : plain D x' { L with rule := u } = plain D x L := funext fun i => by
  unfold plain
  rw [elim_congr (o := L.form.linear) fun c hc => by rw [a _ (row_linear hc)], elim_congr (o := L.wire) fun c hc => by rw [a _ (row_wire hc)],
    elim_congr (o := L.public) fun c hc => by rw [b _ hc]]
  rfl
theorem linear_seen (D : Checks R) : linearIn D x' s ({ L with rule := u }, w) = linearIn D x s (L, w) := by
  simp only [linearIn, plain_seen a b]; rfl
theorem small_seen (c : ∀ v ∈ L.parts.val, (node P v.val).slot = (node Q v.val).slot) (e : L.form.products.val = []) (stars) :
    smallAt C P t x' stars s ({ L with rule := u }, w) = smallAt C Q t x stars s (L, w) := by
  have p : partsIn (C.on L) P x' s ({ L with rule := u }, w) = partsIn (C.on L) Q x s (L, w) :=
    congrArg _ (List.map_congr_left fun v hv => by rw [c v hv, a _ (row_part hv)]; rfl)
  have r : row (C.on L) x' { L with rule := u } = row (C.on L) x L := funext fun i => by
    simp only [row, e, List.map_nil, plain_seen a b]
    rw [elim_congr (o := L.form.star) fun c hc => by rw [a _ (row_star hc).1, a _ (row_star hc).2]]
  simp only [smallAt, smallIn, show C.on { L with rule := u } = C.on L from rfl, p, r, plain_seen a b, linear_seen a b]
  rfl
end
omit [CommRing R] in
theorem before_seen (h : Sees Q P t x x') {k} (hk : k ≤ (order t).length) : before C P t k = before C Q t k :=
  congrArg _ (List.map_congr_left fun j hj => by
    obtain ⟨⟨u, e⟩, -⟩ := h.lines _ (Batch.Proof.Safe.bang_mem (show j < _ by have := List.mem_range.1 hj; omega))
    simp only [takesAt, ringAt, Check.takes, e]; rfl)
theorem claim_seen (h : Sees Q P t x x') (w stars) (now) : claim C P t x' w stars s now = claim C Q t x w stars s noVecs := by
  have len : (order t).length = t.small.val.length + t.whole.val.length := by simp [order]
  have one {k} (hk : k < (order t).length) := h.lines _ (Batch.Proof.Safe.bang_mem hk)
  have at' {k} (hk : k < (order t).length) : ∃ u, Slots.weighed C P t w k = ({ line Q (order t)[k]! with rule := u }, w.drop (before C Q t k)) :=
    (one hk).1.imp fun u e => by rw [Slots.weighed, e, before_seen h hk.le]
  have sm {k} (hk : k ∈ List.range t.small.val.length) : k < (order t).length := by have := List.mem_range.1 hk; omega
  have wh {k} (hk : k ∈ List.range' t.small.val.length t.whole.val.length) : k < (order t).length := by have := List.mem_range'_1.1 hk; omega
  have side {I : List ℕ} (hI : ∀ k ∈ I, k < (order t).length) {F G : Line × List R → List R} (e : ∀ k ∈ I, ∀ u,
      F ({ line Q (order t)[k]! with rule := u }, w.drop (before C Q t k)) = G (line Q (order t)[k]!, w.drop (before C Q t k))) :
      ((I.map (Slots.weighed C P t w)).filter (inSlot s)).flatMap F = ((I.map (Slots.weighed C Q t w)).filter (inSlot s)).flatMap G :=
    side_congr I fun k hk => by obtain ⟨u, q⟩ := at' (hI k hk); rw [q]; exact ⟨rfl, e k hk u⟩
  unfold claim smalls wholes
  dsimp only
  congr 1
  · split
    exacts [rfl, side (fun _ => sm) fun k hk u => by simp only [lefts, (one (sm hk)).2.1, List.flatMap_nil]]
  · split
    exacts [rfl, side (fun _ => sm) fun k hk u => by simp only [rights, (one (sm hk)).2.1, List.flatMap_nil]]
  · congr 1
    · split
      exacts [rfl, side (fun _ => sm) fun k hk u => (star_seen (one (sm hk)).2.2.1).1]
    rw [side (fun _ => wh) (G := lefts C.toChecks x.points) fun k hk u => by simp only [lefts, (one (wh hk)).2.1, List.flatMap_nil],
      side (fun _ => sm) fun k hk u => (dot_seen (one (sm hk)).2.2.1).1,
      List.map_congr_left (g := fun a => head C x a.mask) fun a ha => by simp only [Slots.head, h.masks a (List.mem_of_mem_filter ha)]]
  · congr 1
    · split
      exacts [rfl, side (fun _ => sm) fun k hk u => (star_seen (one (sm hk)).2.2.1).2]
    rw [side (fun _ => wh) (G := rights C.toChecks x.points) fun k hk u => by simp only [rights, (one (wh hk)).2.1, List.flatMap_nil],
      side (fun _ => sm) fun k hk u => (dot_seen (one (sm hk)).2.2.1).2]
  · simp only [List.map_map]
    congr 3 <;> refine List.map_congr_left fun k hk => ?_
    · obtain ⟨u, q⟩ := at' (sm hk)
      obtain ⟨-, a, b, c, d⟩ := one (sm hk)
      exact (congrArg _ q).trans (small_seen b d c a stars)
    · obtain ⟨u, q⟩ := at' (wh hk)
      obtain ⟨-, a, b, c, d⟩ := one (wh hk)
      exact (congrArg _ q).trans (linear_seen b d _)
theorem weights_seen (h : Sees Q P t x x') (τ i) : weights C P t τ i = weights C Q t τ i := by
  unfold weights
  rw [before_seen h le_rfl]
  refine congrArg (Option.map · _) (funext fun a => congrArg (·, _) (List.flatMap_congr fun k hk => ?_))
  have hk := List.mem_range.1 hk
  obtain ⟨⟨u, e⟩, -⟩ := h.lines _ (Batch.Proof.Safe.bang_mem hk)
  simp only [before_seen h hk.le, takesAt, ringAt, Check.takes, e]; rfl
/-- The first claims, which read no later points. -/
def firstOf (C : Field R T) (P : Plan) (t : Test) (x : Mem) (stars : Bool) (τ : Tape) : Option (List (Check.Parts R)) :=
  (weights C P t τ 0).map fun w => (List.range P.terms.slots.val).map fun s => claim C P t x w.1 stars s noVecs
theorem first_seen (h : Sees Q P t x x') (stars τ) : (Slots.first C P t x' stars τ 0).map (·.1) = (firstOf C Q t x stars τ).map still := by
  simp only [Slots.first, firstOf, weights_seen h, Option.map_map, h.terms.1]
  refine congrArg (Option.map · _) (funext fun w => ?_)
  simp only [Function.comp, still, List.map_map]
  exact List.map_congr_left fun s _ => funext fun now => claim_seen h ..
/-- The claims after a level. -/
def nextOf (C : Field R T) (t : Test) (l : ℕ) (kept : List R) (z : R) (cs : List (Check.Parts R)) : List (Check.Parts R) :=
  cs.mapIdx fun s p => p.next C.toChecks (blocks t l) (t.split && l == 0) (if s = 0 then kept else []) z
def foldOf (C : Field R T) (t : Test) (l : ℕ) (kept : Vec) (τ : Tape) (cs : List (Check.Parts R)) : Option (Option (List (Check.Parts R))) :=
  (C.draw τ 1 0).map fun a => if SeedEngine.Meets C.nodes (a.1.getD 0 0) then none else some (nextOf C t l (C.values kept) (a.1.getD 0 0) cs)
theorem fold_still (cs : List (Check.Parts R)) (l τ) : (fold C P t (still cs) x l τ 0).map (·.1) =
    (foldOf C t l (keptAt P x (nats t.levels.val)[l]!) τ cs).map (·.map still) := by
  simp only [Slots.fold, foldOf, Option.map_map]
  refine congrArg (Option.map · _) (funext fun a => ?_)
  simp only [Function.comp]
  split
  · rfl
  · exact congrArg some (List.ext_getElem (by simp [Slots.next, still, nextOf]) fun i _ _ => by simp [Slots.next, still, nextOf])
/-- The claims after l levels whose coins are no nodes. -/
def afterOf (C : Field R T) (P : Plan) (t : Test) (x : Mem) (stars : Bool) (τ : ℕ → Tape) : ℕ → Option (List (Check.Parts R))
  | 0 => firstOf C P t x stars (τ 0)
  | l + 1 => (afterOf C P t x stars τ l).bind fun cs => (foldOf C t l (keptAt P x (nats t.levels.val)[l]!) (τ (l + 1)) cs).join
theorem after_seen (h : Sees Q P t x x') (stars) {τ τ' : ℕ → Tape} (l) (e : ∀ i ≤ l, τ' i = τ i)
    (k : ∀ i < l, keptAt P x' (nats t.levels.val)[i]! = keptAt Q x (nats t.levels.val)[i]!) : afterOf C P t x' stars τ' l = afterOf C Q t x stars τ l := by
  induction l with
  | zero =>
    simp only [afterOf, firstOf, e 0 le_rfl, weights_seen h, h.terms.1, claim_seen h]
  | succ l ih => rw [afterOf, afterOf, ih (fun i hi => e i (by omega)) fun i hi => k i (by omega), e _ le_rfl, k l (by omega)]

end Refine.SeedEngineFirm.Honest.Rows
