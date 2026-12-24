import Refine.SeedEngineFirm.Statement.Member
import Refine.SeedEngine.Proof.Run.SafeBase
/-! # Claims depend on the wires of their lines alone -/
noncomputable section
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Rust seed_engine Classical _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
variable {R T : Type} [CommRing R] {C : Field R T} {D : Checks R} {P : Plan} {t : Test} {l : Line × List R} {x y : ℕ → Vec} {m m' : Mem}
  {σ : Claims R}

section Line
variable (h : ∀ w ∈ rowWires l.1, x w = y w)
include h
theorem same_pair {p} (hp : p ∈ l.1.form.products.val) : x p.1.val = y p.1.val ∧ x p.2.val = y p.2.val :=
  ⟨h _ (by simp only [rowWires, reads, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl ⟨p, hp, by simp⟩))),
    h _ (by simp only [rowWires, reads, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl ⟨p, hp, by simp⟩)))⟩
theorem same_star {p} (hp : l.1.form.star = some p) : x p.1.val = y p.1.val ∧ x p.2.val = y p.2.val :=
  ⟨h _ (by simp [rowWires, reads, starWires, hp]), h _ (by simp [rowWires, reads, starWires, hp])⟩
theorem same_dot {d} (hd : l.1.dot = some d) (g) : x (asRead d g).left.wire.val = y (asRead d g).left.wire.val ∧
    x (asRead d g).right.wire.val = y (asRead d g).right.wire.val := by
  have a := h d.left.wire.val (by simp [rowWires, nats, hd])
  have b := h d.right.wire.val (by simp [rowWires, nats, hd])
  unfold asRead; split
  exacts [⟨b, a⟩, ⟨a, b⟩]
theorem same_lefts : lefts D x l = lefts D y l := List.flatMap_congr fun p hp => by rw [(same_pair h hp).1]
theorem same_rights : rights D x l = rights D y l := List.flatMap_congr fun p hp => by rw [(same_pair h hp).2]
theorem same_starLefts : starLefts C x l = starLefts C y l := List.flatMap_congr fun p hp => by
  rw [(same_star h (by simpa using hp)).1, (same_star h (by simpa using hp)).2]
theorem same_starRights : starRights D x l = starRights D y l := List.flatMap_congr fun p hp => by rw [(same_star h (by simpa using hp)).2]
theorem same_dotLefts : dotLefts D x l = dotLefts D y l := List.flatMap_congr fun p hp => by rw [(same_dot h (by simpa using hp) _).1]
theorem same_dotRights : dotRights D x l = dotRights D y l := List.flatMap_congr fun p hp => by rw [(same_dot h (by simpa using hp) _).2]
end Line
/-- Two memories agree on what a line reads. -/
def SameOn (L : Line) (m m' : Mem) : Prop := (∀ w ∈ rowWires L, m.points w = m'.points w) ∧ ∀ u ∈ L.public, m.publics u.val = m'.publics u.val
section Rows
variable (h : SameOn l.1 m m')
include h
theorem same_plain : plain D m l.1 = plain D m' l.1 := funext fun i => by
  unfold plain
  congr 1; congr 1
  · cases e : l.1.form.linear; rfl
    simp only [Option.elim_some]; rw [h.1 _ (by simp [rowWires, reads, formWires, e])]
  · cases e : l.1.wire; rfl
    simp only [Option.elim_some]; rw [h.1 _ (by simp [rowWires, nats, e])]
  · cases e : l.1.public; rfl
    simp only [Option.elim_some]; rw [h.2 _ e]
theorem same_row : row D m l.1 = row D m' l.1 := funext fun i => by
  unfold row
  rw [same_plain h, List.map_congr_left fun p hp => by rw [(same_pair h.1 hp).1, (same_pair h.1 hp).2]]
  cases e : l.1.form.star; rfl
  simp only [Option.elim_some]; rw [(same_star h.1 e).1, (same_star h.1 e).2]
theorem same_parts (s) : partsIn D P m s l = partsIn D P m' s l := congrArg List.sum (List.map_congr_left fun a ha => by
  rw [h.1 _ (by simp only [rowWires, nats, List.mem_append, List.mem_map]; exact .inr ⟨a, .inl (.inr ha), rfl⟩)])
theorem same_linear (s) : linearIn D m s l = linearIn D m' s l := by unfold linearIn; rw [same_plain h]
theorem same_small (stars s) : smallAt C P t m stars s l = smallAt C P t m' stars s l := by
  unfold smallAt smallIn; rw [same_parts h, same_row h, same_linear h, same_plain h]
end Rows
theorem line_of {w} (hl : l ∈ smalls C P t w ∨ l ∈ wholes C P t w) : ∃ k ∈ order t, l.1 = line P k := by
  have n : (order t).length = t.small.val.length + t.whole.val.length := by simp [order, nats]
  rcases hl with hl | hl <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl <;> exact ⟨_, bang_mem (by simp at hk; omega), rfl⟩
/-- Two memories agree on all that the claims of a test read at their start. -/
def Twins (P : Plan) (t : Test) (m m' : Mem) : Prop := (∀ k ∈ order t, SameOn (line P k) m m') ∧ ∀ a ∈ t.lasts.val, m.points a.mask.val = m'.points a.mask.val
theorem Twins.symm (h : Twins P t m m') : Twins P t m' m :=
  ⟨fun k hk => ⟨fun w hw => ((h.1 k hk).1 w hw).symm, fun u hu => ((h.1 k hk).2 u hu).symm⟩, fun a ha => (h.2 a ha).symm⟩
theorem same_claim (h : Twins P t m m') (g : ∀ k ∈ order t, ∀ w ∈ rowWires (line P k), x w = y w) (w stars s) :
    claim C P t m w stars s x = claim C P t m' w stars s y := by
  have a : ∀ l, l ∈ smalls C P t w ∨ l ∈ wholes C P t w → SameOn l.1 m m' ∧ ∀ w ∈ rowWires l.1, x w = y w := fun l hl => by
    obtain ⟨k, hk, e⟩ := line_of hl; rw [e]; exact ⟨h.1 k hk, g k hk⟩
  have s1 : ∀ l ∈ (smalls C P t w).filter (inSlot s), _ := fun l hl => a l (.inl (List.mem_of_mem_filter hl))
  have s2 : ∀ l ∈ (wholes C P t w).filter (inSlot s), _ := fun l hl => a l (.inr (List.mem_of_mem_filter hl))
  have s3 (c : Prop) [Decidable c] : ∀ l ∈ (if c then [] else (smalls C P t w).filter (inSlot s)), _ := fun l hl => s1 l (by split at hl; cases hl; exact hl)
  simp only [claim]
  rw [List.flatMap_congr fun l hl => same_lefts (s3 _ l hl).2, List.flatMap_congr fun l hl => same_rights (s3 _ l hl).2,
    List.flatMap_congr fun l hl => same_starLefts (s3 _ l hl).1.1, List.flatMap_congr fun l hl => same_starRights (s3 _ l hl).1.1,
    List.flatMap_congr fun l hl => same_lefts (s2 l hl).1.1, List.flatMap_congr fun l hl => same_rights (s2 l hl).1.1,
    List.flatMap_congr fun l hl => same_dotLefts (s1 l hl).1.1, List.flatMap_congr fun l hl => same_dotRights (s1 l hl).1.1,
    List.map_congr_left fun l hl => same_small (a l (.inl hl)).1 stars s, List.map_congr_left fun l hl => same_linear (a l (.inr hl)).1 s,
    List.map_congr_left fun b hb => show head C m b.mask = head C m' b.mask by rw [head, h.2 b (List.mem_of_mem_filter hb), head]]
/-- Each claim reads wires of the lines alone. -/
def Lined (P : Plan) (t : Test) (σ : Claims R) : Prop := ∀ p ∈ σ, ∀ x y, (∀ k ∈ order t, ∀ w ∈ rowWires (line P k), x w = y w) → p x = p y
theorem Lined.at (h : Lined P t σ) (e : Twins P t m m') {p} (hp : p ∈ σ) : p m.points = p m'.points := h p hp _ _ fun k hk => (e.1 k hk).1
theorem lined_first (w stars n) : Lined P t ((List.range n).map (claim C P t m w stars)) := fun p hp x y g => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
  exact same_claim ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ g ..
theorem Lined.next (h : Lined P t σ) (b apart kept z) : Lined P t (next C σ m b apart kept z) := fun p hp x y g => by
  obtain ⟨s, hs, rfl⟩ := List.mem_mapIdx.1 hp
  cases apart; rfl
  simp only [if_true]; rw [h _ (List.getElem_mem hs) x y g]
theorem same_next (h : Lined P t σ) (e : Twins P t m m') (b apart kept z) : next C σ m b apart kept z = next C σ m' b apart kept z := by
  unfold next
  refine List.ext_getElem (by simp) fun s h1 _ => ?_
  rw [List.getElem_mapIdx, List.getElem_mapIdx]
  funext now
  cases apart
  · simp only [Bool.false_eq_true, if_false]; rw [h.at e (List.getElem_mem _)]
  · rfl
theorem same_elim (h : Lined P t σ) (e : Twins P t m m') (s : ℕ) (f : Check.Parts R → R) :
    (σ[s]?.elim 0 fun p => f (p m.points)) = σ[s]?.elim 0 fun p => f (p m'.points) := by
  cases q : σ[s]?; rfl
  simp only [Option.elim_some]; rw [h.at e (List.mem_of_getElem? q)]
theorem same_values (h : Lined P t σ) (e : Twins P t m m') (n j) : values C P t σ m n j = values C P t σ m' n j :=
  List.map_congr_left fun i _ => congrArg List.sum (List.ext_getElem (by simp) fun s _ _ => by
    simp only [List.getElem_mapIdx]; rw [h.at e (List.getElem_mem _)])
theorem same_left (h : Lined P t σ) (e : Twins P t m m') (s) : left C σ m s = left C σ m' s := same_elim h e s fun p => (p.laid C.toChecks 1).X () 0
theorem same_terms (h : Lined P t σ) (e : Twins P t m m') (ho : ∀ a ∈ t.lasts.val, shownAt P m a.place.val = shownAt P m' a.place.val ∧
    m.points a.blind.val = m'.points a.blind.val) (hb : ∀ a, some a ∈ t.rows.val ++ t.gap.val → m.points a.val = m'.points a.val) (j gap) :
    terms C P t σ m j gap = terms C P t σ m' j gap := by
  have op : ∀ a ∈ t.lasts.val, opened C P m a = opened C P m' a := fun a ha => by rw [opened, (ho a ha).1, opened]
  have bl : ∀ l f, (∀ a, some a ∈ l → m.points a.val = m'.points a.val) → blinded C P m j l f = blinded C P m' j l f := fun l f g =>
    congrArg List.sum (List.ext_getElem (by simp) fun s h1 _ => by
      simp only [List.getElem_mapIdx]
      cases q : l[s]'(by simpa using h1); rfl
      simp only [Option.elim_some, head]; rw [g _ (q ▸ List.getElem_mem _)])
  have ro : rowsAt C P t σ m = rowsAt C P t σ m' := funext fun s => by
    unfold rowsAt right claimed
    rw [same_elim h e s (·.error C.toChecks), same_elim h e s fun p => (p.laid C.toChecks 1).Y () 0, same_elim h e s (·.z),
      List.map_congr_left fun a ha => by rw [op a (List.mem_of_mem_filter ha)]]
  unfold terms
  rw [ro, bl _ _ fun a ha => hb a (List.mem_append_left _ ha), bl _ _ fun a ha => hb a (List.mem_append_right _ ha),
    List.map_congr_left fun a ha => by rw [op a ha, same_left h e, head, (ho a ha).2]]
  rfl

end Refine.SeedEngineFirm.Slots
