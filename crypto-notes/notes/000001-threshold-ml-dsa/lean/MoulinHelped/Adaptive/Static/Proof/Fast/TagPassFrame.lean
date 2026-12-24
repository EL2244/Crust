-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassFrame`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpLaws
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s : State G} {Γ : Ghost G} {w w₀ : World G} {ds : List (Due G)} {D : Due G} {I : SessionId G}
  {v : Party G → OutputShares} {C : Crowd G} {cs : List (Crowd G)}

def Ghost.put (Γ : Ghost G) (no : ℕ) (p : Loc → Party G → OutputShares) (r₁ r₂ : Elt → Elt → Elt) (st : Prop) : Ghost G :=
  ⟨update Γ.pre no p, update Γ.ρ₁ no r₁, update Γ.ρ₂ no r₂, update Γ.stuck no st⟩
def Alike (Γ Γ' : Ghost G) (no : ℕ) : Prop := Γ'.pre no = Γ.pre no ∧ Γ'.ρ₁ no = Γ.ρ₁ no ∧ Γ'.ρ₂ no = Γ.ρ₂ no ∧ Γ'.stuck no = Γ.stuck no
theorem alike_put {no m : ℕ} (h : m ≠ no) (p r₁ r₂ st) : Alike Γ (Γ.put no p r₁ r₂ st) m :=
  ⟨update_of_ne h .., update_of_ne h .., update_of_ne h .., update_of_ne h ..⟩
section
variable {Γ' : Ghost G} (h : Alike Γ Γ' C.no)
include h
theorem Alike.testRow : Tags.testRow C Γ' = Tags.testRow C Γ := by
  funext x k; unfold Tags.testRow; rw [h.2.1, h.2.2.1]
theorem Alike.loc : Tags.loc s C Γ' = Tags.loc s C Γ := by funext n; unfold Tags.loc; rw [h.testRow]
theorem Alike.mend : Tags.mend s C Γ' = Tags.mend s C Γ := by funext x; unfold Tags.mend; rw [h.2.2.1]
theorem Alike.filled : Tags.filled s C Γ' = Tags.filled s C Γ := by funext x j; unfold Tags.filled; rw [h.1]
theorem Alike.shut : Shut s C Γ' = Shut s C Γ := by unfold Shut; rw [h.2.2.2]
theorem Alike.hides (p : ∀ d i j, w.Parted d i j → w₀.Parted d i j) (H : Hides s C Γ w) : Hides s C Γ' w₀ := by
  have b {j} : Barred C.base w j → Barred C.base w₀ j := fun ⟨x, i, hi, y⟩ => ⟨x, i, hi, y.imp (p _ _ _) (p _ _ _)⟩
  refine ⟨fun x j hj nb => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h.filled, h.testRow, h.2.1, h.2.2.1, h.2.2.2]
  exacts [H.sum x j hj fun y => nb (b y), H.make, H.hand, H.test, H.prod, fun y => let ⟨j, hj, z⟩ := H.stuck y; ⟨j, hj, b z⟩]
end

theorem taskAt_old {m : ℕ} (h : m < w.committed.length) : taskAt (w.with I v) m = taskAt w m := by
  simp only [taskAt, World.with, List.getElem?_append_left h]
theorem taskAt_new : taskAt (w.with I v) w.committed.length = I.1 := by
  simp only [taskAt, World.with, List.getElem?_concat_length]; rfl
theorem world_with {R R' : Gap G} (h : ∀ m < w.committed.length, R'.pre m = R.pre m) :
    R'.world (w.with I v) = (R.world w).with I (v + R'.pre w.committed.length) := by
  simp only [Gap.world, World.with, List.mapIdx_concat, World.mk.injEq, true_and]
  congr 1
  exact List.ext_getElem (by simp) fun m h1 _ => by
    simp only [List.getElem_mapIdx]; rw [h m (by simpa using h1)]
theorem state_same {R R' : Gap G} (h : ∀ b ∈ s.runs, R'.post b.own.1 = R.post b.own.1) (h' : ∀ x ∈ s.stored, R'.recs x.2.1.keyNo = R.recs x.2.1.keyNo) :
    R'.state s = R.state s := by
  unfold Gap.state
  rw [List.map_congr_left (l := s.runs) fun b hb => show R'.run b = R.run b by rw [Gap.run, h b hb]; rfl,
    List.map_congr_left (l := s.stored) (g := fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • R.recs x.2.1.keyNo)) fun x hx => by rw [h' x hx]]
theorem shift_with (ε ε' : ℕ → Vals) (h : ∀ m < w.committed.length, ε' m = ε m) :
    (shift (w.with I v) ε').world (w.with I v) = ((shift w ε).world w).with I (v + bump I.1 (ε' w.committed.length)) := by
  rw [world_with (R := shift w ε) fun m hm => by simp only [shift, taskAt_old hm, h m hm]]
  simp only [shift, taskAt_new]
theorem virt_with (z : notes s w.committed.length = 0) : virt (w.with I v) s = (virt w s).with I v := by
  rw [virt, shift_with _ _ fun _ _ => rfl, z, bump_zero, add_zero]; rfl
theorem crowds_alike (h : w.committed = w₀.committed) : crowds s w ds = crowds s w₀ ds := crowds_passed (virt_passed h s)
def fresh (w : World G) (D : Due G) (v : Party G → OutputShares) : Crowd G := let no := w.committed.length
  ⟨no, w.of no, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + v j)⟩
theorem crowds_with (len : ds.length = w.committed.length) (z : notes s w.committed.length = 0) :
    crowds s (w.with I v) (ds ++ [D]) = crowds s w ds ++ [fresh w D v] := by
  have l : (virt w s).committed.length = w.committed.length := world_length _ _
  rw [crowds, virt_with z, World.crowds, List.mapIdx_concat]
  congr 1
  · refine List.ext_getElem (by simp [World.crowds]) fun m h1 _ => ?_
    have hm : m < (virt w s).committed.length := by rw [l, ← len]; simpa using h1
    simp only [World.crowds, List.getElem_mapIdx, World.with, World.of, List.getElem?_append_left hm, List.take_append_of_le_length hm.le]
  · have o : ((virt w s).with I v).of w.committed.length = w.of w.committed.length := by
      rw [← world_of (shift w (notes s)) w, World.of, World.of, World.with, List.take_append_of_le_length l.ge]; rfl
    simp only [fresh, len, o]
    rw [← l, World.with, List.getElem?_concat_length]; rfl
theorem crowds_count : (crowds s w ds).length = ds.length := List.length_mapIdx

variable (good : Good s Γ g w₀ ds) (same : w.committed = w₀.committed)
include good
theorem Good.no_at {m : ℕ} (h : (crowds s w₀ ds)[m]? = some C) : C.no = m := (good.well.tidy.crowds.2 m C h).1
theorem Good.index_lt (h : C ∈ crowds s w₀ ds) : C.no < ds.length :=
  crowds_count (s := s) (w := w₀) ▸ (List.getElem?_eq_some_iff.1 (crowd_index good.well.tidy h)).1
theorem Good.run_lt {b : OnlineRun G} (h : b ∈ s.runs) : b.own.1 < ds.length := by
  obtain ⟨C, hC, -⟩ := good.well.tidy.runs b h
  exact crowds_count (s := s) (w := w₀) ▸ (List.getElem?_eq_some_iff.1 hC).1
theorem Good.none_new {k : ℕ} (hk : k ≠ 0) : drew s ds.length k = none := by
  by_contra h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, C, hC, -⟩ := (good.noted.drawn _ _ v hv).resolve_left hk
  exact absurd (crowds_count (s := s) (w := w₀) ▸ (List.getElem?_eq_some_iff.1 hC).1) (lt_irrefl _)
theorem Good.unnoted : notes s ds.length = 0 := by
  simp only [notes, good.none_new (k := 3) (by decide), good.none_new (k := 4) (by decide), good.none_new (k := 5) (by decide),
    Option.getD_none, add_zero]
include same
theorem Good.length : ds.length = w.committed.length := same ▸ good.well.owes.length_eq.trans (world_length _ _)
theorem Good.crowds_with : crowds s (w.with I v) (ds ++ [D]) = crowds s w₀ ds ++ [fresh w D v] := by
  rw [Tags.crowds_with (good.length same) (good.length same ▸ good.unnoted), crowds_alike same]
variable {p : Loc → Party G → OutputShares} {r₁ r₂ : Elt → Elt → Elt} {st : Prop} (n : Noise G)
theorem Good.mask_old {m : ℕ} (h : m < ds.length) :
    mask s (Γ.put ds.length p r₁ r₂ st) (crowds s (w.with I v) (ds ++ [D])) n m = mask s Γ (crowds s w ds) n m := by
  rw [good.crowds_with same, crowds_alike same, mask, mask, List.getElem?_append_left (crowds_count.symm ▸ h)]
  rcases e : (crowds s w₀ ds)[m]? with _ | C
  · rfl
  · simp only [Option.elim, (alike_put (good.no_at e ▸ h.ne) p r₁ r₂ st).shut]
theorem Good.ideal_with : let Γ' := Γ.put ds.length p r₁ r₂ st; let z := ideal s Γ w ds n
    ideal s Γ' (w.with I v) (ds ++ [D]) n =
      (z.1.with I (v + bump I.1 (mask s Γ' (crowds s (w.with I v) (ds ++ [D])) n ds.length)), z.2) := by
  have len := good.length same
  refine Prod.ext ?_ (Prod.ext (state_same (fun b hb => ?_) fun _ _ => rfl) rfl)
  · exact (shift_with _ _ fun m hm => good.mask_old same n (len ▸ hm)).trans (by rw [← len]; rfl)
  · have := good.run_lt hb
    simp only [shift, taskAt_old (len ▸ this), good.mask_old same n this]
theorem Good.member_with : let Γ' := Γ.put ds.length p r₁ r₂ st; let z := member s Γ w ds n
    member s Γ' (w.with I v) (ds ++ [D]) n = (z.1.with I (v + bump I.1 (mask s Γ' (crowds s (w.with I v) (ds ++ [D])) n ds.length) +
      p (loc s (fresh w D v) Γ' n)), z.2) := by
  intro Γ' z
  have len := good.length same
  have old {m} (h : m < ds.length) : (realGap s Γ' (crowds s (w.with I v) (ds ++ [D])) n).pre m = (realGap s Γ (crowds s w ds) n).pre m ∧
      (realGap s Γ' (crowds s (w.with I v) (ds ++ [D])) n).post m = (realGap s Γ (crowds s w ds) n).post m := by
    rw [good.crowds_with same, crowds_alike same]
    simp only [realGap, List.getElem?_append_left (crowds_count.symm ▸ h)]
    rcases e : (crowds s w₀ ds)[m]? with _ | C
    · simp only [Option.elim, and_self]
    · have a := alike_put (Γ := Γ) (good.no_at e ▸ h.ne) p r₁ r₂ st
      have a' := a.1
      rw [good.no_at e] at a'
      simp only [Option.elim, Γ', a.loc, a.filled, a.mend, a', and_self]
  have l : (ideal s Γ w ds n).1.committed.length = ds.length := (world_length _ _).trans len.symm
  have e1 : (realGap s Γ' (crowds s (w.with I v) (ds ++ [D])) n).state (ideal s Γ w ds n).2.1 =
      (realGap s Γ (crowds s w ds) n).state (ideal s Γ w ds n).2.1 := state_same (fun b hb => by
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact (old (good.run_lt hb')).2) fun _ _ => rfl
  have e2 : (realGap s Γ' (crowds s (w.with I v) (ds ++ [D])) n).pre ds.length = p (loc s (fresh w D v) Γ' n) := by
    rw [good.crowds_with same]
    simp only [realGap, ← crowds_count (s := s) (w := w₀) (ds := ds), List.getElem?_concat_length, Option.elim, Γ', Ghost.put, update_self]
  unfold member
  dsimp only
  rw [good.ideal_with same n]
  dsimp only
  rw [e1, world_with fun m hm => (old (l ▸ hm)).1, l, e2]
  rfl

omit n
variable (W : Well (virt (w.with I v) s) g s (ds ++ [D]))
include W
omit W in
theorem Good.fresh_mem : fresh w D v ∈ crowds s (w.with I v) (ds ++ [D]) := by
  rw [good.crowds_with same]; exact List.mem_append_right _ (List.mem_singleton_self _)
theorem Good.no_tag : ∀ τ ∈ s.tags, ¬ (fresh w D v).Under τ.2.1 := fun τ hτ u => by
  obtain ⟨-, -, b, hb, e, -⟩ := tag_under W.tidy (good.fresh_mem same) hτ u
  exact absurd (good.run_lt hb) (by rw [e, good.length same]; exact lt_irrefl _)
theorem Good.unbased (m : (fresh w D v).t matches .keygen _) : drew s (fresh w D v).of 0 = none := by
  by_contra h
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨C₀, h₀, m₀, e⟩ := good.noted.made _ y hy
  have mk {C : Crowd G} (m : C.t matches .keygen _) : ∃ ρ, C.t = .keygen ρ := by revert m; cases C.t <;> simp
  have := make_unique W.owes (show C₀ ∈ crowds s (w.with I v) (ds ++ [D]) by
    rw [good.crowds_with same]; exact List.mem_append_left _ h₀) (good.fresh_mem same) (mk m₀) (mk m) e
  exact absurd (good.index_lt h₀) (by rw [this, good.length same]; exact lt_irrefl _)
theorem Good.with (lt : ds.length < G.maxRuns) (parted : ∀ d i j, w₀.Parted d i j → w.Parted d i j)
    (zero : let C := fresh w D v; Tests C → (∀ k ∈ [0, 1, 3, 4], element (C.totT .tagTest) k = 0) ∧ (C.t.receivers = ∅ → cut (16, 32) (C.totT .macKeys) = 0))
    (hides : let C := fresh w D v; if Tests C then Hides s C (Γ.put ds.length p r₁ r₂ st) w else p = 0) :
    Good s (Γ.put ds.length p r₁ r₂ st) g (w.with I v) (ds ++ [D]) ∧
      pot s (Γ.put ds.length p r₁ r₂ st) (w.with I v) (ds ++ [D]) ≤ pot s Γ w₀ ds := by
  have no : (fresh w D v).no = ds.length := (good.length same).symm
  have cs := good.crowds_with (I := I) (v := v) (D := D) same
  have split {P : Crowd G → Prop} (h : ∀ C ∈ crowds s w₀ ds, P C) (h' : P (fresh w D v)) : ∀ C ∈ crowds s (w.with I v) (ds ++ [D]), P C := by
    rw [cs]; intro C hC
    rcases List.mem_append.1 hC with hC | hC
    exacts [h C hC, List.mem_singleton.1 hC ▸ h']
  have like {C} (hC : C ∈ crowds s w₀ ds) := alike_put (Γ := Γ) (good.index_lt hC).ne p r₁ r₂ st
  have five := good.none_new (k := 5) (by decide)
  have up {m : ℕ} {C} (hC : (crowds s w₀ ds)[m]? = some C) : (crowds s (w.with I v) (ds ++ [D]))[m]? = some C := by
    rw [cs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1]; exact hC
  refine ⟨⟨W, by rw [List.length_append]; exact lt, ⟨fun m k y h => (good.noted.drawn m k y h).imp_right fun ⟨a, C, hC, b⟩ => ⟨a, C, up hC, b⟩,
    split good.noted.sent fun _ τ hτ _ _ h => absurd h.1 (good.no_tag same W τ hτ), split good.noted.zero fun T => ?_,
    split good.noted.base fun m y h => ?_, split good.noted.based fun _ h => ?_, fun of y h => ?_⟩, split (fun C hC => ?_) ?_⟩, ?_⟩
  · rw [no, good.unnoted]; simpa only [element_zero] using zero T
  · rw [good.unbased same W m] at h; cases h
  · rw [no, five] at h; cases h
  · obtain ⟨C, hC, x⟩ := good.noted.made of y h
    exact ⟨C, cs ▸ List.mem_append_left _ hC, x⟩
  · have := good.hides C hC
    split_ifs at this ⊢
    exacts [(like hC).hides parted this, (like hC).1.trans this]
  · dsimp only at hides
    split_ifs at hides ⊢
    exacts [⟨hides.1, hides.2, hides.3, hides.4, hides.5, hides.6⟩, by rw [no]; exact (update_self ..).trans hides]
  refine add_le_add ?_ (mul_le_mul_left (Nat.cast_le.2 ?_) _)
  · split_ifs with x y
    · rfl
    · obtain ⟨C, hC, x⟩ := x
      refine absurd (split (P := fun C => ¬ (Γ.put ds.length p r₁ r₂ st).stuck C.no ∧ (Rooted s C ∨ Fooled s C) → Bad s Γ w₀ ds)
        (fun C hC x => ⟨C, hC, (like hC).2.2.2 ▸ x⟩) (fun x => ?_) C hC x) y
      rcases x.2 with ⟨-, ⟨τ, hτ, u⟩, -⟩ | ⟨u, -⟩
      · exact absurd u.1 (good.no_tag same W τ hτ)
      · rw [no, five] at u; cases u
    all_goals exact zero_le
  · unfold budget
    rw [List.length_append, List.length_singleton, sum_range_succ, cs, sum_congr rfl (g := fun no => (crowds s w₀ ds)[no]?.elim 0 fun C =>
      (if Shut s C Γ then 192 else 0) + if Tests C ∧ ¬ Γ.stuck C.no ∧ drew s no 5 = none then 2 else 0) fun m hm => ?_]
    · rw [← crowds_count (s := s) (w := w₀) (ds := ds), List.getElem?_concat_length, crowds_count]
      simp only [Option.elim]
      split_ifs <;> omega
    · rw [List.getElem?_append_left (crowds_count.symm ▸ mem_range.1 hm)]
      rcases e : (crowds s w₀ ds)[m]? with _ | C
      · rfl
      · have a := like (List.mem_of_getElem? e)
        simp only [Option.elim, a.shut, a.2.2.2]
end MoulinHelped.Adaptive.Tags
