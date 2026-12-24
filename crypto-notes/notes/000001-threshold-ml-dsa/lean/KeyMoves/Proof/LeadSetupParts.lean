import KeyMoves.Proof.LeadForest

/-! # Parts and entries of a set-up, at a place and in the replay -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {K : Com T} {kind : Kind} {I L : Finset ℕ} {good : Role → Bool} {y : Talk T} {r : Run T} {g x a b : ℕ} {j l : Role}
  {part : ℕ → ℕ → Wrap T}

/-- The roles that go on are the lines of `L`, and the forest on `L` has passed its tests. -/
structure Staged (D : Design T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (good : Role → Bool) (y : Talk T) : Prop where
  (nodup : y.cast.Nodup) (invited : ∀ l ∈ y.cast, l ∈ roles I ∅) (apart : Apart (.setup K kind I) good y.cast y.num)
  (cast : ∀ l, l ∈ roles L ∅ ↔ l ∈ y.cast) (wood : (D.forest K kind L).Wood L)
/-- The run of line `j` in the replay, and the entry that it forms from the parts. -/
abbrev Talk.again (D : Design T) (y : Talk T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (j : ℕ) : Run T := y.replay D (.setup K kind I) (.setup K kind L) (old j)
def Talk.formed (D : Design T) (y : Talk T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (part : ℕ → ℕ → Wrap T) (j l : ℕ) : (ℕ × ℕ) × T.Name :=
  let r := y.again D K kind I L j; let F := D.forest K kind L
  Run.entry D { r with node := r.nk D F fun W => (((rising L).flatMap fun g => (F.part L g j).zip (part g j).keys).lookup W).getD (.own 0) } F l

theorem Staged.role (c : Staged D K kind I L good y) (h : j ∈ y.cast) : j = old j.index ∧ j.index ∈ L := by
  obtain ⟨a, b⟩ := mem_roles_left.1 ((c.cast j).2 h)
  obtain ⟨_, i⟩ := j; cases a; exact ⟨rfl, b⟩
theorem Staged.mem (c : Staged D K kind I L good y) (h : x ∈ L) : old x ∈ y.cast := (c.cast _).1 (mem_roles_left.2 ⟨rfl, h⟩)
theorem Staged.peer (c : Staged D K kind I L good y) (h : x ∈ L) (ne : x ≠ j.index) : old x ∈ (Invite.setup K kind I).peers j :=
  mem_peers.2 ⟨c.invited _ (c.mem h), fun e => ne (congrArg Role.index e), fun e => nomatch e.1⟩
theorem Talk.again_symm (ne : a ≠ b) : (y.again D K kind I L a).key D ⟨false, b⟩ = (y.again D K kind I L b).key D ⟨false, a⟩ :=
  Talk.key_symm (fun e => ne (congrArg Role.index e)) fun e => nomatch e.1
section
variable (c : Staged D K kind I L good y) (p : y.Plays D (.setup K kind I) (.setup K kind L) (old g) r) (hg : g ∈ L)
include c p
theorem Staged.key (h : x ∈ L.erase g) : r.key D ⟨false, x⟩ = (y.again D K kind I L g).key D ⟨false, x⟩ :=
  p.key (c.mem (mem_of_mem_erase h)) (c.peer (mem_of_mem_erase h) (ne_of_mem_erase h))
include hg
theorem Staged.nk {came came'} (same : ∀ W ∈ (D.forest K kind L).nodes, (D.forest K kind L).Adds L g W → came W = came' W) :
    ∀ W ∈ (D.forest K kind L).nodes, g ∉ W → r.nk D (D.forest K kind L) came W = (y.again D K kind I L g).nk D (D.forest K kind L) came' W :=
  Run.nk_same c.wood hg (congrArg Prod.fst p.sets) rfl (congrArg Role.index p.me) rfl p.rid (fun _ => c.key p) same
/-- A good giver sends the part that the replay forms. -/
theorem Staged.partFor (hx : x ∈ L) (e : (D.forest K kind L).part L g x ≠ []) :
    r.partFor D (D.forest K kind L) x = (y.again D K kind I L g).partFor D (D.forest K kind L) x := by
  obtain ⟨ne, -, all⟩ := c.wood.part_ne e
  simp only [Run.partFor, Run.stream, Run.kappa, c.key p (mem_erase.2 ⟨ne.symm, hx⟩), p.sets, p.me, p.rid]
  exact congrArg _ (List.map_congr_left fun W hW => c.nk p hg (fun _ _ _ => rfl) W (all W hW).1 (all W hW).2)
/-- A good taker forms the entries of the replay. -/
theorem Staged.entry (h : x ∈ L.erase g) (s : ℕ) :
    Run.entry D { r with step := s, node := r.nk D (D.forest K kind L) (r.came (D.forest K kind L) (part · g)) } (D.forest K kind L) x =
      y.formed D K kind I L part g x := by
  have key := c.key p h
  have sets : r.sets.1 = L := congrArg Prod.fst p.sets
  have me : r.me.index = g := congrArg Role.index p.me
  refine Prod.ext (by simp only [Run.entry, me]; rfl) (congrArg D.H ?_)
  simp only [Run.pairKey, me, p.rid]
  refine congr (congrArg _ (List.map_congr_left fun W hW => congrArg _ ?_)) (congrArg (Key.prf · _) (Eq.trans ?_ key))
  swap; · simp only [Run.key, p.rid]
  obtain ⟨m, out⟩ := List.mem_filter.1 hW
  refine c.nk p hg (fun W hW add => ?_) W (Layout.mem_members.1 m).1 (by rcases le_total g x with o | o <;> simp_all)
  obtain ⟨g', e⟩ := c.wood.giver hW g
  have mem := Layout.mem_part.2 ⟨hW, add, e⟩
  have low := (c.wood.part_ne (List.ne_nil_of_mem mem)).2.1
  rw [Run.came, Run.givers, sets, me, came_at (part := fun i => (part i g).keys) (mem_rising.2 low) mem, came_at (part := fun i => (part i g).keys)
    (List.mem_filter.2 ⟨mem_rising.2 low, by simpa using List.ne_nil_of_mem mem⟩) mem]
end
theorem Staged.stream (c : Staged D K kind I L good y) (p : y.Plays D (.setup K kind I) (.setup K kind L) (old x) r) (hg : g ∈ L) (ne : g ≠ x) :
    ((y.again D K kind I L g).partFor D (D.forest K kind L) x).stream = r.stream D g g r.me.index := by
  simp only [Run.partFor, Run.stream, Run.kappa, c.key p (mem_erase.2 ⟨ne, hg⟩), p.me, p.rid, Talk.again_symm ne]
  show Key.prf (.prf _ (D.H (.setup _ (min g x) (max g x)))) _ = .prf (.prf _ (D.H (.setup _ (min x g) (max x g)))) _
  rw [min_comm, max_comm]; rfl
/-- With true parts both ends of a pair form one entry. -/
theorem Staged.formed_symm (c : Staged D K kind I L good y) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b)
    (parts : ∀ g ∈ L, ∀ x ∈ L, (D.forest K kind L).part L g x ≠ [] → part g x = (y.again D K kind I L g).partFor D (D.forest K kind L) x) :
    y.formed D K kind I L part a b = y.formed D K kind I L part b a := by
  have one {j} (hj : j ∈ L) := true_parts (D := D) (ρ := y.again D K kind I L) c.wood (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Talk.again_symm) hj (came := fun W => (((rising L).flatMap fun g => ((D.forest K kind L).part L g j).zip (part g j).keys).lookup W).getD (.own 0))
    fun W hW add g e => by
      have mem := Layout.mem_part.2 ⟨hW, add, e⟩
      have low := (c.wood.part_ne (List.ne_nil_of_mem mem)).2.1
      rw [came_at (part := fun i => (part i j).keys) (mem_rising.2 low) mem, parts g low j hj (List.ne_nil_of_mem mem)]
      exact congrArg (Option.getD · (.own 0)) (lookup_zip_map mem)
  show ((min a b, max a b), D.H (.entry _ (min a b) (max a b) (List.map _ (List.filter (fun W => decide (min a b ∉ W ∧ max a b ∉ W)) _))
    (.prf _ (D.H (.last _ (min a b) (max a b)))))) = ((min b a, max b a), D.H (.entry _ (min b a) (max b a)
      (List.map _ (List.filter (fun W => decide (min b a ∉ W ∧ max b a ∉ W)) _)) (.prf _ (D.H (.last _ (min b a) (max b a))))))
  rw [min_comm b, max_comm b]
  refine congrArg _ (congrArg _ (congr (congrArg _ (List.map_congr_left fun W hW => congrArg _ ?_)) (congrArg (Key.prf · _) (Talk.again_symm ne))))
  obtain ⟨m, out⟩ := List.mem_filter.1 hW
  have hW := (Layout.mem_members.1 m).1
  obtain ⟨g, e⟩ := c.wood.giver hW 0
  have : a ∉ W ∧ b ∉ W := by rcases le_total a b with o | o <;> simp_all
  exact (one ha W hW this.1 g (Layout.giver_maker e)).trans (one hb W hW this.2 g (Layout.giver_maker e)).symm

end KeyMoves
