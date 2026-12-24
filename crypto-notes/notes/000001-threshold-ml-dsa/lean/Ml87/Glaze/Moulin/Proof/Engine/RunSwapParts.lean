import Ml87.Glaze.Moulin.Proof.Engine.RunInv
-- A copy of `Moulin.Proof.Engine.RunSwapParts`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G}
abbrev Cont (G : Setup) := Got G → Steps G (Kept G)
def Run.swap (a : Run G) (x : FirstDraws G) (k : Cont G) : Run G := { a with x := x, wait := a.wait.map fun p => (p.1, k) }
def World.swap (w : World G) (i : ℕ) (x : FirstDraws G) (k : Cont G) : World G := { w with runs := w.runs.modify i (·.swap x k) }
structure Mode.Hides (μ : Mode F) : Prop where
  read : ∀ (w : World G) (i : ℕ) x k a r, (∀ b ∈ w.runs[i]?, b.Leads) → μ.read (w.swap i x k) a r = μ.read w a r
  read_own : ∀ w (a : Run G) x k r, μ.read w (a.swap x k) r = μ.read w a r
  points : ∀ (w : World G) i x k d, μ.points (w.swap i x k) d = μ.points w d
  gate : ∀ (w : World G) i x k c a v, μ.pass (w.swap i x k) c a v = μ.pass w c a v
  gate_own : ∀ w c (a : Run G) x k v, μ.pass w c (a.swap x k) v = μ.pass w c a v
  stops : ∀ (a : Run G) x k kept, μ.stops (a.swap x k) kept ↔ μ.stops a kept
variable {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G} {i : ℕ} {x : FirstDraws G} {k k' : Cont G} {a : Run G}
theorem find_modify {β γ : Type} {f : β → β} {p : β → Bool} (hp : ∀ a, p (f a) = p a) (g : Option β → γ)
    (hg : ∀ a, g (some (f a)) = g (some a)) (l : List β) (i : ℕ) : g ((l.modify i f).find? p) = g (l.find? p) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => by_cases h : p a <;> simp [hp, h, hg]
    | succ i => by_cases h : p a <;> simp [h, ih]
theorem countP_modify {β : Type} {f : β → β} {p : β → Bool} (hp : ∀ a, p (f a) = p a) (l : List β) (i : ℕ) :
    (l.modify i f).countP p = l.countP p := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [List.countP_cons, hp, ih]
theorem find_swap {γ : Type} {p : Run G → Bool} (hp : ∀ a : Run G, p (a.swap x k) = p a) (g : Option (Run G) → γ)
    (hg : ∀ a : Run G, g (some (a.swap x k)) = g (some a)) : g ((w.swap i x k).runs.find? p) = g (w.runs.find? p) :=
  find_modify hp g hg _ _
theorem countP_swap {p : Run G → Bool} (hp : ∀ a : Run G, p (a.swap x k) = p a) :
    (w.swap i x k).runs.countP p = w.runs.countP p := countP_modify hp _ _
theorem parts_swap : (a.swap x k).parts ρ s = a.parts ρ s := by simp only [Run.parts, Run.sums, Run.swap]
theorem swap_length : (w.swap i x k).runs.length = w.runs.length := List.length_modify ..
theorem swap_at (c : ℕ) : (w.swap i x k).runs[c]? = (w.runs[c]?).map fun a => if i = c then a.swap x k else a :=
  List.getElem?_modify ..
theorem swap_get (h : w.runs[i]? = some a) : (w.swap i x k).runs[i]? = some (a.swap x k) := by simp [swap_at, h]
theorem swap_other {c : ℕ} (h : c ≠ i) : (w.swap i x k).runs[c]? = w.runs[c]? := by simp [swap_at, h.symm]
theorem swap_mem {b : Run G} (h : b ∈ (w.swap i x k).runs) : b ∈ w.runs ∨ ∃ a ∈ w.runs, b = a.swap x k := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem h
  rw [swap_at] at hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hc
  split
  · exact .inr ⟨a, List.mem_of_getElem? ha, rfl⟩
  · exact .inl (List.mem_of_getElem? ha)
theorem holds_swap (d j) : (w.swap i x k).holds d j = w.holds d j := by
  unfold World.holds
  split
  · exact find_swap (fun _ => rfl) (·.elim 0 Run.given) fun _ => rfl
  · rfl
theorem point_swap (d) : (w.swap i x k).point ρ s d = w.point ρ s d := by
  have := find_swap (w := w) (i := i) (x := x) (k := k) (p := fun a : Run G => a.Leads ∧ a.dg.rid.near = d.rid.near) (fun _ => rfl)
    (·.elim 0 (·.parts ρ s)) fun _ => by simp only [Option.elim_some, parts_swap]
  have h (e d j) : (w.swap i x k).nearTag e d j = w.nearTag e d j := rfl
  funext o p
  simp only [World.point, this, h]
theorem points_swap (d) : (w.swap i x k).points ρ s d = w.points ρ s d := by
  funext o; cases o
  · simp only [World.points, World.dealt, point_swap]
  · exact holds_swap _ _
theorem kept_swap (d j) : ((w.swap i x k).run d j).bind (·.kept) = (w.run d j).bind (·.kept) :=
  find_swap (fun _ => rfl) (·.bind Run.kept) fun _ => rfl
theorem read_swap (π : Trapdoor G) (hl : ∀ b ∈ w.runs[i]?, b.Leads) (r) : (w.swap i x k).read π a r = w.read π a r := by
  have key (j) : (r.nonces j).getLeft?.bind ((w.swap i x k).runs[·]?) =
      ((r.nonces j).getLeft?.bind (w.runs[·]?)).map fun b => if (r.nonces j).getLeft? = some i then b.swap x k else b := by
    cases (r.nonces j).getLeft? <;> simp [swap_at, eq_comm]
  unfold World.read
  simp only [key]
  refine if_ctx_congr (and_congr_right fun _ => forall₂_congr fun j _ => ?_) (fun h => congrArg some ?_) fun _ => rfl
  · cases (r.nonces j).getLeft?.bind (w.runs[·]?) with
    | none => simp
    | some b => simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']; split <;> rfl
  · have h1 (j) : (((r.nonces j).getLeft?.bind (w.runs[·]?)).map fun b =>
        if (r.nonces j).getLeft? = some i then b.swap x k else b).elim 0 (·.first) =
        ((r.nonces j).getLeft?.bind (w.runs[·]?)).elim 0 (·.first) := by
      cases (r.nonces j).getLeft?.bind (w.runs[·]?) with
      | none => rfl
      | some b => simp only [Option.map_some, Option.elim_some]; split <;> rfl
    have h2 (j) (hj : j ∈ (a.dg.1.old \ G.C).erase a.party) : (r.nonces j).getLeft? ≠ some i := fun hi => by
      obtain ⟨b, hb, hs, ht, -⟩ := h.2 j (mem_of_mem_erase hj)
      rw [hi] at hb
      have := hl b hb
      rw [Run.Leads, ht, hs, show (honest a.dg.1.old).head? = some a.party from h.1] at this
      exact ne_of_mem_erase hj (Option.some.inj this).symm
    simp only [h1, readKeys]
    congr 2 <;> exact sum_congr rfl fun j hj => by simp only [if_neg (h2 j hj), Option.map_id']
theorem boxed_swap : (w.swap i x k).finalCall (F := F) ρ s a = w.finalCall ρ s a := by
  have h (κ : Kept G) : (w.swap i x k).past ρ s a κ = w.past ρ s a κ := by
    simp only [World.past, World.dealt, kept_swap, point_swap, points_swap]
  funext v
  unfold World.finalCall
  rw [funext h]
theorem boxed_own : w.finalCall (F := F) ρ s (a.swap x k) = w.finalCall ρ s a := by
  have h (κ : Kept G) : w.past ρ s (a.swap x k) κ = w.past ρ s a κ := by unfold World.past; rw [parts_swap]; rfl
  have h' (κ : Kept G) : (a.swap x k).hid ρ s κ = a.hid ρ s κ := by unfold Run.hid; rw [parts_swap]
  funext v; unfold World.finalCall; rw [funext h, funext h']; rfl
theorem hides_hybrid (π : Trapdoor G) (n : ℕ) (own back) : (hybrid (F := F) ρ s π n own back).Hides where
  read _ _ _ _ _ _ h := read_swap π h _
  read_own _ _ _ _ _ := rfl
  points _ _ _ _ _ := points_swap _
  gate w i x k c a v := by
    simp only [hybrid, real, World.entry, kept_swap, funext (holds_swap (w := w) (i := i) (x := x) (k := k) a.dg), boxed_swap]
  gate_own _ _ _ _ _ _ := by simp only [hybrid, real, World.entry, boxed_own]; simp only [Run.swap]
  stops _ _ _ _ := by simp only [hybrid, Run.swap, Run.Leads, Run.sums]
theorem push_swap (j t x') (h : w.runs.length = i) : (w.push (.fresh j t x')).swap i x k = w.push (.fresh j t x) := by
  subst h
  simp only [World.swap, World.push]
  congr 1
  induction w.runs with
  | nil => rfl
  | cons a l ih => simpa using ih
theorem admits_swap' {c e r} : (w.swap i x k).Admits c a e r ↔ w.Admits c a e r := by
  unfold World.Admits; rw [swap_length]; rfl
theorem admits_swap {c e r} : (w.swap i x k).Admits c (a.swap x k') e r ↔ w.Admits c a e r := admits_swap' (a := a)
theorem four_swap (hμ : μ.Hides) (d) : (w.swap i x k).four μ d = (fun y => (y.1, y.2.swap i x k)) <$> w.four μ d := by
  unfold World.four
  rw [hμ.points, show (w.swap i x k).fours = w.fours from rfl]
  split
  · rfl
  · rw [Functor.map_map]; rfl
theorem fourFor_swap (hμ : μ.Hides) (e d) :
    (w.swap i x k).fourFor μ e d = (fun y => (y.1, y.2.swap i x k)) <$> w.fourFor μ e d := by
  unfold World.fourFor
  split
  · exact four_swap hμ d
  · rfl
theorem heard_swap' (hμ : μ.Hides) (hl : ∀ b ∈ w.runs[i]?, b.Leads) (e r off) :
    (w.swap i x k).heard μ a e r off = w.heard μ a e r off := by
  unfold World.heard; rw [hμ.read _ _ _ _ _ _ hl]; rfl
theorem heard_swap (hμ : μ.Hides) (hl : ∀ b ∈ w.runs[i]?, b.Leads) (e r off) :
    (w.swap i x k).heard μ (a.swap x k') e r off = (w.heard μ a e r off).swap x k' := by
  rw [heard_swap' hμ hl]; unfold World.heard; rw [hμ.read_own]; rfl
theorem got_swap' (hμ : μ.Hides) (hl : ∀ b ∈ w.runs[i]?, b.Leads) (e r held off g) :
    (w.swap i x k).got μ a e r held off g = w.got μ a e r held off g := by
  unfold World.got; rw [heard_swap' hμ hl]; rfl
theorem got_swap (hμ : μ.Hides) (hl : ∀ b ∈ w.runs[i]?, b.Leads) (e r held off g) :
    (w.swap i x k).got μ (a.swap x k') e r held off g = w.got μ a e r held off g := by
  unfold World.got; rw [heard_swap hμ hl]; rfl
theorem set_modify_self {β : Type} (l : List β) (i : ℕ) (f : β → β) (b : β) :
    (l.modify i f).set i b = l.set i b ∧ (l.set i b).modify i f = l.set i (f b) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [ih]
theorem set_modify_other {β : Type} (l : List β) {i c : ℕ} (h : c ≠ i) (f : β → β) (b : β) :
    (l.modify i f).set c b = (l.set c b).modify i f := by
  induction l generalizing i c with
  | nil => simp
  | cons a l ih => cases i <;> cases c <;> simp_all
theorem after_swap_fly (m : Sent G) (k₀ k₁ : Cont G) : (w.swap i x k).after μ i (a.swap x k') (.inr (m, k₁)) =
    ((w.after μ i a (.inr (m, k₀))).1, (w.after μ i a (.inr (m, k₀))).2.swap i x k₁) := by
  simp only [World.after, World.swap, set_modify_self]; rfl
theorem after_swap_end (hμ : μ.Hides) (o : Option (Kept G)) : (w.swap i x k).after μ i (a.swap x k') (.inl o) =
    ((w.after μ i a (.inl o)).1, (w.after μ i a (.inl o)).2.swap i x k) := by
  cases o with
  | none => simp only [World.after, World.swap, set_modify_self]; rfl
  | some kept => simp only [World.after, hμ.stops]; split <;> simp only [World.swap, set_modify_self] <;> rfl
theorem after_swap_other {c : ℕ} (h : c ≠ i) (y) :
    (w.swap i x k).after μ c a y = ((w.after μ c a y).1, (w.after μ c a y).2.swap i x k) := by
  rcases y with (_ | kept) | ⟨m, k₁⟩ <;> simp only [World.after]
  · simp only [World.swap, set_modify_other _ h]
  · split <;> simp only [World.swap, set_modify_other _ h]
  · simp only [World.swap, set_modify_other _ h]
theorem World.Sane.swap (h : w.Sane ρ) : (w.swap i x k).Sane ρ where
  length := swap_length.trans_le h.length
  seat b hb := by rcases swap_mem hb with hb | ⟨a, ha, rfl⟩; exacts [h.seat b hb, h.seat a ha]
  cap := (countP_swap fun _ => rfl).trans_le h.cap
  nonce c b hb := by
    rw [swap_at] at hb
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [swap_length]; split <;> exact h.nonce c a ha
  kept b hb hk := by
    rcases swap_mem hb with hb | ⟨a, ha, rfl⟩
    · exact h.kept b hb hk
    · simp [Run.swap, h.kept a ha hk]
  passed c hc := by
    obtain ⟨a, ha, hl⟩ := h.passed c hc
    exact ⟨if i = c then a.swap x k else a, by simp [swap_at, Option.mem_def.1 ha], by split <;> exact hl⟩
  tags τ hτ := by
    obtain ⟨a, ha, hl⟩ := h.tags τ hτ
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    exact ⟨if i = c then a.swap x k else a, List.mem_of_getElem? (i := c) (by simp [swap_at, hc]), by split <;> exact hl⟩
end Moulin.Engine
