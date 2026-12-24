import NistP.GoSmall.Trace.Link.Fine
/-! # From the statements on units (`Asm/Units.lean`) to the relations of the plans -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
variable {c : Params} {F : Forms} {V : Vector} {p : ℕ}

/-- STATUS: what `Performs` gives is the relation `unit`, on the cells of the plan. -/
theorem does_holds {u l t m m'} (e : F.vec.task u (fun _ => 0) l = some t) (d : F.vec.Does c.p u l m m') :
    Rel.holds c F (.unit u l) [t.sources.map m] (t.lanes.map (·.1.cells.map m')) := fun _ e' _ => Option.some.inj (e.symm.trans e') ▸ ⟨m, m', rfl, rfl, d⟩

/-- STATUS: what `Serves` gives (`Asm.Arm.wordUnits_ok`) is the relation `six`. -/
theorem made_holds {u a l t m m'} (e : wordTask u a l = some t) (d : t.Made c.p m m') :
    Rel.holds c F (.six u a l) [t.sources.map m] (t.lanes.map (·.1.cells.map m')) := fun _ e' _ => Option.some.inj (e.symm.trans e') ▸ ⟨m, m', rfl, rfl, d⟩

/-- STATUS: what `Looks` gives is the relation `look`, for words whose low 15 bits are the digits. -/
theorem looks_holds {len off n l s} (e : F.vec.scan len off n l = some s) {t : List W} {ds : List W} {digit : ℕ → ℕ} {m' : ℕ → W} (hd : ∀ j, digit j % 2 ^ 15 = (ds.getD j 0).toNat % 2 ^ 15)
    (r : ∀ x ∈ s.lanes, let d := digit x.2.1 % 2 ^ 15; d / 2 < len / (2 * F.vec.planes) → ∀ v, F.vec.Holds c.p F.vec.stored (F.vec.entry t 1 (d / 2) x.2.2) v →
      F.vec.Holds c.p x.1.cls (x.1.cells.map m') (if x.2.2 = 1 ∧ d % 2 = 1 then -v else v)) :
    Rel.holds c F (.look len off n l) (t :: ds.map ([·])) (s.lanes.map (·.1.cells.map m')) := by
  rintro s' _ _ e' ⟨⟩ - i x hx
  cases e.symm.trans e'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  rw [show (ds.map ([·])).flatten = ds by simp [← List.flatMap_def], ← hd, getD_get (s.lanes.map _) _ (by simpa using hi), List.getElem_map]
  exact r _ (List.getElem_mem hi)

theorem holds_mono {a b x v} (f : Fine V) (le : ((V.range a).zip (V.range b)).all (fun x => x.2.1 ≤ x.1.1 && x.1.2 ≤ x.2.2)) (r : V.Holds p a x v) : V.Holds p b x v := by
  have l := (f.ranges a).1.trans (f.ranges b).1.symm
  refine ⟨r.1, List.forall₂_iff_get.2 ⟨r.2.1.length_eq.trans l, fun i i1 i2 => ?_⟩, r.2.2⟩
  have u := (List.forall₂_iff_get.1 r.2.1).2 i i1 (l ▸ i2)
  have w := List.all_eq_true.1 le ((V.range a)[i]'(l ▸ i2), (V.range b)[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.get_eq_getElem] at u w ⊢
  omega

/-- A class that has all sums of its elements and one number that is not zero has all residues. -/
theorem full [Fact p.Prime] (unit : ∀ u l t m, V.task u (fun _ => 0) l = some t → ∃ m0 m', t.sources.map m = t.sources.map m0 ∧ V.Does p u l m0 m')
    {u l d a b junk beside} (e : V.task u (fun _ => 0) l = some ⟨[(d, .add a b)], junk, beside⟩) (nd : (a.cells ++ b.cells).Nodup) (la : a.cells.length = V.planes) (lb : b.cells.length = V.planes)
    (up : ∀ x v, V.Holds p d.cls x v → V.Holds p a.cls x v) {x y g} (hx : V.Holds p a.cls x 0) (hy : V.Holds p b.cls y g) (g0 : g ≠ 0) (v) : ∃ z, V.Holds p d.cls z v := by
  have ab : a ≠ b := fun c => by
    have : V.planes = 0 := by subst c; by_contra z; obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (la ▸ Nat.pos_of_ne_zero z); exact List.disjoint_of_nodup_append nd hi hi
    obtain rfl : x = y := by rw [List.length_eq_zero_iff.1 (hx.1.trans this), List.length_eq_zero_iff.1 (hy.1.trans this)]
    exact g0 (hy.2.2.symm.trans hx.2.2)
  have step (x w) (hx : V.Holds p a.cls x w) : ∃ z, V.Holds p d.cls z (w + g) := by
    obtain ⟨m0, m', s, does⟩ := unit u l _ (fun i => (((a.cells ++ b.cells).zip (x ++ y)).lookup i).getD 0) e
    have s : (a.cells ++ b.cells).map m0 = x ++ y := by
      rw [← lookup_zip (fun _ => 0) _ (x ++ y) nd (by simp [la, lb, hx.1, hy.1])]; simpa [Task.sources, Elem.srcs] using s.symm
    rw [List.map_append] at s
    obtain ⟨s1, s2⟩ := List.append_inj s (by simp [la, hx.1])
    have := does _ _ e (fun z => if z = a then w else g) (by simp [Elem.srcs, s1, s2, ab.symm, hx, hy]) (by simp) _ List.mem_cons_self
    exact ⟨_, by simpa [Elem.value, ab.symm] using this⟩
  have all (k : ℕ) : ∃ z, V.Holds p d.cls z ((k + 1 : ℕ) * g) := by
    induction k with
    | zero => simpa using step x 0 hx
    | succ k ih => obtain ⟨z, hz⟩ := ih; simpa [add_mul] using step z _ (up _ _ hz)
  simpa [g0] using all (v / g - 1).val

end NistP.GoSmall.Trace.Link
