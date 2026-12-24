import LedgerRules.ExpandedCircuit
import TowerProofs.NlTerms
/-! The table holds on w iff the glue rows (CellTableRel.glue n (NL.G id)) hold on w. -/
namespace CompiledCircuits
open TowerField RowChecker
def GR.toG (q : GR) : TowerProofs.ReferenceVerifier.GRow := ⟨q.kind, q.slot, q.rep, q.I, q.e⟩
/-- the rows of an NL record -/
def xpOf (s : TowerProofs.ReferenceVerifier.NL) : Xp := ⟨s.NB, s.NI, s.nwd, s.kb, s.rows.map fun q => ⟨q.kind, q.slot, q.rep, q.I, q.e⟩, #[]⟩
def Xp.Fits (x : Xp) (s : TowerProofs.ReferenceVerifier.NL) : Prop := s.rows = x.rows.map GR.toG ∧ s.kb = x.kb
theorem xpOf_fits (s) : (xpOf s).Fits s := ⟨by simp only [xpOf, List.map_map]; exact (List.map_id _).symm, rfl⟩
theorem buckets_get (kb n j) (h : j < n) : ∀ l, (buckets kb n l)[j]? = some (l.filter fun q => key kb q.kind q.slot q.I = j)
  | [] => by simp [buckets, h]
  | q :: l => by
    have := buckets_get kb n j h l
    unfold buckets at this ⊢
    rw [List.foldr_cons, Array.getElem?_modify, this, List.filter_cons]
    by_cases c : key kb q.kind q.slot q.I = j <;> simp [c]
theorem look_eq {kb n k sl I} (l) (a : I < n) (b : k < 3) (c : sl < 44) : look kb (buckets kb (132 * n) l) k sl I = l.flatMap (·.at kb k sl I) := by
  have : I / 2 ^ kb ≤ I := Nat.div_le_self _ _
  rw [look, Array.getD_eq_getD_getElem?, buckets_get _ _ _ (by unfold key; omega), Option.getD_some]
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]; split
    · rfl
    · next h =>
      rw [GR.at, if_neg, List.nil_append]
      rintro ⟨rfl, rfl, e⟩; refine h (decide_eq_true ?_); unfold key; split at e <;> rw [e]
theorem G_eq {x : Xp} {s} (h : x.Fits s) (k sl I) : s.G id k sl I = x.rows.flatMap (·.at x.kb k sl I) := by
  rw [TowerProofs.ReferenceVerifier.NL.G, h.1, h.2, List.flatMap_map]; rfl
theorem inst_congr {G G' : Nat → Nat → Nat → Lc} {I} (h : ∀ k < 3, ∀ s < 44, G k s I = G' k s I) : inst G I = inst G' I := by
  have e : ∀ a n, a + n ≤ 44 → ∀ s ∈ List.range' a n, G 0 s I = G' 0 s I ∧ G 1 s I = G' 1 s I ∧ G 2 s I = G' 2 s I := fun a n u s m => by
    have := (List.mem_range'_1.1 m).2; exact ⟨h _ (by omega) _ (by omega), h _ (by omega) _ (by omega), h _ (by omega) _ (by omega)⟩
  unfold inst; congr 1; congr 1
  · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
  · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
  · refine List.map_congr_left fun j m => ?_
    have := List.mem_range.1 m; congr 1
    · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
    · exact List.flatMap_congr fun s m => by simp only [e _ _ (by omega) s m]
variable (w : Nat → K)
theorem glue_iff (n G) : (TowerProofs.CellTableRel.glue n G).Sat w ↔ ∀ I < n, ∀ r ∈ inst G I, r.Holds w := by
  have g : ∀ j < 4, TowerProofs.CellTableRel.grp j = List.range' (8 * j) 8 := fun j h => if_pos h
  simp only [TowerProofs.CellTableRel.glue, Glue.Sat, inst, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_append, List.mem_range, Row.Holds, dotv, fadd_zero]
  exact ⟨fun h I i => ⟨⟨h.1 I i, fun s m => (h.2.1 I i s m).symm⟩, fun j m => g j m ▸ h.2.2 I i j m⟩,
    fun h => ⟨fun I i => (h I i).1.1, fun I i s m => ((h I i).1.2 s m).symm, fun I i j m => (g j m).symm ▸ (h I i).2 j m⟩⟩
theorem triv_holds {r : Row} (h : triv r = true) : r.Holds w := by
  simp only [triv, Bool.and_eq_true, List.isEmpty_iff] at h; rw [Row.Holds, h.1, h.2]; rfl
theorem cp_eq (f) : ∀ l, lcv w (cp f l) = lcv w (l.map fun e => (e.1, kT (f e.2)))
  | [] => rfl
  | e :: l => by
    have := cp_eq f l; unfold cp at this ⊢
    rw [List.filterMap_cons, List.map_cons, lcv_cons, ← this]
    by_cases h : f e.2 = 0
    · simp only [h, if_true]; exact ((congrArg (fadd · _) (zero_fmul _)).trans (zero_fadd _)).symm
    · simp only [h, if_false]; rfl
theorem dotv_app (a b) : dotv w (a ++ b) = fadd (dotv w a) (dotv w b) := by
  induction a with
  | nil => exact (zero_fadd _).symm
  | cons e l ih => rw [List.cons_append, dotv, dotv, ih]; tf; ring
theorem comp_eq (ps : List (Lc × Lc)) : dotv w (ps.flatMap (comp 0)) = kT (dotv w ps).c0 ∧ dotv w (ps.flatMap (comp 1)) = kT (dotv w ps).c1 ∧ dotv w (ps.flatMap (comp 2)) = kT (dotv w ps).c2 := by
  induction ps with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p l ih =>
    simp only [List.flatMap_cons, dotv_app, ih, comp, dotv, lcv_append, cp_eq, comps, kT_mul, kT_add, fadd_zero, if_true, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
    refine ⟨congrArg kT ?_, congrArg kT ?_, congrArg kT ?_⟩ <;> simp only [fadd, fmul] <;> kf <;> ring
theorem split_iff (r : Row) : (∀ s ∈ split r, s.Holds w) ↔ r.Holds w := by
  simp only [split, List.forall_mem_cons, Row.Holds, comp_eq, cp_eq, comps, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨fun h => T.ext (kT_inj h.1) (kT_inj h.2.1) (kT_inj h.2.2), fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩⟩
theorem parts_iff (r : Row) : (∀ s ∈ parts r, s.Holds w) ↔ r.Holds w := by
  rw [← holds_norm w r]; unfold parts; dsimp only; split
  · exact ⟨fun _ => triv_holds w ‹_›, fun _ => nofun⟩
  · rw [← split_iff]
    refine ⟨fun h s m => (holds_norm w s).1 ?_, fun h s m => ?_⟩
    · cases t : triv (normR s)
      exacts [h _ (List.mem_filter.2 ⟨List.mem_map_of_mem m, by rw [t]; rfl⟩), triv_holds w t]
    · obtain ⟨u, v, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1; exact (holds_norm w u).2 (h u v)
theorem table_iff {x : Xp} {s} (h : x.Fits s) (n) : (∀ r ∈ table x n, r.Holds w) ↔ (TowerProofs.CellTableRel.glue n (s.G id)).Sat w := by
  have e : ∀ I < n, inst (look x.kb (buckets x.kb (132 * n) x.rows)) I = inst (s.G id) I := fun I i => inst_congr fun k a sl b => by rw [look_eq _ i a b, G_eq h]
  simp only [glue_iff, table, List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, parts_iff, List.mem_range]
  exact ⟨fun u I i => e I i ▸ u.2 I i, fun u => ⟨rfl, fun I i => (e I i).symm ▸ u I i⟩⟩
theorem table_zero (x n) : (table x n)[0]? = some ⟨[], []⟩ := by simp [table]
#print axioms table_iff
end CompiledCircuits
