import LedgerRules.LiveAll
import LedgerRules.BlockSorting
import LedgerRules.QuadSlotDuties
/-! Acceptance is blind to order; ready, apart entries are mined as one sorted block. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe Safe.Fam List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {two : Bool}
theorem file_perm (hP : P.Ok) {t} {s s' : Win W} {l l'} (h : ∀ g ∈ l, P.fit two t g) (p : l ~ l')
    (e : l.foldlM (Win.file P two t) s = .ok s') : ∃ s'', l'.foldlM (Win.file P two t) s = .ok s'' := by
  have h := fun g m => PrunedWindows.fit_idx two hP (h g m)
  obtain ⟨_, a, b⟩ := (PrunedWindows.fold_ok two hP h).1 e
  have sy : ∀ a ∈ l, ∀ b ∈ l, (∀ d ∈ dated b, pick P two t d.1 a ≠ some d.2) → ∀ d ∈ dated a, pick P two t d.1 b ≠ some d.2 := by
    rintro ⟨x, u, v⟩ m ⟨x', u', v'⟩ m' r
    have := h _ m; have := h _ m'
    simp only [dated, pick, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at *
    cases two <;> grind
  exact ⟨_, (PrunedWindows.fold_ok two hP fun g m => h g (p.symm.subset m)).2 ⟨rfl, fun g m => a g (p.symm.subset m),
    ((p.pairwise_iff fun q => q.symm).1 (b.imp_of_mem fun m m' r => And.intro r (sy _ m _ m' r))).imp (·.1)⟩⟩
variable (o P Hs) in
/-- the slot's verdict does not read the order of a block -/
def Blind : Prop := ∀ {s t v v' s'}, Fits P Hs t v → v.pairs ~ v'.pairs → Hs.step o s t v = .ok s' → ∃ s'', Hs.step o s t v' = .ok s''
theorem hGap_blind (hP : P.Ok) {K} : Blind o P (hGap P two K) := fun f p e =>
  let ⟨_, a, _⟩ := bind_ok.1 e; let ⟨_, b⟩ := file_perm hP f.2.2 p a; ⟨_, bind_ok.2 ⟨_, b, rfl⟩⟩
theorem hQuad_blind (hP : P.Ok) {cv d m R} : Blind o P (hQuad P two cv d m R) := fun {s t v _ _} f p e => by
  cases a : v.pairs.foldlM (Win.file P two t) s.1 with
  | error => cases (congrArg (Except.map _) a).symm.trans e
  | ok => exact let ⟨_, b⟩ := file_perm hP f.2.2 p a; ⟨_, congrArg (Except.map _) b⟩
theorem one_iff {k : Pack W} : k.one = true ↔ ∀ y ∈ k, ∀ z ∈ k, y.2 = z.2 := by
  cases k with
  | nil => simp [Pack.one]
  | cons a r =>
    simp only [Pack.one, head?_cons, Option.any_some, all_eq_true, beq_iff_eq]
    exact ⟨fun h y m z n => (h y m).symm.trans (h z n), fun h y m => h a (.head _) y m⟩
variable (o P) in
abbrev Blk.wire (b : Blk W) : Blk W := sortBy o P id (b.map (·.sort o P))
theorem wire_perm (b : Blk W) : (b.wire o P).flatten ~ b.flatten ∧ (b.all Pack.one = true → (b.wire o P).all Pack.one = true) := by
  refine ⟨(mergeSort_perm _ _).flatten.trans ?_, fun h => all_eq_true.2 fun k m => ?_⟩
  · induction b with
    | nil => exact .nil
    | cons a r ih => exact (mergeSort_perm _ _).append ih
  · obtain ⟨k, mk, rfl⟩ := mem_map.1 ((mergeSort_perm _ _).subset m)
    exact one_iff.2 fun y a z b => one_iff.1 (all_eq_true.1 h k mk) y ((mergeSort_perm _ _).subset a) z ((mergeSort_perm _ _).subset b)
/-- what apply accepts, it accepts in wire order -/
theorem Spec.wire (hP : P.Ok) (law : Sound o P Hs) (bl : Blind o P Hs) {vs as s s'} (h : Spec o P Hs vs as s) {b : Blk W} {ms}
    (a : apply o P Hs s b ms = .ok s') : ∃ s'', apply o P Hs s (b.wire o P) ms = .ok s'' := by
  obtain ⟨p, q⟩ := wire_perm (o := o) (P := P) b
  obtain ⟨⟨r, l, one⟩, k, hs, e, _⟩ := (h.apply_iff hP law).1 a
  obtain ⟨hs', e'⟩ := bl (v' := (b.wire o P).view o P ms) (h.apply_inv hP law a).2.1 (p.symm.flatMap_right _) e
  refine ⟨_, (h.apply_iff hP law).2 ⟨⟨r, ((p.flatMap_right _).append_right ms).length_eq ▸ l, ?_⟩, fun y m => k y (p.subset m), hs', e', rfl⟩⟩
  exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 one).imp_right q)

variable {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Safe.Call W)} {ch : List (Blk W × List (Mt W))} {s : St W (Hs.S W) × List Nat × Int}
  {Z : List (WB W)}
/-- Blocks, end to end. Witnessed entries inside their life, with free inputs and coins, pairwise apart, in stamps on one anchor
    and within the room, are accepted in wire order by pool rules, lane and pool counter. -/
theorem block_end (c : Cx o P D) (lt : StrictTotal o.lt) (h : NodeL o P Hs F.sch (lane0 P) ch s)
    (H : F.Ok (fun _ => True) D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch))
    (zb : Z.map (·.b) = Safe.bodies (ch.map (·.1))) (law : Law o (F.at' ch.length) (upH Hs (F.h ch.length))) {b : Blk W} (z : Ent W → WB W)
    (r : ∀ y ∈ b.flatten, Ready (F.Au ch.length) (now F ch) (F.N ch.length) D (fun n => ∃ z ∈ Z, n ∈ (F.mv z).ins) (· ∈ s.2.1) y (z y) ∧
      (0 ≤ toInt y.1.vbal ∨ y.1.coin ≠ 0))
    (ap : b.flatten.Pairwise fun y y' => Apart o (F.at' ch.length) (z y) (z y')) (room : ch.length + 1 < 2 ^ P.dH)
    (fit : b.leaves.length ≤ (F.p ch.length).room) (one : b.all Pack.one = true) (ne : ∀ k ∈ b, k ≠ []) :
    (b.wire o P).sorted o P = true ∧ ∃ s', applyL o (F.at' ch.length) (upH Hs (F.h ch.length)) (lane0 P) s (b.wire o P) [] = .ok s' := by
  obtain ⟨l0, l1, l2⟩ := lane_state h
  obtain ⟨p, q⟩ := wire_perm (o := o) (P := P) b
  have r := fun y m => r y (p.subset m)
  have ap := (p.pairwise_iff Apart.symm).2 ap
  obtain ⟨⟨s', a⟩, nd, cv⟩ := block_pool (ms := []) c h.split.1 H zb law z (fun y m => { (r y m).1 with
      coin := Decidable.or_iff_not_imp_left.2 fun g ⟨x, mx, e⟩ =>
        (r y m).1.coin.resolve_left g (e ▸ l1 x.b (zb ▸ mem_map_of_mem mx) (e ▸ g)) }) ap room
    (by rw [append_nil]; exact (p.flatMap_right _).length_eq ▸ fit) (q one)
  refine ⟨sorted_sort P lt ?_ ne, (s', _), (applyL_iff (F.ok _)).2 ⟨a, ⟨⟨pairwise_filter.2 (pairwise_map.2 (ap.imp_of_mem fun m m' a g _ e => ?_)),
    fun y m => ?_⟩, fun y m => (r y m).2, fun k _ => Int.le_trans (cv _ (take_sublist _ _)) (by unfold pool; omega)⟩, ⟨.nil, nofun⟩, rfl⟩⟩
  · have : b.flatMap (·.ids o P) = b.flatten.map (·.1.m o P) := by rw [map_flatten]; rfl
    exact this ▸ (p.map _).nodup_iff.1 nd
  · rw [← (r _ m).1.body] at g e; rw [← (r _ m').1.body] at e
    exact a.2.elim (by simpa using g) (· e.symm)
  · exact (r y m).1.body ▸ (r y m).1.coin.elim (· ▸ l0) id
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.block_end
