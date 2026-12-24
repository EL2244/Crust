import Refine.Seed.Proof.BatchTop.RareInv
import Refine.Seed.Proof.BatchTop.RareKnows

/-! # What a member reads of a delivery follows from few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.SessionTop.Proof.Cells (posts_congr flat_le)

/-! ## Digests that agree on the marks -/
section Marks
variable {g g' : In (frame G).toCore Dig → Dig} {T T' : Posts}
/-- The two tables agree on the digests of no part, of the failing part and of no slice. -/
structure Marks (g g' : In (frame G).toCore Dig → Dig) : Prop where
  empty : g' (.part none) = g (.part none)
  fails : g' (.part (some (failing G))) = g (.part (some (failing G)))
  slice : g' (.slice none) = g (.slice none)

theorem bodyOf_same {H H' : Calls} (h1 : H'.S.part [] = H.S.part []) (h2 : H'.S.kemValid = H.S.kemValid) (π r) :
    bodyOf H' st π r = bodyOf H st π r := by
  have e : Batch.digestsOf H' st = Batch.digestsOf H st := by
    funext l j; simp only [Batch.digestsOf, Session.digestsOf, h1]
  funext s i x
  unfold bodyOf
  rw [e, h1, h2]
theorem nil_eq (known m) : (reading g T known m).S.part [] = g (.part none) := by
  show g (partIn known m []) = _
  unfold partIn partUp
  dsimp only
  rw [if_pos (.inl rfl), if_pos rfl]

variable (mk : Marks g g')
include mk
theorem sliceUp_eq : sliceUp g' = sliceUp g := by funext d; simp only [sliceUp, mk.empty, mk.fails, mk.slice]
theorem bodyUp_eq : bodyUp g' = bodyUp g := by
  funext d i u; cases u <;> simp only [bodyUp, sliceUp_eq mk, mk.fails, mk.slice]
theorem local_postIn_eq : postIn g' = postIn g := by funext m c j u; simp only [postIn, mk.empty]
theorem postCell_eq : postCell g' = postCell g := by funext m c j u; simp only [postCell, local_postIn_eq mk]
theorem gotUp_eq (known m j) : gotUp g' T' known m j = gotUp g T known m j := by
  funext s i x
  simp only [gotUp, bodyUp_eq mk, mk.slice,
    bodyOf_same (H := reading g T known m) (H' := reading g' T' known m) (by rw [nil_eq, nil_eq, mk.empty]) rfl]
theorem parses_eq : _root_.Seed.Phase.Real.Parses g' = _root_.Seed.Phase.Real.Parses g := by
  funext u
  cases u
  case spreadKeys x => cases x <;> simp only [_root_.Seed.Phase.Real.Parses, mk.slice]
  all_goals simp only [_root_.Seed.Phase.Real.Parses, mk.empty, mk.slice]
end Marks

/-! ## The game's plan on a table of cells -/
abbrev hOf (h : Cell G → Dig) : In (frame G).toCore Dig → Dig := fun i => h (.inl i)
abbrev qOf (y : Y G) (h : Cell G → Dig) : Plan F (τ G) := (host (yOf y h)).plan
theorem one (a : Cell G) : Dec Set.univ 1 fun h : Cell G → Dig => h a := Dec.cell fun _ _ _ _ => rfl
theorem family (y : Y G) : Family (qOf y) where
  same _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  run n J := one (.inl (.run (n, J)))
  part p := one (.inl (.part p))
  id r i d := one (.inl (.id (r, i, d)))
  junk r i u := ((one (.inl (.part none))).next (fun h => h (.inl (.part none)))
    (fun v h => h (.inl (.id (r, i, fun _ => v, _root_.Seed.Phase.Real.mark (frame G).toCore i u))))
    (fun _ _ w => w) fun _ => one _).of fun _ _ _ _ w => (Prod.mk.inj w).2
  junky := (one (.inl (.slice none))).of fun _ _ _ _ w => congrArg (fun v d => d = v) w
  counted r x := one (.inl (.counted (r, x)))
  slice x := one (.inl (.slice x))
  read c x := one (.inl (.read (c, x)))
  go c x := one (.inl (.go (c, x)))
theorem in_parties (y : Y G) : ∀ h, ∀ j ∈ (qOf y h).committee, j ∈ parties st := fun _ _ hj => List.mem_toFinset.1 hj
theorem parties_len : (parties st).length = st.n.val := by simp [parties]

variable {y : Y G} {h h' : Cell G → Dig} {vk : Holder → Vk} {known : List (Part F (τ G))} {m : Member F (τ G)} {t : Trail}
  {j : F} {b : List ℕ}
theorem marks_of (e : ∀ a ∈ markCells G, h' a = h a) : Marks (hOf h) (hOf h') :=
  ⟨e _ (by simp [markCells]), e _ (by simp [markCells]), e _ (by simp [markCells])⟩
theorem tab_same {c j u} (e : ∀ a ∈ (tabCell G c j u).toList, h' a = h a) : tabled (tOf h') c j u = tabled (tOf h) c j u := by
  unfold tabled
  split
  · exact e _ (by rw [tabCell, dif_pos ‹_›]; exact List.mem_cons_self)
  · rfl
theorem post_same (mk : Marks (hOf h) (hOf h')) {known known' c j u} (e : ∀ a ∈ postCell (hOf h) m c j u, h' a = h a) :
    (reading (hOf h') (tOf h') known' m).S.post c j u = (reading (hOf h) (tOf h) known m).S.post c j u := by
  rw [post_eq _ _ (nOf h'), post_eq _ _ (nOf h), postCell_eq mk]
  cases w : postCell (hOf h) m c j u with
  | none => rfl
  | some a =>
    have v (h : Cell G → Dig) : valOf (hOf h) (tOf h) (nOf h) a = h a := by rcases a with _ | _ | _ <;> rfl
    exact (v h').trans ((e a w).trans (v h).symm)

/-- The contexts k carry the name of m's batch. -/
def Named (m : Member F (τ G)) (k : Step → Ctx (τ G)) : Prop := ∀ s n, k s = .name n → n = (m.batch, m.out)
theorem ctxDig_same (e : nOf h' (m.batch, m.out) = nOf h (m.batch, m.out)) {k : Ctx (τ G)}
    (hk : ∀ n, k = .name n → n = (m.batch, m.out)) : ctxDig (nOf h') k = ctxDig (nOf h) k := by
  cases k with
  | «name» n => rw [hk n rfl]; exact e
  | _ => rfl
theorem named_context {n : Member F (τ G)} (h1 : n.batch = m.batch) (h2 : n.out = m.out) : Named m (context (qOf y h) n) := by
  intro s u e
  cases s <;> cases e <;> rw [← h1, ← h2] <;> rfl
theorem mem_steps (s : Step) : s ∈ steps := by cases s <;> simp [steps]

variable (known m b) in
/-- The cells of a delivery's parts. -/
def partCells : List (Cell G) := ((Log.entriesFrom b 0).getD []).map fun e => .inl (partIn known m (Log.within b e.part))
theorem postAt_same (mk : Marks (hOf h) (hOf h')) (nm : nOf h' (m.batch, m.out) = nOf h (m.batch, m.out))
    {k : Step → Ctx (τ G)} (hk : Named m k) (e1 : ∀ a ∈ headCells (hOf h) (nOf h) m b k, h' a = h a)
    (e2 : ∀ a ∈ partCells known m b, h' a = h a) (s i) :
    postAt (hOf h') (tOf h') (nOf h') vk known m j b (k s) s i = postAt (hOf h) (tOf h) (nOf h) vk known m j b (k s) s i := by
  unfold postAt postOf
  rw [ctxDig_eq, ctxDig_eq, ctxDig_same nm (hk s),
    posts_congr (H := (reading (hOf h) (tOf h) known m).S.toCalls) (H' := (reading (hOf h') (tOf h') known m).S.toCalls) rfl
    fun e x => ⟨post_same mk fun a w => e1 a (List.mem_flatMap.2 ⟨s, mem_steps s, List.mem_filterMap.2 ⟨e, x, w⟩⟩),
      e2 _ (List.mem_map.2 ⟨e, x, rfl⟩)⟩]
theorem headCells_same (mk : Marks (hOf h) (hOf h')) (nm : nOf h' (m.batch, m.out) = nOf h (m.batch, m.out))
    {k : Step → Ctx (τ G)} (hk : Named m k) : headCells (hOf h') (nOf h') m b k = headCells (hOf h) (nOf h) m b k := by
  simp only [headCells, postCell_eq mk, fun s => ctxDig_same nm (hk s)]
theorem headCells_length {D : ℕ} (hD : ((Log.entriesFrom b 0).getD []).length ≤ D) (g Nm k) :
    (headCells (G := G) g Nm m b k).length ≤ 11 * D :=
  flat_le fun _ => (List.length_filterMap_le ..).trans hD

variable (vk known m t j b) in
/-- One reading of the delivery under the contexts k gives the same posts. -/
structure Reading (k : Step → Ctx (τ G)) (h h' : Cell G → Dig) : Prop where
  heads : ∀ a ∈ headCells (hOf h) (nOf h) m b k, h' a = h a
  posts : ∀ s i, postAt (hOf h') (tOf h') (nOf h') vk known m j b (k s) s i =
    postAt (hOf h) (tOf h) (nOf h) vk known m j b (k s) s i
  inbox : inboxAt (hOf h') (tOf h') (nOf h') vk known m t j b k = inboxAt (hOf h) (tOf h) (nOf h) vk known m t j b k

theorem Knows.pass {n D : ℕ} {P} (kn : Knows n P) (hD : ((Log.entriesFrom b 0).getD []).length ≤ D)
    (k : (Cell G → Dig) → Step → Ctx (τ G)) (hk : ∀ h, Named m (k h))
    (e : ∀ h h', P h h' → Marks (hOf h) (hOf h') ∧ nOf h' (m.batch, m.out) = nOf h (m.batch, m.out) ∧ k h' = k h) :
    Knows (n + 12 * D) fun h h' => P h h' ∧ Reading vk known m t j b (k h) h h' := by
  refine ((kn.read (m := 11 * D + D) (fun h => headCells (hOf h) (nOf h) m b (k h) ++ partCells known m b)
    (fun h h' w => ?_) fun h => ?_).mono fun h h' w => ⟨w.1, ?_⟩).le (by omega)
  · obtain ⟨mk, nm, ek⟩ := e h h' w
    rw [ek, headCells_same mk nm (hk h)]
  · rw [List.length_append, partCells, List.length_map]
    exact add_le_add (headCells_length hD ..) hD
  obtain ⟨mk, nm, -⟩ := e h h' w.1
  have e1 := fun a x => w.2.2 a (List.mem_append_left _ x)
  have ps := postAt_same (vk := vk) (j := j) mk nm (hk h) e1 fun a x => w.2.2 a (List.mem_append_right _ x)
  exact ⟨e1, ps, by simp only [inboxAt, ps, gotUp_eq (T := tOf h) (T' := tOf h') mk]⟩

end Refine.Seed.BatchTop.Proof.Cells
