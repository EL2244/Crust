import DevicePrivacy.LedgerRules.TxidOrderDevice
import LedgerRules.DesignLaws
import LedgerRules.SafeKnow
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Parts: wire forms, words. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Q : W → Prop}
theorem piece_inj : Laws.Inj (Piece.doc (W := W)) := fun (.mk ..) (.mk ..) => ⟨fun e => by
  simp only [Piece.doc, Doc.list, Doc.bag, Doc.cons.injEq, Doc.w.injEq, Doc.n.injEq, Doc.set.injEq, Int.natCast_inj, and_true] at e
  obtain ⟨rfl, rfl, rfl, a, b⟩ := e; cases (Laws.ws ..).1 a; cases (Laws.ws ..).1 b; rfl, fun e => e ▸ rfl⟩
theorem parts_inj : Laws.Inj (dParts (W := W)) := fun a b => ⟨fun e => (Laws.dl_iff piece_inj a b).1 (Doc.set.inj e), fun e => e ▸ rfl⟩
theorem pp_inj : Laws.Inj (dPP (W := W)) := fun _ _ => ⟨fun e => Prod.ext ((Laws.pack ..).1 (Doc.cons.inj e).1) ((parts_inj ..).1 (Doc.cons.inj e).2), fun e => e ▸ rfl⟩
variable (o P) in
theorem designQ_wire (two K) : Wire (designQ P two K W o) :=
  let ⟨a, b, _, c, d, e, f, g, h, i, j, k, l, _⟩ := design_wire o P two K; ⟨a, b, fun x y => (pp_inj x y).1, c, d, e, f, g, h, i, j, k, l, fun _ _ _ _ _ => rfl⟩
variable (o P) in
theorem designQ_post (two K) : PostLaw (designQ P two K W o) := design_post o P two K
theorem cl_piece {y : Piece W} : y.doc.Cl Q ↔ Q y.word ∧ (∀ x ∈ y.live, Q x) ∧ ∀ x ∈ y.dead, Q x := by
  simp only [Piece.doc, Doc.list, Doc.bag, cl_cons, cl_w, cl_n, cl_nil, cl_set, cl_map, true_and, and_true]
theorem cl_parts {l : List (Piece W)} : (dParts l).Cl Q ↔ ∀ y ∈ l, y.doc.Cl Q := cl_map
theorem cl_pp {k : PP W} : (dPP k).Cl Q ↔ (dPack k.1).Cl Q ∧ (dParts k.2).Cl Q := cl_cons
theorem mem_src {op} {ks : List (PP W)} {y} (m : y ∈ srcT op ks) : ∃ k ∈ ks, y ∈ k.2 :=
  let ⟨k, u, v⟩ := mem_flatMap.1 m; ⟨k, by split at u; exact u; exact mem_of_mem_take u, v⟩
theorem mem_pT {op ks k y} (m : y ∈ pT o P op ks k) : ∃ x ∈ ks, ∃ z ∈ x.2, y = trim o (idT o P k) z ∧ z.live.any (idT o P k).contains = true :=
  let ⟨z, u, e⟩ := mem_map.1 (mem_mergeSort.1 m); let ⟨x, a, b⟩ := mem_src (mem_filter.1 u).1; ⟨x, a, z, b, e.symm, (mem_filter.1 u).2⟩
theorem cl_trim {l} {y : Piece W} (h : y.doc.Cl Q) : (trim o l y).doc.Cl Q := let ⟨a, b, c⟩ := cl_piece.1 h
  cl_piece.2 ⟨a, fun x m => b x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_mergeSort.1 m)).elim (c x) fun m => b x (mem_filter.1 m).1⟩
theorem cl_pT {op ks k} (h : ∀ x ∈ ks, (dParts x.2).Cl Q) : (dParts (pT o P op ks k)).Cl Q :=
  cl_parts.2 fun _ m => let ⟨x, a, z, b, e, _⟩ := mem_pT m; e ▸ cl_trim (cl_parts.1 (h x a) z b)
theorem mem_idT {k : Pack W} {i} : i ∈ idT o P k ↔ ∃ z ∈ k, z.1.m o P = i := mem_mergeSort.trans (by rw [map_map]; exact mem_map)
theorem idT_one (y) : idT o P [y] = [y.1.m o P] := mergeSort_singleton _
theorem cl_leaf {a c k} (x : Q c) (y : ∀ z ∈ k, Q (z.1.m o P)) : (dParts [⟨0, a, c, idT o P k, []⟩]).Cl Q :=
  cl_parts.2 (forall_mem_singleton.2 (cl_piece.2 ⟨x, fun _ m => let ⟨z, u, e⟩ := mem_idT.1 m; e ▸ y z u, nofun⟩))
end DevicePrivacy.LedgerRules.ChainCircuits
