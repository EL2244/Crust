import HostLayer.BlockBodyReading
import HostLayer.CachedCore
import LedgerRules.LiveNode
import LedgerRules.CoreGame
/-! The model's accept on the archive = own key, a leaf on the chain, no block shows the word. -/
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- an archive of accepted blocks with their mint leaves, newest first -/
structure Tidy (P : Par) (a : Arch W X) (bs : List (Blk W × List W)) : Prop where
  n : a.st.n = bs.length ∧ a.views.length = bs.length
  ancs : ∀ y ∈ a.st.ancs, y.1 ≤ a.st.n
  leaves : a.leaves = bs.reverse.map fun y => y.1.leaves ++ y.2
  pairs : a.views.map (·.pairs) = bs.reverse.map fun y => y.1.flatten.flatMap fun z => z.1.pairs.map fun g => (z.1.x.toNat, g)
  idx : ∀ y ∈ bs, ∀ z ∈ y.1.flatten, z.1.x.toNat ≤ P.x bs.length
theorem x_mono {a b} (h : a ≤ b) : P.x a ≤ P.x b := Nat.div_le_div_right (by omega)
theorem Tidy.init : Tidy P (Arch.init o P Hs) [] := ⟨⟨rfl, rfl⟩, by simp [Arch.init, genesis], rfl, rfl, nofun⟩
/-- the block may be judged by another row Q of the schedule -/
theorem Tidy.push {Q : Par} (ok : Q.Ok) (x : Q.x = P.x) {a bs b ms s} (h : Tidy P a bs) (e : apply o Q Hs a.st b ms = .ok s) :
    Tidy P (a.push o Q Hs b ms) ((b, ms) :: bs) ∧ (a.push o Q Hs b ms).st = s := by
  simp only [Arch.push, e, and_true]
  obtain ⟨-, c, hs, -, rfl⟩ := (apply_iff ok).1 e
  refine ⟨⟨by simp [nextSt, h.n.1], by simp [h.n.2]⟩, fun y m => ?_, by simp [h.leaves], by simp [h.pairs, Blk.view], fun y m z u => ?_⟩
  · simp only [nextSt, mem_cons, mem_filter] at m ⊢; rcases m with rfl | m
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (h.ancs y m.1)
  · rcases mem_cons.1 m with rfl | m
    · have i := c z u (.idx, _) (by simp only [St.cks, mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      have k := c z u (.known, _) (by simp only [St.cks, mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
      have := h.ancs _ (contains_iff_mem.1 k); rw [h.n.1] at this
      exact Nat.le_trans (x ▸ of_decide_eq_true i) (x_mono (by simp; omega))
    · exact Nat.le_trans (h.idx y m z u) (x_mono (by simp))
theorem hitK_iff {k b m} : hitK o P Hs k b m = true ↔ ∃ z ∈ b.flatten, ∃ g ∈ z.1.pairs, g.1 = Hs.Nf (val o) (k.mkk o P m) z.1.x := by
  simp only [hitK, any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact exists_congr fun z => and_congr Iff.rfl ⟨And.right, fun ⟨g, u, v⟩ => ⟨by cases e : z.1.pairs <;> simp_all, g, u, v⟩⟩
theorem Tidy.live {a : Arch W X} {bs} (h : Tidy P a bs) (k m) : a.live o P Hs (k.mkk o P m) = bs.all (!hitK o P Hs k ·.1 m) := by
  have : a.live o P Hs (k.mkk o P m) = (a.views.map (·.pairs)).all (·.all fun g =>
      ((range (P.x bs.length + 1)).map fun j => Hs.Nf (val o) (k.mkk o P m) (.ofNat j))[g.1]? != some g.2.1) := by
    simp only [Arch.live, all_map, h.n.2, Function.comp_def]
  rw [this, h.pairs, all_map, all_reverse, Bool.eq_iff_iff, all_eq_true, all_eq_true]
  refine forall_congr' fun y => forall_congr' fun my => ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hitK_iff]
  simp only [Function.comp_def, all_flatMap, all_map, all_eq_true, not_exists, not_and]
  refine forall_congr' fun z => forall_congr' fun mz => forall_congr' fun g => forall_congr' fun _ => ?_
  have := h.idx y my z mz
  rw [getElem?_map, getElem?_range (by omega)]; simp; exact ⟨fun a b => a b.symm, fun a b => a b.symm⟩
theorem Tidy.accept (on : ∀ c, P.off c = false) {a : Arch W X} {bs} (h : Tidy P a bs) (k m) : accept o P Hs a k m =
    (m.pk == k.pk o P && bs.any (fun y => (y.1.leaves ++ y.2).contains (m.cm o)) && bs.all (!hitK o P Hs k ·.1 m)) := by
  simp only [ChainCircuits.accept, on, Bool.false_or, h.live, h.leaves, any_map, any_reverse, Function.comp_def]
theorem valid_tidy (ok : P.Ok) {low ar ch s} (v : HostCore.Valid (coreAt o P Hs low ar) ch s) :
    Tidy P (arch o P Hs ch) (List.map (·, []) ch) ∧ (arch o P Hs ch).st = s := by
  induction v with
  | nil => exact ⟨.init, rfl⟩
  | @cons ch s b s' x _ e i =>
    obtain ⟨t, rfl⟩ := i
    have e : (apply o P Hs (arch o P Hs ch).st b).toOption.map (fun s => (s, List.flatMap (Pack.facts o P) b, ([] : List (W × W)))) = some (s', x) := e
    cases q : apply o P Hs (arch o P Hs ch).st b <;> rw [q] at e <;> cases e
    exact t.push ok rfl q
theorem accept_valid (ok : P.Ok) {low ar} {ch : List (Blk W)} {s} (v : HostCore.Valid (coreAt o P Hs low ar) ch s) (k m) : accept o P Hs (arch o P Hs ch) k m =
    (m.pk == k.pk o P && List.any ch (fun b : Blk W => b.leaves.contains (m.cm o)) && List.all ch fun b : Blk W => !hitK o P Hs k b m) := by
  have t : Tidy P (arch o P Hs ch) (ch.map (·, [])) := (valid_tidy ok v).1
  rw [t.accept ok.on, any_map, all_map]; simp [Function.comp_def]
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.accept_valid
