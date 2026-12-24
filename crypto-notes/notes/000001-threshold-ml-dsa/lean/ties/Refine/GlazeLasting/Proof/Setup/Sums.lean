import Refine.GlazeLasting.Proof.Setup.Shape
import Refine.MoulinUnaided.Proof.PrepBase
import Refine.MoulinUnaided.Proof.Append
/-! # Sums at given places -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire

theorem word_at {l : List U64} {v : List Fp} (h : Holding l v) {i} (hi : i < l.length) : Word l[i] v[i]! := by
  have e := h.size_eq
  have := List.getElem_of_eq h (i := i) (by simpa [nats] using hi)
  rw [getElem!_pos v i (by omega)]; simpa [nats, Word] using this
theorem holding_of_get {l : List U64} {v : List Fp} (e : l.length = v.length) (h : ∀ i (hi : i < l.length), Word l[i] v[i]!) : Holding l v :=
  List.ext_getElem (by simp [nats, e]) fun i h1 h2 => by
    have := h i (by simpa [nats] using h1); rw [getElem!_pos v i (by simpa using h2)] at this; simpa [nats, Word] using this
section
variable {M : Type} [Add M] [Inhabited M]
def addUpto (sums : List M) (pos : List ℕ) (v : List M) (i : ℕ) : List M := ((pos.zip v).take i).foldl (fun s (p, x) => s.set p (s[p]! + x)) sums
theorem addUpto_all (sums : List M) (pos v) {i} (h : v.length ≤ i) : addUpto sums pos v i = addAt sums pos v := by
  rw [addUpto, List.take_of_length_le (by simp; omega)]; rfl
theorem addUpto_succ (sums : List M) (pos v) {i} (h : i < v.length) (h' : i < pos.length) :
    addUpto sums pos v (i + 1) = (addUpto sums pos v i).set pos[i] ((addUpto sums pos v i)[pos[i]]! + v[i]!) := by
  rw [addUpto, List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, getElem!_pos v i h]; simp [addUpto]
theorem addUpto_length (sums : List M) (pos v i) : (addUpto sums pos v i).length = sums.length := by
  unfold addUpto; generalize (pos.zip v).take i = l
  induction l generalizing sums with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; simp
theorem addAt_length (sums : List M) (pos v) : (addAt sums pos v).length = sums.length := by
  rw [← addUpto_all sums pos v le_rfl, addUpto_length]
theorem addAt_nil (sums : List M) (pos) : addAt sums pos [] = sums := by simp [addAt]
end
variable [Arith.Laws]
theorem add_at_spec {S V pos} (s : Slice zq.Zq) (p : Slice U32) (v : Slice zq.Zq) (hs : AreZ s.val S) (hp : nats p.val = pos) (hv : AreZ v.val V)
    (h : V ≠ [] → V.length ≤ pos.length ∧ ∀ x ∈ pos, x < S.length) : setup.share.add_at s p v ⦃ r => AreZ r.val (addAt S pos V) ⦄ := by
  have lv := hv.length
  have lp : p.val.length = pos.length := by rw [← hp, nats, List.length_map]
  unfold setup.share.add_at setup.share.add_at_loop
  refine index_loop _ (fun i (x : Slice zq.Zq) => AreZ x.val (addUpto S pos V i)) _ _ _ _ (by simp) (by simpa [addUpto] using hs) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < V.length := by simpa [lv] using hi
    obtain ⟨h1, h2⟩ := h (List.ne_nil_of_length_pos (by omega))
    have lx := hx.length.trans (addUpto_length ..)
    have at' : p.val[i.val].val = pos[i.val] := by subst hp; simp [nats]
    have := h2 _ (List.getElem_mem (show i.val < _ by omega))
    simp only [setup.share.add_at_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    have cj : (UScalar.cast .Usize j).val = pos[i.val] := by rw [← at', ← hj]; scalar_tac
    step as ⟨z, back, hz, hb⟩
    step as ⟨y, hy⟩
    refine spec_bind (Arith.Laws.add_assign (hz ▸ hx.get (by omega)) (hy ▸ hv.get (by omega))) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [addUpto_succ _ _ _ hi (by omega), hb, ← cj]; simpa using hx.set hu _
  · intro it it' x e hx
    simp only [setup.share.add_at_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨x, rfl, by rwa [addUpto_all _ _ _ (by simp [lv])] at hx⟩
end Refine.GlazeLasting.Setup
