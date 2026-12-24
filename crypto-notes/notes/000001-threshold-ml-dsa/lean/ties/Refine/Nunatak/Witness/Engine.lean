import Refine.Nunatak.Proof.Total.Contract
import Refine.Nunatak.Statement.Dealer
import Refine.Nunatak.Proof.Dealer.Meets
import Refine.Nunatak.Proof.Joins.Served
import Refine.Nunatak.Witness.Outside
/-!
# A dealer can be asked

Under outside calls that meet Defined, each dealer with keys of the right shapes can be asked on each request that names it.
Keys with a matrix and pieces of zeros, and a plan of one nonce and one attempt, show that such keys and requests exist, and outside calls with
streams of bytes 255 return.
-/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Engine

/-- **Each dealer with keys of the right shapes can be asked** on each request that names it. -/
def Askable : Prop := ∀ [nunatak.Ext], Defined → ∀ keys (rq : Request), KeysOk keys → rq.plan.Ok → rq.plan.old.Nodup →
  keys.party.val = (rq.plan.roles 0).val → ∃ A keyA keyB seedA seedB g, Asked keys rq A keyA keyB seedA seedB g
/-- Such keys and requests exist. -/
def Present : Prop := ∃ keys, ∃ rq : Request, KeysOk keys ∧ rq.plan.Ok ∧ rq.plan.old.Nodup ∧
  keys.party.val = (rq.plan.roles 0).val
/-- **The premises of the dealer's message can be met.** -/
def Met : Prop := ∃ (X : nunatak.Ext) (keys rq A keyA keyB seedA seedB g : _), @Asked X keys rq A keyA keyB seedA seedB g

theorem askable : Askable := fun D keys rq k ok once p => by
  have ne (K : Piece) (h : lacking K ≠ 0) : keys.party.val ≠ (rq.plan.roles (lacking K)).val := fun x =>
    h (rq.plan.roles.injective (Fin.ext (x.symm.trans p)))
  obtain ⟨seed, S⟩ := (lawsMet D).1
  obtain ⟨a, ha⟩ := k.2.2 _ (rq.plan.roles (lacking 0)).isLt (ne 0 (by decide)).symm
  obtain ⟨b, hb⟩ := k.2.2 _ (rq.plan.roles (lacking 1)).isLt (ne 1 (by decide)).symm
  obtain ⟨A, hA⟩ := k.2.1
  obtain ⟨g, x, y, z⟩ := (lawsMet D).2 (bytes keys.tr.val) (fun _ => rq.plan) (fun _ => rq.plan) (fun _ => ok) fun _ => ok
  exact ⟨A, a, b, _, _, g, ok, p, hA, ⟨ha, S _⟩, ⟨hb, S _⟩, D.coinWords, x _, y _, ⟨(z _).1, (z _).2⟩, once⟩
theorem repeat_get {α : Type} [Inhabited α] (n : Usize) (x : α) {i : ℕ} (h : i < n.val) : (Std.Array.repeat n x).val[i]! = x := by
  rw [Std.Array.repeat_val, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
theorem present : Present := by
  obtain ⟨u, hu⟩ := exF .U32 (fun i => ((0 : Vec 5 Fq) i).val) (by norm_num) fun _ => ltq _
  obtain ⟨v, hv⟩ := exF .U32 (fun i => ((0 : Vec 6 Fq) i).val) (by norm_num) fun _ => ltq _
  let row := Std.Array.repeat 7#usize (Std.Array.repeat 256#usize 0#u32)
  refine ⟨⟨0#usize, default, .repeat 3#usize u, .repeat 3#usize v, ⟨6#usize, 5#usize, .repeat 8#usize row⟩, default⟩,
    ⟨⟨1, 1, [], [0]⟩, 0, 0⟩, ⟨show 0 < 3 by decide, ⟨_, Vector.ofFn fun _ => Mldsa.vq row.val 5, ⟨rfl, rfl, by decide, by decide, fun r => ?_⟩,
      rfl⟩, fun J h _ => ⟨0, ?_, ?_⟩⟩, by simp [Plan.Ok, Plan.nonces], .nil, rfl⟩
  · have e : (Std.Array.repeat 8#usize row).val[r.val]! = row := repeat_get _ _ (r.isLt.trans (by decide))
    simp only [e]
    refine ⟨⟨by simp [row], fun i hi j hj => ?_⟩, by simp⟩
    have : row.val[i]! = Std.Array.repeat 256#usize 0#u32 := repeat_get _ _ (hi.trans (by decide))
    rw [this, repeat_get 256#usize _ hj]; decide
  · have : (Std.Array.repeat 3#usize u).val[J]! = u := repeat_get _ _ h
    simp only [this]; exact hu
  · have : (Std.Array.repeat 3#usize v).val[J]! = v := repeat_get _ _ h
    simp only [this]; exact hv
theorem met : Met := by
  obtain ⟨keys, rq, a, b, o, c⟩ := present
  refine ⟨?_, keys, rq, ?_⟩
  swap
  exact @askable (_) (table_defined someTables rq.plan [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩) keys rq a b o c

end Refine.Nunatak.Witness
