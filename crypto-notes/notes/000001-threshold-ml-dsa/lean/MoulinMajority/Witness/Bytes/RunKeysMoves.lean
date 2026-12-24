import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Witness.Bytes.RunKeysReply
import MoulinMajority.Witness.OnBytes.RunBytesLap
import MoulinMajority.Witness.OnBytes.RunIdealStart
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run (kit keyTask)
open MoulinMajority.ByteMove.Run.OnBytes (yOf)
variable {tab : (z : LZ kit) → LV kit z} {g : Oracles} {h : Bytes → Dig} {L : ByteMove.Run.Low ByteMove.Run.Below g h}

theorem km_decode (h : Bytes → Dig) (pk : Party ByteMove.Run.Tri → Bytes) :
    decodeParts (encode (keyTask (yOf h pk))) = some (keyTask (yOf h pk)) :=
  ByteMove.Run.Ideal.decode_short (by simp [keyTask]) (by simp only [keyTask, List.forall_mem_cons, yOf, Approvals.hashOf, List.length_ofFn]; decide)
theorem lb_zero_keys (l : Link ByteMove.Run.Tri) (e : l.keys = 0) (m : ByteMove.Run.Below) : LB l m :=
  fun _ => .inr (by rw [e]; rfl)

variable (ht : PrZero kit tab)
  (hL : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (handler kit q m))).support)
include ht hL

theorem ht_opening_key (j : Party ByteMove.Run.Tri) (h' : Bytes → Dig) (pk : Party ByteMove.Run.Tri → Bytes) :
    HT L KInv (startRun kit j (encode (keyTask (yOf h' pk)))) (fun _ w m => KInv w m) := by
  unfold startRun
  simp only [km_decode]
  simp only [keyTask, Fin.val_one, Fin.isValue]
  refine ht_bind (Mid := fun s w m => KInv w m) (ht_get fun w m h => h) fun s => ?_
  split
  · simp only [pure_bind]
    refine ht_bind ht_keep_need fun _ => ?_
    refine ht_bind ht_keep_need fun _ => ?_
    refine ht_bind (ht_keep_down ht hL mono_kinv _) fun c => ?_
    refine ht_bind (ht_keep_down ht hL mono_kinv _) fun said => ?_
    split
    · refine ht_bind (ht_keep_down ht hL mono_kinv _) fun _ => ?_
      refine ht_bind (ht_mapM (fun i => ?_) _) fun sent => ?_
      · refine ht_bind ht_keep_need fun _ => ?_
        refine ht_bind (ht_keep_down ht hL mono_kinv _) fun e => ?_
        split
        · exact ht_keep_pure
        · exact ht_failure
      refine ht_ite ?_ ?_
      all_goals
        repeat' first
          | (refine ht_bind (ht_keep_down ht hL mono_kinv _) fun _ => ?_)
          | (refine ht_bind (ht_mapM (fun _ => ht_keep_down ht hL mono_kinv _) _) fun _ => ?_)
        refine ht_bind (ht_modify (Post := fun _ w m => KInv w m ∧ LB _ m) ?_) fun _ => ht_put ht hL _ _ _
        exact fun w m hh => ⟨kinv_add_link hh (lb_zero_keys _ rfl m), lb_zero_keys _ rfl m⟩
    · exact ht_failure
  · exact ht_failure

theorem ht_roster (ρ : ℕ) (data : Bytes) : HT L KInv (act kit (.committee ρ data)) (fun _ w m => KInv w m) := by
  unfold act
  dsimp only
  refine ht_bind (Mid := fun s w m => s = w ∧ KInv w m) (ht_get fun w m h => ⟨rfl, h⟩) fun s => ?_
  have mo : Mono fun w m => s = w ∧ KInv w m := mono_and (fun _ _ _ h _ => h) mono_kinv
  refine ht_bind (ht_keep_hash ht hL mo _ _) fun y => ?_
  refine ht_bind ht_keep_need fun _ => ?_
  refine ht_bind (ht_set (Post := fun _ w m => KInv w m) fun w m hh => ?_) fun _ => ht_keep_pure
  obtain ⟨rfl, k1, k2, k3⟩ := hh
  exact ⟨k1, k2, k3⟩

theorem ht_act_reply (c : ℕ) (common private' : Bytes) :
    HT L KInv (act kit (.reply c common private')) (fun _ w m => KInv w m) := by
  unfold act
  refine ht_bind (Mid := fun s w m => s = w ∧ KInv w m) (ht_get fun w m h => ⟨rfl, h⟩) fun s => ?_
  split
  · rename_i l hl
    exact ht_conseq (ht_reply ht hL l c common private') (fun w m hh => ⟨hh.2, hh.2.2.1 l (hh.1 ▸ List.mem_of_getElem? hl)⟩)
      fun _ _ _ h => h
  · exact ht_failure

theorem kinv_roster {ρ : ℕ} {data : Bytes} {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below} {y : Option Bytes}
    (hm : L.Makes (.committee ρ data) (w, m) y (w', m')) (hy : y.isSome) (hk : KInv w m) : KInv w' m' := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hy
  exact ht_roster ht hL ρ data w m b w' m' hm hk
theorem kinv_start_key {j : Party ByteMove.Run.Tri} {h' : Bytes → Dig} {pk : Party ByteMove.Run.Tri → Bytes}
    {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below} {y : Option Bytes}
    (hm : L.Makes (.start j (encode (keyTask (yOf h' pk)))) (w, m) y (w', m')) (hy : y.isSome) (hk : KInv w m) : KInv w' m' := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hy
  exact ht_opening_key ht hL j h' pk w m b w' m' hm hk
theorem kinv_reply {c : ℕ} {common private' : Bytes} {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below}
    {y : Option Bytes} (hm : L.Makes (.reply c common private') (w, m) y (w', m')) (hy : y.isSome) (hk : KInv w m) : KInv w' m' := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hy
  exact ht_act_reply ht hL c common private' w m b w' m' hm hk

omit ht hL in
theorem not_unequal_of_kinv {w : Wires ByteMove.Run.Tri} {m : ByteMove.Run.Below} (hk : KInv w m) :
    ¬ ByteMove.Unequal w m.2.1 := by
  rintro ⟨x, hx, y, hy, -, hne⟩
  apply hne
  by_cases e : m.2.1.pairs = []
  · simp [e]
  · have pos : 0 < m.2.1.pairs.length := List.length_pos_iff.2 e
    have a : x.2.2.2 y.1 < m.2.1.pairs.length := (hk.2.2 x hx y.1).elim id fun z => z ▸ pos
    have b : y.2.2.2 x.1 < m.2.1.pairs.length := (hk.2.2 y hy x.1).elim id fun z => z ▸ pos
    rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, hk.1 _ (List.getElem_mem _), hk.1 _ (List.getElem_mem _)]
end MoulinMajority.OnBytes.Witness
