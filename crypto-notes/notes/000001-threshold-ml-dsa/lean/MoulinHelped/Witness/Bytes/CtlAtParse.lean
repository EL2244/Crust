import MoulinHelped.Witness.Bytes.CtlAtBase
open MoulinHelped.ByteBlame MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Tri kit)

abbrev paT (key : KeyInfo) : Task Tri := Task.batch [caS0, caS1, caS2].toFinset key 4

theorem pa_univ : ([caS0, caS1, caS2].toFinset : Finset (Party Tri)) = univ := by decide
theorem pa_olds (key : KeyInfo) : (paT key).partyList = [caS0, caS1, caS2] := by
  simp only [Task.partyList, Task.parties, pa_univ]; exact ca_sort
theorem pa_news (key : KeyInfo) : (paT key).receiverList = [] := by simp [Task.receiverList, Task.receivers]
theorem pa_mem_r (key : KeyInfo) (j : Party Tri) : j ∈ (paT key).rounders.sort (· ≤ ·) ↔ j.val < 3 := by
  have hf : (paT key).f = 1 := by simp [Task.f, Task.committee, trio]
  have hh : (paT key).holders = (paT key).parties := rfl
  rw [Finset.mem_sort, Task.rounders, hh, show ((paT key).parties.sort (· ≤ ·)) = [caS0, caS1, caS2] from pa_olds key, hf]
  refine iff_of_true ?_ j.2
  rcases j with ⟨_ | _ | _ | v, hv⟩
  · simp [caS0, caS1, caS2]
  · simp [caS0, caS1, caS2]
  · simp [caS0, caS1, caS2]
  · exact absurd hv (by simp only [Tri, trio]; omega)
abbrev paL (key : KeyInfo) (p : List Bytes) : Link Tri := { party := caS0, task := paT key, parts := p, runBelow := .inl 0, first := 0, keys := 0 }
theorem pa_fields (key : KeyInfo) (p : List Bytes) :
    (paL key p).fields = [.nonces, .octets ((paT key).rounders.sort (· ≤ ·))] := by
  simp [Link.fields, Task.rounds]
theorem pa_forms (key : KeyInfo) (p : List Bytes) (j : Party Tri) :
    (paL key p).fields.flatMap (sentForm (paL key p) j) =
      ([], 64) :: (if j.val < 3 then List.replicate 8 ([], 192) else []) := by
  rw [pa_fields]
  have hj : j ∈ (paT key).partyList := by
    rw [pa_olds]; rcases j with ⟨v, hv⟩; have hv' : v < 3 := hv; interval_cases v <;> simp [caS0, caS1, caS2, Fin.ext_iff]
  have hr : j ∈ (paT key).rounders ↔ (j : ℕ) ≤ 2 := by rw [← Finset.mem_sort (· ≤ ·), pa_mem_r]; omega
  simp [sentForm, Field.senders, pa_news, paL, Task.attempts, Task.candidates, Task.audits, Task.slots, show (4 : Size).slots = 0 from rfl, hj, hr]
  split_ifs <;> first | rfl | omega
theorem pa_pieces (L : List (Form × ℕ)) (hL : ∀ x ∈ L, x.1 = []) : ∀ d : Bytes, d.length = (L.map (·.2)).sum →
    (pieces (L.map fun x => x.1.size + x.2) d).flatten = d ∧
    List.Forall₂ (fun x y => y.length = x.1.size + x.2 ∧ pack x.1 (unpack x.1 y) = y.take x.1.size) L
      (pieces (L.map fun x => x.1.size + x.2) d) := by
  induction L with
  | nil =>
    intro d hd
    simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hd
    subst hd
    exact ⟨rfl, List.Forall₂.nil⟩
  | cons x L ih =>
    intro d hd
    have hx : x.1 = [] := hL x List.mem_cons_self
    have hs : x.1.size = 0 := by rw [hx]; rfl
    simp only [List.map_cons, List.sum_cons] at hd
    obtain ⟨h1, h2⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (d.drop x.2) (by rw [List.length_drop]; omega)
    simp only [List.map_cons, pieces, hs, Nat.zero_add, List.flatten_cons, h1, List.take_append_drop, true_and]
    refine List.Forall₂.cons ⟨by rw [List.length_take]; omega, ?_⟩ h2
    rw [hx]; rfl
theorem pa_cut (L : List (Form × ℕ)) (hL : ∀ x ∈ L, x.1 = []) (d : Bytes) (hd : d.length = (L.map (·.2)).sum) :
    (cutBy L d).isSome := by
  unfold cutBy
  rw [if_pos (pa_pieces L hL d hd)]
  rfl
theorem pa_fits (key : KeyInfo) (p : List Bytes) (j : Party Tri) : (ByteBlame.parts (paL key p) j (caFirst j)).isSome := by
  unfold ByteBlame.parts
  rw [Option.isSome_map, pa_forms]
  apply pa_cut
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · split_ifs at hx
      · exact (List.eq_of_mem_replicate hx) ▸ rfl
      · simp at hx
  · simp only [caFirst, List.length_replicate]
    split_ifs <;> simp
theorem pa_blamed (l : Link Tri) (j : Party Tri) : complainedOf l j (caFirst j) = none := by
  unfold complainedOf
  rw [List.find?_eq_none]
  intro i _
  have h1 : (le 1 (l.task.number i)).length = 1 := by simp [le]
  have h2 : 64 ≤ (caFirst j).length := by simp only [caFirst, List.length_replicate]; split_ifs <;> omega
  simp only [decide_eq_true_eq]
  intro e
  rw [e, h1] at h2
  omega
theorem pa_first (key : KeyInfo) (p : List Bytes) :
    ¬ (ByteBlame.sortMessages (paL key p) (fun j => some (caFirst j)) fun j d => (ByteBlame.parts (paL key p) j d).isSome).Nonempty := by
  simp only [Finding.Nonempty, ByteBlame.sortMessages]
  simp
  exact ⟨fun a _ _ => Option.isSome_iff_ne_none.1 (pa_fits key p a), fun a _ => pa_blamed _ a⟩
theorem pa_silent (l : Link Tri) (hl : l.task.partyList = [caS0, caS1, caS2]) (w : Party Tri → Option Bytes)
    (fits : Party Tri → Bytes → Prop) (hw : ∀ j, w j = none) : ByteBlame.sortMessages l w fits = { silent := [caS0, caS1, caS2] } := by
  simp [ByteBlame.sortMessages, hw, hl]
end MoulinHelped.OnBytes.Witness
