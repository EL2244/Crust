import MoulinMajority.Witness.Packed.Build
import MoulinMajority.Witness.Packed.Run
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G}

theorem sentAt_entry (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : PartyState G) (j j' : Party G) :
    ((sentAt t γ i n).body o).entry j = ((sentAt t γ i n).body o).entry j' := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]; rfl
  · rfl
  · rfl
  · rw [sentAt_show l l']; dsimp only; split_ifs <;> rfl
  all_goals first | rfl | (rw [sentAt_lock l]; rfl)
theorem sentAt_spread (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) : (sentAt t γ i n).spread = false := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rfl
  · rfl
  · rw [sentAt_show l l']
  all_goals first | rfl | (rw [sentAt_lock l])
theorem sentAt_echo_sub (γ : ℕ → Broadcast G) {i : Party G} (hi : i ∈ t.parties) (n : ℕ) : (sentAt t γ i n).echo ⊆ t.parties := by
  rw [sentAt_echo]
  split_ifs
  · unfold echo; split_ifs
    · exact subset_rfl
    · exact singleton_subset_iff.2 hi
  · exact empty_subset _

variable (t) (rH : ℕ → Broadcast G) (T : Table G) (δo : Party G → ℕ → Pair)

def viewK (n : ℕ) : View G :=
  { broadcast := γOf t rH T δo (n + 1),
    priv := fun j => ⟨fun _ => none, fun b i => if i = j then due t (γOf t rH T δo) (oOf t rH T δo) (n + 1) b j else 0, ∅⟩ }

theorem viewK_honest : HonestViews (viewK t rH T δo) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

structure HubOk : Prop where
  zero : rH 0 = rH 1
  sum : (rH 1).sum = 0
  list : (rH 1).list = 0
  late : (rH 18).list = 0

theorem common_eta (c : Broadcast G) (hs : c.sum = 0) (hl : c.list = 0) :
    ({ c with sum := 0, list := fun _ => 0, word := c.word } : Broadcast G) = c := by
  cases c; simp only at hs hl; subst hs hl; rfl

theorem γOf_zero (h : HubOk rH) : γOf t rH T δo 0 = γOf t rH T δo 1 := by
  have e0 : γOf t rH T δo 0 = rH 0 := build_fst_le t rH T δo (m := 0) (n := 0) le_rfl (by omega)
  have e1 : γOf t rH T δo 1 = replyOf t rH (build t rH T δo 0).1 (build t rH T δo 0).2 1 := by
    rw [γOf, build_fst_le t rH T δo (m := 1) (n := 1) le_rfl (by omega)]; exact build_fst_new t rH T δo 0
  rw [e0, e1, h.zero]
  have hs : ∀ j, said t (build t rH T δo 0).1 (build t rH T δo 0).2 1 j = {} := fun j => by
    simp only [said, sentAt_one le_rfl]
  have hr : replyOf t rH (build t rH T δo 0).1 (build t rH T δo 0).2 1 =
      { rH 1 with sum := 0, list := fun _ => 0, word := (rH 1).word } := by
    simp [replyOf, hs]
  rw [hr, common_eta _ h.sum h.list]

variable {t rH T δo}
theorem DK_reply (h : HubOk rH) {n e : ℕ} (hn : 1 ≤ n) (he : e ≤ n) :
    (DK t (viewK t rH T δo) n).reply e = γOf t rH T δo e := by
  have hlen := LK_length (viewK t rH T δo) n
  simp only [Transcript.reply, DK, List.reverse_reverse]
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [γOf_zero t rH T δo h]
    simp only [Nat.zero_sub, List.getD_eq_getElem?_getD, LK, List.getElem?_map, List.getElem?_range hn]
    rfl
  · simp only [List.getD_eq_getElem?_getD, LK, List.getElem?_map, List.getElem?_range (show e - 1 < n by omega)]
    simp only [Option.map_some, Option.getD_some, viewK, Nat.sub_add_cancel he0]
end MoulinMajority.Packed.Wit
