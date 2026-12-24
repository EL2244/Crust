import MoulinMajority.Sealed.Adaptive.Moves.Witness.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Numbers
import MoulinMajority.Proof.BytePack
import MoulinMajority.Proof.AlgVals
/-! # The parties and the fields of the two runs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Byte
open MoulinMajority.Check (ceilDiv)
variable {G : Setup} {t : Task G} {d : ℕ} {i j : Party G}

theorem few (hG : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
  simpa using this
theorem kind_ok (hG : Ready G) (k : Kind t) : t.Ok ∧ ¬ t matches .batch .. := by
  have p₀ := (hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty
  have p₁ := (hG.1.2 1).2.2.resolve_left hG.2.2.1.ne_empty
  obtain rfl | ⟨key, home, rfl⟩ := k
  · exact ⟨⟨subset_rfl, hG.2.1, p₀.2.1, trivial⟩, nofun⟩
  · refine ⟨?_, nofun⟩
    show G.members 0 ⊆ G.members key.committee ∧ _ ∧ G.threshold key.committee ≤ _ ∧ 1 ≠ key.committee ∧ G.params 1 = G.params key.committee ∧ _
    rw [home]; exact ⟨subset_rfl, hG.2.1, p₀.2.1, one_ne_zero, p₁.2.2.trans p₀.2.2.symm, hG.2.2.1⟩
def NotBatch (t : Task G) : Prop := ¬ t matches .batch ..
theorem not_batch (k : Kind t) : NotBatch t := by obtain rfl | ⟨key, -, rfl⟩ := k <;> exact Bool.false_ne_true
theorem placed_nodup (t : Task G) (s) : (placed t s).Nodup :=
  List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ u _ v e => (mem_sdiff.1 ((mem_sort _).1 u)).2 (e ▸ (mem_inter.1 ((mem_sort _).1 v)).2)⟩
theorem all_few (hG : G.Fit) (k : Kind t) : #(everyone t) ≤ 256 := by
  have a := few hG 0; have b := few hG 1
  obtain rfl | ⟨key, -, rfl⟩ := k
  · rw [everyone_keygen]; omega
  · exact (card_union_le ..).trans (show #(G.members 0) + #(G.members 1) ≤ _ by omega)
theorem places_le (hG : Ready G) (k : Kind t) : (placed t (everyone t)).length = #(everyone t) ∧ #(everyone t) ≤ 256 ∧ (placed t (everyone t)).Nodup ∧ ∀ j, j ∈ placed t (everyone t) ↔ j ∈ everyone t :=
  ⟨length_placed, all_few hG.1 k, placed_nodup .., fun _ => mem_placed⟩
theorem tagging_sub (k : Kind t) : tagging t (d + 1) ⊆ tagging t d ∧ tagging t d ⊆ everyone t ∧ (d ≤ 5 → tagging t d = everyone t) := by
  refine ⟨?_, Moves.tagging_sub, fun h => ?_⟩ <;> obtain rfl | ⟨key, -, rfl⟩ := k
  · rw [tagging_keygen, tagging_keygen]
  · unfold tagging; dsimp only; split_ifs
    exacts [subset_rfl, subset_union_right, by omega, subset_rfl]
  · rw [tagging_keygen, everyone_keygen]
  · exact if_neg (by omega)
theorem plain (k : Kind t) : t.slots = 0 := by obtain rfl | ⟨key, -, rfl⟩ := k <;> rfl
theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := mem_sort _
theorem mem_news : j ∈ t.receiverList ↔ j ∈ t.receivers := mem_sort _
theorem mem_both : j ∈ t.partyList ++ t.receiverList ↔ j ∈ everyone t := by rw [List.mem_append, mem_olds, mem_news, everyone, mem_union]
theorem dealer_old (h : j ∈ t.dealers) : j ∈ t.parties := by
  cases t <;> first | exact (mem_sort _).1 h | exact (mem_sort _).1 (List.mem_of_mem_take h)
theorem dealers_nodup : t.dealers.Nodup := by
  cases t <;> first | exact sort_nodup .. | exact (sort_nodup ..).sublist (List.take_sublist ..)
theorem apart (k : Kind t) (h : j ∈ t.parties) : j ∉ t.receivers := by
  obtain rfl | ⟨key, -, rfl⟩ := k
  · exact notMem_empty _
  · exact fun u => absurd ((mem_filter.1 h).2.symm.trans (mem_filter.1 u).2) (by decide)
theorem both_nodup (k : Kind t) : (t.partyList ++ t.receiverList).Nodup :=
  List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ u _ v e => apart k (mem_olds.1 u) (e ▸ mem_news.1 v)⟩
theorem placed_all (k : Kind t) : placed t (everyone t) = t.partyList ++ t.receiverList := by
  rw [placed, everyone, union_sdiff_right, sdiff_eq_self_of_disjoint (disjoint_left.2 fun _ => apart k), union_inter_cancel_right]; rfl
theorem short_list (hG : G.Fit) (k : Kind t) {l : List (Party G)} (n : l.Nodup) (h : ∀ j ∈ l, j ∈ everyone t) : l.length ≤ 256 := by
  rw [← List.toFinset_card_of_nodup n]; exact (card_le_card fun j m => h j (List.mem_toFinset.1 m)).trans (all_few hG k)
theorem ceil_le (n c : ℕ) : ceilDiv n c ≤ n := by
  unfold ceilDiv
  rcases c with _ | c
  · simp
  rcases n with _ | n
  · simp
  · exact Nat.div_le_of_le_mul (by rw [show n + 1 + (c + 1) - 1 = n + 1 + c by omega]; nlinarith)
theorem folds (ρ) : (Task.keygen ρ : Task G).plan.k1 ≤ 2 ^ 12 ∧ (Task.keygen ρ : Task G).plan.k2 ≤ 2 ^ 12 := by
  have : ∀ P : Plan, P.products = 44305 → P.k1 ≤ 2 ^ 12 ∧ P.k2 ≤ 2 ^ 12 := fun P e => by unfold Plan.k2 Plan.k1; rw [e]; decide +kernel
  exact this _ rfl

/-- Fields with tags on entries. -/
def Tags : Field G → Prop | .echo .. | .batched .. => True | _ => False
variable (t d) in
/-- The fields after the first reply, with their senders, targets and sizes. -/
def Fine : Field G → Prop
  | .deal _ => d = 1
  | .sum s x => s.Nodup ∧ (∀ j ∈ s, j ∈ tagging t d) ∧ MoulinMajority.Form.size x ≤ 2 ^ 19
  | .list x => (∀ j ∈ t.dealers, j ∈ tagging t d) ∧ MoulinMajority.Form.size x ≤ 2 ^ 14
  | .echo _ s r x y => 2 ≤ d ∧ s.Nodup ∧ r.Nodup ∧ (∀ j ∈ s, j ∈ tagging t d) ∧ (∀ j ∈ r, j ∈ everyone t) ∧ (∀ j ∈ tagging t (d + 1), j ∈ r) ∧ MoulinMajority.Form.size x + MoulinMajority.Form.size y ≤ 2 ^ 14
  | .batched _ x => 2 ≤ d ∧ tagging t d = t.parties ∧ tagging t (d + 1) = t.parties ∧ x.2 ≤ 2 ^ 11
  | _ => False
theorem fields_fine (k : Kind t) (pos : 1 ≤ d) : (fieldsAt t d).length ≤ 2 ∧ (∀ f ∈ fieldsAt t d, Fine t d f) ∧ ∀ f ∈ fieldsAt t d, ∀ f' ∈ fieldsAt t d, Tags f → Tags f' → f = f' := by
  obtain rfl | ⟨key, home, rfl⟩ := k
  · obtain ⟨k1, k2⟩ : (born G).plan.k1 ≤ 2 ^ 12 ∧ (born G).plan.k2 ≤ 2 ^ 12 := folds 0
    have g := ceil_le 1536 ((born G).f + 1)
    have o : ∀ j ∈ (born G).partyList, j ∈ G.members 0 := fun _ => mem_olds.1
    have o' : ∀ j ∈ G.members 0, j ∈ (born G).partyList := fun _ => (mem_olds (t := born G)).2
    have e : ∀ j ∈ (born G).dealers, j ∈ G.members 0 := fun _ => dealer_old
    have n : (born G).partyList.Nodup := sort_nodup ..
    have n' : (born G).dealers.Nodup := dealers_nodup
    have p : (born G).parties = G.members 0 := rfl
    have sum (a) (l : List ℕ) : (a :: l).sum = a + l.sum := List.sum_cons
    by_cases h : d < 28
    · interval_cases d <;>
        simp [fieldsAt, Task.rounds, Adaptive.OnBytes.checkRounds, Fine, Tags, tagging_keygen, everyone_keygen, n, n', p, MoulinMajority.Form.size, width, Task.groups,
          -List.sum_cons, sum] <;>
        and_intros <;> first | assumption | omega
    · rw [show fieldsAt (born G) d = [] from List.getD_eq_default _ _ (show 28 ≤ d by omega)]; simp
  · have a : ∀ j, j ∈ (handed G key).partyList ++ (handed G key).receiverList ↔ j ∈ everyone (handed G key) := fun _ => mem_both
    have o : ∀ j ∈ (handed G key).partyList, j ∈ everyone (handed G key) := fun _ m => (a _).1 (List.mem_append_left _ m)
    have w : ∀ j, j ∈ (handed G key).receiverList ↔ j ∈ (handed G key).receivers := fun _ => mem_news
    have w' : ∀ j ∈ (handed G key).receivers, j ∈ everyone (handed G key) := fun _ => mem_union_right _
    have n : (handed G key).partyList.Nodup := sort_nodup ..
    have n' : (handed G key).receiverList.Nodup := sort_nodup ..
    have n₂ := both_nodup (t := handed G key) (.inr ⟨key, home, rfl⟩)
    by_cases h : d < 7
    · interval_cases d <;> simp [fieldsAt, Task.rounds, Fine, Tags, tagging, n, n', n₂, a, w, MoulinMajority.Form.size, width, -List.mem_append] <;> and_intros <;> assumption
    · rw [show fieldsAt (handed G key) d = [] from List.getD_eq_default _ _ (show 7 ≤ d by omega)]; simp
theorem Fine.senders {f} (k : Kind t) (h : Fine t d f) : (f.senders t).Nodup ∧ ∀ j ∈ f.senders t, j ∈ tagging t d := by
  cases f <;> first | exact h.elim | skip
  · obtain rfl : d = 1 := h
    exact ⟨dealers_nodup, fun j m => (tagging_sub (d := 1) k).2.2 (by omega) ▸ mem_union_left _ (dealer_old m)⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨dealers_nodup, h.1⟩
  · exact ⟨h.2.1, h.2.2.2.1⟩
  · exact ⟨sort_nodup .., fun j m => h.2.1 ▸ mem_olds.1 m⟩
theorem first_fields (k : Kind t) : ∀ f ∈ fieldsAt t 0, f = .nonces ∨ ∃ a b, f = .ciphertexts a b := by
  obtain rfl | ⟨key, -, rfl⟩ := k <;> simp [fieldsAt, Task.rounds]
theorem mem_echo : j ∈ echoAt t d → ∃ f ∈ fieldsAt t d, Tags f ∧ j ∈ f.senders t := by
  unfold echoAt
  cases e : List.find? _ _ with
  | none => nofun
  | some f =>
    have := List.find?_some e
    exact fun m => ⟨f, List.mem_of_find?_eq_some e, by cases f <;> simp_all [Tags], List.mem_toFinset.1 m⟩
theorem echo_sub (_hG : Ready G) (k : Kind t) : echoAt t d ⊆ tagging t d ∧ echoAt t 1 = ∅ := by
  refine ⟨fun j m => ?_, eq_empty_of_forall_notMem fun j m => ?_⟩ <;> obtain ⟨f, a, b, c⟩ := mem_echo m
  · rcases Nat.eq_zero_or_pos d with rfl | pos
    · obtain rfl | ⟨_, _, rfl⟩ := first_fields k f a <;> exact b.elim
    · exact (((fields_fine k pos).2.1 f a).senders k).2 j c
  · have := (fields_fine k le_rfl).2.1 f a
    cases f <;> first | exact b.elim | exact absurd this.1 (by decide)
variable (t) in
def plainLink (n : ℕ) (i : Party G) (e : Message G := {}) : Link G := { party := i, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, last := e }
theorem link_eq (k : Kind t) (n i) : linkAt t n i = plainLink t n i := by simp [linkAt, plainLink, plain k]
theorem mem_sources {f : Field G} (h : ∀ n, f ≠ .packed n) : j ∈ f.sources t i ↔ j ∈ f.senders t ∧ i ∈ f.targets t j := by
  cases f <;> first | exact (h _ rfl).elim | exact List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms
