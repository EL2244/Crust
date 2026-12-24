import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.ReplayForm
import MoulinMajority.Proof.PostPlan
open Refine.MoulinMajorityFull.Coordinator MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable {G : Setup}

theorem piecesCount_le {l : List (Form × ℕ)} {a : ℕ} (h : ∀ x ∈ l, x.1.length + 1 ≤ a) :
    Loops.piecesCount l ≤ l.length * a := by
  unfold Loops.piecesCount
  have := List.sum_le_card_nsmul (l.map fun x => x.1.length + 1) a (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx)
  simpa using this

theorem sizeOf'_le {l : List (Form × ℕ)} {b : ℕ} (h : ∀ x ∈ l, x.1.size + x.2 ≤ b) : sizeOf' l ≤ l.length * b := by
  unfold sizeOf'
  have := List.sum_le_card_nsmul (l.map fun x => x.1.size + x.2) b (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx)
  simpa using this

theorem olds_ne_nil {t : MoulinMajority.Task G} (ht : t.Ok) : t.partyList ≠ [] := by
  intro h
  obtain ⟨j, hj⟩ := ht.2.1
  have : j ∈ t.partyList := (Finset.mem_sort _).2 hj
  rw [h] at this; simp at this

theorem deal_trade (gok : G.Ok) {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hk : H.l.task = .reshare S key ρ)
    (htries : H.l.attempts = 0) (hn : H.l.n = 1) (ht : H.l.task.Ok) (hseeds : H.seeds = [])
    (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) {fs : alloc.vec.Vec wire.Field}
    (hfs : List.Forall₂ (FieldIs H.l.task H.l.n false) fs.val [.deal false, .deal true]) :
    TradeFits fs H .early .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.deal false, .deal true] := by rw [Again.fields_of htries, hn, hk]; rfl
  obtain ⟨c0, c1, hv, h0, h1⟩ : ∃ c0 c1, fs.val = [c0, c1] ∧ FieldIs H.l.task H.l.n false c0 (.deal false) ∧
      FieldIs H.l.task H.l.n false c1 (.deal true) := by
    generalize fs.val = u at hfs
    rcases hfs with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
    cases hnil
    exact ⟨_, _, rfl, h0, h1⟩
  have hdo : H.l.task.dealers = H.l.task.partyList := by rw [hk]; rfl
  have hne := olds_ne_nil ht
  have hfrom : ∀ c f, (c = c0 ∧ f = Field.deal false) ∨ (c = c1 ∧ f = Field.deal true) → FieldIs H.l.task H.l.n false c f →
      c.from ≠ .Coordinator ∧ c.from ≠ .New := by
    intro c f hcf hc
    have e := hc.1
    have es : f.senders H.l.task = H.l.task.partyList := by rcases hcf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Field.senders, hdo]
    rw [es] at e
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at e; simp [sideParties] at e; exact hne e.symm.symm
    · rw [h] at e; simp only [sideParties] at e
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
      exact olds_news_disjoint ht hj (e ▸ hj)
  have f0 := hfrom c0 _ (.inl ⟨rfl, rfl⟩) h0
  have f1 := hfrom c1 _ (.inr ⟨rfl, rfl⟩) h1
  have hall := allParties_length_le gok ht
  have hsrc : ∀ b, ((Field.deal b : MoulinMajority.Field G).sources H.l.task H.l.party).length ≤ 256 := fun b => by
    unfold Field.sources
    refine (List.length_filter_le _ _).trans ?_
    simp only [Field.senders, hdo]
    simp only [allParties, List.length_append] at hall
    omega
  refine ⟨⟨c0, by rw [hv]; simp, f0.1⟩, ?_, (fun bare => ⟨?_, ?_⟩), (fun bare => ⟨?_, ?_⟩), ?_, (fun h => by simp at h),
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, hcn⟩
    rw [hv] at hc
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact absurd hcn f0.2
    · exact absurd hcn f1.2
  · rw [hf0, hF]; simp [Field.common, Loops.piecesCount]
  · rw [hf0, hF]
    have e : replyFieldsOf bare [Field.deal false, Field.deal true] = ([Field.deal false, Field.deal true] : List (MoulinMajority.Field G)) := by
      cases bare <;> simp [replyFieldsOf]
    rw [e]
    refine (piecesCount_le (a := 3) fun x hx => ?_).trans ?_
    · simp only [formsOf, privateForms, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_map] at hx
      rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp [Field.piece, dealForm]
    · simp only [formsOf, privateForms, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_map]
      have := hsrc false; have := hsrc true
      have := Code.usize_big
      omega
  · rw [hf0, hF]; simp [Field.common, formsOf, sizeOf']; have := Code.usize_big; omega
  · rw [hf0, hF]
    have e : replyFieldsOf bare [Field.deal false, Field.deal true] = ([Field.deal false, Field.deal true] : List (MoulinMajority.Field G)) := by
      cases bare <;> simp [replyFieldsOf]
    rw [e]
    have hds : ∀ b, (dealForm H.l.task b).size ≤ 2 ^ 15 := fun b => by
      have p1 := per_le ((Task.plan H.l.task).count H.l.task b).1 H.l.task.width
      have p2 := per_le ((Task.plan H.l.task).count H.l.task b).2 H.l.task.width
      rw [hk] at p1 p2 ⊢
      simp only [dealForm, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      simp only [Plan.count] at p1 p2 ⊢
      cases b <;> simp at p1 p2 ⊢ <;> omega
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (sizeOf'_le (b := 2 ^ 15) fun x hx => ?_)) 64) ?_
    · simp only [formsOf, privateForms, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_map] at hx
      rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simpa [Field.piece] using hds _
    · simp only [formsOf, privateForms, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_map]
      have := hsrc false; have := hsrc true
      have := Code.usize_big
      have : ((Field.deal false : MoulinMajority.Field G).sources H.l.task H.l.party).length + ((Field.deal true : MoulinMajority.Field G).sources H.l.task H.l.party).length ≤ 512 := by omega
      have : (((Field.deal false : MoulinMajority.Field G).sources H.l.task H.l.party).length + ((Field.deal true : MoulinMajority.Field G).sources H.l.task H.l.party).length) * 2 ^ 15 ≤ 512 * 2 ^ 15 := Nat.mul_le_mul_right _ this
      omega
  · rw [hseeds]
    simp only [List.flatten_nil, List.nil_append, List.length_flatMap]
    have hp : (H.l.task.partners H.l.party).length ≤ 256 := by
      unfold Task.partners
      refine List.length_erase_le.trans ?_
      simp only [allParties, List.length_append] at hall
      split
      · simpa using hall
      · rw [hdo]; omega
    have hs : ((H.l.task.partners H.l.party).map fun j => (H.runs j).length).sum ≤ (H.l.task.partners H.l.party).length * 64 := by
      have := List.sum_le_card_nsmul ((H.l.task.partners H.l.party).map fun j => (H.runs j).length) 64 (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; rw [hruns j hj])
      simpa using this
    have := Code.usize_big
    have : (H.l.task.partners H.l.party).length * 64 ≤ 256 * 64 := Nat.mul_le_mul_right _ hp
    omega
  · intro i f hf htag
    rw [hf0, hF] at hf
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [Tagged] at htag
  · intro h; rw [hk] at h; exact absurd rfl h
  · intro _ f hf htag
    rw [hf0, hF] at hf
    simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag
  · intro f hf htag
    rw [hf0, hF] at hf
    simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag

theorem commit_trade (gok : G.Ok) {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hk : H.l.task = .reshare S key ρ)
    (htries : H.l.attempts = 0) (hn : H.l.n = 2) (ht : H.l.task.Ok) (hb : H.bare = false) (hseeds : H.seeds = [])
    (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (htags : H.bare = false → ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, (H.keys j).length = 64)
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : FieldIs H.l.task H.l.n false c (.echo "dealt" (H.l.task.partyList ++ H.l.task.receiverList) (H.l.task.partyList ++ H.l.task.receiverList))) :
    TradeFits fs H .committed .commit := by
  have hf0 : (H.staged .commit).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.echo "dealt" (H.l.task.partyList ++ H.l.task.receiverList) (H.l.task.partyList ++ H.l.task.receiverList)] := by
    rw [Again.fields_of htries, hn, hk]; rfl
  set A := H.l.task.partyList ++ H.l.task.receiverList with hA
  have hne := olds_ne_nil ht
  have hall := allParties_length_le gok ht
  have hAl : A.length ≤ 256 := hall
  have hnd : A.Nodup := allParties_nodup ht
  have e := hc.1
  simp only [Field.senders] at e
  have hdo : H.l.task.dealers = H.l.task.partyList := by rw [hk]; rfl
  have hsrc : ((Field.echo "dealt" A A : MoulinMajority.Field G).sources H.l.task H.l.party).length ≤ 256 := by
    unfold Field.sources
    exact (List.length_filter_le _ _).trans (by simpa [Field.senders] using hAl)
  have hent : ∀ j, (Field.echo "dealt" A A : MoulinMajority.Field G).entry H.l.task j = [] := fun j => by simp [Field.entry]
  refine ⟨⟨c, by rw [hfs]; simp, fun h => ?_⟩, ?_, (fun bare => ⟨?_, ?_⟩), (fun bare => ⟨?_, ?_⟩), ?_,
    (fun h => by simp at h), ?_, ?_, ?_, fun _ _ _ => by omega⟩
  · rw [h] at e; simp only [sideParties] at e
    have e' : H.l.task.partyList ++ H.l.task.receiverList = [] := by rw [← hA]; exact e.symm
    exact hne (List.append_eq_nil_iff.1 e').1
  · rintro ⟨c', hc', hcn⟩
    rw [hfs, List.mem_singleton] at hc'
    subst hc'
    rw [hcn] at e; simp only [sideParties] at e
    rw [hA] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    exact absurd (List.length_eq_zero_iff.1 (by omega)) hne
  · rw [hf0, hF]
    refine (piecesCount_le (a := 1) fun x hx => ?_).trans ?_
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      simp [hent]
    · simp [Field.common, Field.senders]; have := Code.usize_big; omega
  · rw [hf0, hF]
    refine (piecesCount_le (a := 1) fun x hx => ?_).trans ?_
    · cases bare <;> simp only [replyFieldsOf, formsOf, privateForms, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_map, if_true, Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil] at hx
      · obtain ⟨j, -, rfl⟩ := hx; simp [Field.piece]
      · simp at hx
    · cases bare <;> simp [replyFieldsOf, formsOf, privateForms] <;> have := Code.usize_big <;> omega
  · rw [hf0, hF]
    simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, sizeOf', List.map_map]
    have : ((Field.senders H.l.task (Field.echo "dealt" A A)).map ((fun x : Form × ℕ => x.1.size + x.2) ∘
        fun j => ((Field.echo "dealt" A A : MoulinMajority.Field G).entry H.l.task j, 0))).sum = 0 := by
      apply List.sum_eq_zero; intro y hy; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; simp [hent, Form.size]
    rw [this]; have := Code.usize_big; omega
  · rw [hf0, hF]
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (sizeOf'_le (b := 32) fun x hx => ?_)) 64) ?_
    · cases bare <;> simp only [replyFieldsOf, formsOf, privateForms, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_map, if_true, Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil] at hx
      · obtain ⟨j, -, rfl⟩ := hx; simp [Field.piece, Form.size]
      · simp at hx
    · have := Code.usize_big
      cases bare <;> simp [replyFieldsOf, formsOf, privateForms] <;> omega
  · rw [hseeds]
    simp only [List.flatten_nil, List.nil_append, List.length_flatMap]
    have hp : (H.l.task.partners H.l.party).length ≤ 256 := by
      unfold Task.partners
      refine List.length_erase_le.trans ?_
      simp only [allParties, List.length_append] at hall
      split
      · simpa using hall
      · rw [hdo]; omega
    have hs : ((H.l.task.partners H.l.party).map fun j => (H.runs j).length).sum ≤ (H.l.task.partners H.l.party).length * 64 := by
      have := List.sum_le_card_nsmul ((H.l.task.partners H.l.party).map fun j => (H.runs j).length) 64 (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; rw [hruns j hj])
      simpa using this
    have := Code.usize_big
    have : (H.l.task.partners H.l.party).length * 64 ≤ 256 * 64 := Nat.mul_le_mul_right _ hp
    omega
  · intro i f hf _ i' hi' f' hf'
    rw [hf0, hF] at hf hf'
    rcases i with _ | i
    · omega
    · simp at hf
  · intro h; rw [hk] at h; exact absurd rfl h
  · intro _ f hf _ j hj
    rw [hf0, hF] at hf
    simp only [List.mem_singleton] at hf
    subst hf
    unfold Field.sources at hj
    obtain ⟨hjs, hjt⟩ := List.mem_filter.1 hj
    simp only [Field.targets] at hjt
    have hjt' : H.l.party ∈ A.erase j := of_decide_eq_true hjt
    simp only [Field.senders] at hjs
    have hne' : j ≠ H.l.party := fun h => by rw [h] at hjt'; exact (hnd.mem_erase_iff.1 hjt').1 rfl
    exact htags hb j ((hnd.mem_erase_iff).2 ⟨hne', hjs⟩)

end Refine.MoulinMajorityFull
