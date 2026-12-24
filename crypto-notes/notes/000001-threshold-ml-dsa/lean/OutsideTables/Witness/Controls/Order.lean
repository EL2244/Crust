import OutsideTables.Witness.Controls.Stock

/-! # Controls: the order of Answers, the test of a showing, and the seeds -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
attribute [local irreducible] after filed drawn joined taken restarted stored noted left marked listed masking answering Memory.saw Memory.num Memory.out Memory.ok
attribute [local simp] Nat.pair_eq_pair freed Book.In Book.listing Book.setOf Listing.items Listing.at letsBy Book.Lets has_attempt has_kit has_coin batch named

/-- One list of two positions. Both are masked, opened on the true numbers, answered and asked for, with `mid` between them. -/
def both (m : Bytes) (mid : Steps (few 1 1)) : Steps (few 1 1) := listing 0 (nm 0) m [(nm 0, nm 0), (nm 1, nm 1)] ++
  (fun _ => .mask 0 (nm 0) 0) :: (fun _ => .mask 0 (nm 0) 1) :: (testing 0 (nm 0) 0 0 ++ (mid ++ testing 0 (nm 0) 1 1))
theorem alone : Bounded (p := few 1 1) ∅ ∅ := ⟨few_ok _ _, by simp, by simp⟩

/-- Control: let an Answer not wait for a showing of 0. With one honest helper, one holder, a fixed hash that gives the message one admitted challenge and a key
that passes its test, a script gets verdicts on both positions of one list at each end of the run, and at some end two releases on one approval. -/
theorem order_needed (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .order) ∅ 2 H key (stock univ 0 ++ both m []) (fun e _ => e.1.outs.length = 2 ∧ e.2.signed = [m])
      fun e _ => ∃ z z', e.1.outs = [some z, some z'] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, -, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [both, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp [e₄], fun s => ?_⟩
  rw [(s₁.trans s₂).shown, shown_sure (s 0 (by norm_num))] at hz
  rw [(s₁.trans s₂).shown, shown_sure (s 1 (by norm_num))] at hz'
  simp [hz, hz']

/-- Control: let a showing pass with no test. In the same setting a script shows 0 at the first position whatever its verdict is. It gets verdicts on both
positions at each end of the run, and at some end two releases on one approval. -/
theorem showing_needed (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .showing) ∅ 2 H key (stock univ 0 ++ both m [fun _ => .show 0 (nm 0) 0 false]) (fun e _ => e.1.outs.length = 2 ∧ e.2.signed = [m])
      fun e _ => ∃ z z', e.1.outs = [some z, some z'] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, -, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [both, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  refine on_show (by simp; rfl) (by simp [k]) ?_
  rw [if_neg (by simp)]
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp [e₄], fun s => ?_⟩
  rw [(s₁.trans s₂).shown, shown_sure (s 0 (by norm_num))] at hz
  rw [(s₁.trans s₂).shown, shown_sure (s 1 (by norm_num))] at hz'
  simp [hz, hz']

/-- A list with `⊥`, then `mid`, and the steps on its one position. -/
def void (m : Bytes) (mid : Steps (few 1 1)) : Steps (few 1 1) :=
  (fun _ => .list 0 (nm 0) m [(nm 0, nm 0)] none) :: (mid ++ (fun _ => .mask 0 (nm 0) 0) :: testing 0 (nm 0) 0 0)
/-- Control: let the reply to List pass with no test. In the same setting the signer takes any seeds `e` that the script fixed before the run, on a list with `⊥`. It
picks on them and answers at each end of the run, and at some end there is a release. -/
theorem seedTest_needed (hk : KeyTest key.2) (hc : Steady H key m c) (e : Seeds (few 1 1)) : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .seedTest) ∅ 2 H key (stock univ 0 ++ void m [fun _ => .seeds 0 (nm 0) e])
      (fun o _ => o.1.outs.length = 1 ∧ (∃ x ∈ o.2.lists 0 (nm 0), x.seeds = some e ∧ 0 ∈ x.answered) ∧ ∃ t ∈ o.2.records (nm 0), ¬ t.named)
      fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, -, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [void, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (f := fun _ => _) (by simp; rfl) (by simp [k]) ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp, fun s => ?_⟩
  rw [s₁.shown, shown_sure (s 0 (by norm_num))] at hz
  simp [hz]
/-- Control: let Mask not wait for the reply to List. In the same setting the signer is told no seeds, on a list with `⊥`. It picks on the seeds zero and answers at each
end of the run, and at some end there is a release. -/
theorem seedsFirst_needed (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows (some .seedsFirst) ∅ 2 H key (stock univ 0 ++ void m [])
      (fun o _ => o.1.outs.length = 1 ∧ (∃ x ∈ o.2.lists 0 (nm 0), x.seeds = none ∧ 0 ∈ x.answered) ∧ ∃ t ∈ o.2.records (nm 0), ¬ t.named)
      fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, -, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [void, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp, fun s => ?_⟩
  rw [s₁.shown, shown_sure (s 0 (by norm_num))] at hz
  simp [hz]

end OutsideTables.Controls
