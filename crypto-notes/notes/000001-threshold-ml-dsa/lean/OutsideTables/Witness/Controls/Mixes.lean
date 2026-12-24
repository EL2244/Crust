import OutsideTables.Witness.Controls.Marks
import OutsideTables.Statement.Claims

/-! # A list that mixes batches, and what the events on views do not see -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m : Bytes} {c : Chal}
attribute [local irreducible] after filed drawn joined taken restarted stored noted left marked listed masking answering Memory.saw Memory.num Memory.out Memory.ok
attribute [local simp] Nat.pair_eq_pair freed Book.In Book.listing Book.setOf Listing.items Listing.at letsBy Book.Lets has_attempt has_kit has_coin batch named

/-- A second batch, of one coin. -/
def oneCoin : Order (few 1 1) := ⟨univ, 0, 0, 1, fun _ => 2⟩
theorem has_oneCoin {b y} : oneCoin.Has b y ↔ y = .coin (nameOf b 0) := by
  obtain a | a | a := y <;> obtain ⟨⟨b, i⟩, rfl⟩ := Nat.pairEquiv.surjective a <;> simp [Order.Has, oneCoin]
/-- **A list may mix batches.** Beside the true signers, a list with the coin of batch 1 and an attempt and a kit of batch 0, for one set `S`, is taken. The message is signed
and one verdict comes at each end of the run, and some end has a release. -/
theorem mixes (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := few 1 1) ∅ ∅ ∧
    Shows none ∅ 2 H key (stock univ 0 ++ ((fun _ => .order 1 oneCoin) :: (taking 0 1 ++ single 0 (nameOf 1 0) m (nm 0) (nm 0) 0)))
      (fun o _ => o.2.signed = [m] ∧ o.1.outs.length = 1) fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨alone, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, hx, e₁, e₂, e₃, e₅, e₄⟩ := h
  simp only [single, listing, testing, taking, List.cons_append, List.nil_append]
  refine on_order (by simp [k, ho]) (on_draw (by simp [k]) (on_join (by simp [k, ho, *, oneCoin, Order.Fits]) (on_take (by simp [k, ho, has_oneCoin]) ?_)))
  refine on_list (lst univ m (nameOf 1 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order, oneCoin]) (by simp [k, hm, ho, order, oneCoin, Order.Has]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp [e₃, e₄], fun s => ?_⟩
  rw [s₁.shown, shown_sure (s 0 (by norm_num))] at hz
  simp [hz]

/-- **Limit.** `Early` and `Late` read no seeds. With the test of the reply to List dropped, the signer answers on a list with `⊥` under seeds of the script, some end has a
release, and neither event holds at any end. -/
theorem early_blind (hk : KeyTest key.2) (hc : Steady H key m c) (e : Seeds (few 1 1)) :
    Shows (some .seedTest) ∅ 2 H key (stock univ 0 ++ void m [fun _ => .seeds 0 (nm 0) e])
      (fun o V => ((∃ x ∈ o.2.lists 0 (nm 0), x.seeds = some e ∧ 0 ∈ x.answered) ∧ ∃ t ∈ o.2.records (nm 0), ¬ t.named) ∧
        ¬ Early ∅ o.2.called ∧ ¬ Late key V.items o.2.called)
      fun o _ => ∃ z, o.1.outs = [some z] := by
  refine from_stock hk (by simp) fun V B h => ?_
  obtain ⟨k, -, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [void, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (f := fun _ => _) (by simp; rfl) (by simp [k]) ?_
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [after_nil]
  refine ends_pure ⟨⟨by simp, ?_, ?_⟩, fun s => ?_⟩
  · rintro ⟨j, l, i, π, h, ⟨j', -, n⟩ | ⟨j', π', h', n⟩⟩ <;> obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _ <;>
      obtain rfl : j' = 0 := Subsingleton.elim (α := Fin 1) _ _
    · simp [e₃] at h n
      exact n h.1
    · simp [e₃] at h h'
      exact n (h'.2.2.trans h.2.2.symm)
  · rintro ⟨j, l, i, π, v, i', π', v', h, -, lt, -⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [e₃] at h
    omega
  rw [s₁.shown, shown_sure (s 0 (by norm_num))] at hz
  simp [hz]

end OutsideTables.Controls
