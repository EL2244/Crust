import OutsideTables.Witness.Controls.Marks

/-! # Controls: the size of `S`, and one `S` for all items -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest statistic)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
attribute [local irreducible] after filed drawn joined taken restarted stored noted left marked listed masking answering Memory.saw Memory.num Memory.out Memory.ok
attribute [local simp] Nat.pair_eq_pair freed Book.In Book.listing Book.setOf Listing.items Listing.at letsBy Book.Lets has_attempt has_kit has_coin batch named

/-- Control: let a signer join a request whose `S` has fewer than `T` members. With one honest helper, two honest holders and `T = 2`, a key that passes its test and a
fixed hash that gives the message an admitted challenge, holder 1 is never called. The message is signed at each end of the run, and some end has a release. -/
theorem size_needed (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := few 2 2) ∅ ∅ ∧
    Shows (p := few 2 2) (some .size) ∅ 2 H key (stock {0} 0 ++ single 0 (nm 0) m (nm 0) (nm 0) 0) (fun o _ => o.2.signed = [m] ∧ o.2.called 1 = ∅)
      fun o _ => ∃ z, o.1.outs = [some z] := by
  refine ⟨⟨few_ok _ _, by simp, by simp⟩, from_stock hk (by simp) fun V B h => ?_⟩
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, -, e₄⟩ := h
  simp only [single, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst {0} m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  rw [after_nil]
  refine ends_pure ⟨by simp [e₃, e₄], fun s => ?_⟩
  rw [s₁.shown, shown_sure (s 0 (by norm_num))] at hz
  simp [hz]

/-- A batch of one coin for the set `S`. -/
def coins (S : Finset (few 3 2).Holder) : Order (few 3 2) := ⟨S, 0, 0, 1, fun _ => 2⟩
/-- Holders 0 and 1 take the batch 0. Each also takes a coin from a batch with the corrupt holder 2, and lists attempt 0 on this coin. -/
def mixed (m m' : Bytes) : Steps (few 3 2) := taking 1 0 ++ (fun _ => .order 1 (coins {0, 2})) :: (fun _ => .order 2 (coins {1, 2})) :: (taking 0 1 ++ (taking 1 2 ++
  (single 0 (nameOf 1 0) m (nm 0) (nm 0) 0 ++ single 1 (nameOf 2 0) m' (nm 0) (nm 1) 1)))
theorem has_coins {S b y} : (coins S).Has b y ↔ y = .coin (nameOf b 0) := by
  obtain a | a | a := y <;> obtain ⟨⟨b, i⟩, rfl⟩ := Nat.pairEquiv.surjective a <;> simp [Order.Has, coins]
set_option maxHeartbeats 800000 in
/-- Control: let a list hold items of batches with other sets `S`. With one honest helper, three holders, `T = 2` and holder 2 corrupt, a key that passes its test and a
fixed hash that gives two messages the admitted challenges `c` and `c'`, two lists with no common honest signer name one attempt. On the ideal steps two releases then
differ by `c s₁ - c' s₁`, and some end of the run has both. -/
theorem oneSet_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := few 3 2) ∅ {2} ∧
    Shows (p := few 3 2) (some .oneSet) {2} 2 H key (items 3 2 ++ (fun _ => .order 0 (order {0, 1})) :: (taking 0 0 ++ mixed m m')) (Leaks key c c') Twice := by
  have run (V) : Ends H key (fun o V' => Leaks key c c' o V' ∧ (Sure V → Twice o V'))
      (after (some .oneSet) {2} 2 ((fun _ => .order 0 (order {0, 1})) :: (taking 0 0 ++ mixed m m')) {} (filled 3 2 key)) V := by
    have hd : (filled 3 2 key).key = some key.pub ∧ (filled 3 2 key).orders = (fun _ => none) ∧ (filled 3 2 key).salts = 0 ∧ (filled 3 2 key).mark = (fun _ _ => .spent) ∧
      (filled 3 2 key).took = 0 ∧ (filled 3 2 key).kept = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have lets {j B} := @lets_take 3 2 key {0, 1} j 0 0 B
    generalize filled 3 2 key = B at *
    obtain ⟨k, ho, hs, hm, ht, hp⟩ := hd
    simp only [mixed, single, listing, testing, taking, List.cons_append, List.nil_append]
    refine on_order (by simp [k, ho]) (on_draw (by simp [k]) (on_join (by simp [k, ho, hs, order, Order.Fits]) (on_take ⟨by simp [k], by simp, lets (by simp) (by simp)⟩ ?_)))
    refine on_draw (by simp [k]) (on_join (by simp [k, ho, hs, order, Order.Fits]) (on_take ⟨by simp [k], by simp, lets (by simp) (by simp)⟩ ?_))
    refine on_order (by simp [k, ho]) (on_order (by simp [k, ho]) ?_)
    refine on_draw (by simp [k]) (on_join (by simp [k, ho, hs, coins, Order.Fits]) (on_take (by simp [k, ho, has_coins]) ?_))
    refine on_draw (by simp [k]) (on_join (by simp [k, ho, hs, coins, Order.Fits]) (on_take (by simp [k, ho, has_coins]) ?_))
    refine on_list (lst {0, 2} m (nameOf 1 0) [(nm 0, nm 0)]) (by simp [ho, ht, hp, coins]) (by simp [k, hm, ho, has_coins]) fun e => ?_
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
    refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
    refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
    refine on_list (lst {1, 2} m' (nameOf 2 0) [(nm 0, nm 1)]) (by simp [ho, ht, hp, coins]) (by simp [k, hm, ho, has_coins]) fun e => ?_
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc' (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_)
    refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
    refine on_ask (j := 1) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z' hz' => ?_
    rw [after_nil]
    rw [s₁.shown] at hz; rw [(s₁.trans s₂).shown] at hz'
    refine ends_pure ⟨leaks hz hz' (by simp) (by simp), fun s => ?_⟩
    rw [shown_sure (s 0 (by norm_num))] at hz; rw [shown_sure (s 1 (by norm_num))] at hz'
    simp [Twice, hz, hz']
  refine ⟨⟨few_ok _ _, by simp, by simp⟩, ?_⟩
  rw [Shows, played_eq]
  exact ⟨on_items hk fun V => (run V).mono fun _ _ k => k.1, at_items hk fun V s => (run V).mono fun _ _ k => k.2 s⟩

end OutsideTables.Controls
