import OutsideTables.Witness.Controls.Refused
import MoulinTables.Witness.Steady

/-! # The scripts of the controls, beside the true signers -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest)
open MoulinTables.Witness (Steady)
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
attribute [local irreducible] after filed drawn joined taken restarted stored noted left marked listed masking answering Memory.saw Memory.num Memory.out Memory.ok
attribute [local simp] Nat.pair_eq_pair freed Book.In Book.listing Book.setOf Listing.items Listing.at letsBy Book.Lets has_attempt has_kit has_coin batch named

/-- Each end of the script beside the true signers meets `E`. -/
def Holds {p : Profile} (Cs : Finset p.Holder) (H : Bytes → Out) (key : Key) (l : Steps p) (E : Memory p × Book p → Prop) : Prop :=
  ∀ e ∈ (fixed H ((around ∅ Cs 2 (script l {})).serve (keeper key) {})).support, E e.1
theorem holds_ends {p : Profile} {Cs : Finset p.Holder} {l : Steps p} {E} (h : Ends H key (fun o _ => E o) (after none Cs 2 l {} {}) {}) : Holds Cs H key l E := by
  rw [Holds, ← aroundBy_none, ← played, played_eq]; exact h
theorem holds_of {l : Steps (few 1 1)} {E} (hk : KeyTest key.2) (nx : ∀ V B, Stocked key univ 0 B → Ends H key (fun o _ => E o) (after none ∅ 2 l {} B) V) :
    Holds ∅ H key (stock univ 0 ++ l) E := by
  rw [Holds, ← aroundBy_none]
  exact (from_stock (E' := fun _ _ => True) hk (by simp) fun V B h => (nx V B h).mono fun _ _ k => ⟨k, fun _ => trivial⟩).1
/-- The first list of `again`, up to its verdict. -/
theorem first_list {V B l} {P : Memory (few 1 1) × Book (few 1 1) → Vault (few 1 1) → Prop} (hc : Steady H key m c) (h : Stocked key univ 0 B)
    (nx : ∀ V' B' M z o t, B'.key = some key.pub → B'.orders = B.orders → B'.live 0 = ∅ → B'.salts = B.salts → B'.mark 0 (.attempt (nm 0)) = .spent →
      B'.lists 0 = update (fun _ => none) (nm 0) (some o) → B'.records = update (fun _ => none) (nm 0) (some t) → M.outs = [z] → t.list = o.list →
      t.verdicts 0 = some z.isSome → 0 ∈ o.answered → 0 ∉ o.refused → Ends H key P (after none ∅ 2 l M B') V') :
    Ends H key P (after none ∅ 2 (single 0 (nm 0) m (nm 0) (nm 0) 0 ++ l) {} B) V := by
  obtain ⟨k, hd, ho, hm, ⟨ht, hs⟩, -, e₁, e₂, e₃, e₅, e₄⟩ := h
  simp only [single, listing, testing, List.cons_append, List.nil_append]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_)
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  exact nx _ _ _ z _ _ (by simp [k]) (by simp) (by simp [e₅]) (by simp) (by simp) (by simp [e₁]; rfl) (by simp [e₂]; rfl) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem live_kept (hk : KeyTest key.2) (hc : Steady H key m c) : Holds ∅ H key (stock univ 0 ++ again m m' [fun _ => .take 0 0 0 0]) (·.1.outs.length = 1) := by
  refine holds_of hk fun V B h => first_list hc h fun V B M z o t k _ a _ b d e f _ _ _ _ => no_take (by simp [k, a]) ?_
  exact last_single (by simp [k, b, d, e]) (by simp [f])
theorem salts_kept (hk : KeyTest key.2) (hc : Steady H key m c) :
    Holds ∅ H key (stock univ 0 ++ again m m' ((fun _ => .restart 0) :: taking 0 0)) (·.1.outs.length = 1) := by
  refine holds_of hk fun V B h => first_list hc h fun V B' M z o t k ho a s b d e f _ _ _ _ => ?_
  refine on_restart k (on_draw (by simp [k]) (no_join (by simp [k, ho, h.orders, s, h.salts, order]) (no_take (by simp [k]) ?_)))
  exact last_single (by simp [k, e]) (by simp [f])
theorem final_kept (hk : KeyTest key.2) (hc : Steady H key m c) :
    Holds ∅ H key (stock univ 0 ++ again m m' [fun _ => .show 0 (nm 0) 0 true]) (·.1.outs.length = 1) := by
  refine holds_of hk fun V B h => first_list hc h fun V B' M z o t k ho a s b d e f g₁ g₂ g₃ g₄ => ?_
  cases z with
  | none => exact shut_show (o := o) (by simp [d]) (by simp [k, d, e, g₂]) (last_single (by simp [k, b, d, e]) (by simp [f]))
  | some z =>
    refine on_show (o := o) (by simp [d]) (by simp [k, d, e, g₁, g₂, g₃, g₄]) ?_
    simp only [if_true, freed, On, ne_eq, reduceCtorEq, not_false_eq_true]
    exact last_single (by simp [k, b, d, e]) (by simp [f])
theorem closing_kept (hk : KeyTest key.2) (hc : Steady H key m c) : Holds ∅ H key (stock univ 0 ++ reopened m m') (·.1.nums.length = 1) := by
  refine holds_of hk fun V B ⟨k, hd, ho, hm, ⟨ht, hs⟩, _, e₁, e₂, e₃, _, e₄⟩ => ?_
  rw [reopened, listing]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_close (by simp [k]) (no_listing (by simp [k, e₁]) (off (j := 0) (n := nm 1) (by simp [k, e₁]) (.inr (.inl rfl)) ?_))
  exact on_nil (by simp)
theorem void_kept (hk : KeyTest key.2) (e : Seeds (few 1 1)) : Holds ∅ H key (stock univ 0 ++ void m [fun _ => .seeds 0 (nm 0) e]) (·.1.nums = []) ∧
    Holds ∅ H key (stock univ 0 ++ void m []) (·.1.nums = []) := by
  constructor <;> refine holds_of hk fun V B ⟨k, hd, ho, hm, ⟨ht, hs⟩, _, e₁, e₂, e₃, _, e₄⟩ => ?_ <;> rw [void, ← List.append_nil (testing ..)] <;>
    refine on_list (lst univ m (nm 0) [(nm 0, nm 0)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  · refine shut_seeds (by simp; rfl) (by simp [k]) (off (j := 0) (n := nm 0) (by simp [k]) (.inr (.inl rfl)) (no_testing (by simp [k]) ?_))
    exact on_nil (by simp)
  · exact shut_mask (by simp; rfl) (by simp [k]) (no_testing (by simp [k]) (on_nil (by simp)))
theorem order_kept (hk : KeyTest key.2) (hc : Steady H key m c) : Holds ∅ H key (stock univ 0 ++ both m []) (·.1.outs.length = 1) ∧
    Holds ∅ H key (stock univ 0 ++ both m [fun _ => .show 0 (nm 0) 0 false]) fun o => ¬ ∃ z z', o.1.outs = [some z, some z'] := by
  constructor <;> refine holds_of hk fun V B ⟨k, hd, ho, hm, ⟨ht, hs⟩, _, e₁, e₂, e₃, _, e₄⟩ => ?_ <;>
    simp only [both, listing, testing, List.cons_append, List.nil_append] <;>
    refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_ <;>
    refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ _ => ?_) <;>
    refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ _ => ?_ <;>
    refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_) <;>
    refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  · refine on_open (by simp; rfl) (by simp [k]) (shut_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) (no_ask (by simp [k, e₃]) ?_))
    exact on_nil (by simp)
  · cases z with
    | none => exact (outs_grow _ _ _ _).mono fun o _ g ⟨_, _, e⟩ => by simp [e] at g
    | some z =>
      refine shut_show (by simp; rfl) (by simp [k]) (no_testing (l := []) (k := 1) (by simp [k, e₃]) ?_)
      exact on_nil (by simp)
theorem masked_kept (hk : KeyTest key.2) (hc : Steady H key m c) : Holds ∅ H key (stock univ 0 ++ remasked m m') (·.1.nums.length = 2) := by
  refine holds_of hk fun V B ⟨k, hd, ho, hm, ⟨ht, hs⟩, _, e₁, e₂, e₃, _, e₄⟩ => ?_
  rw [remasked, listing, testing]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ h₁ => ?_
  refine on_open (by simp; rfl) (by simp [k]) (on_answer (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp [k]) ?_)
  refine on_ask (j := 0) (by simp; rfl) (by simp; rfl) (by simp [k]) fun z hz => ?_
  cases z with
  | none =>
    refine shut_show (by simp; rfl) (by simp [k]) (no_listing (by simp [k, e₁]) (off (j := 0) (n := nm 1) (by simp [k, e₁]) (.inr (.inl rfl)) ?_))
    exact on_nil (by simp)
  | some z =>
    refine on_show (by simp; rfl) (by simp [k]) ?_
    simp only [if_true, freed, On, ne_eq, reduceCtorEq, not_false_eq_true]
    refine no_listing (by simp [k, e₁]) (off (j := 0) (n := nm 1) (by simp [k, e₁]) (.inr (.inl rfl)) ?_)
    exact on_nil (by simp)
theorem respond_kept (hk : KeyTest key.2) (hc : Steady H key m c) : Holds ∅ H key (stock univ 0 ++ early m m') (·.1.oks = [False, False]) := by
  refine holds_of hk fun V B ⟨k, hd, ho, hm, ⟨ht, hs⟩, _, e₁, e₂, e₃, _, e₄⟩ => ?_
  rw [early, listing]
  refine on_list (lst univ m (nm 0) [(nm 0, nm 0), (nm 1, nm 1)]) (by simp [ho, ht, hs, order]) (by simp [k, hm]) fun e => ?_
  refine on_seeds (by simp; rfl) (by simp [k]) (on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₁ a₀ b₀ d₀ s₁ h₀ => ?_)
  refine on_mask hc (by simp; rfl) (by simp; rfl) rfl (by simp [k]) fun V₂ a₁ b₁ d₁ s₂ h₁ => ?_
  refine on_open (f := fun _ => 0) (by simp; rfl) (by simp [k]) (shut_respond (by simp; rfl) (by simp [k]) (no_testing (by simp [k, e₃]) ?_))
  refine off (j := 0) (n := nm 0) (by simp [k]) (.inr (.inr (.inr (.inr ⟨_, rfl⟩)))) (no_listing (by simp [k, e₁]) ?_)
  refine off (j := 0) (n := nm 1) (by simp [k, e₁]) (.inr (.inl rfl)) (off (j := 0) (n := nm 1) (by simp [k, e₁]) (.inr (.inr (.inl ⟨_, rfl⟩))) ?_)
  exact off_respond (by simp [k, e₁]) (on_nil (by simp))
theorem size_kept (hk : KeyTest key.2) : Holds (p := few 2 2) ∅ H key (stock {0} 0 ++ single 0 (nm 0) m (nm 0) (nm 0) 0) fun o => o.2.signed = [] ∧ o.1.outs = [] := by
  rw [stock, List.append_assoc, List.cons_append, taking]
  refine holds_ends <| on_items hk fun V => on_order (by simp [filled]) (on_draw (by simp [filled]) ?_)
  refine no_join (by simp [filled, order, Order.Fits]) (no_take (by simp [filled]) (last_single (by simp [filled]) ?_))
  simp [filled]
theorem oneSet_kept (hk : KeyTest key.2) :
    Holds (p := few 3 2) {2} H key (items 3 2 ++ (fun _ => .order 0 (order {0, 1})) :: (taking 0 0 ++ mixed m m')) (·.1.outs = []) := by
  refine holds_ends <| on_items hk fun V => ?_
  have lets {j B} := @lets_take 3 2 key {0, 1} j 0 0 B
  simp only [mixed, taking, List.cons_append, List.nil_append]
  refine on_order (by simp [filled]) (on_draw (by simp [filled]) (on_join (by simp [filled, order, Order.Fits]) (on_take ⟨by simp [filled], by simp, lets (by simp) (by simp)⟩ ?_)))
  refine on_draw (by simp [filled]) (on_join (by simp [filled, order, Order.Fits]) (on_take ⟨by simp [filled], by simp, lets (by simp) (by simp)⟩ ?_))
  refine on_order (by simp [filled]) (on_order (by simp [filled]) ?_)
  refine on_draw (by simp [filled]) (on_join (by simp [filled, coins, Order.Fits]) (on_take (by simp [filled, has_coins]) ?_))
  refine on_draw (by simp [filled]) (on_join (by simp [filled, coins, Order.Fits]) (on_take (by simp [filled, has_coins]) ?_))
  have a : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} ∧ ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  refine no_single (by simp [filled, order, coins, a]) ?_
  exact last_single (by simp [filled, order, coins, a]) rfl

/-- **With all rules kept,** the scripts of the controls on the ideal steps gain nothing. They get one verdict, or no two releases, no number on a list with `⊥`, one
number for a kit, no Respond before an Answer, no signed message and no verdict on a short set, and no verdict on a mixed set. -/
theorem kept (hk : KeyTest key.2) (hc : Steady H key m c) (e : Seeds (few 1 1)) :
    Holds ∅ H key (stock univ 0 ++ both m []) (·.1.outs.length = 1) ∧
    Holds ∅ H key (stock univ 0 ++ both m [fun _ => .show 0 (nm 0) 0 false]) (fun o => ¬ ∃ z z', o.1.outs = [some z, some z']) ∧
    Holds ∅ H key (stock univ 0 ++ void m [fun _ => .seeds 0 (nm 0) e]) (·.1.nums = []) ∧ Holds ∅ H key (stock univ 0 ++ void m []) (·.1.nums = []) ∧
    Holds ∅ H key (stock univ 0 ++ again m m' [fun _ => .take 0 0 0 0]) (·.1.outs.length = 1) ∧
    Holds ∅ H key (stock univ 0 ++ again m m' ((fun _ => .restart 0) :: taking 0 0)) (·.1.outs.length = 1) ∧
    Holds ∅ H key (stock univ 0 ++ again m m' [fun _ => .show 0 (nm 0) 0 true]) (·.1.outs.length = 1) ∧
    Holds ∅ H key (stock univ 0 ++ reopened m m') (·.1.nums.length = 1) ∧ Holds ∅ H key (stock univ 0 ++ remasked m m') (·.1.nums.length = 2) ∧
    Holds ∅ H key (stock univ 0 ++ early m m') (·.1.oks = [False, False]) ∧
    Holds (p := few 2 2) ∅ H key (stock {0} 0 ++ single 0 (nm 0) m (nm 0) (nm 0) 0) (fun o => o.2.signed = [] ∧ o.1.outs = []) ∧
    Holds (p := few 3 2) {2} H key (items 3 2 ++ (fun _ => .order 0 (order {0, 1})) :: (taking 0 0 ++ mixed m m')) (·.1.outs = []) :=
  ⟨(order_kept hk hc).1, (order_kept hk hc).2, (void_kept hk e).1, (void_kept hk e).2, live_kept hk hc, salts_kept hk hc, final_kept hk hc, closing_kept hk hc,
    masked_kept hk hc, respond_kept hk hc, size_kept hk, oneSet_kept hk⟩
/-- Witness: a stock key that passes its test, a function in place of the hash and two messages meet the premises of these controls, and `c s₁ - c' s₁` is not zero. -/
theorem steady_met : ∃ (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧
    keyShift key c c' ≠ 0 :=
  let ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met; ⟨H, key, m, m', c, -c, a, b, d, e, f⟩

end OutsideTables.Controls
