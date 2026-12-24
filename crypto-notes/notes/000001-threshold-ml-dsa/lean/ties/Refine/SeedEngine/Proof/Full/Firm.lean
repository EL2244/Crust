import Refine.SeedEngine.Proof.Full.FirmCheck
/-! # Each call keeps Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes word_val vec_val snoc_val most most_le le_most vec_nil bare readyOf)
variable {c : Program} {n m : ℕ}

section
variable [M : Mode]
theorem Firm.call (h : Firm c n) (x : Call) (hx : Fine c x) (hc : n + x.cost c < 2 ^ 31) : Firm (x.next c) (n + x.cost c) := by
  have hs : n + x.cost c < 2 ^ 32 - 2 ^ 22 := by omega
  have hl := h.lengths
  cases x
  case first x => exact h.first x hx hc
  all_goals simp only [Call.cost, Build.Call.cost, Call.next, Fine] at *
  case follow =>
    exact Firm.mono (n := n) { h with extra := fun F e => { h.extra F e with modes := ⟨rfl, (h.extra F e).modes.2⟩ } } (by omega) hs
  case pack on => exact Firm.mono (n := n) { h with } (by omega) hs
  case picks k t => exact h.addShown hs (by omega) _ _ ⟨by omega, by omega⟩
  case pick l y =>
    have b := h.shown hx.2.1
    have r := h.most_ready fun w hw => (hx.1 w hw).lt
    exact (h.need _).addNode hs (by omega) ⟨served_bit, b.1.trans (by omega), (word_le _).trans (by omega), h.slot, nofun, nofun⟩
  case keepIn f U t also =>
    have := Nat.mul_le_mul (show (listed also.val).length + 1 ≤ 33 from Nat.succ_le_succ (Proof.listed_le _))
      (Nat.le_succ (room (Build.head c f).ring (Build.head c f).count.val + 2))
    have := Nat.mul_le_mul_right ((Build.head c f).count.val + 1) (show f.products.val.length + 1 ≤ f.products.val.length + 2 by omega)
    exact h.keepIn hs hx.2 U t also (by omega) (by omega) (by unfold lanesOf; omega)
  case openParts l U t => exact h.openParts hs hx.1 (fun w hw => (hx.2.1 w hw).lt) U t le_rfl
  case tieParts l => exact ((h.mono (by omega) hs).withTie (by omega) l (by omega) (by omega) fun w hw => (hx w hw).lt).need _
  case keepDot d U t => exact h.keepDot hs d U t ⟨hx.1.1.lt, hx.1.2.lt⟩ (by omega) (by unfold dotCost; dsimp only; omega)
  case openDot d a U t =>
    refine h.openDot hs d a U t (fun w hw => ?_) (by omega) (by unfold dotCost; dsimp only; omega)
    simp only [List.mem_cons, Option.mem_toList] at hw
    rcases hw with rfl | rfl | hw
    · exact hx.1.1.lt
    · exact hx.1.2.lt
    · exact (hx.2.1 w hw).lt
  case named i π =>
    obtain rfl := Mode.eq_plain hx
    exact (h.mono (by omega) hs).named i π (by rw [scale_plain]; omega)
  case tag r => exact (h.tag r).mono (by omega) hs
  case early L ψ μ r =>
    refine h.early hs L ψ μ r (fun w hw => ?_) (h.form hx.2.1.1) le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hx.2.2.lt
    · exact hx.1.lt
    · exact hx.2.1.1.lt
    · exact hx.2.1.2.lt
  case late e r => exact h.late hs e r hx.2 le_rfl
  case check r => obtain rfl := Mode.eq_plain hx; exact h.runCheck r hs
  case grow => obtain rfl := Mode.eq_plain hx; exact h.grow.mono (by omega) hs
/-- A call whose cost lies under the new bound. -/
theorem Firm.within (h : Firm c n) (x : Call) (hx : Fine c x) (hc : n + x.cost c < 2 ^ 31) (h1 : x.cost c ≤ m) (h2 : n + x.adds c ≤ m)
    (hm : m < 2 ^ 31) : Firm (x.next c) m := by
  have hs : m < 2 ^ 32 - 2 ^ 22 := by omega
  have all (e : x.adds c = x.cost c) : Firm (x.next c) m := (h.call x hx hc).mono (e ▸ h2) hs
  cases x
  case first x =>
    cases x
    all_goals first | exact all rfl | skip
    all_goals simp only [Call.cost, Call.adds, Build.Call.cost, Call.next, Build.Call.next, Fine, Build.Call.Ok] at *
    case source y r k => exact h.drawn hs _ y hx.1.wire false (by omega) (by omega)
    case given r k t U => exact (h.need _).addNode hs (by omega) ⟨hx, by show k.val ≤ _; omega, by show t.val ≤ _; omega, h.slotOf_lt _, nofun, nofun⟩
    case ofSet U k t => exact h.bitNode hs (by omega) _ _ (by omega) (by omega) ⟨nofun, nofun⟩
    case givenPublic k t => exact h.addShown hs (by omega) _ _ ⟨by omega, by omega⟩
    case concat l =>
      refine h.bitNode hs (by omega) _ _ ((word_le _).trans (by omega)) ((word_le _).trans (most_le fun r hr => ?_)) ⟨nofun, nofun⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      exact (h.wire (hx z hz).1.lt).2.2.1.trans (by omega)
    case input j r k t => exact (h.need _).entered hs j hx.wire (by omega) (by omega)
    case keep f U t =>
      exact h.keepIn hs hx.2 U t 0#u32 (by omega) (by rw [listed_none]; simp only [List.length_nil]; omega)
        (by simp only [lanesOf, stars_none (hx.2.none hx.1)]; simp; omega)
    case «open» f U t => exact h.opened hs (hx.2.none hx.1) hx.2.2.1 (fun w hw => (hx.2.wires hw).lt) U t 1 (by omega) (by omega)
    case sum U k t => exact h.told hs (s := bare t .Sum .Residue k U) (by show n + k.val + 2 ≤ _; omega) ⟨by show t.val ≤ _; omega, by simp [bare], nofun, rfl⟩
    case zeros k =>
      exact h.addNode hs (by omega) ⟨served_bit, by show k.val ≤ _; omega, Nat.zero_le _,
        by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot, nofun, nofun⟩
  all_goals first | exact all rfl | skip
  all_goals simp only [Call.cost, Call.adds, Call.next, Fine] at *
  case picks k t => exact h.addShown hs (by omega) _ _ ⟨by omega, by omega⟩
  case pick l y =>
    have b := h.shown hx.2.1
    have r := h.most_ready fun w hw => (hx.1 w hw).lt
    exact (h.need _).addNode hs (by omega) ⟨served_bit, b.1.trans (by omega), (word_le _).trans (by omega), h.slot, nofun, nofun⟩
  case keepDot d U t => exact h.keepDot hs d U t ⟨hx.1.1.lt, hx.1.2.lt⟩ h2 (by unfold dotCost at *; dsimp only at *; omega)
  case openDot d a U t =>
    refine h.openDot hs d a U t (fun w hw => ?_) h2 (by unfold dotCost at *; dsimp only at *; omega)
    simp only [List.mem_cons, Option.mem_toList] at hw
    rcases hw with rfl | rfl | hw
    · exact hx.1.1.lt
    · exact hx.1.2.lt
    · exact (hx.2.1 w hw).lt
end
theorem firm_new {t : keys.Terms} (ht : Valid t) (p : Parties) (hm : m < 2 ^ 31) : Firm (Build.new t p) m := by
  refine ⟨by omega, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Build.new, filedTo, Mode.firm]
theorem Built.firm (h : Built c n) : Firm c n ∧ n < 2 ^ 31 := by
  induction h with
  | new t p m a _ b => exact ⟨firm_new a p b, b⟩
  | run t U fixed folds m a b =>
    exact ⟨Firm.need (c := { Build.new t ⟨U, 0#u32, U, U, folds⟩ with plan.run := true, growth.fixed := fixed, follows := true, packs := false })
      { firm_new a ⟨U, 0#u32, U, U, folds⟩ b with extra := nofun } _, b⟩
  | call x _ a b d ih => exact ⟨(ih.1.call x (ih.1.fine a) (by omega)).mono b (by omega), d⟩
  | within x _ a b d e f ih => exact ⟨ih.1.within x (ih.1.fine a) b d e f, f⟩
/-- What the premise of a call gives. -/
theorem May.firm {x : Call} (h : May c x) : ∃ n, Firm c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31 := by
  obtain ⟨n, a, b, d⟩ := h
  exact ⟨n, a.firm.1, b, d⟩

end Refine.SeedEngine.Batch.Full
