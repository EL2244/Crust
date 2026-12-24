import Quantum.Witness.ChainBase
import Common.Prog
import Common.Oracle
/-! # The witnesses and the control for HashChain and HashChain with a closed part: the games and their chances -/
noncomputable section
namespace Quantum.ChainWit
open Classical Common Finset
open scoped ENNReal

theorem rare_le {A : Set Val} (h : ∀ y ∈ A, Rare y) : (unif Val).toOuterMeasure A ≤ .ofReal (1 / 64) :=
  (MeasureTheory.measure_mono h).trans share_rare.le
theorem win_one {P : Prop} {i : Decidable P} (h : P) : (PMF.pure (@decide P i) : PMF Bool) true = 1 := by simp [h]
/-- A fresh value wins at least with the share of rare values. -/
theorem fresh_ge (f : Val → PMF Bool) (h : ∀ y, Rare y → f y true = 1) : .ofReal (1 / 64) ≤ (unif Val).bind f true := by
  have := mean_rare 1 0
  rw [mul_one, mul_zero, add_zero] at this
  rw [PMF.bind_apply, ← this]
  exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (by split_ifs with e; exacts [(h y e).ge, zero_le]) _

/-! ## One part, whose witnesses are single rare entries -/
def single : HashChain.Game Unit Bool Val Val :=
  ⟨.pure (), id, fun _ _ => some 0, fun _ _ => ∅, fun _ D x => ∃ y, Rare y ∧ D = {(x, y)}⟩
theorem single_ok : single.Ok (sizes 0) where
  spread := share_one
  few _ _ := le_rfl
  parts _ _ _ h := by cases h; exact one_pos
  last := by rintro _ _ _ ⟨y, -, rfl⟩; exact ⟨⟨y, mem_singleton_self _⟩, rfl⟩
  one := by rintro _ _ _ ⟨y, -, rfl⟩ a ha b hb - -; rw [mem_singleton.1 ha, mem_singleton.1 hb]
  rest := by rintro _ _ _ ⟨y, -, rfl⟩; simp [single]
  linked := by rintro _ _ _ ⟨y, -, rfl⟩ a ha h; exact absurd (by rw [mem_singleton.1 ha]) h
  rare _ D x _ _ _ hx _ := rare_le fun y => by
    rintro ⟨D', hD, u, hu, rfl⟩
    rcases (@mem_insert _ (_) _ _ _).1 (hD (mem_singleton_self _)) with e | e
    · exact (Prod.mk.inj e).2 ▸ hu
    · exact absurd e (hx u)
/-- The relay passes hash on as an ask at false, answers other itself, and looks at the named point. -/
def looks : Relay (Call.Reply (X := Bool)) fun _ : Probe Bool => Val := ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
  | .hash, _ => .ask (.inl (.ask false)) fun r => .ret (r, ())
  | .other, _ => .ret ((), ())
  | .name x, _ => .ask (.inl (.look x)) fun _ => .ret ((), ())⟩
theorem single_wins (x : Bool) (y : Val) (h : Rare y) (D : Finset (Bool × Val)) (hD : (x, y) ∈ D) : single.Wins () D :=
  .inr ⟨{(x, y)}, singleton_subset_iff.2 hD, x, y, h, rfl⟩
theorem picks_ge : 127 / 4096 ≤ HashChain.chance single fun _ => (fun _ => ()) <$> looks.run (picks.shadow ()) := by
  rw [picks, chance_alike _ _ (reader_alike _ _), Relay.run_eq]
  refine le_trans ?_ (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (a := .ofReal (1 / 64) * 1 + .ofReal (63 / 64) * .ofReal (1 / 64)) ?_)
  · rw [mul_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  change _ ≤ ((PMF.pure ()).bind fun _ => lazy (V := fun _ => Val) _ (.ask false fun y =>
    .ask (decide ((if Rare y then (0 : Fin 2) else 1) = 1)) fun y' => .ret (decide (single.Wins ()
      (insert (decide ((if Rare y then (0 : Fin 2) else 1) = 1), y') ∅)))) fun _ => none) true
  rw [PMF.pure_bind, lazy_ask_none _ rfl, PMF.bind_apply, ← mean_rare]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  by_cases h : Rare y
  · simp only [h, if_true]
    rw [lazy_ask_some (V := fun _ : Bool => Val) (v := y) _ (by simp)]
    exact (win_one (single_wins _ y h _ (mem_insert_self ..))).ge
  · simp only [h, if_false]
    rw [lazy_ask_none _ (by simp)]
    exact fresh_ge _ fun y' e => win_one (single_wins _ y' e _ (mem_insert_self ..))
theorem picks_fails {e : ℝ} (he : e < 127 / 4096) : ¬ HashChain.Resists oracle hashed (picks.shadow ()) (sizes 0) 1 1 e := fun h => by
  have fit (a c : Probe Bool → Bool) (ha : a (.ask false)) : looks.Fits oracle a c (picks.shadow ()) 1 1 :=
    (Alike.fits (reader_alike _ _)).2 (fits_of_own _ (fun
      | .hash, _, _ => ⟨.ask (.inl (.ask false)) .ret, ⟨ha, one_pos, fun _ => trivial⟩, rfl⟩
      | .other, _, _ => ⟨.ret (), trivial, rfl⟩) fun _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩)
  have := h _ _ _ _ single (fun _ => looks) single_ok fun _ => ⟨fit _ _ rfl, fit _ _ rfl, fun
    | .other, _, _, _ => trivial
    | .hash, _, _, h => absurd rfl h⟩
  linarith [picks_ge]
theorem picks_holds : Picks := by
  refine ⟨reader_meets _ _, link_lt, picks_fails (by norm_num), fun p hp => ?_⟩
  have := HashChain.counted.2 _ _ _ oracle hashed p (sizes 0) 0 1 1 (1 / 64) hp (by norm_num [sizes]) (by norm_num) fun _ _ => le_rfl
  simpa [sizes] using this
theorem needsClosed : NeedsClosed := picks_fails closed_lt'

/-! ## A closed part that names a head -/
def named : HashChain.Game Unit (Option Val) Val Val :=
  ⟨.pure (), id, fun _ x => x.map fun _ => 0, fun _ x => x.elim ∅ fun y => {y},
    fun _ D x => ∃ y y', x = some y ∧ Rare y' ∧ D = {(none, y), (some y, y')}⟩
theorem named_ok : named.Ok (sizes 1) where
  spread := share_one
  few _ x := by cases x <;> simp [named, sizes]
  parts _ x _ h := by cases x <;> cases h; exact one_pos
  last := by rintro _ _ _ ⟨y, y', rfl, -, rfl⟩; exact ⟨⟨y', by simp⟩, rfl⟩
  one := by rintro _ _ _ ⟨y, y', rfl, -, rfl⟩; simp [named]
  rest := by rintro _ _ _ ⟨y, y', rfl, -, rfl⟩; simp [named, sizes, filter_insert, filter_singleton]
  linked := by rintro _ _ _ ⟨y, y', rfl, -, rfl⟩; simp [named]
  rare _ D x _ _ _ hx _ := rare_le fun y => by
    rintro ⟨D', hD, u, u', rfl, hu, rfl⟩
    rcases (@mem_insert _ (_) _ _ _).1 (hD (mem_insert_of_mem (mem_singleton_self _))) with e | e
    · exact (Prod.mk.inj e).2 ▸ hu
    · exact absurd e (hx u')
/-- The relay passes hash on as an ask at none, and at a message it looks at none and at the named point. -/
def looksTwice : Relay (Call.Reply (X := Option Val)) fun _ : Probe (Option Val) => Val :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .hash, _ => .ask (.inl (.ask none)) fun r => .ret (r, ())
    | .other, _ => .ret ((), ())
    | .name x, _ => .ask (.inl (.look none)) fun _ => .ask (.inl (.look x)) fun _ => .ret ((), ())⟩
theorem follows_ge : 1 / 64 ≤ HashChain.chance named fun _ => (fun _ => ()) <$> looksTwice.run (follows.shadow ()) := by
  rw [follows, chance_alike _ _ (reader_alike _ _), Relay.run_eq]
  refine le_trans (ENNReal.toReal_ofReal (by norm_num)).ge (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  change _ ≤ ((PMF.pure ()).bind fun _ => lazy (V := fun _ => Val) _ (.ask none fun y => .ask none fun u =>
    .ask (some y) fun y' => .ret (decide (named.Wins ()
      (HashChain.Count.noted (.look (some y)) y' (HashChain.Count.noted (.look none) u ∅))))) fun _ => none) true
  rw [PMF.pure_bind, lazy_ask_none _ rfl, PMF.bind_apply, ← one_mul (ENNReal.ofReal _), ← PMF.tsum_coe (unif Val),
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  rw [lazy_ask_some (V := fun _ : Option Val => Val) (v := y) _ (by simp), lazy_ask_none _ (by simp)]
  exact fresh_ge _ fun y' e => win_one (.inr ⟨_, by simp [HashChain.Count.noted, Probe.point, subset_iff], some y, y, y', rfl, e, rfl⟩)
theorem follows_holds : Follows := by
  refine ⟨reader_meets _ _, closed_lt, fun e he h => ?_⟩
  have fit (a c : Probe (Option Val) → Bool) (n) (ha : a (.ask none))
      (hn : ∀ y, (c (.look none)).toNat ≤ n ∧ (c (.look (some y))).toNat ≤ n - (c (.look none)).toNat) :
      looksTwice.Fits oracle a c (follows.shadow ()) 1 n :=
    (Alike.fits (reader_alike _ _)).2 (fits_of_own _ (fun
      | .hash, _, _ => ⟨.ask (.inl (.ask none)) .ret, ⟨ha, one_pos, fun _ => trivial⟩, rfl⟩
      | .other, _, _ => ⟨.ret (), trivial, rfl⟩) fun y _ => ⟨(hn y).1, fun _ => ⟨(hn y).2, fun _ => trivial⟩⟩)
  have := h _ _ _ _ named (fun _ => looksTwice) named_ok (fun _ x hx => by cases x; exacts [rfl, nomatch hx]) fun _ =>
    ⟨fit _ _ 2 rfl fun _ => ⟨one_le_two, le_rfl⟩, fit _ _ 1 rfl fun _ => ⟨Nat.zero_le _, le_rfl⟩, fun
      | .other, _, _, _ => trivial
      | .hash, _, _, h => absurd rfl h⟩
  linarith [follows_ge]
theorem witnesses : Picks ∧ NeedsClosed ∧ Follows := ⟨picks_holds, needsClosed, follows_holds⟩
end Quantum.ChainWit
