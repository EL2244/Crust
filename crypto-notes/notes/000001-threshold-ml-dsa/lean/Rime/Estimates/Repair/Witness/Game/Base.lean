import Rime.Estimates.Repair.Proof.Game.Near
import Rime.Estimates.Repair.Witness.Game.Spec
import Rime.Estimates.Repair.Witness.Live.Join
import Rime.Estimates.Witness.Live.RowGood
import Rime.Estimates.Witness.Stock.Rows
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Toy Goes onGame fine forged b_one wide_one hide_zero p0 fixed_lower)
open Rime.Model (Until)
open Rime.Estimates.Live (rowW Good row row_mem row_hinted row_good row_coins stock_sizes stock_good stock_coins sess0 sess_support wins_by vk0)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
theorem fixed_until {Z β : Type} {V : Z → Type} {bad : (z : Z) → V z → Prop} {g : (z : Z) → V z} (n : ∀ z, ¬ bad z (g z))
    {p q : Prog Z V β} (h : Until bad p q) : fixed g p = fixed g q := by
  induction h with
  | ret a => rfl
  | draw q k k' _ ih => exact congrArg q.bind (funext ih)
  | ask z k k' _ ih => exact ih _ (n z)
variable {G : Setting} {T : Signer G}
theorem toy_clear (sess fips) (z : Ora T) : ¬ Zero z (toyTable T sess fips z) := by
  rcases z with x | _ | _ | _ <;> try exact id
  cases x <;> try exact id
  case pad p =>
    rintro ⟨k, -, e⟩
    simp only [toyTable, coinTable, toyH] at e
    split_ifs at e with c
    exacts [b_one (by decide) e, c (.inr e)]
  case dealDraw a x => cases x <;> first | exact id | exact (b_one (by decide) : (1 : Seed) ≠ 0)
  case image => exact fun ⟨_, e⟩ => wide_one e
  case box => exact fun ⟨w, e⟩ => by simpa [toyTable, coinTable, toyH] using e ⟨0, by omega⟩ (Nat.succ_pos 31)
variable [M : Caps] {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem goes_plain (hy : y.Fit) (wide : y.t < y.n) (c) {s l s'} (h : Goes (toyTable T sess fips) Repair.answer s l s') :
    Goes (onGame (toyTable T sess fips)) (game T c).host s l s' := by
  induction h with
  | nil s => exact .nil s
  | cons h _ ih =>
    rw [fixed_until (toy_clear sess fips) (alike (fun x c m rnd s e => by cases e; exact decide_eq_true rfl) hy.one wide _ _)] at h
    exact .cons ((congrArg PMF.support (fixed_lower _ _)).symm ▸ h) ih
omit M
variable {ρ : Row} (h : Good ρ) (hc : Live.Sign.Coins ρ) (hK : 0 < ρ.K) (ht : ρ.t ≤ 9)
include h hc hK ht
attribute [local irreducible] verdict check in
theorem runs_of {f : ℕ} (l : f < ρ.t) (hn : ρ.t + 1 ≤ ρ.n) : RunsAt ρ f := by
  obtain ⟨C, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := f) (by simp; omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  let y := rowToy ρ C i (rowF ρ fun _ => 0)
  let T := Masked.signer ρ (rowW ρ C i fun _ => 0)
  have hy : y.Fit := h.fit ..
  refine ⟨rowW ρ C i fun _ => 0, ⟨e, l, hi, toyScheme_binds⟩, toyKem_sound _ _ _ _, fun M c => ?_⟩
  have key (fips) := goes_key (y := y) (T := T) (sess := sess0) (fips := fips) hy fun j _ => passes h sess0 rfl j
  have sup (fips) := toyTable_support T sess0 fips (sess_support _)
  refine ⟨whole_on h hc hK ht (by omega) M fun _ _ go => plays_of (game T c) _ (sup _) (first_mem (y := y) c)
      (goes_plain (y := y) hy hn c ((key _).append go)),
    fun hM => moves_on h hc hK ht (by omega) hi (by omega) hn M hM fun _ _ go => ends_of (game T c) _ (sup _) (first_mem (y := y) c)
      (goes_plain (y := y) hy hn c ((key _).append go)), _, wins_by (game T c) _ (sup fun _ => 0) _ (first_mem (y := y) c)
      (goes_plain (y := y) hy hn c (key _)) (last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState (y := y) T) (p0 y) rfl
        (ev_last (y := y) (sess := sess0) T (masked_given ρ _) c))⟩
omit h hc hK ht
theorem differs : Differs := fun G T g seed gid q a ek z v => by
  have l : ((common a.i q).map a.seed).length ≤ G.width :=
    (List.length_map _).trans_le ((List.length_filter_le ..).trans ((List.length_filter_le ..).trans (Nat.le_add_left ..)))
  unfold Repair.give give
  rw [test, if_pos v]
  refine ⟨?_, _, rfl⟩
  change fixed g (test (hide _ (g (.h (.pad _))) ≠ _) >>= _ : Y T _).run = _
  rw [z, hide_zero _ l, test, if_neg (by simp)]; rfl
/-- Runs of the game with the specification's checks. -/
theorem witnessed : Witnessed :=
  ⟨fun z m => have hz : row.t = z.1 ∧ row.n = z.2.1 ∧ z.2.2 < row.t := by revert z; decide
    ⟨row, row_mem, hz.1, hz.2.1, row_hinted, runs_of row_good row_coins (by decide) (by decide) hz.2.2 (by decide)⟩,
  fun ρ m e _ l => have s := stock_sizes ρ m e
    runs_of (stock_good m e) (stock_coins ρ s.1) s.2.2.2.1 s.2.2.2.2.1 l s.2.2.2.2.2, differs⟩
end Rime.Estimates.Repair.Plain
