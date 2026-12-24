import SeedEngine.Specified.Witness.JoinControls
import SeedEngine.Specified.Proof.JoinClosed
/-! # A control on the price of calls of `F` as an oracle -/
noncomputable section
namespace SeedEngine.Specified.Witness.Joining
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves idealWith)
open Setup.Proof Setup.Proof.Stored
open Setup.Proof.Feed (value)
open Setup.Witness.Serving (Direct direct)
open Proof.Join
open GyreHelped.Links (Key)
open scoped ENNReal

/-- The step in `WholeOracle` on the ideal step of the set-up, where a call of `F` costs `c` over the number of keys. -/
def OverStep (c : ℝ) : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (M C z), Premises S X M C z → Within E C → ∀ (I : Intake E) (B : Type) (RB : B → Type)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Caller S P B RB Prop) (N p m) (n : ℕ),
  (∀ F, Counted (A.at F) N p m) → A.Calls Sum.isRight n →
  overF S P (fun F => (idealWith opens Z).Pr (above T X I F (A.at F))) ≤
    overF S P (fun F => goal T X I F opens Z C M (A.at F)) + price Y X z N p m + c * n / Fintype.card S.Key

/-- It holds at the price of one. -/
theorem overStep_one : OverStep 1 := fun _ _ _ _ _ T X _ _ _ h hC I _ _ opens Z _ _ _ _ _ hN hn => by
  rw [one_mul]; exact over_step T X I opens Z Proof.realizesUnkeyed h hC hN hn

/-- The label that holder 1 reads. -/
abbrev label : (streaming PUnit).short.Label := .inr (.inl G.plus, ())
/-- The messages that let holder 1 store. -/
abbrev entering : List (Direct (setup PUnit)) := enter 0 0 fun _ _ y => Classical.choice ((setup PUnit).out' y)
/-- After the admission the environment calls `F` under the one key, and holder 1 reads the stream of a hidden seed. The event is that both agree. -/
def guessing : Caller (streaming PUnit) (setup PUnit) (Direct (setup PUnit)) (fun _ => Unit) Prop :=
  .ask (.inr (0, (), label)) fun w => (admitting entering (1 : Fin 4) (1 : Fin 4) (foretell (1 : Fin 4) (.inl G.plus) () w.2)).via
    fun c => .ask (.inl c) .ret

theorem guessing_at (F) : guessing.at F = admitting entering (1 : Fin 4) (1 : Fin 4) (foretell (1 : Fin 4) (.inl G.plus) () (F 0 () label).2) :=
  (via_via ..).trans (via_self _)

theorem value_one {E : Setting} [E.Chosen] {K : E.Keying} {P : Setup.Setting} (T : Serves E K P) (one : ∀ κ κ' : K.Key, κ = κ') {F u}
    {s : P.Func} {i m τ n v U x} (ke : s.kept m = some (⟨T.same i, τ, n⟩, v)) (κ) :
    value T F (seen u s) i m (.inr (.inl U, x)) = F n κ (.inr (.inl U, x)) := by
  simp only [value, Setting.Keying.keyOf, seen, ke, Option.map_some, Option.elim]
  rw [one κ]

theorem goal_eq {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X I F) {B : Type}
    {RB : B → Type} (opens) (Z : P.Simulator B RB) (C M A) : goal T X I F opens Z C M A =
      (ideal X I C (Classical.arbitrary _) M (beneathOf T F opens Z (gatedWith (gate T) A)) True).toReal := rfl

theorem gate_plus : gate (RB := fun _ : Direct (setup PUnit) => Unit) (serving PUnit) (.inr (.stream (1 : Fin 4) (.inl G.plus) ()))
    (once (1 : Fin 4) (1 : Fin 4) 0) = .ask (.inr (.stream (1 : Fin 4) (1 : Fin 4) (.inl G.plus) ())) fun r =>
      .ret (some r, once (1 : Fin 4) (1 : Fin 4) 0) :=
  gate_stream _ (by simp [Feed.admitted]) (notMem_singleton.2 (by decide))

theorem guessing_real (F) : 1 ≤ (idealWith Sum.getLeft? (Setup.Witness.Serving.passes _)).Pr (above (serving PUnit) X I F (guessing.at F)) := by
  rw [guessing_at, Env.Pr, ← mean_ind_true]
  refine ((congrArg ENNReal.toReal ((mean_aboveOf _ X I F _ _ ind (gatedWith (gate _) _)).trans ?_)).trans ENNReal.toReal_one).ge
  refine (mean_pure ..).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ 1))
  exact (admitting_left X I ind (fun _ _ => rfl) (fun _ _ _ => rfl) _ u (entered ..) trivial _).trans ((foretell_left X I _ _ gate_plus ..).trans
    (ind_pos (congrArg Prod.snd (value_one (serving PUnit) (fun _ _ => rfl) (entered ..) ()))))

theorem guessing_rare (F F₀ : _) (c : Key) : mean (ideal X I {G.plus} F₀ M (beneathOf (serving PUnit) F Sum.getLeft?
    (Setup.Witness.Serving.passes _) (gatedWith (gate (serving PUnit)) (admitting entering (1 : Fin 4) (1 : Fin 4)
      (foretell (1 : Fin 4) (.inl G.plus) () c))))) ind ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hid : (.inl G.plus : G.KeyName) ∈ hiddenKeys {G.plus} := by simp [hiddenKeys]
  refine (ideal_le _ X I _ _ _ _ ind _ F₀ M (fun g => ind ((g label).2 = c)) fun τ g u s _ y => ?_).trans_eq ?_
  · exact admitting_ideal (T := serving PUnit) _ ind _ (fun _ _ => rfl) (fun _ _ _ => rfl) u (entered ..) trivial _
      (fun s y => (foretell_ideal _ X I _ _ gate_plus hid ..).le) y
  · rw [← card_key]
    exact streams_point (K := (streaming PUnit).long) label Prod.snd (read_even _ _ (Equiv.prodPUnit Key).symm) _

theorem guessing_ideal (F) :
    goal (serving PUnit) X I F Sum.getLeft? (Setup.Witness.Serving.passes _) {G.plus} M (guessing.at F) ≤ (2 ^ 256)⁻¹ := by
  rw [guessing_at, goal_eq, ← mean_ind_true]
  refine (ENNReal.toReal_mono (by simp) (guessing_rare F _ _)).trans_eq ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- **Control: calls of `F` must be paid for.** The step fails at the price of zero. With one key only, a call of `F` foretells a stream of a hidden
seed, which is uniform in the ideal world. -/
theorem needs_calls : ¬ OverStep 0 := fun h => by
  have a := h G Y _ _ (serving PUnit) X M {G.plus} z (premises (mem_singleton_self _)) (fun U hU => mem_singleton.1 hU ▸ Subset.rfl) I _ _
    Sum.getLeft? (Setup.Witness.Serving.passes _) guessing ⟨0, 1, 1, 0, 1⟩ 0 1 1 (fun F => by
      rw [guessing_at]
      exact counted_admitting ⟨⟨⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
        ⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => Nat.zero_le _⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩)
    ⟨le_rfl, fun _ => Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun _ => calls_ask (k := id) _ le_rfl) (.none ..)⟩
  have b := overF_mono guessing_real
  have c := overF_mono guessing_ideal
  rw [overF_const] at b c
  have d := price_lt
  have e : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 128 + (2 ^ 256)⁻¹ < 1 := by norm_num
  rw [zero_mul, zero_div] at a
  linarith

end SeedEngine.Specified.Witness.Joining
