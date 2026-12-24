import MoulinCores.Witness.Engine.Signs.Claims
import MoulinCores.Witness.Engine.Signs.Second
import MoulinCores.Witness.Engine.Signs.KeysJoin
import MoulinCores.Witness.Engine.Signs.Staged
import MoulinCores.Witness.Engine.Signs.Chooses
import MoulinCores.Witness.Engine.Signs.Batch
import MoulinCores.Witness.Engine.Signs.Point
import MoulinCores.Witness.Engine.Signs.Rows
import MoulinCores.Witness.Engine.Signs.FirstAfter
import MoulinCores.Witness.Engine.Signs.FirstJoin
import MoulinCores.Witness.Engine.Signs.FirstKeysAfter
import MoulinCores.Witness.Engine.Signs.FirstKeysJoin
import MoulinCores.Witness.Engine.Signs.Provided
import MoulinCores.Witness.Engine.Signs.Guess

/-! # Serac on the engine as specified: honest runs sign

**Limits.** In the four games `H` and the key are random, so a guess also signs (`Signs/Guess` runs one in the game of `InSecond` only). `Signs/Each` states the
runs for each `H` and each key that fit.
On the rows the runs sign on instances with constant hashes of the set-up, 31 runs, streams that repeat across batches and a toy KEM. By reading, the bounds are
void there, so no instance has both a run that signs and small terms of solvers or finders. Batches hold one item, though the frames allow 128. The calls of the
coordinators are not counted. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset SeedEngine Bytewise MoulinCores.Witness Run.Witness
open SeedEngine.Specified (Dealing)
open SeedEngine.Setup.Setting (Hedging)

theorem inSecond : InSecond := inSecond_of (signs_of staged chooses parts point)
theorem inFirst : InFirst := inFirst_of (First.signs_of staged chooses parts point First.signsAt)
theorem inFirstKeyed : InFirstKeyed := inFirstKeyed_of (FirstKeys.signs_of staged chooses parts point FirstKeys.signsAt)
theorem inSecondKeyed : InSecondKeyed := inSecondKeyed_of (Keys.signs_of staged chooses parts point)

/-- **On the row 17 of 25 beside 8 honest runs sign,** on the engine as specified and on keys, on rules and a supply that meet the premises of `OnSpecified` and
`ErrorsAtSize` on them, and at the caps of the bounds. A dealer exists, and so does a KEM whose bound `loss` is under 1. The bound is void on this supply. -/
theorem row_second : Bytewise.second.most = 128 ∧ Bytewise.second.rings.Ok (bits 252) ∧ ∀ C', ∃ (K : Bytewise.second.Supply ∅ C') (X : Bytewise.second.Rules ∅ C')
    (write wrap back a₀ τ run : _), Met K X sizes (2 ^ 127) (2 ^ 113) ∧ Sparse wrap ∧ Nonempty (Dealing K.setup) ∧
    (∃ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1) ∧ (∃ L : Run.Keyed.Later K, L.Ok (1 / 2 ^ 261)) ∧ ∀ c lead g msg o,
      (Possible K X τ run fun B RB pre => second signed chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (K.ports B RB) fun _ =>
        withMessage msg (coordinator K X c write wrap lead back a₀ pre run g msg)) ∧
      ∀ L : Run.Keyed.Later K, Possible K X τ run fun _ _ pre => secondKeyed signed chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o L fun _ =>
        withMessage msg (Keys.coordinator c K X write wrap lead back a₀ pre run g msg) := by
  obtain ⟨most, bare, rings, all⟩ := second_fits
  refine ⟨most, rings, fun C' => ?_⟩
  obtain ⟨K, X, write, wrap, back, a₀, τ, run, met, sparse, fit, deal, kem, late, -⟩ := all C'
  have fit (c lead) := fit c lead ⟨2 ^ 67, 2 ^ 65⟩ Nat.one_le_two_pow le_rfl Nat.one_le_two_pow le_rfl
  exact ⟨K, X, write, wrap, back, a₀, τ, run, met, sparse, deal, kem, late, fun c lead g msg o =>
    ⟨inSecond _ _ C' K X c write wrap lead back _ _ _ a₀ τ run _ g msg o (fit c lead) bare rings,
      fun L => inSecondKeyed _ _ C' K X L c write wrap lead back _ _ _ a₀ τ run _ g msg o (fit c lead) bare rings (by norm_num : 1 < 25)⟩⟩
/-- **On the row 13 of 25 beside 12 honest runs sign,** in the same way, with tags and all holders as the panel. -/
theorem row_first : Bytewise.first.most = 128 ∧ Wire.First.Ok Bytewise.first.rings (fun _ => univ) (bits 252) ∧ ∀ C', ∃ (K : Bytewise.first.Supply ∅ C')
    (X : Bytewise.first.Rules ∅ C') (write wrap back a₀ τ run χ : _), Met K X sizes (2 ^ 127) (2 ^ 113) ∧ Run.First.Tagged (fun _ => univ) X sizes.k ∧ Sparse wrap ∧
    Nonempty (Dealing K.setup) ∧ (∃ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1) ∧ (∃ L : Run.First.Keyed.Later K, (unif _).map L.cut = unif L.Key) ∧
    ∀ c lead g msg o, Gives χ o →
      (Possible K X τ run fun B RB pre => first (fun _ => univ) signed Tagged.chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (Run.First.Supplied.ports K B RB) fun _ =>
        withMessage msg (First.coordinator (fun _ => univ) c K X write wrap lead back χ a₀ pre run g msg)) ∧
      ∀ L : Run.First.Keyed.Later K, Possible K X τ run fun _ _ pre => firstKeyed (fun _ => univ) signed Tagged.chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o L fun _ =>
        withMessage msg (FirstKeys.coordinator (fun _ => univ) c K X write wrap lead back χ a₀ pre run g msg) := by
  obtain ⟨most, tags, panel, rings, ⟨χ, zero⟩, all⟩ := first_fits
  refine ⟨most, rings, fun C' => ?_⟩
  obtain ⟨K, X, write, wrap, back, a₀, τ, run, met, sparse, fit, deal, kem, -, L, -, even⟩ := all C'
  have fit (c lead) := fit c lead ⟨2 ^ 67, 2 ^ 65⟩ Nat.one_le_two_pow le_rfl Nat.one_le_two_pow le_rfl
  have tg : Run.First.Tagged (fun _ => univ) X sizes.k := ⟨met.joined, tags, panel⟩
  exact ⟨K, X, write, wrap, back, a₀, τ, run, χ, met, tg, sparse, deal, kem, ⟨L, even⟩, fun c lead g msg o ho =>
    ⟨inFirst _ _ _ C' K X c write wrap lead back _ _ _ a₀ τ run _ χ g msg o (fit c lead) tg rings zero ho,
      fun L => inFirstKeyed _ _ _ C' K X L c write wrap lead back _ _ _ a₀ τ run _ χ g msg o (fit c lead) tg rings zero ho (by norm_num : 1 < 25)⟩⟩

/-- **One provision serves all corrupt sets, and honest runs sign on it.** On the row 17 of 25 beside 8 one deployment and one provision meet the premises of
`ProvidedSecond` and `ProvidedKeys` on deployment, provision and keys, and with no corrupt party honest runs sign in both games. Own lists are sent back here,
the bounds are void on this provision, and the runs are not shown to keep to the counts of the two claims. -/
theorem provided_second : ∃ (D : Bytewise.second.Deployment) (V : Bytewise.second.Provision), Pulled.Ready D V (2 ^ 127) (2 ^ 113) ∧
    (∃ L : V.Second, L.Ok (1 / 2 ^ 261)) ∧ ∀ C', let K := V.supply ∅ C' ∅; let X := D.rules ∅ C'
      (∃ (W : K.setup.Wiring) (E : Hedging W), loss K E < 1) ∧ ∃ write wrap back a₀ τ run, ∀ c lead g msg o,
      (Possible K X τ run fun B RB pre => second signed chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (K.ports B RB) fun _ =>
        withMessage msg (coordinator K X c write wrap lead back a₀ pre run g msg)) ∧
      ∀ L : V.Second, Possible K X τ run fun _ _ pre => secondKeyed signed chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (L.at ∅ C' ∅) fun _ =>
        withMessage msg (Keys.coordinator c K X write wrap lead back a₀ pre run g msg) := by
  obtain ⟨serve, -, rings, all⟩ := Pulled.second_provided
  obtain ⟨D, V, ready, late, -, all⟩ := serving serve wide_second (by norm_num : 0 < 128) (.refl _) all
  refine ⟨D, V, ready, late, fun C' => ⟨(all C').1, ?_⟩⟩
  obtain ⟨write, wrap, back, a₀, τ, run, fit⟩ := (all C').2
  exact ⟨write, wrap, back, a₀, τ, run, fun c lead g msg o => ⟨inSecond _ _ C' _ _ c write wrap lead back _ _ _ a₀ τ run _ g msg o (fit c lead) rfl rings,
    fun L => inSecondKeyed _ _ C' _ _ _ c write wrap lead back _ _ _ a₀ τ run _ g msg o (fit c lead) rfl rings (by norm_num : 1 < 25)⟩⟩
/-- The same holds on the row 13 of 25 beside 12 for `First.Provided` and `First.ProvidedKeys`. -/
theorem provided_first : ∃ (D : Bytewise.first.Deployment) (V : Bytewise.first.Provision), Pulled.Ready D V (2 ^ 127) (2 ^ 113) ∧
    (∃ L : V.First, L.toLayer.Ok) ∧ ∀ C', let K := V.supply ∅ C' ∅; let X := D.rules ∅ C'
      (∃ (W : K.setup.Wiring) (E : Hedging W), loss K E < 1) ∧ ∃ write wrap back a₀ τ run χ, ∀ c lead g msg o, Gives χ o →
      (Possible K X τ run fun B RB pre => first (fun _ => univ) signed Tagged.chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (Run.First.Supplied.ports K B RB) fun _ =>
        withMessage msg (First.coordinator (fun _ => univ) c K X write wrap lead back χ a₀ pre run g msg)) ∧
      ∀ L : V.First, Possible K X τ run fun _ _ pre => firstKeyed (fun _ => univ) signed Tagged.chains.draw ⟨2 ^ 67, 2 ^ 65⟩ o (L.at ∅ C' ∅) fun _ =>
        withMessage msg (FirstKeys.coordinator (fun _ => univ) c K X write wrap lead back χ a₀ pre run g msg) := by
  obtain ⟨serve, -, tags, panel, rings, all⟩ := Pulled.first_provided
  obtain ⟨D, V, ready, -, late, all⟩ := serving serve wide_first (by norm_num : 0 < 128) (.refl _) all
  refine ⟨D, V, ready, late, fun C' => ⟨(all C').1, ?_⟩⟩
  obtain ⟨write, wrap, back, a₀, τ, run, fit⟩ := (all C').2
  exact ⟨write, wrap, back, a₀, τ, run, (0, 0), fun c lead g msg o ho =>
    ⟨inFirst _ _ _ C' _ _ c write wrap lead back _ _ _ a₀ τ run _ _ g msg o (fit c lead) ⟨(fit c lead).joined, tags, panel⟩ rings ⟨rfl, rfl⟩ ho,
      fun L => inFirstKeyed _ _ _ C' _ _ _ c write wrap lead back _ _ _ a₀ τ run _ _ g msg o (fit c lead) ⟨(fit c lead).joined, tags, panel⟩ rings ⟨rfl, rfl⟩ ho
        (by norm_num : 1 < 25)⟩⟩

end MoulinCores.Run.Signs
