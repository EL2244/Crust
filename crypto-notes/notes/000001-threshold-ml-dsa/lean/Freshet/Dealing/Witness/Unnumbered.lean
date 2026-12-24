import Freshet.Dealing.Witness.Coordinator.Base
import Freshet.Dealing.Proof.Unnumbered
import Freshet.Dealing.Proof.ShowingLeaves
/-! # Freshet, tables that name no session: figures and controls

Claims on the game of `Dealing.Statement.Unnumbered`.

* `UnnumberedAttempts`: both forms of the joined bound in figures, for `2^30` views under one list of parties.
* `OneInput`, a control: only the digest `pd` keeps the tables of two sessions apart in this game. In the preparation's game the
  numbers of keys do so too.
* `OneSession`: with one session, a forger that makes the moves of the preparation's game alone meets that game. So the game can be
  won, and honest votes lead to a finalization that passes (`UnnumberedRuns`).

`Dealing.Witness.UnnumberedTwice` runs two sessions in this game. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-! ## The claims -/
/-- **The bounds in figures**, for the committees and sessions of `JoinedAttempts`, at the reduction `toBase` around `toNumbered`. The
forger's calls and `f + 1` calls for each other move add up to at most `2^128`. The new term is at most `2^-256`. -/
def UnnumberedAttempts : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K A : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → K * (rowOf ((N - 1) / 3)).L = 1024 → 1 ≤ A → A ≤ 256 → U ≤ A * 2 ^ 20 →
  let G := committee N C U K pre start first
  ∀ (𝒜 : Showing.Adversary G) (qh qm : ℕ) (εM εS : ℝ), (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → qh + G.D * qm ≤ 2 ^ 128 → qm ≤ 2 ^ 64 →
  let 𝔅 := Showing.toBase (Unnumbered.toNumbered 𝒜)
  (∀ o₀, Solvers (rowOf G.f).widths o₀ 𝔅 εM εS →
    Unnumbered.chance 𝒜 Ending.Forged ≤ forged 𝔅 + 1.01 * A * 2 ^ 30 * (εM + εS) + 1.02 / 2 ^ 78 + 1 / 2 ^ 256) ∧
  (LateSolvers (rowOf G.f).widths 𝔅 εM εS → Unnumbered.chance 𝒜 Ending.Forged ≤
    forged 𝔅 + 1.004 * A * K * 2 ^ 20 * εM + 1.01 * A * 2 ^ 30 * εS + 1.02 / 2 ^ 78 + 1 / 2 ^ 256)

/-- A process that echoed the plan `π` and holds the vector 0 for each key, and the state in which all processes are such. -/
def readyProc {G : Setting} (π : Plan G) : Process G := { Process.empty with plan := some π, keys := fun _ => some 0 }
def ready {G : Setting} (π : Plan G) : State G := { State.empty with proc := fun _ _ => readyProc π }
/-- **Only `pd` parts the tables of two sessions.** Let the oracle for the digest of plans and keys give one value `d` at all inputs.
Then, from one state, all parties of all sessions accept a table that passes the test, and form one `tab`. In the preparation's
game two sessions hash different entries as soon as one table has an entry. -/
def OneInput : Prop := ∀ G : Setting,
  (∀ (π : Plan G) (entries : Unnumbered.Entries G) (extra : Bytes) (g : Oracles G) (d : Dig), π.Entries entries →
    (∀ κ π t, g (.tab κ π t) = d) → ∃ tab : Dig, ∀ κ l, fixed g (Unnumbered.table (ready π) κ l entries extra) =
      .pure (some (), (ready π).put κ l { readyProc π with table := some (tab, entries) })) ∧
  ∀ (κ κ' : Fin G.U) (e e' : Unnumbered.Entries G) (v : Fin G.V), κ ≠ κ' → (e v).isSome → G.ents κ e ≠ G.ents κ' e'

/-- A forger of the preparation's game, which asks for no leaves. -/
def noLeaves {G : Setting} (𝒜 : Adversary G) : Showing.Adversary G := fun i => (𝒜 i).via fun x => call (Showing.Move.base x)
/-- **With one session the numbers change nothing.** -/
def OneSession : Prop := ∀ G : Setting, G.U ≤ 1 → ∀ (𝒜 : Adversary G) (E : Ending G → Prop),
  Unnumbered.chance (noLeaves 𝒜) E = chance 𝒜 E
/-- **The game can be won, and it runs to a finalization.** In `known`, whose key lots are 0, a forger wins for sure within the stated
counts. In `zero`, whose nonce lots are 0 too, the coordinator's output passes the verifier's tests for sure, with the finalize
votes of all 17 honest parties behind it. -/
def UnnumberedRuns : Prop :=
  (∃ 𝒜 : Showing.Adversary Coordinator.known, (∀ i, (𝒜 i).Calls Showing.Move.isHash 14) ∧
    (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) 825) ∧ Unnumbered.chance 𝒜 Ending.Forged = 1) ∧
  ∃ κ π entries v M who bad, Unnumbered.chance (G := Coordinator.zero) (noLeaves (Coordinator.coordinator κ π entries v M who bad))
    (fun e => e.ok ∧ #(e.s.finalizers e.a e.F.pk e.F.M) = 17) = 1

/-! ## Proofs -/
theorem unnumbered_attempts (h1 : ShowingAttempts) (h2 : LateAttempts) : UnnumberedAttempts := by
  intro N C U K A pre start first h4 hN hC hV hA1 hA hU G 𝒜 qh qm εM εS c1 c2 hh hm 𝔅
  obtain ⟨r, d1, d2⟩ := Unnumbered.reduces G 𝒜 qh qm c1 c2
  have r := r Ending.Forged
  have small : ((qh + qm : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 256 := by
    have : qm ≤ G.D * qm := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have : ((qh + qm : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : qh + qm ≤ 2 ^ 128)
    calc _ ≤ ((2 : ℝ) ^ 128) ^ 2 / 2 ^ 512 := by gcongr
      _ = _ := by norm_num
  refine ⟨fun o₀ hs => ?_, fun hs => ?_⟩
  · have := h1 N C U K A pre start first h4 hN hC hV hA1 hA hU o₀ _ _ qm εM εS d1 d2 hh hm hs
    linarith
  · have := ((h2 N C U K A pre start first h4 hN hC hV hA1 hA hU).2 _ qm εM εS hh hm).2 _ d1 d2 hs
    linarith

theorem one_input : OneInput := by
  refine fun G => ⟨fun π entries extra g d he hd => ⟨g (.g (.table (List.ofFn d ++ extra) (Unnumbered.ents entries))),
    fun κ l => ?_⟩, fun κ κ' e e' v hne hv h => ?_⟩
  · have hp : ((ready π).proc κ l).plan = some π := rfl
    simp only [Unnumbered.table, hp]
    rw [if_pos ⟨⟨rfl, Coordinator.quorum_of fun _ _ => rfl⟩, fun _ => Option.some_ne_none _, rfl, he⟩, ← hd κ π fun _ => 0]
    rfl
  · have hL : 0 < G.L := Nat.pos_of_mul_pos_left (a := G.K) v.pos
    have hk : v.val / G.L < G.K := (Nat.div_lt_iff_lt_mul hL).2 v.isLt
    have key : ∀ (s : Fin G.U) x j n, G.ents s x j n ≠ none → j / G.K = s.val := fun s x j n hx => by
      unfold Setting.ents at hx
      split_ifs at hx with hh
      · have h3 : j - G.offset s < G.K := by
          by_contra q
          have : G.K * G.L ≤ (j - G.offset s) * G.L := Nat.mul_le_mul_right _ (not_lt.1 q)
          have := hh.2
          simp only [Setting.V] at this; omega
        have h1 := hh.1
        unfold Setting.offset at h1 h3
        exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul]; omega)
      · exact absurd rfl hx
    have e1 : (G.offset κ + v.val / G.L - G.offset κ) * G.L + v.val % G.L = v.val := by
      rw [Nat.add_sub_cancel_left]; exact Nat.div_add_mod' _ _
    have some : G.ents κ e (G.offset κ + v.val / G.L) ⟨v.val % G.L, Nat.mod_lt _ hL⟩ ≠ none := by
      unfold Setting.ents
      rw [dif_pos ⟨Nat.le_add_right _ _, by rw [e1]; exact v.isLt⟩]
      simp only [e1]
      exact Option.isSome_iff_ne_none.1 (by rw [Option.isSome_map]; exact hv)
    exact hne (Fin.ext ((key κ e _ _ some).symm.trans (key κ' e' _ _ (h ▸ some))))

theorem one_session : OneSession := by
  intro G hU 𝒜 E
  have hh : ∀ a sk (x : Move G) s, Unnumbered.host a sk (.base x) s = Showing.up ((host a x s).via (below sk)) := by
    intro a sk x s
    rcases x with _ | _ | ⟨κ, l, y⟩ | _ <;> try rfl
    cases y with
    | table entries extra =>
      refine Eq.trans ?_ (Unnumbered.host_ask a sk s κ l (.table entries extra)).symm
      have e : Unnumbered.ents entries = G.ents κ entries := by
        rw [← Unnumbered.shift_ents, show κ.val = 0 by have := κ.isLt; omega]
        funext j; simp [Unnumbered.shift]
      by_cases hl : l ∈ G.C
      · rw [if_pos hl]; exact if_pos hl
      · rw [if_neg hl]; refine (if_neg hl).trans (congrArg _ ?_)
        simp only [Unnumbered.table, act]
        rw [e]; rfl
    | _ => rfl
  have eg : Unnumbered.game (noLeaves 𝒜) = Showing.up (game 𝒜) := by
    simp only [Unnumbered.game, game, play, noLeaves, serve_via, serve_call, hh, Showing.up, via_bind, via_sample, via_pure,
      via_serve]
  have e : (fun _ => none : Showing.RTab G) = Showing.tab (fun _ => none) (fun _ => none) fun _ => none :=
    funext fun z => by cases z <;> rfl
  rw [Unnumbered.chance, chance, eg, Showing.lazy_true, Showing.lazy_true, e, Showing.val, Showing.val, mean_lawWith_map,
    mean_lawWith_map, Showing.law_up, mean_map]

theorem unnumbered_runs (h1 : Coordinator.KnownKeyWins) (h2 : Coordinator.FinalizationPasses) : UnnumberedRuns := by
  obtain ⟨-, -, -, -, κ, π, k, M, who, bad, c1, c2, hw, -⟩ := h1
  obtain ⟨-, κ', π', entries, v, M', who', bad', hp⟩ := h2
  refine ⟨⟨noLeaves _, fun i => ?_, fun i => ?_, (one_session _ le_rfl _ _).trans hw⟩,
    κ', π', entries, v, M', who', bad', (one_session _ le_rfl _ _).trans hp⟩
  · exact Prog.Calls.via (k := 1) (fun x => by rw [Nat.one_mul]; exact Prog.Calls.call _) (c1 i)
  · exact Prog.Calls.via (k := 1) (fun x => by rw [Nat.one_mul]; exact Prog.Calls.call _) (c2 i)
end Freshet.Dealing.Witness
