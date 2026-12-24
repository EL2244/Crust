import MoulinUnaided.Refused.QuantumWire.Statement
import MoulinUnaided.Proof.QuantumWire.Top
import MoulinUnaided.Proof.Joined.QuantumWire
import MoulinUnaided.Witness.QuantumWireWide
import MoulinUnaided.JoinedQuantumWire.Main
import MoulinUnaided.QuantumWire.Main
import MoulinUnaided.Refused.Joined.Proof
import Common.Threshold.Refused.Proof.BearingQuantumChannels
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.QuantumWire
open Classical Common Common.Hop Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_moves root extra)
variable {f : Functions} {Q : Caps} (C : Finset ℕ) {𝒜 : Forger f Q} {n q d h M : ℕ}
theorem onWire_ofBorn (real : Channels.Quantum.Realizes) : Refused.OnWire := fun f Q C 𝒜 n q d h M u => by
  have := (Channels.Quantum.forgeries_ofBorn real τ _ _ rounds (protocol Q) (suite f) (model Q) IdealSigner.Oracle.law C 4 n q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).2.1 𝒜 u.1
    ⟨fun w => (u.2.2 w).of_le fun x => by cases x <;> exact id, fun _ _ x _ _ => acts_step x⟩
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Near at this
  unfold Refused.Reaches Near Refused.forgery
  refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (by convert le_rfl))
  unfold Refused.wireForgery Refused.solved Refused.toHash Channels.Quantum.solved
  unfold Refused.leftOpen at r ⊢
  exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
theorem _root_.MoulinUnaided.QuantumWire.Refused.Reaches.mono {R R' : ℝ} (u : Refused.Reaches f Q C 𝒜 n q d h R) (l : R ≤ R') : Refused.Reaches f Q C 𝒜 n q d h R' :=
  le_trans u (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)
theorem to_muBorn (on : OnlineBorn) {α} (u : Inside f Q 𝒜 α n q d h M) : Refused.forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) ≤
    (IdealSigner.game Q.signer .mu).chance (caller f Q C 𝒜.shadow) + added Q q d h M := by
  have m := (signer C u.2.1 u.2.2.1 u.2.2.2).2.2
  have o := on Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) u.1
  change _ ≤ (IdealSigner.game Q.signer .message).chance (caller f Q C 𝒜.shadow) + _ at o
  unfold added
  linarith
set_option exponentiation.threshold 6000 in
theorem composes_ofBorn (on : OnlineBorn) (real : Channels.Quantum.Realizes) : Refused.OnWire ∧ Refused.Secure ∧ Refused.AtStock ∧ Refused.Figure := by
  have wire := onWire_ofBorn real
  refine ⟨wire, fun f Q C 𝒜 α n q d h M u => ?_, fun f Q C 𝒜 α n q d h M pre S N L u l l' => ?_, fun f Q C 𝒜 n q d h M z hn u => ?_⟩
  · have w := wire f Q C 𝒜 n q d h M u.2.2.1
    obtain ⟨a, b, -⟩ := signer C u.2.1 u.2.2.1 u.2.2.2
    exact ⟨w.mono C ((to_muBorn C on u).trans (add_le_add b le_rfl)), w.mono C ((to_muBorn C on u).trans (add_le_add a le_rfl))⟩
  · obtain ⟨hv, hs⟩ := passed C u.2.2.1
    refine (wire f Q C 𝒜 n q d h M u.2.2.1).mono C ((to_muBorn C on u).trans (add_le_add ?_ le_rfl))
    refine IdealSigner.bound_of _ u.2.1 _ _ _ hv hs (small_gains u.2.2.2 u.2.1.1) ((IdealSigner.to_forgery _ _ _ _ hv hs).trans ?_)
    rw [max_eq_right (show 0 ≤ (gains q d h M).search 1 _ _ from sq_nonneg _)]
    exact (add_le_add (IdealSigner.toStock_holds _ _ pre S N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
  · have a := added_le z
    have s := (sizes z).2
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_muBorn C on ⟨h1, range, u, by omega⟩
    have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
    have lin := Channels.Quantum.linear_holds τ rounds (suite f) n q d h 2 _
      (Refused.forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow)) (card 32) (card 64) (card 64) le_rfl (by norm_num) hn hd hq
      ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)) (wire f Q C 𝒜 n q d h M u)
    obtain ⟨x, y, -⟩ := signer C range u (by omega)
    have one : (IdealSigner.game Q.signer .mu).chance (caller f Q C 𝒜.shadow) ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    have f0 : 0 ≤ IdealSigner.toForgery Q.signer (caller f Q C 𝒜.shadow) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have s0 : 0 ≤ searched q d h M := sq_nonneg _
    have x' := IdealSigner.bound_figure (Z := IdealSigner.toForgery Q.signer (caller f Q C 𝒜.shadow) + 1 / 2 ^ 148) hr range.1 one
      (add_nonneg (add_nonneg f0 s0) (by positivity)) (by
        have : (1 / 2 ^ 227 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
        change _ + searched q d h M + _ ≤ _
        linarith) x
    have y' := IdealSigner.bound_figure hr range.1 one (IdealSigner.positive _ _) le_rfl y
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_moves root extra)
open MoulinUnaided.QuantumWire (added searched gains moves sim_quiet board_reads board_own board_facts small_gains)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Forger f Q Z C R n} {s q d h M : ℕ}
theorem onWire_ofBorn (real : Channels.Quantum.Realizes) (hB : Refused.OnBoard) : Refused.OnWire := fun f Q Z C R n 𝒜 s q d h M u => by
  have := (Channels.Quantum.forgeries_ofBorn real τ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) Oracle.law C 4 s q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)).2.1 𝒜 u.1
    ⟨fun w => (u.2.2 w).of_le fun x => by cases x <;> exact id, acts_joined⟩
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Near at this
  unfold Refused.Reaches Near
  refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (hB Q Z C R n _) le_rfl)) le_rfl))
  unfold Refused.wireForgery Refused.solved Refused.toHash Channels.Quantum.solved
  unfold Refused.leftOpen at r ⊢
  exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
theorem _root_.MoulinUnaided.Joined.QuantumWire.Refused.Reaches.mono {x y : ℝ} (u : Refused.Reaches 𝒜 s q d h x) (l : x ≤ y) : Refused.Reaches 𝒜 s q d h y :=
  le_trans u (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_moves root extra)
open MoulinUnaided.QuantumWire (added searched gains moves sim_quiet board_reads board_own board_facts small_gains)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Forger f Q Z C R n} {s q d h M : ℕ}
attribute [local irreducible] caller
theorem to_muBorn (on : Refused.ToSigner) {α} (u : Inside 𝒜 α s q d h M) {x : ℝ} (l : (IdealSigner.game Q.signer .mu).chance (caller 𝒜.shadow) ≤ x) :
    Refused.forgery Q n (inEngine 𝒜.shadow) ≤ Refused.total Q n (inEngine 𝒜.shadow) (x + added Q q d h M) := by
  have m := (signer u.2.2.1 u.2.2.2.1 u.2.2.2.2).2.2
  refine (on Q Z C R n _ u.1 u.2.1).trans (total_monoBorn ?_)
  rw [show reduction Q C (reduce Q n (inEngine 𝒜.shadow)) = caller 𝒜.shadow by unfold caller; rfl]
  unfold added
  linarith
theorem secure_ofBorn (on : Refused.ToSigner) (wire : Refused.OnWire) : Refused.Secure := fun f Q Z C R n 𝒜 α s q d h M u => by
  have w := wire f Q Z C R n 𝒜 s q d h M u.2.2.2.1
  obtain ⟨a, b, -⟩ := signer u.2.2.1 u.2.2.2.1 u.2.2.2.2
  exact ⟨w.mono (to_muBorn on u b), w.mono (to_muBorn on u a)⟩
theorem atStock_ofBorn (on : Refused.ToSigner) (wire : Refused.OnWire) : Refused.AtStock := fun f Q Z C R n 𝒜 α s q d h M pre S N L u l l' => by
  obtain ⟨hv, hs⟩ := passed u.2.2.2.1
  refine (wire f Q Z C R n 𝒜 s q d h M u.2.2.2.1).mono (to_muBorn on u ?_)
  refine IdealSigner.bound_of _ u.2.2.1 _ _ _ hv hs (small_gains u.2.2.2.2 u.2.2.1.1) ((IdealSigner.to_forgery _ _ _ _ hv hs).trans ?_)
  rw [max_eq_right (show 0 ≤ (gains q d h M).search 1 _ _ from sq_nonneg _)]
  exact (add_le_add (IdealSigner.toStock_holds _ _ pre S N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
theorem linear_ofBorn (wire : Refused.OnWire) (u : Counts 𝒜 s q d h M) (hn : s ≤ 2 ^ 128) (hd : d ≤ q) (hq : q + h ≤ 2 ^ 140) :
    Refused.wireForgery f 𝒜.shadow - Refused.solved 𝒜.shadow ≤ Refused.forgery Q n (inEngine 𝒜.shadow) + 1 / 2 ^ 87 := by
  have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  exact Channels.Quantum.linear_holds τ rounds (suite f) s q d h 2 _ _ (card 32) (card 64) (card 64)
    le_rfl (by norm_num) hn hd hq (chance_range _ _).1 (chance_range _ _).2 (wire f Q Z C R n 𝒜 s q d h M u)
theorem figure_ofBorn (on : Refused.ToSigner) (wire : Refused.OnWire) : Refused.Figure := fun f Q Z C R n 𝒜 s q d h M ok z hn u => by
  have a := MoulinUnaided.QuantumWire.added_le z
  obtain ⟨x, y⟩ := signer_figure z u
  obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
  have inside : Inside 𝒜 4096 s q d h M :=
    ⟨ok, h1, ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩, u, by omega⟩
  have lin := linear_ofBorn wire u hn hd hq
  exact ⟨lin.trans (add_le_add ((to_muBorn on inside x).trans (total_monoBorn (shift a))) le_rfl),
    lin.trans (add_le_add ((to_muBorn on inside y).trans (total_monoBorn (shift a))) le_rfl)⟩
end MoulinUnaided.Joined.QuantumWire
end

section
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Witness _root_.Quantum
open Common.Channels.Quantum.Witness (sweeping sweeps)
attribute [local irreducible] sweeping
theorem MoulinUnaided.unanswered_onWireBorn {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
    {Γ : Suite ρ} (M : Model P.onBoard) (level z) : (wired (Γ := Γ) M).bearing.unanswered level =
      (onLog (M.bearing.unanswered level) z).onWire (ora := fun x => call x) (src := Γ.keyed) := by
  funext x g
  refine Eq.trans ?_ (Common.via_self _).symm
  simp only [Model.unanswered, Model.forged, onLog, valid_eqBorn, new_eqBorn, answered_eq]
theorem MoulinUnaided.adv_unansweredBorn {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
    {Γ : Suite ρ} (M : Model P.onBoard) (E : Env O RO) (C level z) (A : Adversary (Real P Γ) (Forgery τ)) :
    (wired M).adv E C ((wired M).bearing.unanswered level) A = (wired M).adv E C (onLog (M.bearing.unanswered level) z).onWire A := by
  rw [unanswered_onWireBorn M level z]

end

section
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Witness _root_.Quantum
open Common.Channels.Quantum.Witness (sweeping sweeps)
attribute [local irreducible] sweeping
attribute [local irreducible] _root_.Quantum.Same Model.adv
namespace MoulinUnaided.QuantumWire
theorem playedBorn : Refused.Played := fun f Q C A => by
  intro goal
  obtain ⟨⟨a, -⟩, b, -⟩ := Channels.Quantum.solvers τ _ _ _ rounds (protocol Q) (suite f) _ C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  refine ⟨?_, ?_, ?_⟩
  · unfold Refused.wireForgery
    convert adv_unansweredBorn (τ := τ) (Γ := suite f) (model Q) _ C 4 _ A
  · unfold Refused.leftOpen
    convert a A
  · unfold Refused.toHash Refused.leftOpen
    convert same_map (b A) _
end MoulinUnaided.QuantumWire
end

section
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Witness _root_.Quantum
open Common.Channels.Quantum.Witness (sweeping sweeps)
attribute [local irreducible] sweeping
attribute [local irreducible] _root_.Quantum.Same Model.adv
namespace MoulinUnaided.Joined.QuantumWire
attribute [local irreducible] layout handed Engine.crs
theorem playedBorn : Refused.Played := fun f Q Z C R n A => by
  intro goal
  obtain ⟨⟨a, -⟩, b, -⟩ := Channels.Quantum.solvers τ _ _ _ rounds (joined Q Z C R n) (suite f) _ C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  refine ⟨?_, ?_, ?_⟩
  · unfold Refused.wireForgery
    convert adv_unansweredBorn (τ := τ) (Γ := suite f) (board Q Z C R n) _ C 4 _ A
  · unfold Refused.leftOpen
    convert a A
  · unfold Refused.toHash Refused.leftOpen
    convert same_map (b A) _
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire.Main
theorem on_wireBorn : Refused.OnWire := onWire_ofBorn Common.Channels.Quantum.Main.realizes joined_on_boardBorn
theorem secureBorn : Refused.Secure := secure_ofBorn joined_to_signerBorn on_wireBorn
theorem at_stockBorn : Refused.AtStock := atStock_ofBorn joined_to_signerBorn on_wireBorn
theorem in_numbersBorn : Refused.Figure := figure_ofBorn joined_to_signerBorn on_wireBorn
theorem playedBorn : Refused.Played := QuantumWire.playedBorn
end MoulinUnaided.Joined.QuantumWire.Main
end

section
namespace MoulinUnaided.QuantumWire.Main
theorem secureBorn : Refused.Secure := (composes_ofBorn onlineBorn Common.Channels.Quantum.Main.realizes).2.1
theorem at_stockBorn : Refused.AtStock := (composes_ofBorn onlineBorn Common.Channels.Quantum.Main.realizes).2.2.1
theorem in_numbersBorn : Refused.Figure := (composes_ofBorn onlineBorn Common.Channels.Quantum.Main.realizes).2.2.2
theorem playedBorn : Refused.Played := QuantumWire.playedBorn
end MoulinUnaided.QuantumWire.Main
end
