import MoulinMajority.Sealed.OnBytes.ChosenMoves.Algorithm.MoreStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Algorithm.Proof
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Atoms
import Common.Hops.Growing
/-! # Three further claims on the solvers: proofs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Further
open Classical Finset Function Common Common.Threshold Common.Hop
open Quantum Quantum.Lifting in
theorem each_code {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Common.Layer I R α I' R' α'} {o F} {data : L.σ → T} {fits kinds own ans}
    (g : Growing L o (fun _ => false) F data fits ans kinds 4 own 8) {A : Quantum.Attacker I Q R α} {q d h N}
    (s : Common.Sends o A.shadow N) (c : A.Caps o 1 q d h)
    (W : Type) [Fintype W] [AddCommGroup W] (code : (β : Type) → β → W) (side : (z : L.Z) → L.V z → W)
    (i₂ : ∀ z, Injective (side z)) (b : α') :
    Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) (own N + 4 * h) (F A.shadow)
      (general L (fun _ => false) A b (own N + 4 * h) 4 (codes (fun y => code (R' y)) side)) := by
  obtain ⟨run, host, plain, -, -, -, all⟩ := g
  have hp : Law.Pointwise o (Sum.elim (fun _ : Q' => false) fun _ : L.Z => true) 4 L.host := fun x t hx => ⟨_, plain _ x hx, host t x hx⟩
  have mine : L.Own o (Sum.elim (fun _ : Q' => false) fun _ => true) A.shadow (own N) :=
    fun i => Law.Spends.imp ((((all A q d h N s).1 c).1 i).2.2.1) fun _ _ => mine_of_own
  refine ⟨fun _ u => (nomatch u), i₂, .refl _, ?_⟩
  obtain ⟨caps, law⟩ := core_meets L A (ok' := (Law.Plain (Sum.elim (fun _ : Q' => false) fun _ => true) · 4)) b hp c (fun _ u => u)
    (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) mine
  have v := Quantum.Lifting.unrolls _ _ W _ _ _ (Sum.elim (fun _ : Q' => false) fun _ => true) _
    (codes (fun y => code (R' y)) side) _ q d _ (fun | .inl _, u => (nomatch u) | .inr z, _ => i₂ z) caps
  rw [run]
  exact ⟨v.1, fun j => law j _ (v.2 j)⟩
/-- SolversInBound under each one-to-one code of the private answers. -/
theorem solversEvery (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (named) (win : Goal (layered (wire K G)) α) (m) (A : Attacker K G α) (q d h N) (ok : G.Ok)
    (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) (s : Common.Sends Threshold.Move.isOracle A.shadow N) (c : A.Caps Threshold.Move.isOracle 1 q d h) :
    let L := attacking T K named win m; let n := solverCalls G N + 4 * h; let B := (relay T K G α).run A.shadow
    ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), (∀ z, Injective (side z)) → ∀ b,
      let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
      Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run B)) C ∧
        RealKem.advantage K (wire K G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i) := by
  intro L n B V _ _ code side inj b
  obtain ⟨ans, r⟩ := Shape.solver_grows (T := T) (K := K) ok named win m few
  have e := each_code r s c V code side inj b
  refine ⟨e, ?_⟩
  have t := fun i σ hh t => e.2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
theorem inputsApart : InputsApart := by
  intro G T pk g ok hT len inj top a a' f h h'
  have e : top = fun m => Pinned.topAt T (G := G) (pk, fun y => g (true, y)) (g (false, block 62 m.cx 0)) m := funext fun m => by
    simp only [top, Pinned.topAt, Pinned.top]; split_ifs with c <;> simp [c]
  rw [e] at h h'
  exact oneToOne G T (pk, fun y => g (true, y)) (fun y => g (false, y)) ok hT ⟨len, inj⟩ a a' f h h'
open RealKem (reduction solver kit pay_solver solver_first solver_last)
/-- The calls of each solver in the game of IND-CCA2 itself, behind the relay. -/
theorem sending (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (named) (win : Goal (layered (wire K G)) α) (m) (ok : G.Ok) :
    Hop.Sending (attacking T K named win m) Threshold.Move.isOracle (fun _ => false) fun N => (16 * G.n + 8192) * (G.n + N) := by
  have r : (solver K named (wire K G) win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => Shape.forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have sent : Hop.Paced (solver K named (wire K G) win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => RealKem.Fit) 0 (16 * G.n + 8192) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have a : Hop.Sending (relay T K G α) Threshold.Move.isOracle Threshold.Move.isOracle fun N => G.n + N :=
    (paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ _ _ _ _ (fun N => G.n + N) fun N => by omega).2 _ relay_profile (Shape.relay_paced (α := α) (T := T) (K := K)).2
  have b : Hop.Sending (solver K named (wire K G) win) Threshold.Move.isOracle (fun _ => false) fun N => (16 * G.n + 8192) * N :=
    (paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ _ _ _ _ (fun N => (16 * G.n + 8192) * N) fun N => by omega).2 _ (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 sent
  have c : Hop.Sending (ManyKeys.toMany (kit K G m)) (fun _ => false) (fun _ => false) fun N => N := by
    refine (paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ (fun _ _ => True) 0 1 (fun _ => 0) (fun N => N) fun N => by simp).2 _ (ManyKeys.many_profile _) ⟨fun i => ?_, fun x s _ _ _ => ?_, fun _ _ _ _ => trivial, fun _ _ v => v⟩
    · exact fun _ _ => trivial
    · cases x with
      | enc h => simp only [ManyKeys.toMany]; split
                 · exact ⟨le_rfl, fun _ => trivial⟩
                 · trivial
      | dec h ct => simp only [ManyKeys.toMany]; split
                    · exact ⟨le_rfl, fun _ => trivial⟩
                    · exact trivial
  have bc := Hop.sendingCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b c
  exact fun A N h => Hop.sendingCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a bc A N h
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Further
