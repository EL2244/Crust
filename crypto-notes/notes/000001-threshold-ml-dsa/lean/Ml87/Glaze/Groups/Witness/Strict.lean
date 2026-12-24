import Ml87.Glaze.Groups.Statement.Strict
import Ml87.Glaze.Groups.Witness.Pinned
import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Common.Threshold.Proof.Simulate
import Ml87.Glaze.Common.Tools.Given
/-! # The joined form on small groups: the stricter win and the dealer are pinned -/
noncomputable section
namespace Glaze.Game.Joined.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical
open Finset hiding image
variable {Γ : Setting} {O σ : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {M : Model 𝒮} {hash : Bytes → Prog O RO Out}

theorem win_still {τ : Types} {S : Scheme τ O RO} {M : Model S} {g : Config S} {f : Forgery τ} (born : S.given g.log.pub f.origin) (all : ∀ i, S.card g.log.pub i ∈ f.origin.com.parties)
    (fit : M.Fit g.log f.origin) (no : ∀ h new, ¬ M.Agreed g.log (strictAt 0) h new) :
    M.unapproved 0 f g = (· ∧ Unasked g.log f.origin f.msg) <$> S.verify g.log.pub f.origin.key f.msg f.sig := by
  rw [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, map_eq_pure_bind]
  refine _root_.bind_congr fun ok => (LawfulMonad.pure_bind ..).trans (congrArg (pure (f := Prog O RO)) (propext ?_))
  refine ⟨fun w => ⟨w.1.1, fun i run r s e c => w.2 _ .first ⟨r, ⟨e, c⟩, _, all i, i, rfl, run, s⟩⟩, fun w => ⟨⟨w.1, .inl born, fun h d => ?_⟩, fun h d t => ?_⟩⟩
  · cases d with
    | first => exact fit
    | next _ a => exact (no _ _ a).elim
  · obtain ⟨r, ⟨e, c⟩, _, -, i, -, run, s⟩ := t
    cases d with
    | first => exact w.2 i run r s e c
    | next _ a => exact no _ _ a
theorem started_voided {w : Log 𝒮} {i run r} : w.voided.Started i run (.sign r) ↔ w.Started i run (.sign r) := by
  simp only [Log.Started, Log.voided, List.mem_map]
  refine ⟨fun ⟨o, n, e, m, c⟩ => ⟨o, n, ?_⟩, fun ⟨o, n, m⟩ => ⟨o, n, _, m, rfl⟩⟩
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases c
  exact m
theorem corrupt_voided {w : Log 𝒮} {i} : w.voided.Corrupt i ↔ w.Corrupt i := by
  simp only [Log.Corrupt, Log.voided, List.mem_map]
  refine ⟨fun ⟨e, m, c⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  rcases e with _ | _ <;> cases c
  exact m
theorem winsStrictly (p : Plain M) (ver : ∀ pub k m g, 𝒮.verify pub k m g = accepts hash 75 k m g) : WinsStrictly M hash := fun g C m s bad few => by
  have fit : M.Fit g.log.voided (holding g.log.pub.1) := by
    have : ({c ∈ (holding (Γ := Γ) g.log.pub.1).com.parties | ¬ M.Honest g.log.voided (holding g.log.pub.1) c} : Finset _) = C := by
      ext c; simp [Model.Honest, Log.Party, p.card, p.still, corrupt_voided, bad, holding]
    exact (congrArg (M.tolerates _) this).mpr (p.bears C few _)
  have no {h new} : ¬ M.Agreed g.log.voided (strictAt 0) h new := fun ⟨_, c, mem, _, _, _, _, _, d⟩ => by
    obtain ⟨e, -, q⟩ := List.mem_map.1 d
    rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases q
    exact notMem_empty _ mem
  exact (win_still (g := { g with log := g.log.voided }) (f := ⟨holding g.log.pub.1, m, s⟩) (p.given _) (fun _ => mem_univ _) fit fun _ _ => no).trans
    (congrArg₂ (fun U v => (· ∧ U) <$> v) (propext (forall₃_congr fun _ _ _ => imp_congr_left started_voided)) (ver ..))
theorem aside_eq {P : Below Γ} {ν : (z : Hash₇ P ⊕ Ora₄ Γ.ρ) → PMF (Two (Hashes₇ P) Ora₄.Ans z)} (l : ∀ z, ν (.inl z) = laws₇ P z) (r : ∀ z, ν (.inr z) = z.law) (p : Prog _ _ Prop) :
    (Env.random ν).Pr p = (Env.random (laws₇ P)).Pr (aside Ora₄.law p) := by
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) ?_
  refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (laws₇ P) Ora₄.law p)).symm)
  exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => l _ | .inr _ => r _)
theorem strict : Strict := fun Γ S _ _ =>
  ⟨⟨fun _ _ => aside_eq (fun _ => rfl) (fun _ => rfl) _, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩,
    fun D => ⟨fun _ _ => aside_eq (P := D.argued S) (ν := Refused.laws Γ S) (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl) (fun _ => rfl) _, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩⟩
theorem direct : Direct := fun _ _ _ => ⟨fun _ _ => rfl, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩

theorem leaves_first {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R (Option α)} (h : Leaves (∀ a ∈ ·, P a) p) : ∀ n, Leaves (∀ a ∈ ·, P a) (firstSome p n)
  | 0 => fun _ e => nomatch e
  | n + 1 => Leaves.bind h fun | none, _ => leaves_first h n | some _, c => c
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret => exact h
  | draw μ f ih => exact fun b => ih b (h b)
  | ask y f ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) (k y)) fun r _ => ih r (h r)
theorem dealer_hands (B : Begins 𝒮) {vault : 𝒮.State → Vault Γ} (v : ∀ s, vault (B.load s) = s.2.2) (d) :
    Leaves (fun y => Shared y.1 fun i => vault (y.2.1 i).1) (B.seeded d).setup := by
  let On (d : Deal Γ.ρ) := ∃ c : Fin (Γ.ρ.T - 1) → Response, ∀ i, d.point i = modp d.secret.1 + ∑ e, xAt i ^ (e.val + 1) • c e
  have all {α : Type} (p : Groups.Drawing Γ.ρ α) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  have on : Leaves (fun r => On r.1) (Groups.dealing Γ.ρ) :=
    Leaves.bind (all _) fun _ _ => Leaves.bind (all _) fun x _ => Leaves.bind (all _) fun _ _ => Leaves.bind (all _) fun _ _ => ⟨x.2.2.1, fun _ => rfl⟩
  refine leaves_via (Leaves.bind (leaves_first (P := fun r => Γ.Δ.pass r.1 ∧ On r.1) (Leaves.bind on fun r o => ?_) d) fun r ok => ?_) _
  · intro a e
    replace e : (if Γ.Δ.pass r.1 then some r else none) = some a := e
    split_ifs at e with c <;> cases e
    exact ⟨c, o⟩
  have ok : (Γ.Δ.pass (r.getD (⟨0, 0, 0⟩, 0)).1 ∨ (r.getD (⟨0, 0, 0⟩, 0)).1 = ⟨0, 0, 0⟩) ∧ On (r.getD (⟨0, 0, 0⟩, 0)).1 := by
    cases r with
    | none => exact ⟨.inr rfl, 0, fun i => by rw [Option.getD_none, secret_zero]; exact funext fun _ => by simp [modp]⟩
    | some a => exact ⟨.inl (ok a rfl).1, (ok a rfl).2⟩
  generalize r.getD (⟨0, 0, 0⟩, 0) = x at ok
  obtain ⟨e, s, _, _, rho, K⟩ := x
  refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun A _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun z _ => ⟨e, ok.1, rfl, rfl, ok.2, fun i => ⟨?_, fun j => ?_⟩⟩
  · exact congrArg Vault.key (v _)
  · simp only [v, dealt, min_comm i j, max_comm i j]
theorem hands : Hands := fun Γ S D _ => ⟨dealer_hands (begins Γ S) (vault := (·.1.1.1.2.2)) (fun _ => rfl) .., dealer_hands (D.begins S) (vault := (·.1.1.1.1.2.2)) (fun _ => rfl) ..⟩
theorem direct_hands (B : Begins 𝒮) {vault : 𝒮.State → Vault Γ} (v : ∀ s, vault (B.load s) = s.2.2) {R} (sound : Γ.Sound R) (E : Env O RO) :
    ∀ y ∈ (E.law 𝒮.setup).support, Passed y.1 fun i => vault (y.2.1 i) := by
  intro y hy
  obtain ⟨s, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine (?_ : Sure E.answer 𝒮.setup s fun y _ => Passed y.1 fun i => vault (y.2.1 i)) r hr
  rw [B.setup]
  refine sure_bind.2 (sure_true.bind fun a _ _ => sure_bind.2 (sure_sample fun d hd => sure_true.bind fun K _ _ => sure_pure.2 (sure_true.bind fun _ _ _ => sure_pure.2 ?_)))
  refine ⟨d, support_given_subset hd, given_passes (fun z => by simpa [z] using sound.rate) hd, rfl, fun i => ⟨congrArg Vault.key (v _), fun j => ?_⟩⟩
  simp only [v, dealt, min_comm i j, max_comm i j]
theorem handsDirect : HandsDirect := fun Γ S D _ sound =>
  ⟨direct_hands (begins Γ S) (vault := (·.1.1.1.2.2)) (fun _ => rfl) sound _, direct_hands (D.begins S) (vault := (·.1.1.1.1.2.2)) (fun _ => rfl) sound _⟩

end Glaze.Game.Joined.Pinned
