import Rime.Proof.Adaptive.LiftTree
import Rime.Reasons.Proof.Shown.Forget
import Rime.Witness.Game
open Rime.Bound Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
theorem met_toy {ρ : Row} (hρ : Rowed ρ) {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (hh : h ∉ C) (Φ : Face (signer ρ (W0 C h))) (g)
    (fo : Follows Φ (τ0 C h) g) (x : Tests) (least weak) : ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
    Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
    (Keygen.Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow := by
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨o, a, c⟩ := fo.call
  let l := keyPlay C h (Live.Sign.M.F ρ) ++ []; let p := player Φ l (out C h false y) (vk0 C h _)
  have e (i) : (layered (.inl o) p : QuantumAdversary Φ).shadow i = .ask (.inl o) fun _ => p := layered_shadow _ p i
  have z : p.Calls Sum.isLeft 0 := sender_calls _ _
  have law {Q α : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
    induction q generalizing n with
    | ret a => trivial
    | draw q f ih => exact fun b _ => ih b (k b)
    | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
  have one (i) : ((layered (.inl o) p : QuantumAdversary Φ).shadow i).Calls Sum.isLeft 1 := e i ▸ ⟨le_rfl, fun _ => z⟩
  have sends : Law.Calls (!Sum.isLeft ·) p (sent Φ l).length := by
    have back {Q α β γ : Type} {R : Q → Type} {m : Q → Bool} (f : α → β) (f' : α → γ) (q : Prog Q R α) (n) :
        Law.Calls m (f <$> q) n → Law.Calls m (f' <$> q) n := by
      induction q generalizing n with
      | ret a => exact id
      | draw q f ih => exact fun k b m => ih b _ (k b m)
      | ask x f ih => exact fun k => ⟨k.1, fun r => ih r _ (k.2 r)⟩
    exact back _ _ _ _ (script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  have run : Lifted.OneH.Live.Path g (((layered (.inl o) p : QuantumAdversary Φ).shadow (vk0 C h _)).serve (host x Φ) (st0 C h _))
      (out C h false y, now (fun _ => empty) []) :=
    e _ ▸ path_bind (a := (a, st0 C h _)) (path_map c) (sender_path _ _ (vk0 C h _) (goes_host go))
  have last (n) (q : n ≤ 1) : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h false y, n) (now (fun _ => empty) [])).via Φ.text) true := by
    rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) q)
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  refine ⟨layered (.inl o) p, (sent Φ l).length,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (law z)⟩⟩,
    fun i => e i ▸ ⟨Nat.zero_le _, fun _ => sends⟩, fun _ => (after_caps _ (fun _ => True) sends).skel, fun i => law (one i), ⟨pos_counted 1,
      (tools.meets _ _ _ _ _).1 _ 1 fun i => law (one i)⟩, ?_, ?_⟩
  · refine chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_, last 0 (Nat.zero_le _)⟩
    rw [serve_map]; exact path_map_iff.2 ⟨_, run, rfl⟩
  · obtain ⟨n, q⟩ := tally_in (c := Sum.isLeft) run 0
    exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, last n (by simpa using (tally_out q).2 1 (one _))⟩
end Rime.Witness

namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted
variable {ρ : Row} {W : World ρ.n} {D : Type}
theorem forget_foe {Φ : Face (signer ρ W)} (A : Model.QuantumAdversary Φ) (caps : A.Caps Sum.isLeft 1 1 1 0) :
    ∃ F : QuantumAdversary Φ D, F.Caps Sum.isLeft 1 1 1 0 ∧ F.shadow = forget D A.shadow ∧
      ∀ N, Sends Sum.isLeft (fun i => (A.tree i).skel) N → Sends Sum.isLeft (fun i => (F.tree i).skel) N := by
  let one (y : Φ.O ⊕ Move ρ W) : Prog _ (Replies Φ D) (Model.Replies Φ y) := .ask y fun r => .ret (firstPart y r)
  let up (y : Φ.O ⊕ Move ρ W) (s : Unit) := Functor.map (f := Prog _ (Replies Φ D)) (·, s) (one y)
  have ora : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Replies Φ D z → Model.Replies Φ x, Sum.isLeft z ∧
      up x s = .ask z fun r => .ret (m r, s) := fun x s c => ⟨x, firstPart x, c, rfl⟩
  have msg : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (up x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨⟨A.S, A.start, fun i => tree up (fun a _ => .ret a) (A.tree i) ()⟩, ⟨caps.1, fun i =>
    tree_caps _ _ ora msg (fun _ _ => by trivial) (fun f s k => plain_kept _ ora f s 1 k) _ _ _ _ _ (caps.2 _)⟩,
    funext fun i => (tree_shadow ..).trans ?_, fun N hN i => Law.calls_mono (Adaptive.Lifting.under_skel up id (c := (!Sum.isLeft ·))
      (a := 0) (w := 1) ?_ ?_ (fun f s k => (plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ ora f s 1 k).1) _ _ _ _ _ N (caps.2 _) (hN _)) (by omega)⟩
  · rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc, forget_eq]
    exact bind_pure _
  all_goals rintro (z | y) s c <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact absurd rfl c | cases c
theorem met_of {Φ : Face (signer ρ W)} (st : Φ.Steady) {x k least weak} : (∃ (F : Model.QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
      Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
      (Keygen.Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < Model.chance x Φ k least weak F.shadow ∧ 0 < Model.printed x Φ k least weak F.shadow) →
    ∃ (F : QuantumAdversary Φ (Option Why)) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
      Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Keygen.Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < chance (reasons W) x Φ k least weak F.shadow ∧ 0 < printed (reasons W) x Φ k least weak F.shadow := by
  rintro ⟨A, N, caps, n, sk, one, ⟨pos, -⟩, c₁, c₂⟩
  obtain ⟨F, caps', e, sk'⟩ := forget_foe (D := Option Why) A caps
  have one' (i) : Law.Calls Sum.isLeft (F.shadow i) 1 := e ▸ forget_calls _ (one i)
  have f := forgets ρ W _ (reasons W) Φ x k least weak A.shadow st
  exact ⟨F, N, caps', fun i => e ▸ forget_calls _ (n i), sk' N sk, one', ⟨pos, (tools.meets _ _ _ _ _).1 _ 1 one'⟩,
    e ▸ c₁.trans_eq f.1.symm, e ▸ c₂.trans_eq f.2.symm⟩
end Rime.Reasons.Witness
