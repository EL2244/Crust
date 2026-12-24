import Common.Hops.Proof.Logged
import MoulinHelped.Strong.Statement
import MoulinHelped.Proof.TopClashAll
import MoulinMajority.Proof.KeyOnly.Tidy
import Moulin.Proof.Signer.Whole.EndWin
/-! # From messages to their digests -/
open Common Common.Hop Shared.Gauss Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Classical Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Chain (calls_digest)
open Shared.Gauss.Share (leaves_logger calls_lower)
open Common.Hop.Tools (collide_le)
variable {G : Setup}

/-- A phase under the key on another message with the same μ. -/
def clash (o : ℕ × Many) (s : State G) : Box.X Bool := s.stored[o.1]?.elim (pure false) fun (_, key, _) => do
  let mu ← digest hash (key.pk (← call (Box.Ora.a key.rho))) o.2.1
  pure (decide (∃ y ∈ s.sessions, y.2.2.2 = mu ∧ y.2.2.1 ≠ o.2.1))
theorem wins_le (O : Oracles) (o : ℕ × Many) (s : State G) :
    fixed O (wins false o s) true ≤ fixed O (wins true o s) true + fixed O (clash o s) true := by
  simp only [clash, wins]
  cases s.stored[o.1]? with
  | none => exact le_self_add
  | some x =>
    obtain ⟨j, key, sh⟩ := x
    simp only [Option.elim, outnumber, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_digest', Up.fixed_pure]
    by_cases c : ∃ y ∈ s.sessions, y.2.2.2 = Up.Table.mu O (key.pk (O (.a key.rho))) o.2.1 ∧ y.2.2.1 ≠ o.2.1
    · rw [decide_eq_true c, PMF.pure_apply_self]; exact (PMF.coe_le_one ..).trans le_add_self
    refine le_add_right (Up.bind_true_le _ fun ok => Up.pure_true_le fun z => ?_)
    rw [decide_eq_true_eq] at z ⊢
    exact ⟨z.1, z.2.1, lt_of_le_of_lt (Set.encard_le_encard (by
      rintro x ⟨y, hy, k, e, r⟩; exact ⟨y, hy, k, not_not.1 fun n => c ⟨y, hy, e, n⟩, r⟩)) z.2.2⟩
theorem digest_logged (pk : PK) (m : Bytes) (L) : Leaves (fun r => ∃ o₁ o₂, r.1 = take 64 o₂ ∧ ⟨.h (take 64 o₁ ++ m), o₂⟩ ∈ r.2 ∧ L ⊆ r.2)
    ((digest hash pk m).serve (logger Up.watched) L) := by
  intro o₁ o₂
  dsimp only [Up.watched, ↓reduceIte]
  refine ⟨o₁, o₂, ?_, List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
  dsimp only
theorem clash_logged (o : ℕ × Many) (z : GameState G) (L) (h : Logged z.2 L) :
    Leaves (fun r => r.1 → ¬ Hop.Apart Up.mark r.2) ((clash o z.2).serve (logger Up.watched) L) := by
  simp only [clash]
  cases z.2.stored[o.1]? with
  | none => exact nofun
  | some x =>
    obtain ⟨j, key, sh⟩ := x
    simp only [Option.elim, Up.serve_bind]
    refine leaves_bind (leaves_logger Up.watched (leaves_true _) L) fun A hA =>
      leaves_bind (digest_logged _ o.2.1 A.2) fun r ⟨o₁, o₂, e₁, m, sub⟩ e ap => ?_
    obtain ⟨y, hy, eq, ne⟩ := of_decide_eq_true e
    obtain ⟨tr, y', len, mem, e'⟩ := h y hy
    have := ap ⟨.h (tr ++ y.2.2.1), y'⟩ (sub (hA.2 mem)) ⟨.h (take 64 o₁ ++ o.2.1), o₂⟩ m (e'.symm.trans (eq.trans e₁))
    exact ne (List.append_inj (Box.Ora.h.inj this) (len.trans (length_take64 o₁).symm)).2
theorem clash_le (A : Adversary G (ℕ × Many)) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (game clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨I, i0, hI⟩ := host_real_spends (G := G) (c := Up.watched)
  show (Game.on Box.Ora.law (pure ((), GameState.init)) (hostReal G) (fun a z => clash a z.2)).chance A ≤ _
  refine collide_le Box.Ora.law (pure ((), GameState.init)) (hostReal G) A Up.watched tools Move.isOra (fun a z => clash a z.2)
    Up.mark (fun z L => Logged z.2 L) (fun _ h => nomatch h) ?_ (fun x s L _ h => host_logged x s L h)
    (fun o z L h => clash_logged o z L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) s L hx h <;> first | cases hx; done | exact fun _ => h
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) s hx <;> first | cases hx; done | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 I 1024 ⟨?_, ?_, fun o s _ => calls_lower _ ?_⟩
    · exact fun _ => i0
    · exact fun x s _ hs => spends_lower (hI x s hs)
    simp only [clash]; cases s.2.stored[o.1]?
    · trivial
    · exact calls_le (n := 1) (m := 2) (calls_one _) (fun _ => calls_add (m := 0) (calls_digest Up.calls_hash ..) fun _ => trivial) (by omega)
theorem clashes (A : Adversary G (ℕ × Many)) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (game (wins false)).chance A ≤ (game (wins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact (last_le'' (P := fun _ => True) (E := fun _ => True) _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun g o z _ _ => wins_le g o z.2) fun _ => tidy_any' _).trans (add_le_add le_rfl (clash_le A v M hv hM))
theorem stronger : Stronger := fun G A => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  refine le_of_le_of_eq ((last_le'' (P := fun _ => True) (E := fun _ => True) (l' := fun o z => wins false (asList o) z.2)
    (l'' := fun _ _ => pure false) _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun g o z _ _ => le_add_right ?_) fun _ => tidy_any' _).trans_eq (by rw [Four.chance_false, add_zero])) (on_map' ..).symm
  · cases o with
    | forged no m σ =>
      simp only [KeyOnly.stock, adversaryWins, wins, asList]
      cases z.2.stored[no]? with
      | none => exact le_rfl
      | some x =>
        simp only [Option.elim, outnumber, MoulinMajority.KeyOnly.accepts, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, PMF.bind_bind, pure_bind, Up.fixed_bind,
          Up.fixed_call, PMF.pure_bind, fixed_digest', Up.fixed_pure]
        refine Up.bind_true_le _ fun ok => Up.pure_true_le fun e => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e ⊢
        refine ⟨List.forall_mem_singleton.2 ⟨e.1.1, e.2⟩, List.nodup_singleton _, ?_⟩
        refine (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)).trans_lt (Nat.cast_pos.2 Nat.one_pos)
        rintro y ⟨w, hw, k, m, sg, -⟩; exact e.1.2 w hw k sg m
    | _ => simp [KeyOnly.stock, KeyOnly.Counts, PMF.map_apply]
end MoulinHelped.Strong
