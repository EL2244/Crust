import Rime.Mldsa87.Proof.CommitmentBox.Base
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
theorem tv_le_one {β : Type} (p q : PMF β) : tv p q ≤ 1 := (ENNReal.tsum_le_tsum fun _ => tsub_le_self).trans_eq p.tsum_coe
theorem far_eq (B : Caller ρ n) : ρ.K * Tok.farOne O.gad (setup O B) = .ofReal (ρ.K * O.far) := by
  have h : Tok.farOne O.gad (setup O B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => tv_le_one ..)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact congrArg _ (ENNReal.ofReal_toReal h).symm
theorem far_nonneg : 0 ≤ ρ.K * O.far := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
variable {B : Caller ρ n} {v : Gains} {g : More} {N : ℕ}
theorem near_over (G : Given) {D X Y : Type} (pre : PMF D) (mat hd loc ent fin) (L : Bool → X → PMF Y)
    (far : ∀ x, tv (L true x) (L false x) ≤ .ofReal (ρ.K * O.far)) (hv : v.Bounds Call.isOra B) (hp : v.Plus)
    (hg : g.Bounds Call.isOra B) (hN : Sends Call.isOra B N) :
    Near ((Kit.entries (Y := fun _ => Y) (L true)).chance ((above pre mat hd loc ent fin).run B))
      ((Kit.entries (Y := fun _ => Y) (L false)).chance ((above pre mat hd loc ent fin).run B)) (xT O v g N) (eT O v g N) := by
  have b := over_bounds pre mat hd loc ent fin G (v := v) (g := g) hN
  have := G.kit.entries X (fun _ => Y) L _ _ _ _ true (far_nonneg O) far (b.1 hv)
    (hp _ _ 0 _ (far_nonneg O)).2.1 (b.2.1 hg)
  simp only [Gains.under, More.under, id, zero_add, one_mul, Bool.not_true] at this
  exact this
theorem entries (G : Given) (hv : v.Bounds Call.isOra B) (hp : v.Plus) (hg : g.Bounds Call.isOra B) (hN : Sends Call.isOra B N)
    (A : Mat) : Tok.Entries (table B A) (ρ.K * Tok.farOne O.gad (setup O B)) (xT O v g N) (eT O v g N) := by
  intro ts θ asked L R far
  rw [far_eq] at far
  have key (P : PMF (Entry ρ)) : (Kit.entries (Y := fun _ : Dig => Entry ρ) fun _ => P).chance ((above (PMF.pure ()) (fun _ => A)
      (fun _ k => ((ts k).1, (ts k).2.1)) (fun _ _ mu => id mu) (fun _ k mu y => if k = θ then y else (ts k).2.2 mu)
      fun _ s => (s θ).isSome = asked).run B) = (Lemmas.Binding.Ex (Tok.tape (ts θ).1 (ts θ).2.1 P) fun t =>
        ∑ a, Tok.upon (table B A) θ asked (update ts θ t) a).toReal := by
    rw [chance_over _ _ _ _ _ _ (fun _ => id) (fun _ => injective_id) (fun _ mu => mu), Ex_pure, Tok.tape, Ex_map]
    refine congrArg _ (congrArg _ (funext fun f => ?_))
    rw [← table_sum]
    refine sum_congr rfl fun a _ => ?_
    have e : tapes (fun k => ((ts k).1, (ts k).2.1)) (fun _ mu => mu) (fun k mu y => if k = θ then y else (ts k).2.2 mu) f =
        update ts θ ((ts θ).1, (ts θ).2.1, f) := by
      funext k; by_cases c : k = θ
      · subst c; simp [tapes]
      · simp [tapes, c]
    simp only [e, Tok.upon, noted, Option.isSome_map, mul_ite, mul_one, mul_zero]
  have := near_over O G (PMF.pure ()) (fun _ => A) (fun _ k => ((ts k).1, (ts k).2.1)) (fun _ _ mu => id mu)
    (fun _ k mu y => if k = θ then y else (ts k).2.2 mu) (fun _ s => (s θ).isSome = asked)
    (fun b _ => if b then L else R) (fun _ => far) hv hp hg hN
  simp only [if_true, Bool.false_eq_true, if_false, key] at this
  exact this
theorem marks_grow (G : Given) (hg : g.Marks Call.isOra B) (hN : Sends Call.isOra B N) (A : Mat) :
    Tok.Marks (table B A) (g.mark 1 (N + 2)) := by
  intro sh w
  let hd (k : Fin n) := ((w k).1.1, (w k).1.2.1)
  let ent (k : Fin n) (mu : Dig) (y : Bool) : Entry ρ := if y then (w k).2 mu else (w k).1.2.2 mu
  let fin (s : Noted n Bool) : Prop := ∃! θ, sh θ = true ∧ ∃ m, s θ = some (m, true)
  have b := (over_bounds (PMF.pure ()) (fun _ => A) (fun _ => hd) (fun _ => Prod.mk) (fun _ => ent) (fun _ => fin) G
    (v := Gains.counted 0) (g := g) hN).2.2 ⟨1, by decide⟩ hg
  have := G.kit.marked Unit (Fin n × Dig) _ _ b ()
  simp only [More.under, id, zero_add, one_mul] at this
  convert this using 1
  funext m
  rw [Mark.val, over_run]
  refine congrArg _ (Eq.symm ((Hop.bind_true ..).trans ((avg_pure ..).trans ?_)))
  refine (fixed_body hd Prod.mk ent fin m (B A) fun _ => none).trans ((table_sum B A _ _).symm.trans ?_)
  refine sum_congr rfl fun a _ => congrArg₂ (· * ·) rfl ?_
  refine if_congr (existsUnique_congr fun θ => and_congr_right fun _ => exists_congr fun x => ?_) rfl rfl
  simp only [noted, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨y, p, q, r⟩ => q ▸ ⟨p, r⟩, fun ⟨p, q⟩ => ⟨x, p, rfl, q⟩⟩
theorem rules (G : Given) : Rules := fun _ _ _ _ _ O _ _ _ _ _ _ _ hv hp hg hm hN A =>
  ⟨entries O G hv hp hg hN A, marks_grow G hm hN A⟩
end Rime.Mldsa87.Tokens
