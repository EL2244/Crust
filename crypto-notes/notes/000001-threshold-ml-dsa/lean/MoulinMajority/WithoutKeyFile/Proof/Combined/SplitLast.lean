import MoulinMajority.Proof.RealYSplitNew
import MoulinMajority.Proof.RealYSplitPass
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
open Common.Hop MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.Split
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.ByteMove MoulinMajority.ByteMove.YPass
open Common (Layer Game Nothing)
open Common.Hop (raise val)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

theorem chance_le_two {I Q β : Type} {R : Q → Type} (Γ : Game I R β) [∀ z, Countable (Γ.V z)]
    (h₁ h₂ : (x : Q) → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) (R x × Γ.σ))
    (l₁ l₂ : β → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) Bool) (e₁ : Γ.host = h₁) (e₂ : Γ.host = h₂)
    (hl : ∀ g a s, fixed g (raise (Γ.last a s)) true ≤ fixed g (raise (l₁ a s)) true + fixed g (raise (l₂ a s)) true)
    (A : I → Prog Q R β) : Γ.chance A ≤ Game.chance ({ Γ with host := h₁, last := l₁ } : Game I R β) A +
      Game.chance ({ Γ with host := h₂, last := l₂ } : Game I R β) A := by
  subst e₁ e₂
  have F (l : β → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) Bool) := tools.fixes _ _ _ _ _ _ _ Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (l a s)) A
  rw [tools.plays.2 _ _ _ _ Γ A, tools.plays.2 _ _ _ _ ({ Γ with last := l₁ } : Game I R β) A,
    tools.plays.2 _ _ _ _ ({ Γ with last := l₂ } : Game I R β) A]
  have u := (F l₁).2.2 (Game.play Γ A) (Game.play ({ Γ with last := l₁ } : Game I R β) A)
    (Game.play ({ Γ with last := l₂ } : Game I R β) A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun g => ?_
  · simpa using u
  simp only [Game.play]
  rw [(F Γ.last).1 g, (F l₁).1 g, (F l₂).1 g, one_mul, add_zero, ← Key.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold val
  rw [← Key.avg_add]
  exact avg_le_avg fun r _ => hl g r.1 r.2
theorem union_le {U : Type} (q : PMF U) (p : PMF Bool) (e : Bool → Bool) (f : U → Bool → Bool) (c : U → Bool)
    (h : ∀ u b, e b → f u b ∨ c u) : (p.map e) true ≤ (q.bind fun u => p.map (f u)) true + (q.map c) true := by
  rw [PMF.map, PMF.map, bind_true_avg q, bind_true_avg q, ← Key.avg_add, ← avg_const_here q (p.bind _ true)]
  refine avg_le_avg fun u _ => ?_
  cases hc : c u
  · refine le_add_right ?_
    rw [PMF.map, bind_true_avg, bind_true_avg]
    refine avg_le_avg fun b _ => ?_
    cases he : e b
    · simp [he]
    · simp [he, (h u b he).resolve_right (by simp [hc])]
  · exact le_add_left ((PMF.coe_le_one _ _).trans (by simp [hc]))

variable {G : Setup} {α : Type} (k : Kit G) (gt : (y : ZZ k) → VV k y) (last : α → State G → X Bool)
def ora (z : Ora) : z.Ans := gt (.inr (.inl (.inr (.inr z))))
theorem core_fixed (p : X Bool) (t : (YL k).σ) :
    fixed gt ((right (V₀ := Nothing) (right (V₀ := Nothing) (p.via fun y =>
      (.ask (.inr y) .ret : Prog (SecretCall G ⊕ Ora) (Two SecretCall.Reply Ora.Ans) _)))).serve ((YL k).inner (Two Nothing (XL G).V)) t >>=
        fun r => right ((YL k).last r.1 r.2)) = fixed (ora k gt) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext ih)
  | ask z f ih => exact ih _
theorem two_fixed {β : Type} (l : β → State G → X Bool) (p : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) β) (z : (XL G).σ)
    (t : (YL k).σ) : let L := (vault false (Party G → Bytes) β).comp (core l)
    fixed gt ((p.serve (L.inner Nothing) z >>= fun r => right (L.last r.1 r.2)).serve ((YL k).inner (Two Nothing (XL G).V)) t >>=
      fun r => right ((YL k).last r.1 r.2)) = (fixed gt (serve2 k p z t)).bind fun r => fixed (ora k gt) (l r.1.1 r.1.2.2.2) := by
  intro L
  have e : L.inner Nothing = (XL G).inner Nothing := low_inner l
  rw [e]
  erw [Linking.Mch.serve_bind', fixed_bind, fixed_bind, PMF.bind_bind]
  exact congrArg _ (funext fun r => (fixed_bind ..).symm.trans (core_fixed k gt _ _))
variable (a : α) (s : (probeGame k α).σ)
abbrev Loose : Prop := ¬ Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1))
abbrev probedGame : Game (Party G → Bytes) (Reply (G := G)) α := (probedOf k last).comp (YL k)
theorem game_fixed : fixed gt ((gameOf k last).last a s) =
    (fixed (ora k gt) (last a s.1.2.2.2)).map fun b => b || decide (Unequal s.1.1 s.2.1 ∨ Loose k s) :=
  (fixed_map ..).trans (congrArg _ (core_fixed k gt _ _))
theorem probed_fixed : fixed gt ((probedGame k last).last a s) = (unif (Fin 64 → Fin 256)).bind fun u =>
    (fixed (ora k gt) (last a s.1.2.2.2)).map fun b => (fails k gt s.1.1 s.2.1 (List.ofFn u) || decide (Loose k s)) || b := by
  refine (two_fixed k gt (fun (o : α × Bool) s => (o.2 || ·) <$> last o.1 s) (.ask (.inl .look) fun y =>
    (fun b => (a, b || decide (¬ Matches s.1.1 y.2))) <$> probe s.1.1) s.1.2 s.2).trans ?_
  have e : serve2 k (Prog.ask (.inl .look) fun y => (fun b => (a, b || decide (¬ Matches s.1.1 y.2))) <$> probe s.1.1) s.1.2 s.2 =
      serve2 k (probe s.1.1 >>= fun b => pure (a, b || decide (Loose k s))) s.1.2 s.2 := rfl
  rw [e, serve2_bind, fixed_bind]
  erw [probe_fixed]
  rw [PMF.bind_map, PMF.bind_bind]
  exact congrArg _ (funext fun u => (PMF.pure_bind ..).trans (fixed_map ..))
theorem pass_fixed' : fixed gt ((ByteMove.pass k α).last a s) = (unif (Fin 64 → Fin 256)).map fun u =>
    decide (Unequal s.1.1 s.2.1) && !fails k gt s.1.1 s.2.1 (List.ofFn u) := by
  show fixed gt ((fun r : Bool × Bool => r.1 && !r.2) <$> (fun b => (decide (Unequal s.1.1 s.2.1), b)) <$>
    ((Prog.serve ((XL G).inner Nothing) (probe s.1.1) s.1.2 >>= fun r => right ((XL G).last r.1 r.2)).serve
      ((YL k).inner (Two Nothing (XL G).V)) s.2 >>= fun r => right ((YL k).last r.1 r.2))) = _
  rw [fixed_map, fixed_map]
  erw [last_fixed k gt s.1.1 s.1.2 s.2, probe_fixed k gt s.1.1 s.1.2 s.2]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl
theorem probed_host : (probedGame k last).host = (probeGame k α).host := by
  have e : (probedOf k last).host = (aboveKeyed k α).host := by
    unfold probedOf aboveKeyed; rw [comp_host, comp_host, low_inner]; rfl
  unfold probeGame probedGame; rw [comp_host, comp_host, e]; rfl
theorem last_le : fixed gt ((gameOf k last).last a s) true ≤
    fixed gt ((probedGame k last).last a s) true + fixed gt ((ByteMove.pass k α).last a s) true := by
  rw [game_fixed, probed_fixed, pass_fixed']
  refine union_le _ _ _ _ _ fun u b h => ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
  cases fails k gt s.1.1 s.2.1 (List.ofFn u) <;> tauto
theorem game_le (B : ByteAdversary G α) : (gameOf k last).chance B ≤ (probedGame k last).chance B + (ByteMove.pass k α).chance B := by
  have : ∀ z, Countable ((gameOf k last).V z) := fun z => by
    rcases z with (e | e | o) | f | e
    · exact e.elim
    · exact e.elim
    · exact Linking.Mch.oraCountable o
    · show Countable (Fun.Ans f)
      cases f <;> infer_instance
    · exact e.elim
  refine chance_le_two (gameOf k last) (probedGame k last).host (ByteMove.pass k α).host (probedGame k last).last (ByteMove.pass k α).last
    ((host_eq k last).trans (probed_host k last).symm) (host_eq k last) (fun g a s => ?_) B
  let gt : (y : ZZ k) → VV k y := fun | .inl e => e.elim | .inr z => g z
  have hr (p : Prog (ZZ k) (VV k) Bool) : fixed g (raise p) = fixed gt p :=
    Linking.Mch.fixed_via _ _ _ (fun y => by rcases y with e | z; exact e.elim; rfl) p
  exact (congrArg (· true) (hr _)).le.trans ((last_le k gt last a s).trans
    (add_le_add (congrArg (· true) (hr _)).ge (congrArg (· true) (hr _)).ge))
end MoulinMajority.WithoutKeyFile.OnBytes.Split
