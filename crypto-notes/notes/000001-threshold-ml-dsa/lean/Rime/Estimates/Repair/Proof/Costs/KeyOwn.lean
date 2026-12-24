import Rime.Estimates.Proof.Costs.Key
import Rime.Estimates.Repair.Proof.Costs.KeyOwnAssoc
import Rime.Estimates.Repair.Proof.Costs.KeyUpper
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {cost : T.Req → ℕ} {wd : ℕ} {π : Bound.Route}
theorem inner_up (hp : Weighed π) (y : Still.Keygen.Op T ⊕ Moves.Spot G ⊕ Empty) (t : (π.S.bottom T C' ld).σ) :
    Law.Calls (every Dealt.Call.isOra) ((π.S.bottom T C' ld).inner (Repair.Keygen.upper C' ld T r).V y t) (upWeight (π.width G) y) := by
  rcases y with y | z
  · exact Made.calls_of_spends (spends_right (P := fun _ _ => True) (by rw [low_every]; exact Law.calls_iff.1 (hp.host _ _ _ _ y t)))
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem inner_low (hp : Weighed π) (y : Still.Keygen.Op T ⊕ Empty) (t : (π.S.bottom T C' ld).σ) :
    Law.Calls (every Dealt.Call.isOra) ((π.S.bottom T C' ld).inner Nothing y t) (Sum.elim (weight (π.width G)) (fun e : Empty => e.elim) y) := by
  rcases y with y | e
  · exact Made.calls_of_spends (spends_right (P := fun _ _ => True) (by rw [low_every]; exact Law.calls_iff.1 (hp.host _ _ _ _ y t)))
  · exact e.elim
theorem weighs_first' (hw : 1 ≤ wd ∧ wd ≤ G.width + 2) (i : Unit) :
    Weighs (Sum.elim (weight wd) fun e : Empty => e.elim) ((Still.Keygen.upper C' ld T r).first i) (keyed G) := by
  refine weighs_alone (weighs_keyed hw (Still.Keygen.cost_bind (Still.Keygen.cost_each fun _ => Still.Keygen.cost_ite
    (Still.Keygen.cost_run (Still.Keygen.cost_text (Still.Keygen.cost_H _))) (Still.Keygen.cost_pure _)) fun _ => Still.Keygen.cost_pure _) ?_)
  have := Still.Keygen.n_le (G := G); rw [Nat.max_zero]; nlinarith
theorem weighs_last' (hw : 1 ≤ wd ∧ wd ≤ G.width + 2) (f : Forgery G) (s : Still.Keygen.Up T) :
    Weighs (Sum.elim (weight wd) fun e : Empty => e.elim) ((Still.Keygen.upper C' ld T r).last f s) (keyed G) :=
  weighs_alone (weighs_keyed hw (Still.Keygen.cost_run (Still.Keygen.costO_bind (Still.Keygen.costO_mk (Still.Keygen.cost_pure _)) fun _ =>
    Still.Keygen.costO_bind (Still.Keygen.cost_text (Still.Keygen.cost_check ..)) fun _ =>
    Still.Keygen.costO_bind (Still.Keygen.cost_claim ..) fun _ => Still.Keygen.costO_bind (Still.Keygen.costO_discard
      (Still.Keygen.costO_mk (Still.Keygen.cost_pure _))) fun _ => Still.Keygen.costO_pure _))
    (by nlinarith [Nat.zero_le G.width]))
theorem spends_unright {Q Z₀ Z₁ β : Type} {R : Q → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {p : Prog (Q ⊕ Z₁) (Two R V₁) β}
    {n : ℕ} {P : β → ℕ → Prop} (h : Law.Spends (fun _ => false) (right (V₀ := V₀) p) n P) : Law.Spends (fun _ => false) p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => rcases y with x | z <;> exact ⟨Nat.zero_le _, fun r => ih r (h.2 r)⟩
theorem mine_of_billed (hp : Weighed π) (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
    {p : Prog (Call T) Call.Reply (Forgery G)} {s : Moves.Over G} {u : Still.Keygen.Up T} {t : (π.S.bottom T C' ld).σ} {n N : ℕ}
    (h : Billed (Repair.Keygen.upper C' ld T r) Call.isOra (price (π.width G) C' ld r cost) p (s, u) n) (l : n + keyed G ≤ N) :
    (π.S.toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) p (s, (u, t)) N := by
  induction p generalizing s u t n N with
  | ret f =>
    refine Law.calls_bind.2 ?_
    show Law.Calls (every Dealt.Call.isOra) (right (V₀ := Moves.Spot.Ans)
      (((Still.Keygen.upper C' ld T r).comp (π.S.bottom T C' ld)).last _ (u, t))) N
    refine Made.calls_of_spends (spends_every (P := fun _ _ => True) (Law.calls_iff.1 ?_))
    exact Law.calls_bind.2 ((spends_weighed (m := 0) (inner_low hp) (weighs_last' (hp.width G) _ u) (spends_none _) t (by omega)).imp
      fun y _ _ => Made.calls_of_spends (spends_every (Law.calls_iff.1 (Law.calls_mono (hp.last _ _ _ _ y.1 y.2) (Nat.zero_le _)))))
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    change if x.isOra then ∀ y, Billed (Repair.Keygen.upper C' ld T r) Call.isOra (price (π.width G) C' ld r cost) (k y) (s, u) n else
      price (π.width G) C' ld r cost x (s, u) ≤ n ∧ Law.Spends (fun _ => false) ((Repair.Keygen.upper C' ld T r).host x (s, u)) 0 fun y _ =>
        Billed (Repair.Keygen.upper C' ld T r) Call.isOra (price (π.width G) C' ld r cost) (k y.1) y.2 (n - price (π.width G) C' ld r cost x (s, u)) at h
    show if x.isOra then ∀ y, (π.S.toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) (k y) (s, (u, t)) N else
      Law.Spends (every Dealt.Call.isOra) ((π.S.toDealt T C' ld r).host x (s, (u, t))) N fun y m =>
        (π.S.toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) (k y.1) y.2 m
    split_ifs at h ⊢
    · exact fun y => ih y (h y) l
    · have := h.1
      refine Assoc.spends_host (Moves.toStill T) (Still.Keygen.upper C' ld T r) (π.S.bottom T C' ld) x s u t ?_
      exact (spends_weighed (m := n - price (π.width G) C' ld r cost x (s, u) + keyed G) (inner_up hp)
        (weighs_upper (hp.width G) hc x (s, u)) h.2 t (by omega)).imp fun y _ e => ih _ e.1 e.2
theorem keyOwn (hp : Weighed π) : KeyOwn π := fun G T C' ld r cost hc A n h i => by
  refine Law.spends_bind.2 (spends_every ?_)
  refine Law.spends_bind.2 (spends_every ?_)
  refine Law.spends_of_calls (hp.first G T C' ld i) (Nat.zero_le _) fun y m l => Law.spends_map.2 ?_
  have b := spends_unright (Law.spends_bind.1 (h y.1))
  exact (spends_weighed (m := n + keyed G) (inner_low hp) (weighs_first' (hp.width G) _) b _ (by omega)).imp
    fun z _ e => mine_of_billed hp hc e.1 e.2
end Rime.Estimates.Repair.Costs
