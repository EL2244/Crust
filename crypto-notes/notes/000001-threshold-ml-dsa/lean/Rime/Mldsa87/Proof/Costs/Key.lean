import Rime.Mldsa87.Proof.Costs.KeyLight
import Rime.Mldsa87.Proof.Costs.Plan
open Rime.Mldsa87.Keygen
noncomputable section
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {cost : T.Req → ℕ} {α : Type}
def weights : Keygen.Op T ⊕ Empty → ℕ := Sum.elim weight fun e => e.elim
theorem weighs_alone {p : Mid T α} {n : ℕ} (h : Weighs weight p n) : Weighs weights (alone p) n :=
  h.via fun _ => weighs_call _ le_rfl
theorem weighs_keyed {p : Mid T α} {n : ℕ} (h : Cost p n) (l : n ≤ 200 * (G.width + 1) ^ 2) : Weighs weight p (keyWork G) :=
  (weighs_of_calls h weight_le).mono (by rw [keyWork, Nat.mul_comm]; exact Nat.mul_le_mul_right _ l)
theorem inner_calls (y : Keygen.Op T ⊕ Empty) (t : Last T) :
    Law.Calls (every Dealt.Call.isOra) ((bottom T C' ld).inner Nothing y t) (weights y) := by
  rcases y with y | e
  · exact Hop.Made.calls_of_spends (spends_right (P := fun _ _ => True) (by rw [low_every]; exact Law.calls_iff.1 (finish_calls y t)))
  · exact e.elim
theorem weighs_step (a : Held G) {p : Prog (Ask G T.P) (Ask.Reply T.A) α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Weighs weight ((p.via (a.answer (T := T))).via pub) n := by
  have u : Weighs (fun _ => 1) p n := by simpa using weighs_of_calls (k := 1) h fun _ => le_rfl
  refine (u.via (ω' := fun z : Ora T => weight (.pub z)) fun x => ?_).via fun z => weighs_call _ le_rfl
  cases x
  exacts [weighs_call _ le_rfl, weighs_call _ le_rfl, trivial, trivial]
theorem weighs_serve (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x)) (x : Call T) (s : Up T) :
    Weighs weight (serve C' ld r x s) (price C' ld r cost x s) := by
  unfold price
  split_ifs with e
  · obtain ⟨y, e⟩ := e; rw [e]; trivial
  cases x with
  | ora z => exact weighs_keyed (cost_map _ (cost_call _)) (by nlinarith [Nat.zero_le G.width])
  | name p => trivial
  | start i =>
    rw [serve]; split
    · exact weighs_keyed (cost_ite (cost_map _ (cost_upStart ..)) (cost_pure _)) (by rw [Nat.max_zero]; nlinarith [Nat.zero_le G.width])
    · trivial
  | step m x =>
    rw [serve]; split
    · exact weighs_keyed (cost_bind (cost_run (cost_upStep ..)) fun o => cost_map _ (cost_elim (cost_run (cost_upSpill ..)) fun _ => cost_pure _))
        (by simp only [Nat.max_zero, sq]; nlinarith [Nat.zero_le G.width])
    · trivial
  | recover i x =>
    rw [serve]; split
    · split_ifs
      · refine (Weighs.bind (m := (G.width + 6) * width G) (weighs_light (cost_upRecover ..) (light_upRecover ..))
          fun o => Weighs.map _ ?_).mono (le_of_eq (by ring))
        cases o
        · exact weighs_light (cost_text (cost_opened ..))
            (light_text (Shape.few_then (light_check ..) fun _ => light_unbox ..))
        · trivial
      · trivial
    · trivial
  | request n l y =>
    rw [serve]; dsimp only; split
    · rename_i g a h
      rw [if_pos ⟨_, h⟩]; exact (weighs_step a (hc ..)).map _
    · exact Weighs.map _ (weighs_call _ (Nat.zero_le _))
    · trivial
  | away i x =>
    rw [serve]; split_ifs
    · exact (weighs_light (cost_text (cost_away ..)) (light_text (light_away ..))).map _
    · trivial
theorem weighs_first (i) : Weighs weights ((upper C' ld T r).first i) (keyWork G) := by
  refine weighs_alone (weighs_keyed (cost_bind (cost_each fun _ => cost_ite (cost_run (cost_text (cost_H _))) (cost_pure _))
    fun _ => cost_pure _) ?_)
  have := n_le (G := G); rw [Nat.max_zero]; nlinarith
theorem weighs_last (f : Forgery G) (s : Up T) : Weighs weights ((upper C' ld T r).last f s) (keyWork G) :=
  weighs_alone (weighs_keyed (cost_run (costO_bind (costO_mk (cost_pure _)) fun _ => costO_bind (cost_text (cost_check ..)) fun _ =>
    costO_bind (cost_claim ..) fun _ => costO_bind (costO_discard (costO_mk (cost_pure _))) fun _ => costO_pure _))
    (by nlinarith [Nat.zero_le G.width]))
theorem mine_of_billed (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
    {p : Prog (Call T) Call.Reply (Forgery G)} {s : Up T} {t : Last T} {n N : ℕ}
    (h : Billed (upper C' ld T r) Call.isOra (price C' ld r cost) p s n) (l : n + keyWork G ≤ N) :
    (toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) p (s, t) N := by
  induction p generalizing s t n N with
  | ret f =>
    exact Law.calls_bind.2 ((spends_weighed (m := 0) inner_calls (weighs_last f s) (spends_none _) t (by omega)).imp fun _ _ _ => trivial)
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    change if x.isOra then ∀ y, Billed (upper C' ld T r) Call.isOra (price C' ld r cost) (k y) s n else
      price C' ld r cost x s ≤ n ∧ Law.Spends (fun _ => false) ((upper C' ld T r).host x s) 0 fun y _ =>
        Billed (upper C' ld T r) Call.isOra (price C' ld r cost) (k y.1) y.2 (n - price C' ld r cost x s) at h
    show if x.isOra then ∀ y, (toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) (k y) (s, t) N else
      Law.Spends (every Dealt.Call.isOra) ((toDealt T C' ld r).host x (s, t)) N fun y m =>
        (toDealt T C' ld r).Mine Call.isOra (every Dealt.Call.isOra) (k y.1) y.2 m
    split_ifs at h ⊢
    · exact fun y => ih y (h y) l
    · have := h.1
      exact Law.spends_map.2 ((spends_weighed (m := n - price C' ld r cost x s + keyWork G) inner_calls
        (weighs_alone (weighs_serve hc x s)) h.2 t (by omega)).imp fun y _ e => ih _ e.1 e.2)
theorem keyOwn : KeyOwn := fun G T C' ld _ r cost _ hc A n h i => by
  refine Law.spends_bind.2 (spends_right (Law.spends_map.2 fun _ _ => ?_))
  exact Law.spends_map.2 ((spends_weighed (m := n + keyWork G) inner_calls (weighs_first _) (h _) _ (by omega)).imp
    fun y _ e => mine_of_billed hc e.1 e.2)

theorem billed_of_calls {w : ℕ} (hw : ∀ y, cost y ≤ w) {p : Prog (Call T) Call.Reply (Forgery G)} {s : Up T} {a b n : ℕ}
    (ha : Law.Calls (fun x => !x.isOra && !Call.isRequest x) p a) (hb : Law.Calls Call.isRequest p b) (l : a * keyWork G + b * w ≤ n) :
    Billed (upper C' ld T r) Call.isOra (price C' ld r cost) p s n := by
  induction p generalizing s a b n with
  | ret f => trivial
  | draw q k ih => exact fun c hc => ih c (ha c hc) (hb c hc) l
  | ask x k ih =>
    show if x.isOra then ∀ y, Billed (upper C' ld T r) Call.isOra (price C' ld r cost) (k y) s n else
      price C' ld r cost x s ≤ n ∧ Law.Spends (fun _ => false) ((upper C' ld T r).host x s) 0 fun y _ =>
        Billed (upper C' ld T r) Call.isOra (price C' ld r cost) (k y.1) y.2 (n - price C' ld r cost x s)
    have a₁ : (!x.isOra && !Call.isRequest x).toNat ≤ a := ha.1
    have b₁ := hb.1
    have m (c d : ℕ) (u : ℕ) : (u - c) * d ≤ u * d := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    split_ifs with o
    · exact fun y => ih y (ha.2 y) (hb.2 y) ((Nat.add_le_add (m ..) (m ..)).trans l)
    have e : price C' ld r cost x s ≤ (!x.isOra && !Call.isRequest x).toNat * keyWork G + (Call.isRequest x).toNat * w := by
      unfold price
      split_ifs
      · exact Nat.zero_le _
      cases x
      case ora => exact absurd rfl o
      case request n l y => dsimp only; split_ifs <;> simp [Call.isRequest, hw]
      case away => have := width_small (G := G); simp only [Call.isRequest, Call.isOra, keyWork]; simp; nlinarith [Nat.zero_le G.width]
      case recover =>
        have := Nat.mul_le_mul (show 69 * G.width + 22 ≤ 200 * (G.width + 1) ^ 2 by nlinarith [Nat.zero_le G.width])
          (show width G ≤ 8 * G.width + 80 by have := width_small (G := G); omega)
        simpa [Call.isRequest, Call.isOra, keyWork] using this
      all_goals simp [Call.isRequest, Call.isOra]
    have s₁ := Nat.sub_mul a (!x.isOra && !Call.isRequest x).toNat (keyWork G); have s₂ := Nat.sub_mul b (Call.isRequest x).toNat w
    have t₁ := Nat.mul_le_mul_right (keyWork G) a₁; have t₂ := Nat.mul_le_mul_right w b₁
    exact ⟨by omega, (spends_none _).imp fun y _ _ => ih y.1 (ha.2 y.1) (hb.2 y.1) (by beta_reduce; omega)⟩
theorem kinds : Kinds := fun _ _ _ _ _ _ _ _ _ _ hw ha hb _ =>
  (spends_none _).imp fun y _ _ => billed_of_calls hw (ha y.1) (hb y.1) le_rfl
end Rime.Mldsa87.Costs
