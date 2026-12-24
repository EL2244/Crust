import SpongeKem.PointTop
import SpongeJoin.Top
import ByRun.Join
import Adaptive.Model
/-! Security over five oracles. q counts all queries, z.q the first chunks of SHAKE256. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
open Perm (SpreadAt advKemAt advOpenAt meet)
open E2E.Fig

theorem budget_le {Q A α : Type} {c c' : Q → Nat} (hc : ∀ q, c' q ≤ c q) {T : Prog Q A α} {n : Nat} (h : Budget c T n) : Budget c' T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (hc q) h.1, fun a => (ih _ (h.2 _)).mono (by have := hc q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem mean_nn (G : Env → Tbl → PP Bool) : 0 ≤ mean goodPads fun E τ => runP (G E τ) ind :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
theorem arA {a b c d : Rat} (h : a + (b + c) ≤ d) : 0 + (a + b) + c ≤ d := by grind
theorem arR {r a b c d : Rat} (h : r + a + b + c ≤ d) : r + (a + b) + c ≤ d := by grind
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  (hR : ∀ _ : Kit, ∃ Rep, Refines code room Rep ∧ Blind Rep) {m q : Nat} {W : Num → Com} {z : Size} {γ ε : Rat}
  (hm : Stays W m) (hγ : SpreadAt γ ε) (hq : q ≤ 2 ^ 252) (hz : z.q ≤ q) (hn : z.n ≤ 2 ^ 59)
include hR in
theorem cost_of (e : Entry) : ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n := (hR (kit fun _ _ => 0)).elim fun _ x => @Refines.cost (kit _) _ _ _ x.1 e
include hR hm hγ hq hz hn
attribute [local irreducible] forger koH AG.koAll2 rprog rprogA conv convA routed routedA padR padA simP AG.simP tblLaw envLaw kemProgA
theorem secure_of (hW : ∀ d, (W d).Fit) (A : Adv XQ) (h0 : A.Budget Cmd.isXof q) (hh : A.Budget isHead z.q) (h1 : A.Budget Cmd.isCall z.n)
    (h2 : A.Budget Cmd.isMake z.k) (h3 : A.Budget Cmd.isKeyRun z.r) (h4 : A.Budget Cmd.isKeygen z.g) :
    let few := z.q + 2 ^ 33 * (z.n + 1); let all := q + 2 ^ 33 * (z.n + 1); let R := reduce code room m W A z
    succ (codeMachine code) W Fips.verify A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds few z.n) +
      advKemAt z.k z.r R.kem + delta γ all z.n (z.k * z.r) + meet z.k few + 2 * ε) ∧
    (∀ sb M t, (R.solve sb M t).Budget (fun _ => 1) few) ∧ ∀ O, (R.kem O).Budget (fun | .ek _ => 0 | _ => 1) (2 ^ 9 * z.n) := by
  have hC := cost_of hR
  have w := fun E O => padR_within (room := room) (W := W) hC (setupOf W) E O A h0 hh h1
  have w' := fun E O => (inner_within O (w E O)).2 E
  have hf := fun K => SK.onlyH_forged (K := K) (SG.Spent (setupOf W) z.g)
  have t := model_le (cap := z.lim.cap) (c := ⟨z.n, z.k, z.r⟩) ⟨hm.1, stays_setup hW hm.2⟩ (by dsimp only; omega) hγ (gameP code W · · A) _
    (fun E τ j => padR_mix code room E τ j W _ A) w fun E τ Ω hE hτ => (hR (kit (kor τ Ω))).elim fun _ x =>
      @game_under code room _ W (kit (kor τ Ω)) x.1 E τ Ω hE ⟨hτ, rfl⟩ hW z A h1 h2 h3 h4
  have b := fun E O => ((hops2 (mlkemAt O)).ref codec (setupOf W) (z.per m).lim.cap z.n z.k z.r false (by omega)).2.2 _
    (fun E => conv O (routed O (padR code room W (setupOf W) E O A))) E _ _ (w' E O).1 (w' E O).2.2.1
  have x : E2E.Within (fun E => .coin (tblLaw padLaw E) fun O => simP (mlkemAt O) codec (setupOf W) (z.per m).lim.cap z.n z.k z.r false
      (fun E => conv O (routed O (padR code room W (setupOf W) E O A))) E) _ _ := fun E => ⟨fun O _ => (b E O).1, fun O _ => (b E O).2⟩
  have u := zero_loss hopKL tier62 (show 8 * z.n ≤ _ by omega) (by omega) (by omega)
    (unforgeable (wide (setupOf W) (z.per m).lim.cap) (z.per m).lim.cap holds1025 false _ x)
  replace u := arS Rat.natCast_nonneg (seeds_le (a := z.q + 2 ^ 33 * (z.n + 1)) (n := z.n) rfl (by omega) _ _) u
  have d := fun x l => arR (small_le hγ.1 (N := q + 2 ^ 31 * z.n + 2 ^ 15 * (2 * z.n)) (a := q + 2 ^ 33 * (z.n + 1)) (x := x) (n := z.n)
    (c := z.k * z.r) (by omega) l (by omega))
  refine ⟨arT (to_pt hC hW A h0 h1) (factor_le (by omega)) (mean_nn _) (bytes_nn ..) t u (d _ (by omega)) (meets_le _ (by omega)),
    fun sb M v => ?_, fun O => ?_⟩
  · exact ((asks_of (fun E j => (hopC _ _ false E j _ _).1 _ (x E).1 (x E).2) (Nat.le_refl _)).2.1 sb M v).mono (by omega)
  · have e := kemProg_enc codec _ fun E => SK.F.rprog_enc (setupOf W) z.lim.cap z.n false (Borne (setupOf W))
      (fun E => conv O (routed O (padR code room W (setupOf W) E O A))) _ (hf _) (envOf O E) (w' _ O).2.2.2
    have e' := kemProg_dec codec _ fun E => ((hopFair _ codec (setupOf W) z.lim.cap z.n false (Borne (setupOf W)) _
      (fun E => conv O (routed O (padR code room W (setupOf W) E O A))) _ (hf _)).2 (envOf O E) _ _ _ (w' _ O).2.1 (w' _ O).2.2.1 (w' _ O).2.2.2).2.2.2
    refine (budget_le (fun x => ?_) (e.add e')).mono (by omega)
    cases x <;> exact Nat.le_refl _
theorem secureA_of {ν : Nat} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (A : AdvA (Cmd XQ) Forgery) (h0 : A.Budget (·.cost Cmd.isXof 0) q)
    (hh : A.Budget (·.cost isHead 0) z.q) (h1 : A.Budget (·.cost Cmd.isCall 1) z.n) (h2 : A.Budget (·.cost Cmd.isMake 0) z.k)
    (h3 : A.Budget (·.cost Cmd.isKeyRun 0) z.r) (h4 : A.Budget (·.cost Cmd.isKeygen 0) z.g) (h5 : A.Budget (·.cost Cmd.isFirst 0) z.u) :
    let few := z.q + 2 ^ 34 * (z.n + 1); let all := q + 2 ^ 34 * (z.n + 1); let R := reduceA code room m W A z
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds few z.n) +
        checks z ν + advOpenAt z.k z.r R.kem + deltaA γ all z.n (z.k * z.r) + meet z.k few + ε) ∧
    (∀ sb M t, (R.solve sb M t).Budget (fun _ => 1) few) ∧ ∀ O, (R.kem O).Budget OQ.isUse (2 ^ 9 * z.n) ∧ (R.kem O).Budget OQ.isTest all := by
  have hC := cost_of hR
  have fit := fun d => (hW d).1
  have w := fun E O => padA_within (room := room) (W := W) hC E O A h0 hh h1
  have w' := fun E O => (inner_withinA O (setupOf W) (w E O)).2 E
  have t := model_leA (cap := z.cap) (c := ⟨z.n, z.k, z.r⟩) ⟨hm.1, stays_setup fit hm.2⟩ (by dsimp only; omega) hγ
    (gamePA (over1 fun _ _ _ _ => ()) code W () · · A (strictA code)) _ (fun E τ j => padA_mix code room E τ j W A) w
    fun E τ Ω hE hτ => (hR (kit (kor τ Ω))).elim fun _ x =>
      @game_underA code room _ W (kit (kor τ Ω)) x.1 E τ Ω hE ⟨hτ, rfl⟩ fit z x.2 A h1 h2 h3 h4 h5
  have b := fun O => (AG.hopsA (mlkemAt O)).refB codec (setupOf W) (z.per m).cap z.n z.k z.r false _
    (fun E => convA O (routedA O (setupOf W) (padA code room E O W A))) _ _ _ _ (w' · O)
  obtain ⟨x, e, s, y⟩ := AG.lower AG.hopsL End.one_ok (sets_wide (setsOf hW) (z.per m).cap) (z.per m).cap
    (A := fun E => .coin (tblLaw padLaw E) fun O => AG.simP (mlkemAt O) codec (setupOf W) (z.per m).cap z.n z.k z.r false
      (fun E => convA O (routedA O (setupOf W) (padA code room E O W A))) E) fun E => ⟨fun O _ => (b O E).1, fun O _ => (b O E).2⟩
  simp only [succ3, prog3N_one] at y
  rw [checks_eq] at s
  refine ⟨arT (to_ptA hC fit A h0 h1) (factor_le (by omega)) (mean_nn _) (bytes_nn ..) t
    (arC Rat.natCast_nonneg (AG.tail holds1025 tier62 (show 8 * z.n ≤ _ by omega) (by omega) _ x e s y) (seeds3_le (by omega))
      (le_of_eq' (Rat.add_zero _).symm))
    (arA (Rat.le_trans (Rat.add_le_add_left.2 (byteLoss_le (by omega) (by omega))) (smallA_le hγ.1 (by omega)))) (meets_le _ (by omega)),
    fun sb M v => ((AG.asks2 a1025 _ _ x (Nat.le_refl _)).2.1 sb M v).mono (by omega), fun O => ?_⟩
  have H := AG.hopsU (mlkemAt O)
  have n := fun E => H.count (setupOf W) z.cap z.n false (fun _ _ => False) _
    (fun E => stopA (convA O (routedA O (setupOf W) (padA code room E O W A)))) (fun _ _ _ _ => .ret false) E _ _ (fun _ _ _ _ => trivial)
    (AG.stopA_bud (w' E O).2.1) (AG.stopA_bud (w' E O).2.2.1)
  simp only [← AG.map_false] at n
  exact ⟨((H.bud codec (.coin envLaw _) _).2.2 fun E _ => (n (envOf O E)).2.2.2).mono (by omega),
    ((H.bud codec (.coin envLaw _) _).1 fun E _ => (n (envOf O E)).2.1).2.2.mono (by omega)⟩
end Threshold.Moulin.Ora
