import Rime.Counted.Hedged.Proof.Plan
import Rime.Counted.Proof.Claims.Form
import Rime.Counted.Proof.Claims.Lend
import Rime.Counted.Proof.Library.Run.Loop
import Rime.Counted.Proof.Library.SoundTermGame
import Rime.Proof.Identity.Game.ShakeFormat
open Cost Rime.Identity Rime.Shake.Identity
noncomputable section
set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
namespace Rime.Counted.Hedged
open Classical Finset Common Rime.Keygen Rime.Counted
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif sample)
open Rime.Shake (Hash Ans Coded root_mono headed_mono lift lawU)
open Rime.Shake.Identity (hedged)
open Rime.Shake.Identity.Formatted (oracle passes pr_random)
open Rime.Bound (pos_under)
open Cost.Data (code)

section
variable {L : ℕ} {VK σ : Type} (S : Coded L VK σ)
def answers (c : Hash ⊕ Bytes) (s : Formatted.Kept VK σ) : Shake.Code L (Two (Ans L) (fun _ => Option σ) c × Formatted.Kept VK σ) :=
  (fun r => (r.1, s.1, s.2.1, r.2)) <$> oracle S s.1 c s.2.2
def verdict (a : Bytes × σ) (s : Formatted.Kept VK σ) : Shake.Code L Bool :=
  (fun P : Prop => decide (P ∧ a.1 ∉ s.2.2.map Prod.fst)) <$> passes S s.2.1 a.1 a.2
theorem hedged_game (X : VK → Prog (Hash ⊕ Bytes) (Two (Ans L) fun _ => Option σ) (Bytes × σ)) : Shake.Identity.hedged S X = (Game.on (lawU L)
    (do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, [])) (answers S) (verdict S)).chance X := by
  have run (xi : Key) (vk : VK) (p : Prog (Hash ⊕ Bytes) (Two (Ans L) fun _ => Option σ) (Bytes × σ)) (l) :
      (p.serve (oracle S xi) l >>= fun r => (fun P : Prop => decide (P ∧ r.1.1 ∉ r.2.map Prod.fst)) <$>
        passes S vk r.1.1 r.1.2) = p.serve (answers S) (xi, vk, l) >>= fun r => verdict S r.1 r.2 := by
    induction p generalizing l with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
    | ask c k ih =>
      show ((oracle S xi c l >>= fun r => (k r.1).serve _ r.2) >>= _) =
        (answers S c (xi, vk, l) >>= fun r => (k r.1).serve (answers S) r.2) >>= _
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, answers, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1 r.2)
  refine (pr_random ..).trans (Eq.trans ?_ (Hop.chance_on ..).symm)
  refine congrArg (fun p => (lazy (lawU L) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun xi => ?_))
  show (fun P : Prop => decide P) <$> ((S.key xi >>= fun vk => (pure (vk, xi) : Shake.Code L (VK × Key))) >>= fun k =>
      (X k.1).serve (oracle S k.2) [] >>= fun r => passes S k.1 r.1.1 r.1.2 >>= fun P =>
        pure (P ∧ r.1.1 ∉ r.2.map Prod.fst)) =
    (S.key xi >>= fun vk => (pure (vk, xi, vk, []) : Shake.Code L (VK × Formatted.Kept VK σ))) >>= fun y =>
      (X y.1).serve (answers S) y.2 >>= fun r => verdict S r.1 r.2
  simp only [_root_.map_bind, ← run, bind_pure_comp, Functor.map_map, bind_map_left]
  exact congrArg _ (funext fun vk => congrArg _ (funext fun r => congrArg (· <$> _) (funext fun P => decide_eq_decide.2 Iff.rfl)))
end
variable {x : Caps} {D : Val → PMF ℤ}
theorem hedged_near (H : Hyps x D) {A A' : B 2592 → Prog _ (Hedges x.L) (Bytes × Bytes)}
    (h : ∀ i, (code i).size ≤ 2 ^ 18 → Close (2 ^ 23) 0 (A i) (A' i)) : Shake.Identity.hedged x.S A ≤ Shake.Identity.hedged x.S A' := by
  obtain ⟨⟨i, -⟩, hash, sign, -⟩ := Witness.fits x D H.met
  rw [hedged_game, hedged_game]
  refine (chance_near (ρ := 2 ^ 23) (ε := 0) (e := 0) (lawU x.L) _ _ _ (fun _ => True) (fun _ => True) (fun y _ => h y (i y))
    (fun _ _ => ⟨trivial, trivial⟩) ?_ zero_le le_rfl).trans_eq (add_zero _)
  rintro (z | m) s T - r hr
  · exact ⟨trivial, hash z _⟩
  · refine ⟨trivial, ?_⟩
    have l : Leaves (fun o : Option Bytes => (code o).size ≤ 2 ^ 23) ((Shake.Identity.coded x.S).sign s.1 m) := by
      change Leaves _ (Option.elim _ _ _)
      cases unformat m
      · exact (show 1 ≤ 2 ^ 23 by decide)
      · exact fun rnd => sign _ _ _ rnd
    obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((lazyT_map ..).subst (motive := fun p : PMF _ => r ∈ p.support) hr)
    obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((lazyT_map ..).subst (motive := fun p : PMF _ => k ∈ p.support) hk)
    exact leaves_of_path l k' hk'

variable {H H' : Family x ℝ} {a : ℝ} {b : ℕ} {v : Gains}
theorem price_le (p : Pos v) (w N : ℕ) {y y' : ℝ} (e : y ≤ y') :
    price x.G w v N 0 y ≤ price x.G w v N 0 y' :=
  add_le_add le_rfl (root_mono (by linarith) ((p _ _).1 _ (by positivity)).1)
theorem side_le (row : x.ρ ∈ Rime.rows) (ok : Bound.Choice.Ok ⟨a, b, x.tries⟩) (l : H.Le H') (p : Pos v) (f : Fresh v) :
    bound x H a b v ≤ bound x H' a b v := by
  have q₁ := pos_under (pos_under p id (Shake.own x.ρ x.b x.N)) (max · 1) 0
  have q₃ := pos_under (pos_under q₁ (· + 1) 0) (Whole.weight true) 0
  have f₃ := (((f.under id (Shake.own x.ρ x.b x.N)).under (max · 1) 0).under (· + 1) 0).under (Whole.weight true) 0
  have s (use) (w N) := sum_le_sum (s := univ \ x.W.C) fun j hj => price_le (x := x) q₃ w N (l.uf use j (mem_sdiff.1 hj).2)
  exact add_le_add le_rfl (root_mono (add_le_add (add_le_add le_rfl (add_le_add (keyed_le row ok l q₃ f₃ (s false _ _))
    (headed_mono (G := x.G) q₃ (s true _ _)))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1)
variable (x) (A : Adversary x)
def swap (H : Family x ℝ) : Family x ℝ :=
  { H with forgery use j := if h : Honest (G := x.G) j then Shake.Identity.hedged x.S (heldUf x use ⟨j, h⟩ A) else 0 }
theorem sum_at (f : HonestParty x.G → ℝ) (g : ℝ → ℝ) :
    ∑ j, g (f j) = ∑ j ∈ univ \ x.W.C, g (if h : Honest (G := x.G) j then f ⟨j, h⟩ else 0) := by
  rw [sum_subtype (p := Honest (G := x.G)) (univ \ x.W.C) (fun j => by simp [Honest])]
  exact sum_congr rfl fun j _ => by rw [dif_pos j.2]
theorem side_held (a : ℝ) (b : ℕ) (v : Gains) :
    Shake.Identity.side (w := wire x.suite) x.S [] x.b x.U x.dl ⟨a, b, x.tries⟩ x.weak A v x.N =
      bound x (swap x A (ended x A (inmost x v))) a b v := by
  have e (use) : ∑ i, Shake.Identity.priced (w := wire x.suite) x.S [] x.b use i A v x.N = ∑ j ∈ univ \ x.W.C,
      price x.G (Share.work x.ρ) (Shake.Identity.inner x.ρ x.b v x.N) (2 * x.N) 0 ((swap x A (ended x A (inmost x v))).forgery use j) :=
    sum_at x (fun j => Shake.Identity.hedged x.S (heldUf x use j A)) _
  simp only [Shake.Identity.side, e, Shake.Identity.inner, Shake.keyed, masked_held, inRun_held x A _ _ (inmost x v)]
  rfl
theorem swap_le {u} {Y : Family x ℝ} (l : (swap x A (held x A)).Le Y) : (swap x A (ended x A u)).Le Y :=
  ⟨l.uf, l.kem, l.prf, l.key, fun r hr => (min_le_left _ _).trans (l.sis r hr)⟩
end Rime.Counted.Hedged
