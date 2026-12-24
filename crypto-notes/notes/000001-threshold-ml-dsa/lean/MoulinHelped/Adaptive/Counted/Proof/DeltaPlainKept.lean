import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyMake
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyParts
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyShowLive
import MoulinHelped.Adaptive.Model.Solver
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
/-! # The move of the kept values of a key generation or plain batch, as a program -/
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Plain
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val MoulinHelped.Adaptive.Code.Early
open Cost.Data (code)
variable {G : Setup}

theorem keptMake_made : Made 6000 fun g => ∀ E (z : Held keep), Ev E z.w (cut (13171, 2741) (Patch.keptMake z.a)) (short 13171) g (2 ^ 37) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have h1 := ev_lower (f := fun n => if n < 128 then (z.a .key (2816 + n)).1 else if n = 128 then 0 else -(z.a .key (2816 + (256 - n))).1)
      (ev_upto (N := 256) (by decide)) fun i _ => seekAs E (pair z.w i.w) _ fp
    have h2 := fun (y : Held (lower 256 fp)) (i : Held (upto 13171)) =>
      have : Ev E _ (slot y.a 0 (i.a - 10017)) fp _ _ := (seekAs E (pair (pair z.w y.w) i.w) (y.a, (0 : ℕ), i.a - 10017)
        (Cost.both (lower 256 fp) (Cost.both (sized 20) (sized 20)))).comp fun u p => slotAt_made.spec E 256 ⟨_, u, p⟩ (Nat.le_refl 256)
      seekAs E (pair (pair z.w y.w) i.w) (if i.a < 21 then (z.a .tieMask i.a).1 else if i.a < 33 then (z.a .seedCoin (i.a - 21)).1
        else if i.a < 5665 then 0 else if i.a < 8481 then (z.a .key (i.a - 5665)).1 else if i.a < 10017 then (z.a .quotient (i.a - 8481)).1
        else if i.a < 10145 then slot y.a 0 (i.a - 10017) else if i.a < 10147 then (z.a .testBits (i.a - 10145)).1
        else if i.a < 13115 then (z.a .macKeys (i.a - 10147)).1 else (z.a .tagTest (i.a - 13115)).1,
        if i.a < 2741 then (if i.a < 1301 then (z.a .tieMask i.a).2 else if i.a < 2629 then (z.a .macKeys (i.a - 1301)).2
          else (z.a .tagTest (i.a - 2629)).2) else 0) twin
    exact (h1.keep fun u p => ev_short (ev_upto (by decide)) (by decide) (fun i l => (h2 ⟨_, u, p⟩ i).as fun _ q => by
      simp only [slot, Nat.mul_zero, Nat.zero_add] at q; rw [cut, if_pos l]; exact q) fun i l => cut_zero l (le_trans (by decide) l)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- A cell of keptBatch, from the place p of its candidate and the attempts a, b and c that it may read. -/
def batchCell (K n p a b c : ℕ) (total : OutputShares) : Twin :=
  if n < 5632 * K then (if p < K then total (.nonce a) (n % 2816) else (0, 0)) else (if n < 5632 * K + 2816 then (total .keyMask (n - 5632 * K)).1
    else if n < 5888 * K + 2816 then (total (.cross b) ((n - (5632 * K + 2816)) % 256)).1 else (total (.noise c) ((n - (5888 * K + 2816)) % 121)).1, 0)
theorem batchCell_eq {K n : ℕ} {l : List ℕ} (e : l.length = K) (hK : K ≤ 32) (h : n < 6130 * K + 2816) (total : OutputShares) :
    cut (6130 * K + 2816, 5632 * K) (Patch.keptBatch K l total) n = batchCell K n (l.idxOf (n / 2816)) (min (l.idxOf (n / 2816)) 31)
      (min ((n - (5632 * K + 2816)) / 256) 31) (min ((n - (5888 * K + 2816)) / 242) 31) total := by
  subst e
  simp only [cut, Patch.keptBatch, batchCell, if_pos h, ← List.idxOf_lt_length_iff]
  split_ifs <;> first | rfl | rw [min_eq_left (by omega)]
theorem keptBatch_made : Made 5000 fun g => ∀ E (z : Held (Cost.both (upto 32) (Cost.both (many (sized 8 : Cost.Rep ℕ) 64) keep))), z.a.2.1.length = z.a.1 →
    Ev E z.w (cut (6130 * z.a.1 + 2816, 5632 * z.a.1) (Patch.keptBatch z.a.1 z.a.2.1 z.a.2.2)) (short (2 ^ 18)) g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E z e => ?_, ?_⟩
  · have hK : z.a.1 ≤ 32 := z.ok.1.2
    have h1 := fun (i : Held (upto (2 ^ 18))) (p : Held (upto 64)) (a b c : Held (upto 31)) =>
      show Ev E (pair (pair (pair (pair (pair z.w i.w) p.w) a.w) b.w) c.w) (batchCell z.a.1 i.a p.a a.a b.a c.a z.a.2.2) twin _ _ by
        unfold batchCell; exact seekAs E _ _ _
    have h2 := fun i : Held (upto (2 ^ 18)) => hold (fun p => batchCell z.a.1 i.a p (min p 31) (min ((i.a - (5632 * z.a.1 + 2816)) / 256) 31)
        (min ((i.a - (5888 * z.a.1 + 2816)) / 242) 31) z.a.2.2) (seekUp' E (pair z.w i.w) (z.a.2.1.idxOf (i.a / 2816)) 64) fun p =>
      hold (batchCell z.a.1 i.a p.a · _ _ _) (seekUp' E _ (min p.a 31) 31) fun a =>
      hold (batchCell z.a.1 i.a p.a a.a · _ _) (seekUp' E _ (min ((i.a - (5632 * z.a.1 + 2816)) / 256) 31) 31) fun b =>
      hold (batchCell z.a.1 i.a p.a a.a b.a · _) (seekUp' E _ (min ((i.a - (5888 * z.a.1 + 2816)) / 242) 31) 31) (h1 i p a b)
    exact (ev_short ((seek E _ (6130 * z.a.1 + 2816)).upto (by omega)) (by decide) (fun i l => batchCell_eq e hK l _ ▸ h2 i)
      fun i l => cut_zero l (by dsimp only; omega)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem cut_cat (n k : ℕ × ℕ) (x y : Vals) : cut (n.1 + k.1, n.2 + k.2) (cat n x y) = cat n (cut n x) (cut k y) := by
  funext i; simp only [cut, cat]; congr 1 <;> split_ifs <;> first | rfl | omega
/-- The move of the kept values. -/
def keptOf (t : Task G) (r : Broadcast G) (total : OutputShares) : Vals := if t.attempts = 0 then Patch.keptMake total
  else cat (6130 * t.attempts + 2816, 5632 * t.attempts) (Patch.keptBatch t.attempts (lives t r) total) (total .macKeys)
/-- The same, cut to the counts. -/
def keptMove (t : Task G) (r : Broadcast G) (total : OutputShares) : Vals := cut (t.plan.kept, t.plan.keptModQ) (keptOf t r total)
theorem keptMove_made : Made (2 ^ 16) fun g => ∀ (G : Setup) E β (t : Task G) (r : Broadcast G) (total : OutputShares) u₁ u₂ u₃, view t u₁ →
    common β r u₂ → keep total u₃ → t.slots = 0 → Squared t r → Ev E (pair (pair u₁ u₂) u₃) (keptMove t r total) (short (2 ^ 18)) g (2 ^ 38) := by
  apply Exists.intro; refine ⟨fun G E β t r total u₁ u₂ u₃ h₁ h₂ h₃ hk hs => ?_, ?_⟩
  · have : Has view t u₁ := ⟨h₁⟩
    have : Has (common β) r u₂ := ⟨h₂⟩
    have h1 := ev_pair (seek E (pair (pair u₁ u₂) u₃) t.attempts)
      (ev_pair (seekAs E _ ((List.range t.candidates).filter (· ∉ r.audited)) (many (sized 8) 64)) (ev_snd h₃))
    have : Has keep total u₃ := ⟨h₃⟩
    have h2 := fun (x : Held (short (2 ^ 18))) => seekAs E (pair (pair (pair u₁ u₂) u₃) x.w)
      (cat (6130 * t.attempts + 2816, 5632 * t.attempts) x.a (cut t.macCount (total .macKeys))) (short (2 ^ 18))
    unfold keptMove keptOf; rw [kept_eq h₁.ok, keptq_eq h₁.ok]
    exact ((seek E _ (t.attempts = 0)).branch (fun _ => test_zero)
      (fun e => (ev_snd h₃).comp fun u p => (keptMake_made.spec E ⟨_, u, p⟩).as fun _ q => by
        simp only [if_pos e]; exact q.le (by decide))
      fun e => (h1.comp (e' := cut (6130 * t.attempts + 2816, 5632 * t.attempts) (Patch.keptBatch t.attempts (lives t r) total)) fun u p => keptBatch_made.spec E ⟨_, u, p⟩
        (lives_length ⟨hs.2.1.trans (Task.audits_plain hk).symm, Task.cands_plain hk ▸ hs.2.2⟩)).keep fun u p => (h2 ⟨_, u, p⟩).as fun _ q => by
          simp only [if_neg e]; exact cut_cat (_, _) t.macCount _ _ ▸ q).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Plain
