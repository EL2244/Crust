-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineCoins`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyRound
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineRows
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgStub
import MoulinMajority.Adaptive.Counted.Proof.Code.RunNatCoin
import MoulinMajority.Adaptive.Static.Proof.Packed.FlowSteps
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeCoins
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeCount
open Cost Moulin MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {l : ℕ → ℕ} {y : ℕ → Broadcast G}

abbrev Heard := ℕ → ℕ → Fp × Fp
abbrev Tossed := ℕ → Option (ℕ → Fp)
def bitsOf (x : Ctx G) : Replay.Signs := (attemptGroups x.t, 1, 0, 3 * polysPerVector x.t, vOut x 4)
def fed (x : Ctx G) : Heard := fun m j => if m < 6 ∧ j < 8192 then (0, vOut x (m + 5) j) else 0
def tossing (x : Ctx G) : Program Fp Tossed := noiseAndMasks (bitsOf x).1 (Replay.tryBits (bitsOf x))
theorem claims_short (F : Facts x.t) (h : 5 ≤ n) (h' : n ≤ 11) : (claimsAt x.t n).length ≤ if n = 11 then 4096 else 8192 := by
  have := claims_len F coins_prof (n := n) (by simp; omega)
  have := F.T_le
  interval_cases n <;> simp_all <;> omega
attribute [local irreducible] Program.Maps in
theorem stands (F : Facts x.t) {R : Heard} (hR : ∀ i < 6, R i = fed x i) : ∀ m ≤ 6,
    (prog x.t (m + 1)).Maps (hvL x) (fun a c => c = coinMap (hvL x) a) (reach R m 0 (tossing x))
  | 0, _ => by
    have e : prog x.t 1 = noiseAndMasks (attemptGroups x.t) fun g j => out x.t 4 (3 * polysPerVector x.t + 764 * g + j) := by
      simp only [prog, program]
    rw [reach_zero, e, tossing]
    exact maps_coins (hvL x) rfl _ _ _ fun i j => by rw [Replay.tryBits, bitsOf]; dsimp only; rw [one_mul, zero_add]; exact hv_out.symm
  | m + 1, hm => by
    have h := stands F hR m (by omega)
    obtain ⟨k, hk, -⟩ := claims_prof F coins_prof (n := m + 5) (by simp; omega)
    have hl := claims_short F (n := m + 5) (by omega) (by omega)
    rw [if_neg (by omega)] at hl
    change prog x.t (m + 1) = _ at hk
    rw [Frame.prog_succ hk, reach_succ]
    rw [hk] at h
    obtain ⟨_, _, e, -⟩ | ⟨e, -⟩ | ⟨c, k₁, k', e, e', g⟩ := h.cases <;> cases e
    rw [e', reach, reach_zero, Nat.zero_add, hR m (by omega), List.length_map]
    convert g _ using 2
    rw [List.map_map]
    exact List.map_congr_left fun j q => by rw [fed, if_pos ⟨by omega, (List.mem_range.1 q).trans_le hl⟩]; rfl
theorem claims_coins (F : Facts x.t) (h : 5 ≤ n) (h' : n ≤ 11) :
    ∃ c k, reach (fed x) (n - 5) 0 (tossing x) = .step c k ∧ claimsV x n = c.map fun z => (z.pairs, z.v) := by
  have g := stands F (fun _ _ => rfl) (n - 5) (by omega)
  obtain ⟨k, hk, -⟩ := claims_prof F coins_prof (n := n) (by simp; omega)
  rw [show n - 5 + 1 = n - 4 by omega, hk] at g
  obtain ⟨_, _, e, -⟩ | ⟨e, -⟩ | ⟨c, k₁, k', e, e', -⟩ := g.cases <;> cases e
  exact ⟨_, _, e', by rw [claimsV, List.map_map]; rfl⟩
def clear (x : Ctx G) (l : ℕ → ℕ) (z : Vals) (s j : ℕ) : Fp × Fp := if j < 4096 then
  ((z (x.t.slots * j + s)).1, (if j < 2 * attemptGroups x.t then 0 else vTie x l 11 j s) + (z (x.t.slots * j + s)).1) else 0
def result : Program Fp α → Option α | .done b => some b | _ => none
def endsV (x : Ctx G) (y : ℕ → Broadcast G) (s : ℕ) : Option Tossed := (ends x.t y s).map (coinMap (hvL x))
theorem hv_got : hv x (got x.t y s j).2 = (if j < 2 * attemptGroups x.t then 0 else vTie x (candidateOf x.t (y 3)) 11 j s) +
    ((y 11).word (x.t.slots * j + s)).1 := by
  have e (a : Affine) (z : Fp) : hv x (a + z • (1 : Affine)) = hv x a + z := congrArg (hv x a + ·) (mul_one z)
  simp only [got, e]; split_ifs <;> rfl
theorem ends_eq (F : Facts x.t) : endsV x y s =
    result (reach (Function.update (fed x) 6 (clear x (candidateOf x.t (y 3)) (y 11).word s)) 7 0 (tossing x)) := by
  have h := stands F (R := Function.update (fed x) 6 (clear x (candidateOf x.t (y 3)) (y 11).word s))
    (fun i e => Function.update_of_ne e.ne ..) 6 le_rfl
  obtain ⟨k, hk, -⟩ := claims_prof F coins_prof (n := 11) (by simp)
  have hl := claims_short F (n := 11) (by omega) le_rfl
  rw [if_pos rfl] at hl
  change prog x.t 7 = _ at hk
  rw [endsV, ends, reach_succ]
  rw [hk] at h ⊢
  obtain ⟨_, _, e, -⟩ | ⟨e, -⟩ | ⟨c, k₁, k', e, e', g⟩ := h.cases <;> cases e
  have g' := g ((List.range (claimsAt x.t 11).length).map (got x.t y s))
  rw [e', reach, reach_zero, Nat.zero_add, Function.update_self, List.length_map]
  rw [List.map_map, List.map_congr_left (g := clear x (candidateOf x.t (y 3)) (y 11).word s) fun j q => by
    rw [clear, if_pos ((List.mem_range.1 q).trans_le hl), ← hv_got]; rfl] at g'
  dsimp only
  obtain ⟨_, _, e, e', rfl⟩ | ⟨e, e'⟩ | ⟨_, _, _, e, e', -⟩ := g'.cases <;> rw [e, e'] <;> rfl

def ready (x : Ctx G) (w : Val) : Prop := _root_.Cost.both (Replay.signs 16) replies (bitsOf x, fed x) w
theorem ready_made : Made 6000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u → Ev E u x ready g (2 ^ 35) := by
  apply Exists.intro; refine ⟨fun G E x u h => ?_, ?_⟩
  · have F := h.out.ok.facts
    have h1 := ev_table (N := 2 ^ 22) (f := vOut x 4) (r := fp) (ev_upto (E := E) (v := u) (by decide)) (fun i _ => seek E _ _) fun i e => by
      rw [vOut, vA, vG, pt_far h.out _ (by omega), pt_far h.out _ (by split_ifs <;> omega), add_zero]; exact Blank.out
    have h2 := fun m : Held (upto 6) => ev_table (N := 8192) (f := fun j => if j < 8192 then ((0 : Fp), vOut x (m.a + 5) j) else 0)
      (r := _root_.Cost.both fp fp) (ev_upto (E := E) (v := pair u m.w) (by decide))
      (fun i e => (seekAs E _ ((0 : Fp), vOut x (m.a + 5) i.a) (_root_.Cost.both fp fp)).as fun _ p => by rwa [if_pos e])
      fun i e => by rw [if_neg (by omega)]; exact Blank.out
    have h3 := ev_table (N := 6) (f := fed x) (r := table (_root_.Cost.both fp fp)) (ev_upto (E := E) (v := u) (by decide))
      (fun m e => (h2 m).as fun _ p => by unfold fed; simpa only [e, true_and] using p) fun m e => by
        unfold fed; simp only [not_lt.2 e, false_and, if_false]; exact (Blank.out : table (_root_.Cost.both fp fp) (0 : ℕ → Fp × Fp) _)
    exact ((ev_pair (ev_pair (seek E u (attemptGroups x.t)) (ev_pair oneP (ev_pair (seekAs E u (0 : Fp) fp)
      (ev_pair (seekAs E u (3 * polysPerVector x.t) (_root_.Cost.sized 32)) h1)))) h3).as (e' := x) (r' := ready) fun _ => id).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem claims_made : Made (2 ^ 18 + 10000) fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) u₁ u₂ u₃, pk x u₁ → ready x u₂ → upto 11 n u₃ → 4 ≤ n →
    Ev E (pair (pair u₁ u₂) u₃) (claimsV x n) (many line (2 ^ 18)) g (9 * 2 ^ 33 + 100) := by
  apply Exists.intro; refine ⟨fun G E x n u₁ u₂ u₃ h₁ h₂ h₃ e => ?_, ?_⟩
  · have F := h₁.ok.facts
    have : Has (upto 11) n u₃ := ⟨h₃⟩
    have h1 := (use3 (ev_at' (v := pair (pair u₁ u₂) u₃) (E := E) (.comp .fst (.comp .snd .fst)) 5 h₂.1) (ev_at' (.comp .snd (.comp .snd .fst)) 5 h₂.2)
      (seekTo E _ (n - 5) 64) (g := .comp coinsAt_made.code (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))) fun _ _ _ p₁ p₂ p₃ =>
        Replay.Ev.shift (m := 9) rfl (coinsAt_made.spec E 16 _ _ _ (pair _ (pair _ _)) (by omega) ⟨p₁, p₂, p₃⟩))
    have h2 := fun z : Held (many claim 8192) => ev_turn ((ev_id (E := E) z.ok).revMap (f := fun c => (c.pairs, c.v)) (s := line)
      (c' := .pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))) (m' := 9) fun y => ⟨pair _ _, _, rfl, ⟨y.ok.1, y.ok.2.1⟩, le_rfl⟩)
    have h3 : ¬ n = 4 → Ev E (pair (pair u₁ u₂) u₃) (claimsV x n) (many line (2 ^ 18)) _ _ := fun e' => by
      obtain ⟨c, k, e₁, e₂⟩ := claims_coins F (n := n) (by omega) h₃.2
      have hl : c.length ≤ 8192 := by
        have := claims_short F (n := n) (by omega) h₃.2
        have := congrArg List.length e₂
        simp only [claimsV, List.length_map] at this
        split_ifs at * <;> omega
      rw [e₂]
      exact ((h1.comp (r' := many claim 8192) (e' := c) (c' := .snd) (m' := 1) fun u p =>
        ⟨_, _, rfl, by change ahead _ (reach _ _ _ (tossing x)) u at p; rw [e₁] at p; exact p.2.le hl, le_rfl⟩).comp (e' := c.map fun z => (z.pairs, z.v)) fun u p => h2 ⟨c, u, p⟩).as
        fun _ p => p.le (p.1.trans (by norm_num))
    exact ((seek E (pair (pair u₁ u₂) u₃) (n = 4)).branch (fun _ => test_zero)
      (fun e' => (four_made.spec G E x u₁ ⟨h₁⟩).inRound.inRound.as fun _ p => by rw [e']; exact p) h3).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_result {p : Program Fp α} {r : _root_.Cost.Rep α} (h : Ev E v p (ahead r) c m) :
    Ev E v (result p) (maybe r) (.comp (.ite .fst (.num 0) (.pair (.num 1) .snd)) c) (m + 6 + 1) := h.comp fun u g => by
  cases p with
  | done b => exact ⟨_, _, run_else (by rw [← g.1]; rfl) rfl, holds_some g.2, le_rfl⟩
  | fail => exact ⟨_, _, run_then rfl (by rw [show u.fst = _ from g]; simp) rfl, holds_none, by decide⟩
  | step _ _ => exact ⟨_, _, run_then rfl (by rw [g.1]; simp) rfl, holds_none, by decide⟩
theorem clear_made : Made 6000 fun g => ∀ (G : Setup) E (x : Ctx G) l (z : Vals) (s : ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ → Has vals z u₃ →
    Has (upto 63) s u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (clear x l z s) (table (_root_.Cost.both fp fp)) g (2 ^ 26) :=
  ⟨_, fun G E x l z s _ _ _ _ _ _ _ _ => (ev_table (N := 4096) (ev_upto (by decide)) (fun i e => (seekAs E _ ((z (x.t.slots * i.a + s)).1,
    (if i.a < 2 * attemptGroups x.t then 0 else vTie x l 11 i.a s) + (z (x.t.slots * i.a + s)).1) (_root_.Cost.both fp fp)).as fun _ p => by rwa [clear, if_pos e])
    fun i e => by rw [clear, if_neg (by omega)]; exact Blank.out).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def slotted (x : Ctx G) : _root_.Cost.Rep (ℕ → Option Tossed) := lower x.t.slots (maybe Replay.tossed)
theorem ends_made : Made (2 ^ 18 + 8000) fun g => ∀ (G : Setup) E (x : Ctx G) (y : ℕ → Broadcast G) u₁ u₂ u₃ u₄, pk x u₁ → ready x u₂ →
    lives (candidateOf x.t (y 3)) u₃ → vals (y 11).word u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (endsV x y) (slotted x) g (2 ^ 40 + 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun G E x y u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have : Has pk x u₁ := ⟨h₁⟩
    have h1 := fun (s : Held (upto 63)) (R : Held replies) (z : Held (table (_root_.Cost.both fp fp) : _root_.Cost.Rep (ℕ → Fp × Fp))) =>
      seekAs E (pair R.w z.w) (Function.update R.a 6 z.a) replies
    have h2 := fun s : Held (upto 63) => use2 (e := Function.update (fed x) 6 (clear x (candidateOf x.t (y 3)) (y 11).word s.a)) (ev_at' (v := pair (pair (pair (pair u₁ u₂) u₃) u₄) s.w) (E := E)
      (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 h₂.2) (use4 (seek E _ x) (ev_at' (.comp .snd (.comp .fst .fst)) 5 h₃)
        (ev_at' (.comp .snd .fst) 3 h₄) (ev_snd s.ok) fun _ _ _ _ p₁ p₂ p₃ p₄ => clear_made.spec G E x _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩)
      fun u u' p p' => h1 s ⟨_, u, p⟩ ⟨_, u', p'⟩
    have h3 := fun s : Held (upto 63) => ev_result ((ev_pair (ev_at' (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 h₂.1)
      (ev_pair (h2 s) ((ev_num 7 4).upto (N := 64) (by omega)))).comp fun u p => coinsAt_made.spec E 16 _ _ _ u (by omega) p)
    exact (ev_lower (seek E _ x.t.slots) fun s _ => (h3 s).as fun _ p => by rw [ends_eq F]; exact p).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
