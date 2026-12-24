import Rime.Mldsa87.Witness.Live.Fine
import Rime.Mldsa87.Witness.Live.KeyWorld
import Rime.Mldsa87.Witness.Live.SignDealt
import Rime.Mldsa87.Witness.Live.SignFlip
import Rime.Mldsa87.Witness.Live.SignNarrow
import Rime.Mldsa87.Witness.Live.SignStep
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Stamped Rime.Mldsa87.Ctl
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
structure Rowed (ρ : Row) : Prop where
  (slot : ∀ j, slotWidth ρ j ∈ widths) (piece : pieceWidth ρ ∈ widths ∧ 0 < ρ.dist.v₁) (few : ρ.slots ≤ 256) (pos : 0 < ρ.K) (lam : 0 < ρ.lam)
  (filt : admissible ρ.filt (sampleInBall fine)) (check : keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt 0)
  (accepts : ∀ c, accept ρ.Z ρ.L ρ.lnMZ c 0 0 (fun _ => 0)) (most : 1 ≤ ρ.most) (wb : ρ.wb = 8) (eb : ρ.eb = 12)
  (loud : narrow (fun _ => loud ρ) = false)
abbrev world (n : ℕ) (C : Finset (Fin n)) (h : Fin n) (F : Prf) (Qs : ℕ) : World n := ⟨C, h, toyScheme, toyKem, F, 99, 99, 99, 99, Qs⟩
abbrev F (ρ : Row) (stop : Bool) : Prf := toyF (pieceWidth ρ) (slotWidth ρ) fun c _ => if c = 2 ∧ stop = false then 1 else 0
variable {ρ : Row} {W : World ρ.n}
abbrev Wd (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (Qs : ℕ) (stop : Bool) : World ρ.n := world ρ.n C h (F ρ stop) Qs
theorem Rowed.zero (h : Rowed ρ) (W : World ρ.n) : Zero (setting ρ W) :=
  ⟨draw_gauss h.piece.2 ▸ samp_zero _ h.piece.1, by simp only [Row.keeps, h.check, Bool.or_true], fun _ _ => h.check⟩
def sess (ct : Dig) (dg : Digits ρ) : (x : Stamped.Point ρ W) → x.Ans
  | .handle r => B.take 64 r | .commit _ _ sd => (B.take 64 sd, 0) | .nonce _ j => const (.ofNat 256 j) | .session .. => ct
  | .digits .. => dg | .offset .. => Classical.arbitrary _ | .token .. | .stamp .. | .challenges .. | .coin .. | .mask .. => 0
theorem sess_support (ct dg) (x : Stamped.Point ρ W) : sess ct dg x ∈ x.law.support := by cases x <;> exact mem_unif _
def hand (ct : Dig) (dg : Digits ρ) : Handler (signer ρ W)
  | .h x => sess ct dg x | .f y => hash fine y | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
def body0 (ρ : Row) : Body ρ := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
theorem body_of : Body.of (fun _ => some 0) = some (body0 ρ) := by simp [Body.of, body0]
def tok (u : Dig) (S : SignerSet (setting ρ W)) : Token ρ W := ⟨u, S, 0, 0, 0, body0 ρ⟩
theorem take_zero (m n : ℕ) : B.take m (0 : B n) = 0 := by funext i; simp [B.take, B.slice]
theorem low_zero {n : ℕ} (k : ℕ) : low k (0 : B n) = true := by simp [low, le, B.take, B.slice]
theorem low_one_work : low 8 (1 : Dig) = false := by decide
theorem low_one_stop : low 12 (1 : Seed) = false := by decide
theorem draw_zero (hl : Rowed ρ) (j) : ρ.draw j (zeroStr (slotWidth ρ j)) = some 0 := samp_zeroStr _ (hl.slot j)

variable {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {Qs : ℕ} {stop : Bool} (ct : Dig) (dg : Digits ρ)
  (g : Group (setting ρ (Wd C h Qs stop))) (a : Share (setting ρ (Wd C h Qs stop))) (w : Switch)
theorem coin_eq (lab) : hand (W := Wd C h Qs stop) ct dg (.own (.abort lab)) = if stop then 0 else 1 := by
  simp only [hand, use_abort]; cases stop <;> funext i <;> simp [Block.cut]
theorem token_eq (u salt S) : tokenOf (hand ct dg) g a u salt S (body0 ρ) = tok u S := by
  have e : ∀ x : Seed, x = 0 → (⟨u, S, 0, x, B.take 64 x, body0 ρ⟩ : Token ρ (Wd C h Qs stop)) = tok u S := fun _ e => by
    rw [e, take_zero]; rfl
  exact e ((F ρ stop).use 0 (.seed 0)) ((use_seed (pieceWidth ρ) (slotWidth ρ) _ 0 0).trans (funext fun i => by simp [Block.cut]))
theorem commit_ok (hl : Rowed ρ) (r : Room) (hr : r.offer ∧ r.commit) (u S o) (f : Seed) (hi : w.member → a.i ∈ S.1) :
    (some (0, shown g.A (body0 ρ), B.take 64 f), ⟨if w.offer then some (B.take 64 f) else some u, some (tok u S, none)⟩,
      [.offer, .commit]) ∈ (fixed (hand ct dg) (stepWith g a w r (.commit u 0 S) ⟨some u, o⟩)).support := by
  have := commits (hand ct dg) g a w r hr u 0 S o f (body0 ρ) hi (by
    rw [← body_of]
    refine congrArg Body.of (funext fun j => ?_)
    have e : (const (.ofNat 256 j) 0).val = j := Nat.mod_eq_of_lt (j.2.trans_le hl.few)
    simp only [hand, sess, use_nonce, e, draw_zero hl])
  rwa [token_eq] at this
variable (u : Dig) (S : SignerSet (setting ρ (Wd C h Qs stop))) (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes)
theorem pads_eq (j) : (pads (hand ct dg) g (tok u S) c sd j).1 = if j ∈ S.1 then B.take 64 (sd j) else c.cms j := by
  by_cases e : j ∈ S.1
  · rw [if_pos e]; unfold pads; rw [if_pos (show j ∈ (tok u S).S.1 from e)]; rfl
  · rw [if_neg e]; unfold pads; rw [if_neg (show j ∉ (tok u S).S.1 from e)]
def msg0 (ctr : B 2) (ctx M : Bytes) : Bytes := format ((0 : Dig).bytes ++ ctr.bytes ++ ctx) M
def mark (ctx M : Bytes) : Fin 256 := if ctx.length + M.length = 1 then 2 else 1
theorem mu_eq (hn : ctx.length + M.length < 900) : muAt (hand ct dg) g (tok u S) c sd ctr ctx M = const (mark ctx M) := by
  have l : (msg0 ctr ctx M).length = 68 + (ctx.length + M.length) := by simp [msg0, format, B.bytes]; omega
  refine (ev_mu fine _ _ (fun _ => rfl) g.pk (msg0 ctr ctx M) (by omega) (by omega)).trans (congrArg const ?_)
  unfold mark; rw [l]; split_ifs <;> first | rfl | omega
abbrev zAt := (outAt (hand ct dg) g a (tok u S) c sd ctr ctx M).2
abbrev ptsAt := pointsAt (hand ct dg) g a (tok u S) c sd ctr ctx M
theorem out_ok (hl : Rowed ρ) (hE : a.E = fun _ => 0) (hn : ctx.length + M.length < 900) (m) : (zAt ct dg g a u S c sd ctr ctx M m).isSome ∧
    ∃ y, (m.val, (const (mark ctx M)).bytes ++ w1Encode y) ∈ ptsAt ct dg g a u S c sd ctr ctx M := by
  obtain ⟨y, hy⟩ : ∃ y, (outAt (hand ct dg) g a (tok u S) c sd ctr ctx M).1 m =
      some ⟨(const (mark ctx M)).bytes ++ w1Encode y, List.replicate 64 (mark ctx M), chal fine (mark ctx M)⟩ := by
    simp only [outAt, answers, ev_bind, ev_each, ev_pure, mu_eq ct dg g u S c sd ctr ctx M hn, pointAt]
    exact ⟨_, ev_pick fine _ _ (fun _ => rfl) hl.filt _ _⟩
  have hz : (zAt ct dg g a u S c sd ctr ctx M m).isSome := by
    simp only [outAt, answers, ev_bind, ev_each, ev_pure] at hy
    have e (lab) : hand (W := Wd C h Qs stop) ct dg (.own (.coins lab)) = fun _ => 0 := by
      simp only [hand, use_coins]
    have x0 : (tok u S).body.x m = 0 := rfl
    simp only [zAt, outAt, answers, ev_bind, ev_each, ev_pure, hy, Option.elim_some, Stamped.share, own, ev_call, e, hE, shareOf_zero, x0,
      hl.accepts, if_true, Option.isSome_some]
  exact ⟨hz, y, point_mem _ g a _ c sd ctr ctx M hy hz⟩
theorem passes {r : Room} {u' : Dig} (h₁ : w.handle → u = u') (h₂ : w.short → ctx.length ≤ 189) (h₃ : M.length ≤ ρ.most)
    (h₄ : w.seeds → ∀ j ∈ S.1, B.take 64 (sd j) = c.cms j) (h₅ : w.work → low ρ.wb ct) (h₆ : w.narrow → narrow fun _ => dg)
    (h₇ : w.cap → r.bind ct) : Passes (hand ct dg) g w (tok u S) c sd ctr ctx M r u' :=
  ⟨h₁, h₂, h₃, fun t j => by rw [pads_eq]; split_ifs with e; exacts [h₄ t j e, rfl], h₅, h₆, h₇⟩
theorem sign_ok (hl : Rowed ρ) (hs : stop = false) {r u'} (p : Passes (hand ct dg) g w (tok u S) c sd ctr ctx M r u') (o) :
    (some (zAt ct dg g a u S c sd ctr ctx M), ⟨o, if w.spent then none else some (tok u S, some c)⟩,
      [.bind S ct (msg0 ctr ctx M), .answer ct (ptsAt ct dg g a u S c sd ctr ctx M)]) ∈
    (fixed (hand ct dg) (stepWith g a w r (.sign u' sd ctr ctx M) ⟨o, some (tok u S, some c)⟩)).support := by
  refine mem_ev ((ev_sign _ g a w _ c sd ctr ctx M p o).trans ?_)
  subst hs
  rw [coin_eq, hl.eb]
  exact if_neg (by simp [low_one_stop])
theorem sign_stops (hs : stop = true) {r u'} (p : Passes (hand ct dg) g w (tok u S) c sd ctr ctx M r u') (o) :
    (some fun _ => none, ⟨o, if w.spent then none else some (tok u S, some c)⟩, []) ∈
    (fixed (hand ct dg) (stepWith g a w r (.sign u' sd ctr ctx M) ⟨o, some (tok u S, some c)⟩)).support := by
  refine mem_ev ((ev_sign _ g a w _ c sd ctr ctx M p o).trans ?_)
  subst hs
  rw [coin_eq]
  exact if_pos (low_zero _)
end Rime.Mldsa87.Live.Sign
