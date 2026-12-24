import Cost.Proof.StepPick
import Rime.Counted.Proof.Lattice.Host
open Cost Rime.Core
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
variable {E : Library} {δ : ENNReal} {v a : Val} {c c' c'' : Code} {b m m' n B f g A : ℕ} {x : Caps} {φ : Fees} {how : Write} {s : Core.State}

def Goes (x : Caps) (s : Core.State) (h : ℕ) : Prop := ¬ s.dealt = none ∧ ¬ s.lost ∧ s.atts.length < na x ∧ 1 ≤ h
theorem draw_no {m} {t : Try (.cells x.ρ.t)} (h : ¬ Goes x s t.h) : Core.answer (frame x) m (.draw t) s = pure (none, s) := by
  simp only [Core.answer]
  cases e : s.dealt with
  | none => rfl
  | some d => exact if_neg fun q => h ⟨by simp [e], q.1, q.2.1, q.2.2.2.1⟩
theorem draw_yes (y : Scene x) (g : s.g = none) (e : s.dealt = some (y.2.1, y.2.2.1)) (e' : s.A = y.1) (h : ¬ s.lost) (h' : s.atts.length < na x) :
    Core.answer (frame x) (.loop how) (.draw (tryOf y)) s = drawn how s y := by
  simp only [Core.answer, e]
  refine (if_pos ⟨h, h', rfl, Nat.le_add_left .., le_rfl⟩).trans (bind_congr fun cs => ?_)
  rw [g, e', attempt_eq]
  simp only [map_eq, assoc, pure_then]
  exact bind_congr fun | none => by rw [← e, ← g, ← e']; rfl | some _ => by rw [← e, ← g, ← e']; rfl
theorem exEq {Q α : Type} {R : Q → Type} {J : Port Q R} {p p' : Prog Q R α} {r : _root_.Cost.Rep α} (e : p = p') (h : _root_.Cost.Ex E δ J v p' r c m) :
    _root_.Cost.Ex E δ J v p r c m := e ▸ h
theorem exBranch {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {T : Prop} (h : Ev E v T (sized b) c m)
    (yes : T → _root_.Cost.Ex E δ J v p r c' n) (no : ¬ T → _root_.Cost.Ex E δ J v p r c'' n) : _root_.Cost.Ex E δ J v p r (.ite c c' c'') (m + n + 1) :=
  ⟨Sim.test h (fun _ l q => (yes q).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩)
    fun _ l q => (no q).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩⟩
abbrev asking (t : ℕ) : _root_.Cost.Rep (Dig × Wrap t × ℕ × Pair × Vec 6 Fq) := both exact (both exact (both (upto 5) (both (pairs 20) exact)))
theorem scene_made : Made 300 fun c => ∀ E x r (s : Core.State) (y : Scene x) p t, s.dealt = some (y.2.1, y.2.2.1) → s.A = y.1 →
    asking 1 (y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.2.1 + 1, y.2.2.2.2.2.2.2, y.2.2.2.2.2.1) p → held r s t →
    Ev E (pair p t) y scene c 240200 := by
  apply Exists.intro; refine ⟨fun E x r s y p t e e' hp ht => ?_, ?_⟩
  · have hd := ht.2.2.2.2.1
    simp only [stateParts, e] at hd
    have h₁ : Ev E (pair p t) () (fun _ u => u = pair t.snd.snd.fst t.snd.snd.snd.snd.fst.snd) (.pair (.comp .fst (.comp .snd (.comp .snd .snd)))
      (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))) 21 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h₂ : Ev E (pair p t) y.2.2.2.2.2.2.1 exact (ap .sub (.comp .fst (.comp .snd (.comp .snd .fst))) (.num 1)) 16 := by
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> simp only [Val.fst, Val.snd, Op.run] <;> have := hp.2.2.1.1 <;> simp only [Val.fst, Val.snd] at this <;> rw [this]
      · rfl
      · have : (y.2.2.2.2.2.2.1.val + 1).size ≤ 3 := Nat.size_le.2 (by have := y.2.2.2.2.2.2.1.isLt; omega)
        simp only [Val.nat, Nat.size_one]; omega
    have h₃ := (show Ev E (pair p t) _ _ (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 from ⟨_, _, rfl, hp.2.2.2.1, le_rfl⟩).comp
      (loadPair_made.spec 20 E _)
    refine ((((h₁.two (h₂.two h₃)).keep (y := y) (r' := scene) (m' := 70) (c' := .pair (.comp .fst (.comp .fst .snd))
      (.pair (.comp .fst (.comp .snd (.comp .fst .snd))) (.pair (.comp .snd (.comp .snd (.comp .fst .snd))) (.pair (.comp .fst (.comp .fst .fst))
      (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))
        (.comp .snd .snd))))))) ?_))).le (by omega)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q, q'⟩
    exact ⟨_, _, rfl, ⟨e' ▸ ht.2.2.1, hd.2.1, hd.2.2, hp.1, hp.2.1, hp.2.2.2.2, q, q'⟩, by decide⟩
  · exact Sized.out.trans (by decide +kernel)
variable (x) in
theorem goes_made : Made 400 fun c => ∀ E φ [Lends E x φ] r (s : Core.State) (z : Dig × Wrap 1 × ℕ × Pair × Vec 6 Fq) p t,
    asking 1 z p → held r s t → Ev E (pair p t) (Goes x s z.2.2.1) (sized 2) c 1000 :=
  ⟨_, fun E φ L r s z p t hp ht => by
    have : Has _ z p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    have : Ev E (pair p t) s.atts.length (sized 272) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))) 15 :=
      ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized ht.2.2.2.2.2.2.1), le_rfl⟩
    have : Ev E (pair p t) (na x) (sized 265) _ _ := (ev_cst le_rfl (na_lt L)).as fun _ q =>
      ⟨q.1, q.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (na_lt L))⟩
    exact Ev.le (by unfold Goes; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem once_le : storeSteps how + steerSteps + pickSteps + 1351200 ≤ trySteps := by cases how <;> decide +kernel
variable (x) in
theorem draw_made (how) : Made (typedText + 64500) fun c => Used how → ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] B f g a A (s : Core.State)
    (z : Try (.cells x.ρ.t)) p t, (x.tries + 1) * (trySteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) ≤ A →
    z.V = x.ρ.V → z.D = x.ρ.L → z.M = Core.rowM x.ρ → z.u = 0 → asking 1 (z.mu, z.off, z.h, z.e, z.w) p → inner x how a s t →
    ∃ k, _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair p t) (Core.answer (frame x) (.loop how) (.draw z) s)
      (both drawReply (after x how a A s k)) c (1010 + k) := by
  refine ⟨.ite (goes_made x).code (.comp (drawn_made x how).code (.pair .snd scene_made.code)) (.pair (.num 0) .snd),
    fun U E φ L δ _ B f g a A s z p t hA e₁ e₂ e₃ e₄ hp h => ⟨if Goes x s z.h then A else 0, upTo' (exBranch
      (n := 3 + if Goes x s z.h then A else 0) ((goes_made x).spec E φ _ s _ p t hp h.2) (fun q => ?_) fun q => ?_) (by omega)⟩,
    Sized.out.trans (by simp only [Nat.size_zero]; omega)⟩
  · obtain ⟨mu, off, k, V, D, M, e, u, w⟩ := z
    obtain ⟨q₁, q₂, q₃, q₄⟩ := id q
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 q₁
    obtain _ | k := k
    · cases q₄
    have l : k < 5 := hp.2.2.1.2
    cases e₁; cases e₂; cases e₃; cases e₄
    rw [if_pos q]
    refine exEq (draw_yes (x := x) (s.A, d.1, d.2, mu, off, w, ⟨k, l⟩, e) h.1.1 hd rfl q₂ q₃) <| upTo' (from2 (ev_snd h)
      (scene_made.spec E x _ s (s.A, d.1, d.2, mu, off, w, ⟨k, l⟩, e) p t hd rfl hp h.2) fun t u => (drawn_made x how).spec U E φ δ B f g a A s _ t u q₂ q₃)
      (by have := once_le (how := how); rw [Nat.add_mul x.tries 1] at hA; omega)
  · rw [draw_no q, if_neg q]
    have H : Ev E (pair p t) (none, s) (both drawReply (after x how a A s 0)) (.pair (.num 0) .snd) 3 := ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, h, le_rfl⟩, le_rfl⟩
    exact upTo' (Ex.pure (h := H)) (by omega)
def outer (r : _root_.Cost.Rep Core.State) : _root_.Cost.Rep Core.State := fun s t => r s t.snd ∧ t.fst = t.snd.fst.fst
abbrev headed : Code := .pair .fst (.pair (.comp .fst (.comp .fst .snd)) .snd)
variable (x) in
theorem host_made (how) : Made (typedText + 68600) fun c => Used how → ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] B f g a A φ' (z : Core.Call (.cells x.ρ.t))
    (s : Core.State) p t, (x.tries + 1) * (trySteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) ≤ A → ¬ z.isOra →
    (corePort x φ').call z (.inl p) → outer (inner x how a) s t →
    ∃ k, _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair p t) (Core.answer (frame x) (.loop how) z s)
      (both ((corePort x φ').reply z) (outer (after x how a A s k))) c (18800 + k) := by
  refine ⟨.comp headed (.comp (pick (.comp .fst .fst) [.id, .comp (deal_made x how).code (.pair (.comp .snd .fst) .snd),
    .comp (draw_made x how).code (.pair (.comp .snd .fst) .snd), .comp (peeking_made x how).code (.pair (.comp .snd .fst) .snd)] 0)
    (.pair .fst (.comp .snd .snd))), fun U E φ L δ _ B f g a A φ' z s p t hA hz hc h => ?_,
    Sized.out.trans (by norm_num [size_log]; omega)⟩
  obtain ⟨_, ⟨⟩, ⟨⟨rfl, -⟩, hc⟩, -⟩ := hc
  suffices H : ∃ k, _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair (code z) t.snd) (Core.answer (frame x) (.loop how) z s)
      (both ((corePort x φ').reply z) (after x how a A s k)) _ (18780 + k) by
    obtain ⟨k, H⟩ := H
    exact ⟨k, upTo' ((H.after (k := 5) rfl).recode fun y => (⟨_, _, rfl, ⟨y.ok.1, y.ok.2, rfl⟩, le_rfl⟩ : Ev E _ _ _ headed 9))
      (by omega)⟩
  cases z with
  | f y => exact absurd rfl hz
  | deal rest => exact ⟨_, upTo' (Ex.pick (k := 1) (m := 3) rfl rfl ((Ex.pure (h := (deal_made x how).spec E a A rest s _ h.1)).after (k := 5) rfl))
      (by simp only [Nat.size_one]; omega)⟩
  | draw z =>
    obtain ⟨k, H⟩ := (draw_made x how).spec U E φ δ B f g a A s z (code (z.mu, z.off, z.h, z.e, z.w)) _ hA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      ⟨rfl, rfl, ⟨rfl, hc.2.2.2.2.1⟩, ⟨rfl, hc.2.2.2.2.2⟩, rfl⟩ h.1
    exact ⟨k, upTo' (Ex.pick (k := 2) (m := 3) rfl rfl (H.after (k := 5) rfl)) (by rw [show Nat.size 2 = 2 by decide]; omega)⟩
  | peek n i =>
    exact ⟨0, exEq (peek_eq n i) <| upTo' (Ex.pick (k := 3) (m := 3) rfl rfl ((Ex.pure (h := (peeking_made x how).spec E a A (n, i) s (code (n, i)) _
      ⟨⟨rfl, Nat.succ_le_succ (Nat.size_le.2 hc.1)⟩, rfl, hc.2.le⟩ h.1)).after (k := 5) rfl)) (by rw [show Nat.size 3 = 2 by decide]; omega)⟩
end Rime.Counted.Lattice
