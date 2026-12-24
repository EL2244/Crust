import Refine.Seed.Proof.SessionRound.Code
import Refine.Seed.Proof.SessionTop.Bounds
import Refine.Seed.Proof.SessionTop.Tied
import Refine.Seed.Proof.SessionTop.Ext

/-! # SessionRound: the game on the public calls, from the inner game -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionRound.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop
open Refine.Seed.SessionTop.Proof Refine.Seed.SessionTop.Proof.Wrap Refine.Seed.SessionTop.Proof.Machine
open _root_.Seed.Tree (prob)

variable {Pr α : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {secret : Wide → Array U8 64#usize}

theorem screen_calls (o : CCall st G → Bool) (c : CCall st G) (s) : (screen c s).Calls o (o c).toNat := by
  cases c <;> first | exact calls_map _ (calls_call _ le_rfl) | skip
  unfold screen
  dsimp only
  split
  · trivial
  · exact calls_map _ (calls_call _ le_rfl)

theorem shield_calls {𝒜 : Adversary st G α} {o n} (h : 𝒜.Calls o n) : (shield 𝒜).Calls o n := by
  have := calls_serve (o₁ := o) (o₂ := fun _ => false) (o₃ := fun _ => false) (o' := o) (a := 1) (b := 0) (h := screen)
    (fun x s _ => by simpa using screen_calls o x s) h (calls_none 𝒜) (calls_none 𝒜) ∅
  exact calls_map _ (by simpa using this)

theorem shield_counted {𝒜 : Adversary st G α} {q c D} (h : Counted 𝒜 q c D) : Counted (shield 𝒜) q c D :=
  ⟨shield_calls h.1, shield_calls h.2.1, shield_calls h.2.2⟩

variable (real : Bool) (y : CDraws st G)
/-- The inner game as a host on its list of calls. -/
def inner (c : CCall st G) (cs : List (CCall st G)) : c.Reply × List (CCall st G) := ((worldOf y cs).reply real c, c :: cs)
/-- The wrapper's answers and state under the inner game, with the calls that it has passed on. -/
def joint (c : CCall st G) (u : Finset Pr × List (CCall st G)) : c.Reply × Finset Pr × List (CCall st G) :=
  let r := ev (inner real y) (screen c u.1) u.2
  (r.1.1, r.1.2, r.2)
abbrev after (xs : List (CCall st G)) := _root_.Seed.Tree.run (joint real y) (∅, []) xs

theorem plain_screen (c : CCall st G) (s) : Plain (screen c s) := by
  cases c <;> first | exact Plain.map (Plain.call _) | skip
  unfold screen
  exact Plain.ite (Plain.pure _) (Plain.map (Plain.call _))

theorem shield_eq (𝒜 : Adversary st G α) (E : α → (y : CDraws st G) → World y → Prop) : cPlay real (shield 𝒜) E =
    (prob (fun y xs x => (joint real y x (after real y xs)).1) 𝒜 fun a y xs => E a y (worldOf y (after real y xs).2)).toReal := by
  unfold cPlay _root_.Seed.chance prob shield
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_map, PMF.map_comp, ← _root_.Seed.Tree.law_joined (inner real ω) screen (joint real ω)
    (fun x s t => law_ev _ (plain_screen x s) t) (fun a u => E a ω (worldOf ω u.2)) (∅, []) 𝒜 []]
  rfl

theorem joint_round (π b) (u : Finset Pr × List (CCall st G)) : joint real y (.round π b) u = if π ∈ u.1 then (none, u) else
    if Kept st ((worldOf y u.2).reply real (.round π b)) then (some (.inr .TooFew), insert π u.1, .round π b :: u.2)
    else ((worldOf y u.2).reply real (.round π b), u.1, .round π b :: u.2) := by
  unfold joint screen Kept
  dsimp only
  split
  · rfl
  · rw [ev_map, ev_call]; dsimp only [inner]; split <;> rename_i h <;> simp only [h, if_true, if_false]

/-- The public game follows the inner game under the wrapper. -/
def Follows (O : Outer y) (u : Finset Pr × List (CCall st G)) : Prop :=
  O.shut = u.1 ∧ O.W.ghost = (worldOf y u.2).ghost ∧ ∀ π ∉ u.1, O.W.code π = (worldOf y u.2).code π

variable {real y} (fit : Fit st G secret) (ap : Apart st G (vkOf y))
include fit ap

theorem follows_step {O : Outer y} {u} (c : CCall st G) (h : ¬ (worldOf y (joint real y c u).2.2).ghost.met) :
    ¬ (worldOf y u.2).ghost.met ∧ (Follows y O u →
      O.reply secret real c = (joint real y c u).1 ∧ Follows y (O.step secret c) (joint real y c u).2) := by
  by_cases a : ∃ π b, c = .round π b
  swap
  · have e : joint real y c u = ((worldOf y u.2).reply real c, u.1, c :: u.2) := by
      cases c <;> first | rfl | exact absurd ⟨_, _, rfl⟩ a
    rw [e] at h ⊢
    obtain ⟨-, -, h3, h4⟩ := step_other (worldOf y u.2) c fun π b e => a ⟨π, b, e⟩
    refine ⟨mt h4 h, fun ⟨f1, f2, f3⟩ => ?_⟩
    obtain ⟨⟨g, code⟩, s⟩ := O
    dsimp only at f1 f2 f3
    subst f2
    cases c <;> first | exact absurd ⟨_, _, rfl⟩ a | exact ⟨rfl, f1, rfl, f3⟩
  obtain ⟨π, b, rfl⟩ := a
  rw [joint_round] at h ⊢
  by_cases s : π ∈ u.1
  · rw [if_pos s] at h ⊢
    refine ⟨h, fun f => ?_⟩
    unfold Outer.reply Outer.step
    dsimp only
    rw [f.1, if_pos s, if_neg fun c => c.1 s]
    exact ⟨rfl, f⟩
  rw [if_neg s] at h ⊢
  have h' : ¬ ((worldOf y u.2).step (.round π b)).ghost.met := by split at h <;> exact h
  clear h
  have m := (step_round fit.1 ap _ π b h').1
  refine ⟨m, fun ⟨f1, f2, f3⟩ => ?_⟩
  have k := keeps fit.1 ap u.2 m π
  have w : worldOf y (.round π b :: u.2) = (worldOf y u.2).step (.round π b) := rfl
  generalize worldOf y u.2 = W at *
  have g : (O.W.step (.round π b)).ghost = (W.step (.round π b)).ghost := by unfold World.step; dsimp only; rw [f2]
  have op : Open π O.W b ↔ Open π W b := by unfold Open; rw [f2]
  generalize hA : W.reply real (.round π b) = A
  unfold World.reply at hA
  unfold Outer.reply Outer.step Follows
  dsimp only at hA ⊢
  rw [f1, if_neg s]
  dsimp only
  by_cases o : Open π W b
  swap
  · have : ¬ Halts secret π O.W b := fun c => o (op.1 c.1)
    rw [if_neg o] at hA
    subst hA
    rw [if_neg fun c => o (op.1 c.2), if_neg (mt op.1 o), if_neg this, if_neg (by rintro ⟨_, c, -⟩; cases c), w]
    exact ⟨rfl, rfl, g, fun ρ c => (f3 ρ c).trans (by unfold World.step; dsimp only; rw [if_neg o])⟩
  have nm : ¬ Meets (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) := fun c => h' (by
    unfold World.step moved
    unfold Open at o
    dsimp only
    generalize outcome (keysOf G y.2.1) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) = out at o
    rcases out with _ | _ | _
    · exact absurd rfl o
    all_goals exact .inr c)
  have r := run_out fit ap W O.W f2 (f3 π s) b k nm o
  have other : ∀ ρ ∉ u.1, ρ ≠ π → ∀ x, Function.update O.W.code π x ρ = (W.step (.round π b)).code ρ := fun ρ c ne x => by
    unfold World.step; dsimp only; rw [if_pos o, Function.update_of_ne ne, Function.update_of_ne ne, f3 ρ c]
  rw [if_pos o] at hA
  subst hA
  rw [if_pos ⟨s, op.2 o⟩, if_pos (op.2 o)]
  split at r <;> rename_i t
  · rw [if_pos t, if_pos r.2, w]
    exact ⟨r.1, rfl, g, fun ρ c => other ρ (fun d => c (Finset.mem_insert_of_mem d)) (fun d => c (d ▸ Finset.mem_insert_self ..)) _⟩
  · rw [if_neg t, if_neg r.2, w, r.1]
    refine ⟨rfl, rfl, g, fun ρ c => ?_⟩
    by_cases e : ρ = π
    · subst e; unfold World.step; dsimp only; rw [if_pos o, Function.update_self, Function.update_self, f3 ρ c]
    · exact other ρ c e _

theorem follows (xs) (h : ¬ (worldOf y (after real y xs).2).ghost.met) : Follows y (outerOf secret y xs) (after real y xs) ∧
    ∀ x ys, x :: ys <:+ xs → (outerOf secret y ys).reply secret real x = (joint real y x (after real y ys)).1 := by
  induction xs with
  | nil => exact ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ c => by simp at c⟩
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := follows_step (real := real) (O := outerOf secret y cs) fit ap c h
    obtain ⟨i1, i2⟩ := ih h1
    refine ⟨(h2 i1).2, fun x ys e => ?_⟩
    rcases List.suffix_cons_iff.1 e with e | e
    · cases e; exact (h2 i1).1
    · exact i2 x ys e

omit fit ap

theorem carries : SessionRound.Carries := fun Pr α _ st G 𝒜 => ⟨fun _ _ => shield_calls, fun secret fit real q c D hc E => by
  refine le_trans ?_ (tied Pr α st G fit.1 real (shield 𝒜) q c D (shield_counted hc))
  rw [abs_sub_comm, shield_eq, shield_eq, show oPlay secret real 𝒜 _ = _ from _root_.Seed.Tree.chance_list _ _ _]
  refine (_root_.Seed.Tree.close_along (good := fun y xs => ¬ ((worldOf y (after real y xs).2).ghost.met ∨
    ¬ Apart st G (keysOf G y.2.1))) (fun xs y g => ?_) (fun a xs y g => ?_) 𝒜).trans (by simp only [not_not]; rfl)
  · exact (follows fit (not_not.1 (not_or.1 g).2) xs (not_or.1 g).1).2
  · rw [(follows fit (not_not.1 (not_or.1 g).2) xs (not_or.1 g).1).1.2.1]⟩

theorem on_code : SessionRound.OnCode := fun Pr α _ st G secret fit real 𝒜 q c D hc => by
  refine le_trans ?_ (tied Pr α st G fit.1 real (shield 𝒜) q c D (shield_counted hc))
  rw [shield_eq, show oPlay secret real 𝒜 _ = _ from _root_.Seed.Tree.chance_list _ _ _]
  have drop : ∀ {x z : ℝ} {rep : _root_.Seed.Tree.Rep (CDraws st G) (CCall st G) CCall.Reply},
      |(prob rep 𝒜 fun _ _ _ => False).toReal - x| ≤ z → x ≤ z := fun h => by
    rw [show prob _ 𝒜 (fun _ _ _ => False) = 0 by simp [prob, _root_.Seed.Tree.val_const], ENNReal.toReal_zero, zero_sub,
      abs_neg] at h
    exact (le_abs_self _).trans h
  refine drop ((_root_.Seed.Tree.close_along (good := fun y xs => ¬ ((worldOf y (after real y xs).2).ghost.met ∨
    ¬ Apart st G (keysOf G y.2.1)))
      (fun xs y g => (follows (secret := secret) fit (not_not.1 (not_or.1 g).2) xs (not_or.1 g).1).2) (fun a xs y g => ?_) 𝒜).trans
      (by simp only [not_not]; rfl))
  · have ap := not_not.1 (not_or.1 g).2
    obtain ⟨f1, f2, f3⟩ := (follows (secret := secret) fit ap xs (not_or.1 g).1).1
    refine iff_false_intro fun ⟨π, h1, h2, r, hr, h⟩ => h ?_
    rw [f2] at h1 ⊢
    rw [f3 π (f1 ▸ h2)] at hr
    exact ((keeps fit.1 ap _ (not_or.1 g).1 π).2 h1).2 r hr

theorem bounds : SessionRound.Bounds := by
  intro Pr _ st G secret γ fit hsp
  obtain ⟨B1, B2⟩ := SessionTop.Proof.bounds Pr st G γ fit.1 hsp
  refine ⟨fun real 𝒜 q c D n l hc hn hl => ?_, fun 𝒜 q c D n l m hc hn hl hm => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := B1 real (shield 𝒜) q c D n l (shield_counted hc) (shield_calls hn) (shield_calls hl)
    have C := fun E => (abs_sub_le_iff.1 ((carries Pr Unit st G 𝒜).2 secret fit real q c D hc E)).1
    unfold onGhost at k1 k2 k3 k4
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := C fun _ _ g => _root_.Seed.Session.Real.TwoRecords g.σ
      linarith
    · have := C fun _ y g => _root_.Seed.Session.Real.Untrue (y.1.2.to _) g.σ
      linarith
    · have := C fun _ y g => _root_.Seed.Session.Real.OtherValue (y.1.2.to _) g.σ
      linarith
    · have := C fun _ y g => _root_.Seed.Session.Real.FalseField (y.1.2.to _) g.σ
      linarith
  · have k := B2 (shield 𝒜) q c D n l m (shield_counted hc) (shield_calls hn) (shield_calls hl) (shield_calls hm)
    have C := fun real => (carries Pr Bool st G 𝒜).2 secret fit real q c D hc fun b _ _ => b = true
    rw [Fintype.sum_bool] at k ⊢
    refine (abs_three (C true) k (C false)).trans ?_
    linarith

theorem fit_exists : FitExists := by
  intro X base hb
  obtain ⟨ext, h⟩ := ext_exists X base hb
  exact ⟨fun H => { ext H with hash_kem_seed := fun s => .ok s }, Outside.wideArr,
    fun H hl => ⟨h H hl, fun w => (spec_ok _).2 (Outside.wide_wideArr w)⟩⟩

theorem passes [varve.Ext] : Passes := Session.Proof.Guard.passes
theorem ends [varve.Ext] : Ends := Session.Proof.Guard.ends

end Refine.Seed.SessionRound.Proof
