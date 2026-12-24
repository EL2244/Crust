import Glaze.Committees.Witness.Statement
import Ogive.Witness.Signed
import RimeCapped.Proof.Basics
import Ogive.Proof.Core.Exact
import Ogive.Proof.Attempt.Shapes
import Ogive.Proof.Attempt.Nears
/-! # The game can be won and played -/
noncomputable section
namespace Glaze.Committees.Witness
open Classical Common Common.Hop Function Ogive
open Finset hiding image
open Shared.Games.Roster.Core.Wit
open Shared.Games.Lifted.OneH.Live (Path)
open AllLive.Witness (Can muAt path_true)
open Ogive.Witness (image_zero' draws mem_each choose_two found pick₀ mu₀)
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_call ev_mem mem_unif)

theorem can_accepts {g : Bytes → Out} {k : PK} {msg : Bytes} {s : Sig} {P : Prop → Prop} (w1 : Vec 6 (ZMod 16))
    (hw : (fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (g s.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = w1)
    (hz : size (centred s.z) < 524288 - 196) (hc : s.ct = take 48 (g (muAt g k msg ++ w1Encode w1))) (hh : weight s.h ≤ 55) (hP : ∀ p : Prop, p → P p) :
    Can (V := fun _ => Out) g (accepts call 55 k msg s) P := by
  subst hw
  unfold accepts verify recompute digest
  exact .bind (.bind (.bind (.bind (.call (.bind (.call (.pure (.bind (.call (.pure (.bind (.call (.pure (.pure
    (hP _ ⟨⟨hz, hc⟩, hh⟩)))))))))))))))
theorem forged_eval (g : Bytes → Out) (a : Rho × Mat) {b} (h : Path (V := fun _ => Out) g (Core.forged call (.of a 0) []
    ([], ⟨take 48 (g (muAt g (.of a 0) [] ++ w1Encode 0)), 0, fun _ => false⟩)) b) : b = true := by
  have nd (o : Bytes × Sig) : NoDraw (Core.forged call (.of a 0) [] o) := by
    unfold Core.forged accepts verify recompute digest
    exact fun _ _ _ _ _ _ => trivial
  have can : Can (V := fun _ => Out) g (Core.forged call (.of a 0) [] ([], ⟨take 48 (g (muAt g (.of a 0) [] ++ w1Encode 0)), 0, fun _ => false⟩)) (· = true) := by
    refine .bind (can_accepts 0 ?_ ?_ (by simp only []) ?_ fun p hp => .skip fun _ => .pure (decide_eq_true ⟨hp, by simp⟩))
    · funext i; simp [PK.of, high_form, Mat.app, ringMul, scale, useHint_form, decompose_form, modpm]
    · simp [size, centred]
    · simp [weight]
  have := path_iff.1 (path_true can)
  rw [fixed_eval g (nd _)] at this
  have h' := path_iff.1 h
  rw [fixed_eval g (nd _)] at h'
  exact ((PMF.mem_support_pure_iff ..).1 h').trans ((PMF.mem_support_pure_iff ..).1 this).symm
attribute [local irreducible] Core.forged in
theorem won : Won := by
  intro Γ τ h0 ok
  refine chance_one fun g => ?_
  have z : update (0 : Γ.Party → Pair) Γ.u 0 = 0 := update_eq_self ..
  have c : (Three.model Γ).check (0 : Γ.Party → Pair) 0 := fun S _ g => by simpa [Three.triple, z] using ok
  have v (A) : Core.vector (M := model Γ τ) A 0 (0 : Γ.Party → Pair) = 0 := by simp [Core.vector, Three.model, image_zero']
  rintro ⟨_, y, ⟨a, -, x, hx, rfl⟩, run, fin⟩
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (h0 ▸ show x ∈ Γ.D.piece.support from hx)
  cases run
  obtain ⟨b, hb, e⟩ := path_map_iff.1 fin
  erw [v] at hb
  rw [forged_eval g a hb, Bool.true_and] at e
  exact of_decide_eq_false e c
theorem released : Released := by
  intro Γ τ Λ A s j off mu σ g r hr done z hz
  rw [← path_iff] at hr
  simp only [answer] at hr
  split at hr
  swap
  · cases hr; cases done
  rename_i rest k x _ ha
  split_ifs at hr
  swap
  · cases hr; cases done
  obtain ⟨y, ⟨_, hy, rfl⟩, hr⟩ := path_bind_iff.1 hr
  obtain ⟨p, -, hr⟩ := path_bind_iff.1 hr
  obtain ⟨v, -, rfl⟩ := path_bind_iff.1 hr
  simp only [answer, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hz
  by_cases c : ∃ u ∈ v, τ.Passes u
  swap
  · rw [if_neg c] at hz; cases hz
  rw [if_pos c] at hz
  obtain ⟨u, rfl, pass⟩ := c
  rcases p with _ | p
  · cases hz
  cases hz
  refine ⟨k, x, _, _, p, u, ha, rfl, pass, fun i => ?_, rfl⟩
  have := Ladder.each_support hy i
  split_ifs at this ⊢ with h
  exacts [⟨this, rfl⟩, ⟨(PMF.mem_support_pure_iff ..).1 this, rfl⟩]

attribute [local irreducible] Rime.cells Row.choose w1Encode Common.sampleInBall fine Rime.combine
set_option maxRecDepth 100000
/-- Five parties on the row, of which the last is corrupt, with the toy draws: each count is 1, and E is 0 or 3. -/
abbrev toy : Setting := ⟨five.ρ, draws, 5, 3, ∅, 4, 16⟩
def seats : Three.Kind toy := ⟨![0, 1, 2], by show StrictMono _; decide⟩
def x₀ : Three.Known toy := fun _ => ((), some ())
abbrev g₀ : Bytes → Out := fun _ => fine
def w₀ : Vec 6 Fq := five.ρ.opened 0
theorem cells₀ : (Rime.cells 0 five.ρ.hid w₀).w1 0 = 0 ∧ (Rime.cells 0 five.ρ.hid w₀).o 0 = fun _ => 256 * ((2 : ℕ) : ℤ) := by
  have : w₀ = Rime.openSum 2 0 := by
    funext p
    have z : join (0 : five.ρ.Wrap) (m := 6 * 256) (by decide) p = 0 := by unfold Ogive.join; split <;> rfl
    simp only [w₀, Row.opened, z, Rime.openSum, Pi.zero_apply, ZMod.val_zero]; rfl
  rw [this]; exact Rime.Witness.cells_zero (t := 2) (by decide) _
theorem all_hidden (g : Fin 3) : Three.Hidden seats.1 g := (Three.hidden_iff g).2 (by revert g; decide)
theorem sum₀ : (model toy five.test).sum 0 seats x₀ 0 0 = w₀ := by
  have b : five.ρ.bracket 0 = 0 := by funext p; simp [Row.bracket]
  have h (u) : half 768 u (0 : five.ρ.Value) = 0 := rfl
  have p (i) : five.ρ.part .three 0 i = 0 := by fin_cases i <;> simp [Row.part, Form.part, h, b]
  simp only [Core.Model.sum, Three.model, all_hidden, if_true, zero_add, w₀]
  erw [show (fun g : Fin 3 => (0 : Fin 3 → five.ρ.Value) g) = 0 from rfl]
  simp [p, Form.add]; rfl
theorem vector₀ : Core.vector (M := model toy five.test) 0 0 (0 : toy.Party → Pair) = 0 := by simp [Core.vector, Three.model, image_zero']
theorem can_complete (j : ℕ) (b : Bool) (σ : Core.State (model toy five.test)) (hk : σ.key = some 0) (ha : σ.attempts[j]? = some (seats, x₀, .tossed)) {P}
    (h : P (some (0, some pick₀, some (if b then 0 else -3)), { σ with
      attempts := σ.attempts.set j (seats, x₀, if b then .passed 0 else .done), placed := mu₀ :: σ.placed })) :
    Can (V := fun _ => Out) g₀ (answer five.test (sampled toy) 0 0 (.complete j 0 mu₀) σ) P := by
  have len : mu₀.length = 64 := by simp [mu₀, take]
  have y0 : (0 : Pair) ∈ ((sampled toy).nonce 0).support := by
    have m : some 0 ∈ (draws.nonce 0 <$> draws.coins).support := (PMF.mem_support_map_iff ..).2 ⟨(), (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
    exact (RimeCapped.mem_sure ((PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩)).2 m
  have n1 (y c X) : (1 : ℤ) ∈ ((sampled toy).count y c X).support := by
    obtain ⟨u, hu⟩ := (given draws.noise (·.isSome)).support_nonempty
    obtain rfl := (PMF.mem_support_pure_iff ..).1 (support_given_subset hu)
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hu, rfl⟩
  have val : (fun g : Fin 3 => if g ∈ Three.hiddenSet seats.1 then five.ρ.value (image 0 ((0 : Fin 3 → Pair) g)) else 0) = 0 := by
    funext g p; split_ifs <;> simp [image_zero', Row.value]
  have steer : ev (V := fun _ => Out) g₀ (five.ρ.steer .three call 0 0 mu₀ w₀ 0) = some pick₀ := by
    have s : w₀ + Mat.app 0 (modq (0 : Vec 5 ℤ)) = w₀ := by funext p; simp [Mat.app, ringMul]
    have c : five.ρ.choose .three 0 (Rime.cells 0 five.ρ.hid w₀) (fun _ => sampleInBall fine) = some 0 := by
      unfold Row.choose; exact choose_two (by decide) cells₀.2 AllLive.Witness.fine_filter
    simp only [Row.steer, Row.pickOn, ev_bind, ev_each, ev_map, ev_pure, ev_call, s, c, Option.map_some, pick₀]
  have known (c) : Three.knownCount 0 (0 : toy.Party → Pair) seats.1 x₀ c = 0 := sum_eq_zero fun g hg => absurd (all_hidden g) (mem_filter.1 hg).2
  simp only [answer, hk, ha, if_pos len]
  refine .bind (.sample (b := 0) (mem_each fun g => by split_ifs; exacts [y0, (PMF.mem_support_pure_iff ..).2 rfl]) ?_)
  rw [val, sum₀, vector₀]
  refine .bind ⟨_, path_iff.2 (steer ▸ ev_mem g₀ _), .bind (.sample (b := some (if b then 0 else -3)) ?_ (.pure ?_))⟩
  · rw [Option.elim, opens, if_pos (show Three.Sound 0 seats.1 x₀ from fun g n => absurd (all_hidden g) n)]
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 1, mem_each fun g => by rw [if_pos (all_hidden g)]; exact n1 _ _ _, (PMF.mem_support_bind_iff ..).2
      ⟨if b then 3 else 0, (PMF.mem_support_map_iff ..).2 ⟨b, mem_unif _, rfl⟩, (PMF.mem_support_pure_iff ..).2 ?_⟩⟩
    rw [known]; cases b <;> simp
  · have p0 : five.test.Passes (ρ := five.ρ) 0 := by unfold Test.Passes; decide +kernel
    have p3 : ¬ five.test.Passes (ρ := five.ρ) (-3) := by unfold Test.Passes; decide +kernel
    rw [← hk]
    cases b <;> simpa [p0, p3, Rime.Live.Sign.scale_zero] using h
theorem can_ask {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → P (R x × σ)} {c k s} {E : α × σ → Prop}
    (e : Can (V := fun _ => Out) g₀ (h c s) fun y => Can (V := fun _ => Out) g₀ ((k y.1).serve h y.2) E) : Can (V := fun _ => Out) g₀ ((Prog.ask c k).serve h s) E := e.bind
theorem can_toss (σ : Core.State (model toy five.test)) (hk : σ.key = some 0) (l : σ.attempts.length < 16) {P}
    (h : P (some x₀, { σ with attempts := σ.attempts ++ [(seats, x₀, .tossed)] })) : Can (V := fun _ => Out) g₀ (answer five.test (sampled toy) 0 0 (.toss seats) σ) P := by
  rw [answer, if_pos ⟨by rw [hk]; rfl, l⟩]
  exact .map (.sample (mem_each fun _ => (PMF.mem_support_bind_iff ..).2 ⟨(), (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_bind_iff ..).2 ⟨some (), (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩) h)
def sig₀ : Sig := ⟨take 48 fine, Rime.shiftOf (Rime.cells 0 five.ρ.hid w₀).shift, fun _ => false⟩
theorem played : Played := by
  refine ⟨toy, seats, rfl, rfl, by decide, chance_pos (g := g₀) (fun _ => mem_unif _) ?_⟩
  have run : Can (V := fun _ => Out) g₀ ((signer five.test seats (0, 0)).serve
      (fun c (x : (Rho × Mat) × Option Pair × Core.State (model toy five.test)) => (fun r => (r.1, x.1, x.2.1, r.2)) <$> answer five.test (sampled toy) x.1.2 (x.2.1.getD 0) c x.2.2)
      ((0, 0), some 0, ⟨none, [], []⟩)) fun y => y.1 = ([], sig₀) ∧ y.2.1 = (0, 0) ∧ y.2.2.1 = some 0 ∧ y.2.2.2.key = some 0 ∧ mu₀ ∈ y.2.2.2.placed := by
    refine can_ask (.map (.pure (can_ask (.map (.map (.call (can_ask (.map (.map (.call ?_))))))))))
    refine can_ask (.map (can_toss _ rfl (by decide) (can_ask (.map (can_toss _ rfl (by decide) ?_)))))
    refine can_ask (.map (can_complete 0 false _ rfl rfl (can_ask (.map (.pure ?_)))))
    refine can_ask (.map (can_complete 1 true _ rfl rfl (can_ask (.map (.pure (.pure ⟨?_, rfl, rfl, rfl, List.mem_cons_self⟩))))))
    have p0 : five.test.Passes (ρ := five.ρ) 0 := by unfold Test.Passes; decide +kernel
    have p3 : ¬ five.test.Passes (ρ := five.ρ) (-3) := by unfold Test.Passes; decide +kernel
    have z : modq (0 : Vec 5 ℤ) = 0 := by funext i; simp [modq]
    simp [p0, p3, image_zero', z, pick₀, sig₀]
    erw [sum₀, found _ cells₀.1]; rfl
  have ck : (model toy five.test).check 0 0 := fun S _ g => by
    simpa [Three.triple] using passes_zero (ρ := five.ρ) (by decide +kernel)
  obtain ⟨⟨_, _, _, ⟨_, _, _⟩⟩, path, rfl, rfl, rfl, rfl, mem⟩ := run
  refine ⟨((0, 0), (0, 0), some 0, ⟨none, [], []⟩), _, ⟨_, mem_unif _, _, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩, path, path_true ?_⟩
  simp only [Option.elim]
  erw [vector₀]
  refine .bind (can_accepts 0 ?_ (AllLive.Witness.shift_small _) (by simp only [sig₀]) ?_ fun p hp =>
    .bind (.bind (.call (.bind (.call (.pure (.pure (decide_eq_true ⟨hp, mem, ck⟩))))))))
  · have a (c) : (Mat.app 0 sig₀.z - scale c fun i => (((PK.of (0, 0) 0).t1 i).val * 2 ^ 13 : Fq)) = 0 := by
      funext i; simp [Mat.app, scale, ringMul, PK.of, high_form, modpm]
    funext i; exact (congrArg (fun v : Vec 6 Fq => useHint false (v i)) (a _)).trans AllLive.Witness.hint_zero
  · simp [weight, sig₀]
end Glaze.Committees.Witness
