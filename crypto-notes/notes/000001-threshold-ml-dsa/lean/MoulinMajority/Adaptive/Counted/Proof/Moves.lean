import MoulinMajority.Adaptive.Counted.Proof.Code.GameLate
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWMove
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWStart
import MoulinMajority.Adaptive.Counted.Proof.Plan
/-! # The code for a move of the static game -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
variable {G : Setup} {α γ Q : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {β n : ℕ} {wx wz : Val} {c : Code} {m : ℕ}

theorem exMove {p : Prog Q R γ} {r : Cost.Rep γ} {cs : List Code} (j : ℕ) (hj : j < 8) (h : wx.fst = num j) (hc : cs[j]? = some c)
    (H : Cost.Ex E δ J (pair wx wz) p r c m) : Cost.Ex E δ J (pair wx wz) p r (Cost.pick (.comp .fst .fst) cs 0) (m + 200) := by
  have : j.size ≤ 3 := Nat.size_le.2 hj
  exact exLe (Ex.pick (m := 3) (by rw [← h]; rfl) hc H) (Nat.add_le_add_left ((Nat.mul_le_mul hj (by omega : _ ≤ 18)).trans (by decide)) _)
/-- The parts of the state that a move does not change are put back. -/
theorem ev_restand {z : Stand G} {w s l v c₀ c₁ c₂ m₀ m₁ m₂ i} (h : Ev E v z (stand β n) c m) (h₀ : Ev E v w (@world G β (Bad.of z.fallen) i) c₀ m₀)
    (h₁ : Ev E v s (@state G β (Bad.of z.fallen) (n + 4)) c₁ m₁) (h₂ : Ev E v l (many opener 1) c₂ m₂) (e : i ≤ n + 4) :
    Ev E v { z with w := w, s := s, opened := z.opened ++ l } (stand β (n + 4))
      (five c₀ c₁ (.comp (placeCode 2) c) (walk c₂ (.comp (placeCode 3) c) (.pair .snd (.comp .snd .fst))) (.num 0)) (2 * m + m₀ + m₁ + m₂ + 80) :=
  (ev_stand (z := { z with w := w, s := s, opened := z.opened ++ l }) (h₀.as fun _ q => @world.mono G β _ (Bad.of z.fallen) _ _ _ q e) h₁
    (h.place 2 fun _ q => q.2.2.1) ((h₂.revAppend (h.place (y := z.opened.reverse) 3 fun _ q => q.2.2.2)).as fun _ q =>
      List.reverse_append ▸ q.le (q.1.trans (by omega)))).le (by simp only [sizes]; omega)
abbrev restand (c : Code) : Code := .comp (.pair (.comp .fst (.comp .fst .snd)) (five (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)
  (.comp (placeCode 2) (.comp .snd .fst)) (walk (.num 0) (.comp (placeCode 3) (.comp .snd .fst)) (.pair .snd (.comp .snd .fst))) (.num 0))) (.pair .id c)
theorem exStand {z : Stand G} {p : Prog Q R ((α × World G) × State G)} {r : Cost.Rep α} {i} (h : stand β n z wz)
    (H : Cost.Ex E δ J (pair wx wz) p (Cost.both (Cost.both r (@world G β (Bad.of z.fallen) i)) (@state G β (Bad.of z.fallen) (n + 4))) c m) (e : i ≤ n + 4) :
    Cost.Ex E δ J (pair wx wz) ((fun y => (y.1.1, { z with w := y.1.2, s := y.2 })) <$> p) (Cost.both r (stand β (n + 4)))
      (restand c) (m + 120) :=
  exLe (exMap H fun y => ev_pair (r := r) (m := 5) ⟨_, _, rfl, y.ok.1.1, le_rfl⟩ ((ev_restand (l := []) (m := 3) (m₀ := 5) ⟨_, _, rfl, h, le_rfl⟩
    ⟨_, _, rfl, y.ok.1.2, le_rfl⟩ (ev_second y.ok) evNil e).as fun _ q => by simpa only [List.append_nil] using q)) (by omega)
theorem exHost {z : Stand G} {μ : Mode G (StateT (State G) (Prog Q R))} {x : Move G} {r : Cost.Rep x.Reply} {i} (h : stand β n z wz) (H : letI := Bad.of z.fallen
    Cost.Ex E δ J (pair wx wz) ((Adaptive.answer Task.plan μ x z.w).run z.s) (Cost.both (Cost.both r (world β i)) (state β (n + 4))) c m) (e : i ≤ n + 4) :
    Cost.Ex E δ J (pair wx wz) ((fun y => (y.1, { z with w := y.2.1, s := y.2.2 })) <$> @host (Bad.of z.fallen) G _ _ μ x (z.w, z.s))
      (Cost.both r (stand β (n + 4))) (restand c) (m + 120) := exAs _ (bind_bind _ _ _) (exStand h H e)
theorem names_eq (z : Stand G) (c p) : z.names c p = @narrowed G (Bad.of z.fallen) z.w c p := by simp only [Stand.names, narrowed, mem_fallen]
theorem fees (π : ℕ) (N : Counts) : startFee π N + 2 ^ 10 ≤ moveFee' π N ∧ replyFee π N + 2 ^ 10 ≤ moveFee' π N := by
  simp only [startFee, replyFee, goFee, onwardFee, passFee, enterFee, earlySteps, earlyBoxes, moveFee']; omega
theorem moves (k : Kit G) : Moves k := fun C => by
  refine' ⟨Cost.pick (.comp .fst .fst) [.num 0, _, _, _, _, _, _, _] 0, fun E β π L δ Q R J z => ?ga, ?gb⟩
  case ga =>
    letI := Bad.of z.fallen
    intro Y N hk n x wx wz hn hx ho hf hz
    have := fees π N; have := L.large
    have f : Ev E (pair wx wz) z (stand β n) .snd 1 := ev_snd hz
    have f₀ := stand_world f; have f₁ := stand_state f
    have f₂ := f₁.as (r' := state β (n + 4)) fun _ q => q.mono (by omega)
    have g : ∀ i, Ev E (pair wx wz) () (same (place i wx)) (.comp (placeCode i) .fst) (1 + (2 * i + 1) + 1) := fun i =>
      Ev.place (x := ()) (r := same wx) i ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by rw [e]; rfl
    have late (y : OnlineMove G) h₁ h₂ (h₀ : afterCall β y wx) :=
      exHost (μ := Y.mode (Stored.session z.w (.online y))) (x := .online y) hz (exMap (exUse2 (part_of wx) f₁ fun _ _ e q => (show _ = wx from e) ▸
        (after_made k C).spec E β π δ Q R J Y N hk n y (z.w, z.s) wx _ (by omega) h₀ h₁ h₂ hf.2 q) (g := fun x => ((x.1, z.w), x.2))
        fun x => ev_pair (ev_pair (ev_first x.ok) f₀.inRound) (ev_second x.ok)) (by omega)
    cases x with
    | start j t =>
      obtain ⟨wt, rfl, ht⟩ := hx
      refine' exLe (exMove 1 (by decide) rfl rfl (exStand (i := n + 1 + 1) hz (exUse2 (n := startFee π N) (f₀.two f₁) ((g 1).two (g 2)) ?gc) (by omega))) (by omega)
      case gc =>
      rintro _ _ ⟨_, _, rfl, p, p'⟩ ⟨_, _, rfl, rfl, rfl⟩
      exact (onStart_made k C).spec E β π δ Q R J Y N hk _ n z.w z.s j t _ _ _ (by omega) p p' ht
    | reply c r p =>
      obtain ⟨wc, wr, wp, rfl, hc, hr, hp⟩ := hx
      refine' exLe (exMove 2 (by decide) rfl rfl (exHost (x := .reply c r (z.names c p)) (i := n + 1) hz
        (exUse2 (n := replyFee π N) (f₀.two f₁) ((g 1).two ((g 2).two (g 3))) ?gd) (by omega))) (by omega)
      case gd =>
      rintro _ _ ⟨_, _, rfl, q, q'⟩ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      rw [names_eq]
      exact (onReply_made k C).spec E β π δ Q R J Y N hk n z.w z.s c r p _ _ _ _ _ (by omega) q q' hc hr hp
    | abort c =>
      have f₃ : Ev E (pair wx wz) c cnt (.comp .snd .fst) 3 := ⟨_, _, rfl, hx.2, le_rfl⟩
      refine' exLe (exMove 3 (by decide) hx.1 rfl (exHost (x := .abort c) (r := fun y => said (masked (.abort c) (z.w, z.s) y)) (i := n) hz
        (exAs _ (stop_eq Y _ z.w z.s c) (exSome (ev_earlyAt (ev z.w.runs) f₃) (exPure (ev_pair (ev_pair (ev_quiet.as fun _ => id) f₀) f₂)) fun a wa e ha =>
          exPure (ev_pair (ev_pair (use3 f₀.inRound f₃.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (stop_made k).spec E β π n z.w z.s c a _ _ _ q q' q'' e) (use3 f₀.inRound f₃.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (halted_made G).spec E β n z.w c a _ _ _ q q' q'' e)) f₂.inRound))) (by omega))) ?f3
      case f3 => unfold moveFee'; omega
    | look =>
      refine' exLe (exMove 4 (by decide) (by rw [hx]; rfl) rfl (exHost (x := .look) (i := n) hz (exPure (ev_pair (ev_pair (ev_pair
        (ev_logged (ev z.w.tags) hf.1) ((ev_count (ev z.w.runs) (fun _ q => q.1) hz.1.1.2.1).cnt (by omega))) f₀) f₂)) (by omega))) ?f4
      case f4 => unfold moveFee'; omega
    | online y => cases y with
      | ora => exact absurd rfl ho
      | look =>
        refine' exLe (exMove 5 (by decide) (by rw [hx]; rfl) rfl (late .look (by simp) (by simp) hx)) ?f5
        case f5 => unfold moveFee'; omega
      | next c r p =>
        refine' exLe (exMove 6 (by decide) (by obtain ⟨_, _, _, rfl, -⟩ := hx; rfl) rfl (late (.next c r p) (by simp) (by simp) hx)) ?f6
        case f6 => unfold moveFee'; omega
      | sign c ts msg =>
        obtain ⟨wc, wt, wm, rfl, hc, ht, hm⟩ := hx
        refine' exLe (exMove 7 (by decide) rfl rfl (exMap (exUse2 (r := same (tuple [wc, wt, wm])) (x := ()) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩ f₁ fun _ _ e q => (show _ = tuple [wc, wt, wm] from e) ▸
          (open_made k C).spec E β π δ Q R J Y N hk n c ts msg z.s _ _ _ _ (by omega) hc ht.1 hm q) fun y =>
            ev_pair (r := said) (m := 5) (c := .comp .fst (.comp .fst .snd)) ⟨_, _, rfl, y.ok.1.1, le_rfl⟩ (ev_restand (l := y.a.1.2) (m₂ := 5) (c₂ := .comp .snd (.comp .fst .snd))
              f.inRound f₀.inRound (ev_second y.ok) ⟨_, _, rfl, y.ok.1.2, le_rfl⟩ (by omega)))) ?f7
        case f7 => unfold moveFee'; omega
  case gb => exact Sized.out.trans (by simp only [Nat.zero_add, Nat.reduceAdd, sizes, sizes']; omega)
end MoulinMajority.Adaptive.Code
