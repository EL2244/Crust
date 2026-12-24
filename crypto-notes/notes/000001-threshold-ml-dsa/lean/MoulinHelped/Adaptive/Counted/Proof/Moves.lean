import MoulinHelped.Adaptive.Counted.Proof.Code.GameLate
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWMove
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWStart
import MoulinHelped.Adaptive.Counted.Proof.PlanBank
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
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} {α γ Q : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {β n : ℕ} {wx wz : Val} {c : Code} {m : ℕ}

/-- The parts of the state that a move does not change are put back. -/
theorem ev_restand {z : Stand G} {w s l v c₀ c₁ c₂ m₀ m₁ m₂ i} (h : Ev E v z (stand β n) c m) (h₀ : Ev E v w (@world G β (Bad.of z.fallen) i) c₀ m₀)
    (h₁ : Ev E v s (@state G β (Bad.of z.fallen) (n + 4)) c₁ m₁) (h₂ : Ev E v l (many opener 1) c₂ m₂) (e : i ≤ n + 4) :
    Ev E v { z with w := w, s := s, opened := z.opened ++ l } (stand β (n + 4))
      (five c₀ c₁ (.comp (placeCode 2) c) (walk c₂ (.comp (placeCode 3) c) (.pair .snd (.comp .snd .fst))) (.comp (placeCode 4) c))
      (3 * m + m₀ + m₁ + m₂ + 90) :=
  (ev_stand (z := { z with w := w, s := s, opened := z.opened ++ l }) (h₀.as fun _ q => @world.mono G β _ (Bad.of z.fallen) _ _ _ q e) h₁
    (h.place 2 fun _ q => q.2.2.1) ((h₂.revAppend (h.place (y := z.opened.reverse) 3 fun _ q => q.2.2.2.1)).as fun _ q =>
      List.reverse_append ▸ q.le (q.1.trans (by omega))) (stand_links (z := z) h)).le (by simp only [sizes]; omega)
abbrev restand (c : Code) : Code := .comp (.pair (.comp .fst (.comp .fst .snd)) (five (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)
  (.comp (placeCode 2) (.comp .snd .fst)) (walk (.num 0) (.comp (placeCode 3) (.comp .snd .fst)) (.pair .snd (.comp .snd .fst)))
  (.comp (placeCode 4) (.comp .snd .fst)))) (.pair .id c)
theorem exStand {z : Stand G} {p : Prog Q R ((α × World G) × State G)} {r : Cost.Rep α} {i} (h : stand β n z wz)
    (H : Cost.Ex E δ J (pair wx wz) p (Cost.both (Cost.both r (@world G β (Bad.of z.fallen) i)) (@state G β (Bad.of z.fallen) (n + 4))) c m) (e : i ≤ n + 4) :
    Cost.Ex E δ J (pair wx wz) ((fun y => (y.1.1, { z with w := y.1.2, s := y.2 })) <$> p) (Cost.both r (stand β (n + 4)))
      (restand c) (m + 140) :=
  exLe (exMap H fun y => ev_pair (r := r) (m := 5) ⟨_, _, rfl, y.ok.1.1, le_rfl⟩ ((ev_restand (l := []) (m := 3) (m₀ := 5) ⟨_, _, rfl, h, le_rfl⟩
    ⟨_, _, rfl, y.ok.1.2, le_rfl⟩ (ev_second y.ok) evNil e).as fun _ q => by simpa only [List.append_nil] using q)) (by omega)
theorem exHost {z : Stand G} {μ : Mode G (StateT (State G) (Prog Q R))} {x : Move G} {r : Cost.Rep x.Reply} {i} (h : stand β n z wz) (H : letI := Bad.of z.fallen
    Cost.Ex E δ J (pair wx wz) ((Adaptive.answer Task.plan μ x z.w).run z.s) (Cost.both (Cost.both r (world β i)) (state β (n + 4))) c m) (e : i ≤ n + 4) :
    Cost.Ex E δ J (pair wx wz) ((fun y => (y.1, { z with w := y.2.1, s := y.2.2 })) <$> @host (Bad.of z.fallen) G _ _ μ x (z.w, z.s))
      (Cost.both r (stand β (n + 4))) (restand c) (m + 140) := exAs _ (bind_bind _ _ _) (exStand h H e)
theorem names_eq (z : Stand G) (c p) : z.names c p = @narrowed G (Bad.of z.fallen) z.w c p := by simp only [Stand.names, narrowed, mem_fallen]
theorem take_narrowed [Bad] (z : World G) (a : PrepRun G) (c f r p) : a.take z.tags f r (narrowed z c p) = a.take z.tags f r p := by
  unfold narrowed; split_ifs <;> rfl
theorem fees (π : ℕ) (N : Counts) (t : ℕ) : startFee π N + 2 ^ 12 ≤ restFee π N + t ∧ replyFee π N t + 2 ^ 12 ≤ restFee π N + t := by
  simp only [startFee, replyFee, goFee, onwardFee, passFee, enterFee, earlySteps, earlyBoxes, restFee]; omega
theorem moves (k : Kit G) : Moves k := fun C => by
  refine' ⟨Cost.pick (tagLess 0) [.id, _, _, _, _, _, _, _, .id, .id, .id, .id, _] 0, fun E β π L δ Q R J z => ?ga, ?gb⟩
  case ga =>
    letI := Bad.of z.fallen
    intro Y N hk n x wx wz hn hx ho hs hf hz
    generalize ht : (if z.Draws x then N.T else 0) = t
    have := fees π N t; have := L.large
    have f : Ev E (pair wx wz) z (stand β n) .snd 1 := ev_snd hz
    have f₀ := stand_world f; have f₁ := stand_state f
    have f₂ := f₁.as (r' := state β (n + 4)) fun _ q => q.mono (by omega)
    have g : ∀ i, Ev E (pair wx wz) () (same (place i wx)) (.comp (placeCode i) .fst) (1 + (2 * i + 1) + 1) := fun i =>
      Ev.place (x := ()) (r := same wx) i ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by rw [e]; rfl
    have late (y : OnlineMove G) h₁ h₂ h₃ (h₀ : afterCall β y wx) :=
      exHost (μ := Y.mode (Stored.session z.w (.online y))) (x := .online y) hz (exMap (exUse2 (part_of wx) f₁ fun _ _ e q => (show _ = wx from e) ▸
        (after_made k C).spec E β π δ Q R J Y N hk n y (z.w, z.s) wx _ (by omega) h₀ h₁ h₂ h₃ hf.2.1 q) (g := fun x => ((x.1, z.w), x.2))
        fun x => ev_pair (ev_pair (ev_first x.ok) f₀.inRound) (ev_second x.ok)) (by omega)
    cases x with
    | start j t =>
      obtain ⟨wt, rfl, ht⟩ := hx
      refine' exLe (exTagged 0 1 (by decide) (by decide) rfl rfl (exStand (i := n + 1 + 1) hz (exUse2 (n := startFee π N) (f₀.two f₁) ((g 1).two (g 2)) ?gc) (by omega))) (by omega)
      case gc =>
      rintro _ _ ⟨_, _, rfl, p, p'⟩ ⟨_, _, rfl, rfl, rfl⟩
      exact (onStart_made k C).spec E β π δ Q R J Y N hk _ n z.w z.s j t _ _ _ (by omega) p p' ht
    | reply c r p =>
      obtain ⟨wc, wr, wp, rfl, hc, hr, hp⟩ := hx
      refine' exLe (exTagged 0 2 (by decide) (by decide) rfl rfl (exHost (x := .reply c r (z.names c p)) (i := n + 1) hz
        (exUse2 (n := replyFee π N t) (f₀.two f₁) ((g 1).two ((g 2).two (g 3))) ?gd) (by omega))) (by omega)
      case gd =>
      rintro _ _ ⟨_, _, rfl, q, q'⟩ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
      rw [names_eq]
      exact (onReply_made k C).spec E β π δ Q R J Y N hk n z.w z.s c r p _ _ _ _ _ (by omega) q q' hc hr hp t fun a f e e' u u' =>
        ht ▸ (if_pos ⟨⟨f, by simp only [World.hears, names_eq, e, take_narrowed, e', Option.bind_eq_bind, Option.bind_some]; exact congrArg some (if_neg u)⟩, u'⟩).ge
    | abort c =>
      have f₃ : Ev E (pair wx wz) c cnt (.comp .snd .fst) 3 := ⟨_, _, rfl, hx.2, le_rfl⟩
      refine' exLe (exTagged 0 3 (by decide) (by decide) hx.1 rfl (exHost (x := .abort c) (r := fun y => said (masked (.abort c) (z.w, z.s) y)) (i := n) hz
        (exAs _ (stop_eq Y _ z.w z.s c) (exSome (ev_earlyAt (ev z.w.runs) f₃) (exPure (ev_pair (ev_pair (ev_quiet.as fun _ => id) f₀) f₂)) fun a wa e ha =>
          exPure (ev_pair (ev_pair (use3 f₀.inRound f₃.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (stop_made k).spec E β π n z.w z.s c a _ _ _ q q' q'' e) (use3 f₀.inRound f₃.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (halted_made G).spec E β n z.w c a _ _ _ q q' q'' e)) f₂.inRound))) (by omega))) ?f3
      case f3 => unfold restFee; omega
    | look =>
      refine' exLe (exTagged 0 4 (by decide) (by decide) (by rw [hx]; rfl) rfl (exHost (x := .look) (i := n) hz (exPure (ev_pair (ev_pair (ev_pair
        (ev_logged (ev z.w.tags) hf.1) ((ev_count (ev z.w.runs) (fun _ q => q.1) hz.1.1.2.1).cnt (by omega))) f₀) f₂)) (by omega))) ?f4
      case f4 => unfold restFee; omega
    | online y => cases y with
      | ora => exact absurd rfl ho
      | look =>
        refine' exLe (exTagged 0 5 (by decide) (by decide) (by rw [hx]; rfl) rfl (late .look (by simp) (by simp) (by simp) hx)) ?f5
        case f5 => unfold restFee; omega
      | next c r p =>
        refine' exLe (exTagged 0 6 (by decide) (by decide) (by obtain ⟨_, _, _, rfl, -⟩ := hx; rfl) rfl (late (.next c r p) (by simp) (by simp) (by simp) hx)) ?f6
        case f6 => unfold restFee; omega
      | fastSign | fastNext => exact absurd rfl hs
      | peek c r =>
        refine' exLe (exTagged 0 30 (by decide) (by decide) (by obtain ⟨_, _, rfl, -⟩ := hx; rfl) rfl (late (.peek c r) (by simp) (by simp) (by simp) hx)) ?f8
        case f8 => unfold restFee; omega
      | sign c ts msg =>
        obtain ⟨wc, wt, wm, rfl, hc, ht, hm⟩ := hx
        refine' exLe (exTagged 0 7 (by decide) (by decide) rfl rfl (exMap (exUse2 (r := same (tuple [wc, wt, wm])) (x := ()) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩ f₁ fun _ _ e q => (show _ = tuple [wc, wt, wm] from e) ▸
          (open_made k C).spec E β π δ Q R J Y N hk n c ts msg z.s _ _ _ _ (by omega) hc ht.1 hm q) fun y =>
            ev_pair (r := said) (m := 5) (c := .comp .fst (.comp .fst .snd)) ⟨_, _, rfl, y.ok.1.1, le_rfl⟩ (ev_restand (l := y.a.1.2) (m₂ := 5) (c₂ := .comp .snd (.comp .fst .snd))
              f.inRound f₀.inRound (ev_second y.ok) ⟨_, _, rfl, y.ok.1.2, le_rfl⟩ (by omega)))) ?f7
        case f7 => unfold restFee; omega
  case gb =>
    have : Sized (tagLess 0) 64 := ⟨by decide +kernel⟩
    have : Nat.size 11 ≤ 4 ∧ Nat.size 12 ≤ 4 := by decide
    exact Sized.out.trans (by simp only [Nat.zero_add, Nat.reduceAdd, sizes, sizes']; omega)
end MoulinHelped.Adaptive.Code
