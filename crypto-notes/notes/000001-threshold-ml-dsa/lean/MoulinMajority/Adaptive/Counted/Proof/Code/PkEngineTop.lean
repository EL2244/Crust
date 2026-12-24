-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineTop`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyTop
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealMake
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineCheck
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineFlow
open Cost MoulinMajority.Adaptive.Packed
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
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G}

theorem drawn_made : Made 1500 fun g => ∀ (G : Setup) E β (t : Task G) (r : Broadcast G) u₁ u₂, Has view t u₁ → Has (common β) r u₂ →
    Ev E (pair u₁ u₂) (Drawn t r) (_root_.Cost.sized 2) g (2 ^ 18) :=
  ⟨_, fun _ E _ t r u₁ u₂ _ _ => ((seekAs E (pair u₁ u₂) (#r.audited = t.audits ∧ ∀ y ∈ r.audited.sort (· ≤ ·), y < t.candidates) (_root_.Cost.sized 2)).test
    (by simp [Drawn, subset_iff])).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem over_made : Made 500 fun g => ∀ (G : Setup) E (x : Ctx G) y u₁ u₂, Has pk x u₁ → slotted x (endsV x y) u₂ →
    Ev E (pair u₁ u₂) (Ended x.t y) (_root_.Cost.sized 2) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E x y u₁ u₂ _ h => ?_, ?_⟩
  · have h1 := ev_loop (f := fun n => ∀ s < n, (endsV x y s).isSome) (_root_.Cost.sized 2) (seek E (pair u₁ u₂) x.t.slots) ((ev_true trivial).test (by simp)) fun i e u p =>
      (ev_snd p).branch (fun _ => test_zero) (fun g => ((ev_at (ev_at' (p := lower x.t.slots (maybe Replay.tossed)) (.comp .snd .fst) 3 h)
        (ev_snd (upto_sized i.ok)) e).inRound.comp (c' := .fst) (m' := 1) fun w q => ⟨_, _, rfl, by
          revert q; rw [Nat.forall_lt_succ_right]; cases endsV x y i.a
          · intro q; obtain rfl : w = num 0 := q; exact ⟨by simp [code, Val.fst], by decide⟩
          · intro q; rw [q.1]; exact ⟨by simp [code, eq_true g], by decide⟩, le_rfl⟩))
        fun g => ev_false fun q => g fun s l => q s (by omega)
    exact (h1.test (by simp [Ended, endsV])).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def after (x : Ctx G) (y : ℕ → Broadcast G) (w : Val) : Prop := ∃ u₁ u₂ u₃ u₄ u₅, w = pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅ ∧ pk x u₁ ∧ ready x u₂ ∧
  lives (candidateOf x.t (y 3)) u₃ ∧ _root_.Cost.both vals vals ((y 7).sum, (y 11).word) u₄ ∧ keptAt x.i x.o (Packed.ended x.t y) u₅
theorem steps_made : ∃ F : Code → Code → Code → Code → Code → Code, (∀ c₁ c₂ c₃ c₄ c a, c₁.size ≤ a → c₂.size ≤ a → c₃.size ≤ a → c₄.size ≤ a →
    (F c₁ c₂ c₃ c₄ c).size ≤ 10 * a + c.size + 600000) ∧ ∀ (G : Setup) E β (x : Ctx G) s s' S q c₁ c₂ c₃ c₄ c m n u, ctx0 x u → x.t.slots ≠ 0 →
    (∀ u, pk0 x u → Ev E u s (sent x.t x.o) c₁ m) → (∀ u, pk x u → Ev E u s' (sent x.t x.o) c₂ m) →
    (∀ r e u₁ u₂ u₃ u₄, pk x u₁ → lives (candidateOf x.t r) u₂ → common β r u₃ → upto 11 e u₄ → 4 ≤ e → e < 11 →
      Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (S r e) (sent x.t x.o) c₃ m) →
    (∀ r u₁ u₂, pk x u₁ → lives (candidateOf x.t r) u₂ → Ev E (pair u₁ u₂) (S r 11) (sent x.t x.o) c₄ m) →
    (∀ y u, after x y u → PlaysEarly β E x.t x.o u (q y) (keptAt x.i x.o) c n) →
    PlaysEarly β E x.t x.o u (steps x.t s s' S q) (keptAt x.i x.o) (F c₁ c₂ c₃ c₄ c) (max m (n + 2 ^ 40 + 2 ^ 37) + 2781 * 10 ^ 9) := by
  apply Exists.intro
  refine And.symm ⟨fun G E β x s s' S q c₁ c₂ c₃ c₄ c m n u h hk h₁ h₂ h₃ h₄ hq => ?_, fun c₁ c₂ c₃ c₄ c a e₁ e₂ e₃ e₄ => ?_⟩
  · have last := fun (r r' r'' : Broadcast G) u₁ u₂ u₃ u₄ (p₁ : pk x u₁) (p₂ : lives (candidateOf x.t r) u₂) (p₃ : vals r'.sum u₃) (p₄ : vals r''.word u₄) =>
      Plays.once (v := pair (pair (pair u₁ u₂) u₃) u₄) (ready_made.spec G E x u₁ ⟨p₁⟩).inRound.inRound.inRound fun a pa =>
      Plays.once (use4 (ev_at' (.comp .fst (.comp .fst (.comp .fst .fst))) 7 p₁) (ev_snd pa) (ev_at' (.comp .snd (.comp .fst (.comp .fst .fst))) 7 p₂)
        (ev_at' (.comp .snd .fst) 3 p₄) fun _ _ _ _ g₁ g₂ g₃ g₄ => ends_made.spec G E x (trio r r' r'') _ _ _ _ g₁ g₂ g₃ g₄) fun b pb =>
      have a₁ := ev_at' (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) a) b) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 p₁
      have a₂ := ev_at' (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) a) b) (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 p₂
      have a₃ := ev_at' (E := E) (v := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) a) b) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 p₃
      Plays.guard (f := fun _ => q (trio r r' r'')) (use2 a₁ (ev_snd pb) fun _ _ g g' => over_made.spec G E x _ _ _ ⟨g⟩ g') fun _ =>
        Plays.on ((((a₁.two (ev_at' (.comp .snd .fst) 3 pa)).two a₂).two (ev_pair a₃ (ev_at' (.comp .snd (.comp .fst .fst)) 5 p₄))).two
          (use4 a₁ a₂ a₃ (ev_snd pb) fun _ _ _ _ g₁ g₂ g₃ g₄ => ended_made.spec G E x (trio r r' r'') _ _ _ _ g₁ g₂ g₃ g₄)) (by
          rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩; exact hq _ _ ⟨_, _, _, _, _, rfl, g₁, g₂, g₃, g₄, g₅⟩)
    have say := fun (r : Broadcast G) u₁ u₂ u₃ (p₁ : pk x u₁) (p₂ : lives (candidateOf x.t r) u₂) (p₃ : common β r u₃) e (l : 4 ≤ e) (l' : e < 11) =>
      Replay.Ev.shift (u := pair (pair u₁ u₂) u₃) (c := .pair .id (.num e)) (m := 1 + (e.size + 1) + 1) rfl
        (h₃ r e u₁ u₂ u₃ (num e) p₁ p₂ p₃ ⟨rfl, by omega⟩ l l')
    have mid : ∀ (r : Broadcast G) u₁ u₂ u₃, pk x u₁ → lives (candidateOf x.t r) u₂ → common β r u₃ →
        PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (middle x.t r (S r) q) (keptAt x.i x.o) _ _ := fun r u₁ u₂ u₃ p₁ p₂ p₃ =>
      have z := say r u₁ u₂ u₃ p₁ p₂ p₃
      Plays.fly (z 4 (by omega) (by omega)) fun _ => Plays.fly (z 5 (by omega) (by omega)).inRound fun _ =>
      Plays.fly (z 6 (by omega) (by omega)).inRound.inRound fun _ => Plays.fly (z 7 (by omega) (by omega)).inRound.inRound.inRound fun y =>
      Plays.on ((ev_at' (y := ()) (p := fun _ t => t = pair (pair u₁ u₂) u₃) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl).two
        ((ev_at' (.comp .fst .snd) 3 y.ok.1).place 0 (r' := vals) (y := y.a.1.sum) fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.1)) (by
        rintro _ ⟨_, u₄, rfl, rfl, p₄⟩
        exact Plays.fly (z 8 (by omega) (by omega)).inRound fun _ => Plays.fly (z 9 (by omega) (by omega)).inRound.inRound fun _ =>
          Plays.fly (z 10 (by omega) (by omega)).inRound.inRound.inRound fun _ =>
          Plays.fly (h₄ r u₁ u₂ p₁ p₂).inRound.inRound.inRound.inRound.inRound fun y' =>
          on4 (ev_at' (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 p₁)
            (ev_at' (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 p₂)
            (ev_at' (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 p₄)
            ((ev_at' (.comp .fst .snd) 3 y'.ok.1).place 1 (r' := vals) (y := y'.a.1.word) fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.1)
            (last r y.a.1 y'.a.1))
    unfold steps
    refine Plays.le (Plays.fly ev_mute fun _ => Plays.on (pk0_made.spec G E x u ⟨h⟩ hk).inRound fun u₀ p₀ => Plays.fly (h₁ u₀ p₀) fun _ =>
      Plays.on (pk_made.spec G E x u₀ ⟨p₀⟩).inRound fun u₁ p₁ => Plays.fly (h₂ u₁ p₁) fun z =>
        have a₁ := ev_at' (E := E) (v := pair u₁ z.w) (.comp (placeCode 0) .fst) 3 p₁.1.1.1
        have a₂ := ev_at' (E := E) (v := pair u₁ z.w) (.comp .fst .snd) 3 z.ok.1
        Plays.guard (f := fun _ => middle x.t z.a.1 (S z.a.1) q) (use2 a₁ a₂ fun _ _ g g' => drawn_made.spec G E β x.t _ _ _ ⟨g⟩ ⟨g'⟩) fun _ =>
          on3 (ev_at' .fst 1 p₁) (use2 a₁ a₂ fun _ _ g g' => live_made.spec G E β x.t _ _ _ ⟨g⟩ ⟨g'⟩) a₂
            fun _ _ _ g₁ g₂ g₃ => mid z.a.1 _ _ _ g₁ g₂.1 g₃) ?_
    simp only [show Nat.size 4 = 3 from rfl, show Nat.size 5 = 3 from rfl, show Nat.size 6 = 3 from rfl, show Nat.size 7 = 3 from rfl,
      show Nat.size 8 = 4 from rfl, show Nat.size 9 = 4 from rfl, show Nat.size 10 = 4 from rfl]
    omega
  · have : _root_.Cost.Sized c₁ a := ⟨e₁⟩
    have : _root_.Cost.Sized c₂ a := ⟨e₂⟩
    have : _root_.Cost.Sized c₃ a := ⟨e₃⟩
    have : _root_.Cost.Sized c₄ a := ⟨e₄⟩
    have : _root_.Cost.Sized c c.size := ⟨le_rfl⟩
    refine Sized.out.trans ?_
    simp only [show Nat.size 4 = 3 from rfl, show Nat.size 5 = 3 from rfl, show Nat.size 6 = 3 from rfl, show Nat.size 7 = 3 from rfl,
      show Nat.size 8 = 4 from rfl, show Nat.size 9 = 4 from rfl, show Nat.size 10 = 4 from rfl, show Nat.size 2 = 2 from rfl, Nat.size_one, Nat.size_zero]
    omega
theorem closed_made : Made (2 ^ 20 + 2 ^ 18 + 4000) fun g => ∀ (G : Setup) E β (x : Ctx G) y u, after x y u →
    PlaysEarly β E x.t x.o u (closed x.t x.i y) (keptAt x.i x.o) g (97 * 2 ^ 42 + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun G E β x y u h => ?_, ?_⟩
  · obtain ⟨u₁, u₂, u₃, u₄, u₅, rfl, h₁, h₂, h₃, h₄, h₅⟩ := h
    have : Has pk x u₁ := ⟨h₁⟩
    rw [closed, ← Frame.check_eq]
    exact (Plays.bind (f := fun _ => Frame.locking x.t x.i (Packed.ended x.t y))
      (Plays.on (ev_at' (y := ()) (p := fun _ t => t = pair (pair (pair u₁ u₂) u₃) u₄) .fst 1 rfl) fun _ e => e ▸ check_made.spec G E β x y _ _ _ _ h₁ h₂ h₃ h₄)
      fun z => Plays.fly (ev_echoed (f := fun _ => {}) ev_body0 (seekAs E _ x ctx0)
        (⟨_, _, rfl, ⟨by decide, rfl⟩, by decide⟩ : Ev E _ .commit step (.pair (.num 1) (.num 0)) 4)) fun _ =>
        Plays.guard (f := fun _ => .done (Packed.ended x.t y)) (seekAs E _ (x.i ∈ x.t.signers) (_root_.Cost.sized 2)) fun _ =>
          Plays.done (ev_at' (.comp .snd (.comp .fst .fst)) 5 h₅)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem packed (h : ctx0 x w) (e : x.t.slots ≠ 0) : Facts x.t := Ok.facts ⟨h.1.fair.ok, h.1.ok, e⟩
theorem member_made : Made (7 * 2 ^ 20) fun g => ∀ (G : Setup) E β (x : Ctx G) u, ctx0 x u → x.t.slots ≠ 0 →
    PlaysEarly β E x.t x.o u (x.t.plan.party x.t x.i) (keptAt x.i x.o) g (98 * 2 ^ 42) :=
  ⟨steps_made.choose two_made.code three_made.code mid_made.code eleven_made.code closed_made.code, fun G E β x u h e => member_steps (i := x.i) (packed h e) ▸
    (steps_made.choose_spec.2 G E β x _ _ _ _ _ _ _ _ _ (2 ^ 46) _ u h e (fun u p => two_made.spec G E x _ u p)
      (fun u p => (three_made.spec G E x _ u p).le (by omega)) (fun r n _ _ _ _ p₁ p₂ p₃ p₄ l l' => (mid_made.spec G E β x r n _ _ _ _ p₁ p₂ p₃ p₄ l l').le (by omega))
      (fun r _ _ p p' => (eleven_made.spec G E x r _ _ p p').le (by omega))
      (closed_made.spec G E β x)).le (by omega),
    (steps_made.choose_spec.1 _ _ _ _ _ (2 ^ 18 + 265000) (Sized.out.trans (by norm_num)) (Sized.out.trans (by norm_num)) Sized.out
      (Sized.out.trans (by norm_num))).trans ((Nat.add_le_add_right (Nat.add_le_add_left Sized.out _) _).trans (by norm_num))⟩
theorem outs_made : Made (2 ^ 20) fun g => ∀ (G : Setup) E β (x : Ctx G) (i : Party G) h κ u w, ctx0 x u → x.t.slots ≠ 0 → events β never h w →
    (playE h (x.t.plan.party x.t i)).1 = .done κ → Ev E (pair u w) κ (keptAt x.i x.o) g (117 * 2 ^ 35) :=
  ⟨.comp (.comp .snd .fst) (steps_made.choose mute mute mute mute (Plays.stay 0 .snd)), fun G E β x i h κ u w p hk e e' =>
    (ev_ended (steps_made.choose_spec.2 G E β x {} {} (fun _ _ => {}) (fun y => .done (Packed.ended x.t y)) _ _ _ _ _ _ _ u p hk (fun _ _ => ev_mute)
      (fun _ _ => ev_mute) (fun _ _ _ _ _ _ _ _ _ _ _ _ => ev_mute) (fun _ _ _ _ _ => ev_mute)
      fun _ _ ⟨_, _, _, _, _, q, _, _, _, _, g⟩ => q ▸ Plays.done (ev_snd g)) e (steps_done (packed p hk) e')).le (by omega),
    by have := steps_made.choose_spec.1 mute mute mute mute (Plays.stay 0 .snd) 100 (by decide) (by decide) (by decide) (by decide)
       have : (Plays.stay 0 .snd).size ≤ 100 := by decide
       simp only [Code.size]; omega⟩
end MoulinMajority.Adaptive.Code.Engine
