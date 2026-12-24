import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.TopCallsAll
import MoulinMajority.Adaptive.Proof.TopClashFalls
/-! # The calls of the simulator, and two messages with one μ, with late names -/
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Share (leaves_logger calls_lower)
variable {G : Setup}

theorem late_oks {z : Stand G} (h : z.w.Oks) (x : Act G) : (z.late x).w.Oks := fun _ m => by
  let _ := Bad.of z.fallen
  rw [late_w] at m
  obtain ⟨a, m', r⟩ := late_mem_back m
  exact r.transcript ▸ h a m'
theorem late_quiet {z : Stand G} (h : Calls.Quiet z) (x : Act G) : Calls.Quiet (z.late x) := ⟨late_oks h.1 x, late_s (z := z) (x := x) ▸ h.2⟩
theorem steps_late {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulatorFallsLate G).Steps Act.isOra c (fun z => Calls.Quiet z.1) w :=
  let s := Calls.steps_falls (G := G) ∅ ha hb hw
  ⟨s.first, fun x z h i => s.host x (z.1.late x, z.2) h (late_quiet i x), s.last⟩
theorem profilesLate : ProfilesLate := fun G => by
  refine ⟨⟨Calls.ansFalls, fun s x h => ?_, (Calls.reads_falls (G := G) ∅).weigh⟩, _,
    steps_late (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
    steps_late (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)⟩
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | rfl | cases h
open Shared.Gauss in
theorem splitLate (A : Attacker G Win) :
    (gameFallsLate (Stand.wins false)).chance A ≤ (gameFallsLate (Stand.wins true)).chance A + (gameFallsLate Stand.clash).chance A := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have F (last : Win → Stand G → Box.X Bool) := tools.fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), Stand.init)) Stand.answerLate last A
  have e (last : Win → Stand G → Box.X Bool) : (gameFallsLate last).chance A =
      (lazy Box.Ora.law (play (pure ((), Stand.init)) Stand.answerLate last A) (fun _ => none) true).toReal := (F last).2.1
  have := (F (Stand.wins false)).2.2
    (play (pure ((), Stand.init)) Stand.answerLate (Stand.wins false) A)
    (play (pure ((), Stand.init)) Stand.answerLate (Stand.wins true) A)
    (play (pure ((), Stand.init)) Stand.answerLate Stand.clash A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top
    fun O => by
      simp only [play, pure_bind, one_mul, add_zero, Up.fixed_bind, bind_true]
      rw [← Core.avg_add]
      exact Core.avg_mono fun r => wins_le O r.1 r.2
  rw [e, e, e]
  simpa only [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this

theorem clash_leLate (A : Attacker G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Act.isOra A) (hM : Sends Act.isOra A M) :
    (gameFallsLate Stand.clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  let _ := Bad.of (G := G) ∅
  show (Game.on Ora.law (pure ((), Stand.init)) Stand.answerLate Stand.clash).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), Stand.init)) Stand.answerLate A Up.watched tools Act.isOra Stand.clash
    Up.mark (fun z L => Logged z.s L) (fun _ h => nomatch h) ?_ (fun x s L _ h => answer_logged x (s.late x) L (late_s (z := s) (x := x) ▸ h))
    (fun o z L h => @last_logged (Bad.of z.fallen) G o (z.w, z.s) L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact fun _ => h | cases hx
  · intro x s hx
    rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;>
      first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun z : Stand G => z.w.Oks ∧ z.s.Tame) 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact calm_init
    · intro x s _ hs
      exact spends_lower (answer_spends _ x (s.late x) ⟨late_oks hs.1 x, late_s (z := s) (x := x) ▸ hs.2⟩)
    · intro o s _
      exact calls_lower _ (@calls_clash (Bad.of s.fallen) G _ o s.s)
theorem clashesLate : ClashesLate := fun _ A v M hv hM => (splitLate A).trans (add_le_add le_rfl (clash_leLate A v M hv hM))
end MoulinMajority.Adaptive.Late
