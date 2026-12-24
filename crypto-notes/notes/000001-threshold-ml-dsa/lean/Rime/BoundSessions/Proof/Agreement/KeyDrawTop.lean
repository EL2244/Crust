import Rime.BoundSessions.Proof.Agreement.KeyDrawEarly
import Rime.BoundSessions.Proof.KeyGeneration.DrawTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Op Op.isOra W base drawOf)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Core Cq DrawY core cp_weak cq_weak drawLaw few fresh real_le rest yes)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Atoms Even Idle Moves Zero ZeroAt ask_low atoms_of_draw cq_and deal_of_draw drawRoute earlyBox moves_deal moves_dec moves_draw moves_ek moves_image moves_own moves_send moves_star moves_still ownCore si_of_draw stays_of still tab through zero_base zero_both zero_close zero_even zero_make)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Agreement
namespace Keygen
namespace Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem zero_le_one' (c : Event) (B : Caller T) : worth₂ C' ld c 0 (tab T) (tab T) (fun _ => none) B ≤
    worth₂ C' ld c 1 (tab T) (tab T) (fun _ => none) B + ((G.W.qRun ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 := by
  refine worth_le c (Idle (tab T)) (idle_tabled c 1) ZeroAt (fun s => rest s.made) (fun x => ⟨⟨by simp [few, core, fresh],
    by simp [few, core, fresh], fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, by simp⟩,
    ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.sub_le ..)) _⟩) (fun s z => ?_) (fun s y => zero_base _) (fun s x o _ _ => ?_) B
  · rw [ask_low C' ld (by omega), ask_low C' ld (by omega)]; exact zero_base z
  by_cases mk : ∃ m i pid mine, x = .make m i pid mine
  · obtain ⟨m, i, pid, mine, rfl⟩ := mk; exact zero_make s m i pid mine _
  by_cases cl : ∃ i gid k seed, x = .close i gid k seed
  · obtain ⟨i, gid, k, seed, rfl⟩ := cl; exact zero_close s i gid k seed
  let Rel (c : Core G) (u u' : Tab (Below T)) := c.made = s.made ∧ Zero (few c) u u'
  have b (s' : Box' T) (z) : Cq (tab T) (tab T) (Rel (core s')) (fun _ => Rel (core s')) (base z) (base z) := cq_and fun _ => zero_base z
  have d (s' : Box' T) (m V x) : Even (tab T) (tab T) (Rel (core s')) (drawOf 0 s' m V x) (drawOf 1 s' m V x) :=
    fun D N n t t' F F' r z y k => zero_even s' m V x D _ (fun _ _ a => a) t t' F F' r.2 z (fun _ _ a => y _ _ (n _ _ ⟨r.1, a⟩))
      fun _ _ _ a => k _ _ _ ⟨r.1, a⟩
  have At (s' : Box' T) : Atoms C' ld 0 1 _ _ (Rel (core s')) s' := atoms_of_draw (by omega) (by omega) (b s') (d s')
  refine stays_of (cp_weak (?_ : Moves C' ld 0 1 _ _ Rel s x) (fun _ _ r => ⟨rfl, r⟩) fun a _ _ r => ⟨r.2, (congrArg rest r.1).le⟩)
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, not_true, Op.isOra] at p o
  case own i x =>
    refine moves_own fun g => cq_weak (cq_and (P := s.made = s.made) (A := Zero (few (ownCore (core s) i x))) fun _ =>
      zero_both (z := .inr (.seed i x)) ?_ ?_) (fun _ _ r => ⟨rfl, r.2.more ?_ ?_ ?_ ?_⟩) fun _ _ _ r => ⟨?_, r.2⟩
    · cases x <;> exact g
    · rintro _ _ ⟨⟩; cases x <;> first | trivial | exact .inl (.head _)
    · cases x <;> rfl
    · cases x <;> rfl
    · cases x <;> exact fun _ => id
    · intro j y; cases x <;> cases y <;> first | exact id | exact Or.imp (.tail _) id
    · cases x <;> rfl
  case make => exact (mk ⟨_, _, _, _, rfl⟩).elim
  case draw => exact moves_draw (d s _ _ _ _ _ yes) fun _ _ _ => d s _ _ _ _ _ yes
  case deal m x =>
    refine moves_deal At fun _ _ => ?_
    have d := deal_of_draw (by omega) (by omega) (b s) (d s) m x True _ yes
    split <;> exact ⟨fun _ _ r => r, d⟩
  case ek => exact moves_ek At fun _ _ _ _ r => r
  case dec => exact moves_dec At fun _ _ r => r
  case star => exact moves_star fun _ _ _ _ _ r => r
  case send => exact moves_send At fun ms ek _ _ _ _ _ => cp_weak (B' := fun _ => Rel (core s)) (d s _ _ (.m _ ek) _ _ yes) (fun _ _ r => r) fun _ _ _ r _ => r
  case image V _ => exact moves_image At fun _ => si_of_draw (by omega) (by omega) (b s) (d s) V _ _ yes
  case close => exact (cl ⟨_, _, _, _, rfl⟩).elim
end Couple
open Rime.BoundSessions.Agreement.Keygen.Couple Shared.Games Common in
theorem draws (tl : Tools) : Draws := fun G T c C' ld w B v M fit hv hs => by
  have one (lv) : worth₂ C' ld c lv (tab T) (tab T) (fun _ => none) B ≤ 1 := worth_eq C' ld c lv _ _ B ▸ worth_le_one ..
  have top (lv) := ne_top_of_le_ne_top ENNReal.one_ne_top (one lv)
  simp only [boxed_worth, worth_eq]
  refine ⟨?_, ?_⟩
  · have f : ((G.W.qRun ^ 2 : ℕ) : ENNReal) / 2 ^ 257 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top 1, f⟩) (Keygen.Couple.zero_le_one' c B)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (top 1) f, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow]; rfl
  · have : ∀ x, Countable (DrawY G x) := fun x => by rcases x with ⟨_, x⟩; cases x <;> infer_instance
    have k := keyed_hop (drawLaw G) tl fit c (lv := 2) (by omega) (fun _ => drawRoute) (fun z k => ?_) (fun _ z => ?_) B v M hv hs
    · have l := late_le (C' := C') (ld := ld) c B
      have e := early_le (C' := C') (ld := ld) c B
      have e' : worth₂ C' ld c 2 (earlyBox T) (earlyBox T) (fun _ => none, (), fun _ => none) B ≤ 1 := worth_eq C' ld c 2 _ _ B ▸ worth_le_one ..
      exact (Real.sqrt_le_sqrt (real_le e e')).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add (real_le l (one 2)) le_rfl) le_rfl k)
    · rcases z with x | _ | _ | _
      · cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_map _ (weigh_below rfl (le_max_left ..))
      all_goals exact weigh_side _ (le_max_right ..)
    · unfold drawRoute; split
      · exact calls_add (m := 0) (calls_one _) fun _ => trivial
      · split
        · exact calls_add (m := 0) (calls_one _) fun _ => trivial
        · exact calls_one _
      · exact calls_one _
end Keygen
end Agreement
end
end BoundSessions
end Rime
