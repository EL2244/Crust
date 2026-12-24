import MoulinCores.Proof.Engine.First.RunsTo

/-! # First kind: the calls of both translators, and the joined bounds -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First
open Run.Swap (costs_aside)

namespace Swap
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {α : Type} (u v w : ℕ)
/-- The weights `u`, `v` and `w` for calls of `H`, of `Hash` and of the game. -/
def onWire : Bytes ⊕ Wire.First.Move F.rings → ℕ | .inl _ => u | .inr (.hash _) => v | .inr _ => w
/-- The price of a move of the adversary of the functionality. -/
def onRun : Bytes ⊕ Turn F (F.setting C C').Adv → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine z) => (4 * u + F.perMove * w) * (Enters.isEnter z).toNat | _ => 4 * u + F.perMove * w
/-- The price of a move on messages. -/
def onMail : Bytes ⊕ Turn F (Mail F C C') → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine (.plain (.hash _))) => 0 | _ => 4 * u + F.perMove * w

theorem costs_through {P : MailPlayer F C C' α} {n} (h : Costs (onMail u v w) P n) : Costs (onRun u v w) (through X P) n := by
  have sim {β : Type} {x : (F.setting C C').Acts β} {k} (hx : x.Calls Enters.isEnter k) : Costs (onRun (F := F) (C := C) (C' := C') u v w)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z)))
      ((4 * u + F.perMove * w) * k) := Costs.via (fun z => Costs.call le_rfl) ((Costs.of_calls hx).times _)
  have o := Enters.only_enter (G := F.setting C C')
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | _ | (z | k | _ | _ | _) | _) s
  any_goals exact Costs.map (Costs.call le_rfl)
  · refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact (sim (Enters.started_calls ..)).map
  · exact (sim (Enters.fix_calls o ..)).le (Nat.zero_le _)
  · exact (sim (Enters.join_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.reply_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.verdict_calls o ..)).le (Nat.zero_le _)
  · exact (sim (Enters.aside_calls o ..)).le (Nat.zero_le _)

/-- The weights on the calls of the translator's code. -/
abbrev inRelay : (Bytes ⊕ Wire.First.Move F.rings) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (onWire u v w) fun _ => 0
theorem costs_common (s : Copy F C C') (x named n) : Costs (inRelay u v w) (s.common N X x named n) (Run.Swap.onRun u v w (.inr x)) := by
  refine Costs.map (Costs.via ?_ (Run.Swap.costs_move N X u v w x s.base))
  rintro ((z | z | ⟨c, _, _⟩) | z)
  · exact Costs.call le_rfl
  · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.call le_rfl

theorem costs_translate {P : RunPlayer F C C' α} {n} (h : Costs (onRun u v w) P n) : Costs (onWire u v w) (translate panel N X P) n := by
  have one : w ≤ F.perMove * w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move, onRun]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((costs_common ..).bind (fun _ => Costs.pure _ 0) le_rfl)
  · exact costs_common ..
  · exact Costs.ite (costs_common ..).map trivial
  · split
    · trivial
    · exact (costs_common ..).map
    · trivial
  · exact costs_common ..
  · refine Costs.ite (Costs.bind (a := u * 4) (b := w) ?_ (fun r => Costs.bind (a := w) (b := 0) (Costs.call le_rfl) (fun _ => trivial) le_rfl)
      (by omega)) trivial
    refine Costs.via ?_ ((step_hashes C N x _).times u)
    rintro (z | z)
    · exact Costs.call (by simp [onWire])
    · trivial
  · exact Costs.ite (Costs.map (Costs.call (one.trans (Nat.le_add_left ..)))) trivial
  · exact Costs.map (Costs.call (one.trans (Nat.le_add_left ..)))
  · exact costs_common ..
end Swap

theorem joinedCalls : JoinedCalls := fun p F panel C C' X N _ P h h' h'' m hP => by
  have k (u v w) : Costs (Swap.onWire u v w) (translate panel N X (through X P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
    Swap.costs_translate panel N X u v w (Swap.costs_through X u v w
      (((((Costs.of_calls hP.1).times u).add ((Costs.of_calls hP.2.1).times v)).add ((Costs.of_calls hP.2.2.2).times _)).mono
        (by rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | (z | _ | _ | _ | _) | _) <;> simp [Swap.onMail]) le_rfl))
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals rintro (z | z | _ | _ | _) <;> simp [Swap.onWire]

theorem onEngine (toRuns : ToRuns) (overRuns : OverRuns) (calls : JoinedCalls) (wire : Wire.First.UnforgeableOnMessages) : UnforgeableOnEngine :=
  fun p F panel C C' X N P k h h' h'' m n ε α T ok cap lo hi hP hb => by
    have a := toRuns p F panel C C' X N (p.noise · 0) Unit (fun _ => pure ()) (fun _ => P) k h h' h'' m n T fun _ => ⟨hP, hb⟩
    have b := (overRuns p F panel C C' X N k ε T ok).1 (through X P)
    have c := wire p F.rings panel C C'.1 N _ _ _ _ ε α T.1.profile ok T.1.setting.within C'.2 cap lo hi (calls p F panel C C' X N _ P h h' h'' m hP)
    intro m'
    simp only [m'] at *
    linarith

theorem joinedOnEngine (toRuns : ToRuns) (overRuns : OverRuns) (calls : JoinedCalls) (link : PerLink) (wire : Wire.First.Joined)
    (counts : JoinedCounts) : JoinedOnEngine := fun p F panel C C' X N d P h h' h'' m a s hP => by
  intro m' A y
  have c (w) := calls p F panel C C' X N _ (P w) h h' h'' m (hP w)
  have main (k b : ℕ) (ε : ℝ) (T : Tagged panel X k) (ok : Ok F.rings panel ε) (hb : ∀ w, Names (P w) b) :
      onMessages panel N d.draw X opened P ≤ engineError X h'' m b k + joinedBound p N a ((h' + 4 * m') * ε) y := by
    rw [add_comm]
    exact (toRuns p F panel C C' X N _ _ _ P k h h' h'' m b T fun w => ⟨hP w, hb w⟩).trans
      (add_le_add (((overRuns p F panel C C' X N k ε T ok).2 _ _).trans
        ((wire p F.rings panel C C'.1 N).2 d _ _ _ _ ε a s ok T.1.setting.within C'.2 c)) le_rfl)
  refine ⟨main, fun l T z hl a₁ a₂ ok hb all few => (main _ _ _ T ok hb).trans (add_le_add ?_ ?_), fun k => ?_⟩
  · rw [Join.bits_ofNat 124]
    exact (Run.Swap.bound_le X link z hl a₁ a₂ all).trans_eq (by norm_num)
  · have e : ((h' : ℝ) + 4 * m') * bits 252 ≤ bits 124 := by
      have : (h' : ℝ) + 4 * m' ≤ 2 ^ 128 := by exact_mod_cast few
      rw [Join.bits_ofNat 252, Join.bits_ofNat 124]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
    unfold joinedBound
    gcongr
  · exact ((counts p C C'.1 N _ h' m' k).2 F.rings).2 panel _ c

end MoulinCores.Run.First
