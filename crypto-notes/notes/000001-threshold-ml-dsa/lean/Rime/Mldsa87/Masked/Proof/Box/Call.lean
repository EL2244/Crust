import Rime.Mldsa87.Masked.Proof.Box.CallTry
import Rime.Mldsa87.Masked.Proof.Box.Dom
import Rime.Mldsa87.Masked.Proof.Box.Guard
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
namespace Anew
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Constants (coin)
attribute [local irreducible] cells choose
variable (F : Frame)
def norm (s : State) : State := if s.lost then { s with set := blank } else s
def mute (m : Mode) : (x : Call F.t) → State → P (x.Reply × State)
  | .f y, s => if s.lost then pure (0, s) else answer F m (.f y) s
  | x, s => (fun r => (r.1, norm r.2)) <$> answer F m x s
def shut (o : Bytes × Bytes) (s : State) : P Bool := if s.lost then pure false else ending .unset o s
theorem norm_lost (s : State) : (norm s).lost = s.lost := by unfold norm; split_ifs <;> rfl
theorem norm_live {s : State} (h : ¬ s.lost) : norm s = s := if_neg h
theorem mute_live (m) (x : Call F.t) {s : State} (h : ¬ s.lost) : mute F m x s = (fun r => (r.1, norm r.2)) <$> answer F m x s := by
  cases x <;> try rfl
  simp only [mute, if_neg h, answer, Functor.map_map, norm_live h]
theorem mute_stays (m) (x : Call F.t) (s : State) (h : s.lost) : Leaves (fun r => r.2.lost = true) (mute F m x s) := by
  have e (x : Call F.t) : Leaves (fun r => r.2.lost = true) ((fun r => (r.1, norm r.2)) <$> answer F m x s) :=
    leaves_bind (Mix.lost_stays F m x s h) fun r u => (norm_lost _).trans u
  cases x <;> try exact e _
  rw [mute, if_pos h]; exact h
theorem muted (T : Tools) (f : P ((Key × Mat) × State)) (m) (B : Caller F.t) :
    (Game.on (fun _ : Bytes => unif Out) f (answer F m) (ending .unset)).chance B =
      (Game.on (fun _ : Bytes => unif Out) f (mute F m) shut).chance B := by
  refine le_antisymm ((dom_by (h' := mute F m) (l' := shut) T (fun _ => 1) 1 ENNReal.one_ne_top (fun _ => True) (·.lost) (fun _ _ _ => ⟨trivial, le_rfl⟩)
    (fun g x s _ r hr => ⟨trivial, fun h => Mix.leaves_fixed g (Mix.lost_stays F m x s h) r hr⟩) (fun g a s _ => ?_)
    (fun g x s K _ h => ?_) B).trans_eq (by simp)) ((dom_by (h' := answer F m) (l' := ending .unset) T (fun _ => 1) 1
    ENNReal.one_ne_top (fun _ => True) (·.lost)
    (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun g x s _ r hr => ⟨trivial, fun h => Mix.leaves_fixed g (mute_stays F m x s h) r hr⟩)
    (fun g a s _ => ?_) (fun g x s K _ h => ?_) B).trans_eq (by simp))
  · split_ifs with h; exacts [Mix.lost_ends g _ a s h, by rw [shut, if_neg h, one_mul]]
  · rw [mute_live F m x h, fixed_map, Core.avg_map, one_mul]
    exact Core.avg_mono fun r => by split_ifs with u; exacts [zero_le, by rw [norm_live u, one_mul]]
  · split_ifs with h; exacts [by rw [shut, if_pos h]; exact if_neg nofun, by rw [shut, if_neg h, one_mul]]
  · rw [mute_live F m x h, fixed_map, Core.avg_map, one_mul]
    exact Core.avg_mono fun r => by rw [norm_lost]; split_ifs with u; exacts [zero_le, by rw [norm_live u, one_mul]]
def after (s : Table × State) (a : Try F.t) (coins : List Bool) : Option Kept → Option (High × Option Pick) × Table × State
  | some k => (some (cellOf k.w, k.pick), s.1, { s.2 with atts := s.2.atts ++ [⟨a.mu, k.pick, coins, k.Z, ∅⟩], set := k.set })
  | none => (none, s.1, { s.2 with lost := true })
def code : (x : Call F.t) → Table × State → C Side (x.Reply × Table × State)
  | .f y, s => if s.2.lost then pure (0, s) else (·, s) <$> rd s.1 s.2.set y
  | .draw a, s => match s.2.dealt with
    | some d => if ¬ s.2.lost ∧ s.2.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M then
        sample (each a.h fun _ => coin (1 / a.M)) >>= fun c =>
          after F s a (List.ofFn c) <$> attemptC F s.2.A s.1 d.1 d.2 a ((List.ofFn c).all id) s.2.set
      else pure (none, s)
    | none => pure (none, s)
  | x, s => (fun r => (r.1, s.1, r.2)) <$> (answer F .plain x s.2).via fun y => call (Ask.ask y)
def close (o : Bytes × Bytes) (s : Table × State) : C Side Bool := if s.2.lost then pure false else s.2.dealt.elim (pure false) fun d =>
  (fun r => decide (¬ s.2.lost ∧ ∃ x ∈ r, Wins .unset s.2 x)) <$> pointOf (rd s.1 s.2.set) ⟨s.2.rho, s.2.A, high d.2⟩ o.1 o.2
def begin (φ : Figures) : PMF ((Key × Mat) × Table × State) := (unif (Key × Mat × Table)).bind fun k => (unif (Vec 8 Fq)).map fun t =>
  ((k.1, k.2.1), k.2.2, ⟨k.1, k.2.1, some k.2.2, fun _ => t, none, true && decide (¬ (φ.Good k.2.1 ∧ φ.Even k.2.2)), [], blank⟩)
def cap (s : Table × State) : ℕ := (if s.2.lost then F.na else min s.2.atts.length F.na) * (F.tries + 1)
theorem cap_le (s) : cap F s ≤ F.na * (F.tries + 1) := Nat.mul_le_mul_right _ (by split_ifs <;> omega)
theorem code_counts (x : Call F.t) (s : Table × State) : ∃ n, (¬ x.isOra → Cost (code F x s) (n * 8)) ∧
    Law.Calls isSet (code F x s) n ∧ cap F s + n ≤ F.na * (F.tries + 1) ∧
    Leaves (fun y => cap F s + n ≤ cap F y.2 ∧ y.2.2.A = s.2.A ∧ (s.2.lost → y.2.2.lost)) (code F x s) := by
  obtain ⟨g, rho, A, g₀, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y =>
    refine ⟨0, fun h => (h rfl).elim, ?_, cap_le .., ?_⟩ <;> rw [code] <;> split_ifs
    exacts [trivial, Law.calls_map.2 (sets_rd ..), ⟨le_rfl, rfl, id⟩, leaves_map _ fun _ => ⟨le_rfl, rfl, id⟩]
  | deal rest =>
    refine ⟨0, fun _ => trivial, trivial, cap_le .., ?_⟩
    simp only [code, answer, Hop.via_pure, map_pure]; split_ifs <;> exact ⟨le_rfl, rfl, id⟩
  | peek n i =>
    refine ⟨0, fun _ => trivial, trivial, cap_le .., ?_⟩
    simp only [code, answer, Hop.via_pure, map_pure]
    cases atts[n]? with
    | none => exact ⟨le_rfl, rfl, id⟩
    | some b => dsimp only; split_ifs <;> exact ⟨by simp [cap], rfl, id⟩
  | draw a =>
    rcases dealt with _ | d
    swap
    · simp only [code]; split_ifs with h
      · have e : cap F (g, ⟨rho, A, g₀, star, some d, lost, atts, set⟩) + (F.tries + 1) = (atts.length + 1) * (F.tries + 1) := by
          rw [cap, if_neg h.1, min_eq_left h.2.1.le, Nat.succ_mul]
        refine ⟨F.tries + 1, fun _ => cost_draw fun _ => cost_map _ (counts_attempt ..).1,
          sets_draw fun _ => Law.calls_map.2 (counts_attempt ..).2, e ▸ Nat.mul_le_mul_right _ h.2.1,
          fun c => leaves_map _ fun k => ⟨e ▸ Nat.mul_le_mul_right _ ?_, by cases k <;> rfl, fun l => (h.1 l).elim⟩⟩
        cases k
        · exact h.2.1
        · have := h.2.1; simp only [after, if_neg h.1, List.length_append, List.length_singleton]; omega
      · exact ⟨0, fun _ => trivial, trivial, cap_le .., le_rfl, rfl, id⟩
    · exact ⟨0, fun _ => trivial, trivial, cap_le .., le_rfl, rfl, id⟩
def proj (s : Table × State) (T : Cover) : State := norm { s.2 with g := some s.1, set := merge s.2.set T }
variable {F} {φ : Figures}
theorem world_ideal (T : Tools) (H : F.Fit φ) (new : Bool) (B : Caller F.t) :
    (world (F.na * (F.tries + 1)) (φ.e * φ.cell) new (begin φ) (code F) close).chance B =
      (ideal F φ false true (.loop (how new)) .unset).chance B := by
  refine Eq.trans ?_ (muted F T _ _ B).symm
  refine world_eq proj (cap F) (fun s => ¬ s.2.lost → φ.Good s.2.A)
    (fun G => ?_) (fun y hy => ?_) (fun x s J => ?_) (fun G x s c T J hc hT => ?_) (fun G a s c T => ?_) B
  · rw [begin, PMF.map_bind, fixed_bind, fixed_sample]
    refine congrArg _ (funext fun ⟨rho, A, g⟩ => ?_)
    rw [PMF.map_comp]; refine (fixed_bind ..).trans ?_; rw [fixed_sample, if_neg Bool.false_ne_true]
    refine congrArg _ (funext fun t => congrArg PMF.pure (Prod.ext rfl ?_))
    have : merge blank blank = blank := funext fun y => by simp [merge]
    simp only [comp, proj, this, norm, ite_self]
  · obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    intro h; by_contra g; exact h (by simp [g])
  · obtain ⟨n, -, a, -, b⟩ := code_counts F x s
    refine ⟨n, a, bind_pure (code F x s) ▸ leaves_bind (f := pure) b fun y u => ?_⟩
    exact ⟨u.1, fun h => u.2.1 ▸ J fun l => h (u.2.2 l)⟩
  · obtain ⟨g, rho, A, g₀, star, dealt, lost, atts, set⟩ := s
    cases x with
    | f y =>
      cases lost
      · simp [mute, code, proj, norm, answer, fixed_read, run_map, run_rd, PMF.pure_map]
      · exact Eq.trans (by rfl) (run_done _ _ _)
    | deal rest => cases lost <;> cases dealt <;> exact Eq.trans (by rfl) (run_done _ _ _)
    | peek n i =>
      rw [show proj (g, ⟨rho, A, g₀, star, dealt, lost, atts, set⟩) T =
        ⟨rho, A, some g, star, dealt, lost, atts, bif lost then blank else merge set T⟩ by cases lost <;> rfl]
      simp only [mute, code, answer, Hop.via_pure, map_pure, run_pure, PMF.pure_map]
      cases lost <;> cases atts[n]? <;> first | rfl | (dsimp only; split_ifs <;> rfl)
    | draw a =>
      cases lost
      swap
      · cases dealt <;> simp [mute, code, proj, norm, answer, run_pure, PMF.pure_map] <;> rfl
      rcases dealt with _ | d
      · exact Eq.trans (by rfl) (run_done _ _ _)
      simp only [mute, code, proj, norm, answer, Bool.false_eq_true, if_false, not_false_eq_true, true_and]
      split_ifs with h
      swap
      · exact Eq.trans (by rfl) (run_done _ _ _)
      have room : c + (F.tries + 1) ≤ F.na * (F.tries + 1) := by
        have := Nat.mul_le_mul_right (F.tries + 1) (Nat.succ_le_of_lt h.1)
        rw [cap, if_neg Bool.false_ne_true, min_eq_left h.1.le] at hc; rw [Nat.succ_mul] at this; omega
      have fit₀ : Fits (φ.e * φ.cell) firstLaw (spots F A a) (off none) := fits H.1 A a.mu a.off (w := Prod.fst) (fun x => by
        rw [firstLaw, PMF.map_comp, show (Prod.fst ∘ fun w : Vec 8 Fq => ((w, 0) : Side)) = id from rfl, PMF.map_id]
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 H.1.e.1)) _
      have fit (c keep) : Fits (φ.e * φ.cell) (tryLaw' F A d.1 a c) (spots F A a) keep := fits H.1 A a.mu a.off (w := Prod.fst) (fun x => by
        refine le_trans (le_of_eq ?_) ((H.1.flat A (J Bool.false_ne_true) _ h.2.1 _ h.2.2.1 (Constants.centre a.D c a.e) (x + a.target F d.1 c)).1.trans_eq
          (congrArg _ ((PMF.uniformOfFintype_apply _).trans (PMF.uniformOfFintype_apply _).symm)))
        rw [tryLaw', PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun Z => ?_
        by_cases e : x + a.target F d.1 c = image A Z
        · rw [if_pos e]; exact if_pos (eq_sub_iff_add_eq.2 e)
        · rw [if_neg e]; exact if_neg fun u => e (eq_sub_iff_add_eq.1 u)) keep
      rw [fixed_map, fixed_bind, fixed_sample, run_bind, run_sample, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine congrArg _ (funext fun cs => ?_)
      rw [fixed_map, attempt_eq g d.2 fit₀ fit _ set room hT, comp, run_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      obtain ⟨_ | k, t⟩ := r <;> rfl
  · obtain ⟨g, rho, A, g₀, star, dealt, lost, atts, set⟩ := s
    cases lost
    swap
    · exact Eq.trans (by rfl) (run_done _ _ _)
    rcases dealt with _ | d
    · exact Eq.trans (by rfl) (run_done _ _ _)
    simp only [shut, close, proj, norm, ending, Bool.false_eq_true, if_false, Option.elim, fixed_map, run_map, PMF.map_comp]
    rw [run_pointOf (S := Side) _ _ _ _ _ c, PMF.map_comp]; rfl
end Anew
open Rime.Mldsa87.MaskedForm.Core.Anew in
theorem calls (T : Tools) : Calls := fun F φ B H v bounds => by
  have pos : 0 ≤ φ.e * φ.cell := mul_nonneg (zero_le_one.trans H.1.e.1) H.1.signs.2.2.1
  have := near (F.na * (F.tries + 1)) _ true (begin φ) (code F) close T Call.isOra
    (fun s => (F.na * (F.tries + 1) - cap F s) * 8 + 8) (8 * (F.na * (F.tries + 1)) + 8) pos ?_ (fun y _ => by omega) ?_ ?_ B v bounds
  · rwa [world_ideal T H, world_ideal T H] at this
  · intro x s h; cases x <;> try cases h
    rw [code]; split_ifs; exacts [.inl ⟨_, rfl⟩, ora_rd ..]
  · intro x s h
    obtain ⟨n, a, -, b, c⟩ := code_counts F x s
    refine ⟨_, a h, by omega, bind_pure (code F x s) ▸ leaves_bind (f := pure) c fun y u => ?_⟩
    have := u.1; have := cap_le F y.2; show _ ≤ _; omega
  · intro a s; unfold close; split_ifs; · trivial
    cases s.2.dealt with
    | none => trivial
    | some t => exact cost_map _ (cost_mono (cost_pointOf ..) (by omega))
end Rime.Mldsa87.MaskedForm.Core
