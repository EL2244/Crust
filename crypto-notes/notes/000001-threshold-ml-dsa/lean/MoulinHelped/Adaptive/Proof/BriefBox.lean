import MoulinHelped.Adaptive.Proof.BriefPlan
/-! # The MAC keys and masks against uniform masks, with no loss while no false value passes -/
open Common.Hop MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief
open scoped ENNReal
variable {G : Setup} {α σ τ : Type} {l : Trail G} {b : Brief.Box G} {g : Ghost} {c : Call G}

omit [Bad] in
/-- A family of states on the left against one state on the right, where dead states on the left are worth nothing. -/
theorem val_family_cut {P : Trail G → Brief.Ask G → Prop} {h : Hosts G σ} {h' : Hosts G τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Dead : σ → Prop) (dead : ∀ A s, Dead s → Hop.val h fin A s = 0)
    (last : ∀ a l t, Inv l t → avg (K t) (fin a) ≤ fin' a t)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞) (Ψ : Option Vals × τ → ℝ≥0∞), Inv l t → P l x → (∀ r s, Dead s → F (r, s) = 0) →
      (∀ r t', Fits x r → Inv ((x, r.isSome) :: l) t' → avg (K t') (fun s => F (r, s)) ≤ Ψ (r, t')) →
      avg (K t) (fun s => avg (h x s) F) ≤ avg (h' x t) Ψ)
    (A : Caller G α) : ∀ l t, Ruled P A l → Inv l t → avg (K t) (Hop.val h fin A) ≤ Hop.val h' fin' A t := by
  induction A with
  | ret a => intro l t _ i; simp only [funext (val_ret h fin a), val_ret]; exact last a l t i
  | draw q k ih =>
    intro l t R i; simp only [funext (val_draw h fin q k), val_draw]
    rw [Up.mean_comm]; exact Up.mean_mono _ fun b hb => ih b l t (R b hb) i
  | ask x k ih =>
    intro l t R i; simp only [funext (val_ask h fin x k), val_ask]
    exact step l t x _ _ i R.1 (fun _ s d => dead _ s d) fun r t' f i' => ih r _ t' (R.2 r f) i'

/-- The box with uniform masks, beside a record of what the masks fix of the dealt values. -/
def haunted : Hosts G (Brief.Box G × Ghost)
  | .inl no, z => (boxI (.inl no) z.1).map fun r => (r.1, r.2, z.2.opens no)
  | .inr c, z => if c.holds (z.1.last c) then (unif Flat).map fun u => let v := ideal c z.1 (nth u); let r := z.1.sends c (nth u) v
      (r.1, r.2, if z.1.Last c then z.2.after c z.1 v else z.2) else pure (none, z)
theorem haunted_le (pay : α → ℝ≥0∞) (A : Caller G α) (z : Brief.Box G × Ghost) :
    Hop.val haunted (fun a _ => pay a) A z ≤ Hop.val boxI (fun a _ => pay a) A z.1 := by
  refine val_le_rel (h := haunted) (h' := boxI) (fin := fun a _ => pay a) (fin' := fun a _ => pay a) (fun z w => w = z.1) (fun a s t _ => le_rfl) (fun x s t F F' e h => ?_) A z _ rfl
  subst e
  rcases x with no | c
  · exact (Up.mean_map ..).trans_le (Up.mean_mono _ fun u _ => h _ _ _ rfl)
  · simp only [haunted, Brief.lazy]
    by_cases e : c.holds (s.1.last c)
    · simp only [if_pos e, Up.mean_map]; exact Up.mean_mono _ fun u _ => h _ _ _ rfl
    · rw [if_neg e, if_neg e, Up.mean_pure', Up.mean_pure']
      exact h _ _ _ rfl
/-- Where a mask cannot be drawn again, a false value passes. -/
theorem cheats_of (T : Facts l b g) (o : Ok l (.inr c)) (hold : c.holds (b.last c)) (last : b.Last c) (ν : Noise G)
    (h : ¬ Fine (g.fix c.no) c b (keys (base ν c.no))) : Cheats (veiled b g ν) (.inr c) := by
  refine ⟨hold, last, ?_⟩
  simp only [Fine, not_forall, not_and_or, not_not] at h
  rw [show (veiled b g ν).guards c.no = _ from congrFun (T.map o) _]
  obtain ⟨τ, e, ⟨i, m⟩ | ⟨i, m⟩⟩ := h
  · have k := in_stage1 i
    split_ifs at k
    · simp [multK, k] at m
    obtain ⟨t1, t2⟩ := T.mult3 o last i.1 k
    refine ⟨τ, i.1, .inr ⟨k, or_iff_not_imp_left.2 fun tr => ⟨Eq.trans ?_ m, fun z => i.2.2.2 ?_⟩⟩⟩
    · obtain ⟨φ, e⟩ := Option.ne_none_iff_exists'.1 t1
      simp only [multK, k, Prod.fst_add, elt_adj1 (Brief.live_lt o.1 i.1) (Nat.zero_le _), e, Option.elim]
    · rw [t2, (gap_zero c _ (b.err c 1 _).1 τ).2 z, mul_zero, zero_add] at m
      simp only [Brief.Bare, k]; exact ⟨not_not.1 tr, z.1, m, z.2⟩
  · have k := in_stage2 i
    split_ifs at k
    · simp [multK, k] at m
    obtain ⟨t1, t2⟩ := T.mult2 o last i.1 k
    refine ⟨τ, i.1, .inl ⟨k, fun (tr : b.True c τ) => i.2.2.2 ?_, Eq.trans ?_ m⟩⟩
    · rw [t2, dot_zero _ fun n hn => by simpa [Brief.Box.delta, skip] using tr n hn, zero_add] at m
      simp only [Brief.Bare, k]; exact ⟨tr, m⟩
    · obtain ⟨φ, e⟩ := Option.ne_none_iff_exists'.1 t1
      simp only [multK, k, Prod.snd_add, elt_adj2 (Brief.live_lt o.1 i.1) (Nat.zero_le _), e, Option.elim]
theorem watched_eq (x : Brief.Ask G) (s : Brief.Box G) (F : Option Vals × Brief.Box G × Bool → ℝ≥0∞) (dead : ∀ r s, F (r, s, true) = 0) :
    avg (watched x (s, false)) F = if Cheats s x then 0 else avg (boxR x s) fun r => F (r.1, r.2, false) := by
  rw [watched, Up.mean_map]
  split_ifs with h
  · simp only [h, decide_true, Bool.or_true, dead, Up.mean_const]
  · simp only [h, decide_false, Bool.or_false]

theorem step_cut (T : Facts l b g) (x : Brief.Ask G) (F : Option Vals × Brief.Box G → ℝ≥0∞) (Ψ : Option Vals × Brief.Box G × Ghost → ℝ≥0∞)
    (o : Ok l x) (next : ∀ r (t : Brief.Box G × Ghost), Fits x r → Facts ((x, r.isSome) :: l) t.1 t.2 →
      avg (unif (Noise G)) (fun ν => F (r, veiled t.1 t.2 ν)) ≤ Ψ (r, t)) :
    avg (unif (Noise G)) (fun ν => if Cheats (veiled b g ν) x then 0 else avg (boxR x (veiled b g ν)) F) ≤ avg (haunted x (b, g)) Ψ := by
  have drop : avg (unif (Noise G)) (fun ν => if Cheats (veiled b g ν) x then 0 else avg (boxR x (veiled b g ν)) F) ≤
      avg (unif (Noise G)) fun ν => avg (boxR x (veiled b g ν)) F := Up.mean_mono _ fun ν _ => by split_ifs; exacts [zero_le, le_rfl]
  rcases x with no | c
  · refine drop.trans ?_
    simp only [haunted, Brief.lazy, Up.mean_map]
    refine le_trans (le_of_eq ?_) ((Up.mean_const _ (avg (unif (Noise G)) fun ν => F (none, veiled b (g.opens no) ν))).ge.trans
      (Up.mean_mono _ fun u _ => next none ({ b with guards := update b.guards no (nth u) }, g.opens no) rfl (T.opens o _)))
    refine Eq.trans ?_ (mean_open o.1 fun β => F (none, { b with guards := fun i => (g.opens no).x i (β i) }))
    refine Up.mean_congr _ fun ν _ => Up.mean_congr _ fun u _ => congrArg (fun y => F (none, { b with guards := y })) (funext fun i => ?_)
    by_cases e : i = no
    · subst e; simp [Ghost.opens]
    · simp [Ghost.opens, veiled, update_of_ne e]
  by_cases hold : c.holds (b.last c)
  swap
  · refine drop.trans ?_
    have (ν : Noise G) : boxR (.inr c) (veiled b g ν) = pure (none, veiled b g ν) := if_neg hold
    simp only [haunted, if_neg hold, this, Up.mean_pure']
    refine next none (b, g) (fun k => absurd ?_ hold) (T.still o T.marked.quiet rfl nofun)
    rw [o.1.holds, if_pos k]; trivial
  have R (ν : Noise G) : boxR (.inr c) (veiled b g ν) = (unif Flat).map fun u => (veiled b g ν).sends c (nth u) (real c (veiled b g ν) (nth u)) :=
    if_pos hold
  by_cases last : b.Last c
  swap
  · refine drop.trans ?_
    simp only [haunted, if_pos hold, if_neg last, Up.mean_map, R]
    rw [Up.mean_comm]
    refine Up.mean_mono _ fun u _ => le_trans (le_of_eq (Up.mean_congr _ fun ν _ => ?_))
      (next _ (_, g) (fun _ => rfl) (T.still o (T.marked.sends (nth u) _) (if_neg last) fun _ => last))
    rw [sends_early (b := veiled b g ν) last _ _ (ideal c b (nth u))]; rfl
  let Γ (v : Vals) (y : ℕ → Vals) := F ((b.sends c 0 v).1, { (b.sends c 0 v).2 with guards := y })
  have left (ν : Noise G) : avg (boxR (.inr c) (veiled b g ν)) F =
      Γ (veilOn (g.fix c.no) c b (base ν c.no)) (spread g.x c.no #c.dg.task.signers (g.fix c.no) ν) := by
    rw [R, Up.mean_map, ← Up.mean_const (unif Flat) (Γ _ _)]
    refine Up.mean_congr _ fun u _ => ?_
    rw [sends_last (b := veiled b g ν) last, show real c (veiled b g ν) (nth u) = _ from
      real_adj (T.ready o last) _ (congrFun (T.map o) _) _]
    unfold spread
    rw [← T.map o, update_eq_self]
    rfl
  simp only [haunted, if_pos hold, if_pos last, Up.mean_map, left]
  refine (Up.mean_mono _ (g' := fun ν => if Fine (g.fix c.no) c b (keys (base ν c.no)) then
    Γ (veilOn (g.fix c.no) c b (base ν c.no)) (spread g.x c.no #c.dg.task.signers (g.fix c.no) ν) else 0) fun ν _ => ?_).trans ?_
  · by_cases fine : Fine (g.fix c.no) c b (keys (base ν c.no))
    · rw [if_pos fine]; split_ifs; exacts [zero_le, le_rfl]
    · rw [if_neg fine, if_pos (cheats_of T o hold last ν fine)]
  rw [resend (T.ready o last) (T.lt o) g.x Γ]
  refine Up.mean_mono _ fun u _ => (Up.mean_mono _ fun ν _ => ?_).trans (next (b.sends c (nth u) (ideal c b (nth u))).1
    ((b.sends c (nth u) (ideal c b (nth u))).2, g.after c b (ideal c b (nth u))) (fun _ => rfl)
    (T.last o last (nth u) (ideal c b (nth u))))
  split_ifs
  · rw [sends_last last (nth u)]; exact le_rfl
  · exact zero_le

theorem honest : Honest := fun G α pay A R => by
  let g : Ghost := ⟨fun _ _ _ => (none, none), fun _ _ => 0, ∅, ∅⟩
  have := val_family_cut (P := Ok) (h := watched) (h' := haunted) (fin := fun a z => if z.2 then 0 else pay a) (fin' := fun a _ => pay a)
    (fun z => (unif (Noise G)).map fun ν => (veiled z.1 z.2 ν, false)) (fun l z => Facts l z.1 z.2) (·.2 = true)
    (Gap.val_dead _ (fun a s d => if_pos d) fun x s d r hr => ?_) (fun a l t _ => ?_) (fun l t x F Ψ T o dead next => ?_) A [] ({}, g) R Facts.start
  · rw [Up.mean_map, show (fun ν => Hop.val watched (fun a z => if z.2 then 0 else pay a) A (veiled ({} : Brief.Box G) g ν, false)) =
      fun _ => Hop.val watched (fun a z => if z.2 then 0 else pay a) A ({}, false) from rfl, Up.mean_const] at this
    exact this.trans (haunted_le pay A _)
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (Bool.or_eq_true ..).mpr (.inl d)
  · rw [Up.mean_map]; exact (Up.mean_const ..).le
  · simp only [Up.mean_map] at next ⊢
    simp only [watched_eq x _ F fun r s => dead r _ rfl]
    exact step_cut T x (fun r => F (r.1, r.2, false)) Ψ o next
end MoulinHelped.Adaptive.Queue
