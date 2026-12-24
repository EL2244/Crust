import Common.Hops.Proof.On
import Common.OracleGames.Proof.Chains
import Rime.Mldsa87.Masked.Proof.Box.GhostHost
import Rime.Mldsa87.Masked.Proof.Box.Whole
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample leaves_fixed)
open scoped ENNReal
section Route
variable {Q Q' Q'' α σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
def up (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun x => call (Sum.inl x)
theorem keeps_up (ν) (p : Prog Q R α) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_via (r : (x : Q) → Prog Q' R' (R x)) (h : (y : Q') → σ → Prog Q'' R'' (R' y × σ)) (p : Prog Q R α) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem serve_still (r : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (_ : σ) => (·, s) <$> r x) s = (·, s) <$> p.via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show ((·, s) <$> r x >>= fun y => (k y.1).serve _ y.2) = (·, s) <$> (r x >>= fun y => (k y).via r)
    simp only [_root_.map_bind, bind_map_left, ih]
theorem serve_kept (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (r : (x : Q) → Prog Q' R' (R x)) (s : σ)
    (e : ∀ x, h x s = (·, s) <$> r x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (h x s >>= fun y => (k y.1).serve _ y.2) = (·, s) <$> (r x >>= fun y => (k y).via r)
    simp only [e, _root_.map_bind, bind_map_left, ih]
theorem aside_up {I β : Type} (ν) (f : Prog Q' R' I) (r : (x : Q) → Prog Q' R' (R x)) (l : α → Prog Q' R' β) (A : I → Prog Q R α) :
    aside ν ((·, ()) <$> up f >>= fun y => (A y.1).serve (fun x _ => (·, ()) <$> up (r x)) y.2 >>= fun y => up (l y.1)) =
      f >>= fun i => (A i).via r >>= l := by
  have e : ((·, ()) <$> up f >>= fun y => (A y.1).serve (fun x _ => (·, ()) <$> up (r x)) y.2 >>= fun y => up (l y.1)) =
      up (f >>= fun i => (A i).via r >>= l) := by
    simp only [serve_still, bind_map_left, up, Hop.via_bind, via_via]
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
end Route
variable (F : Frame) (φ : Figures)
abbrev Ask (t : ℕ) := Hide.Call (Option (Call t)) Bytes
abbrev Told' (t : ℕ) : Ask t → Type := Hide.Call.Reply Told fun _ => Out
def route : (x : Call F.t) → Prog (Ask F.t) (Told' F.t) x.Reply
  | .f y => call (Hide.Call.ask y)
  | x => call (Hide.Call.send (some x))
def judge (o : Bytes × Bytes) (s : State) : P Bool := s.dealt.elim (pure false) fun d =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins .unset s x)) <$> pointOf call ⟨s.rho, s.A, high d.2⟩ o.1 o.2
def opening : Prog (Ask F.t) (Told' F.t) (Key × Mat) := (fun s : State => (s.rho, s.A)) <$> call (Hide.Call.send none)
def closing (o : Bytes × Bytes) : Prog (Ask F.t) (Told' F.t) Bool :=
  call (Hide.Call.send none) >>= fun s : State => (judge o s).via fun y => call (Hide.Call.look y)
def toHide : Layer (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) Unit (Told' F.t) Bool where
  σ := Unit
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := (·, ()) <$> up (opening F)
  host x _ := (·, ()) <$> up (route F x)
  last o _ := up (closing F o)
theorem run_toHide (B : Caller F.t) : (toHide F).run B () = opening F >>= fun i => (B i).via (route F) >>= closing F :=
  aside_up _ (opening F) (route F) (closing F) B
theorem judge_via (o : Bytes × Bytes) (s : State) : (judge o s).via (read s.g s.set) = ending .unset o s := by
  unfold judge ending
  cases s.dealt <;> simp only [Option.elim, Hop.via_pure, Hop.via_map, via_pointOf, via_call']
theorem judge_calls (o : Bytes × Bytes) (s : State) : Law.Calls (fun _ => true) (judge o s) 8 := by
  unfold judge pointOf
  cases s.dealt
  · trivial
  cases Strong.sigDecode o.2 <;> simp [Law.Calls, verify, recompute, digest, call, Functor.map, bind, Prog.bind, pure]
theorem looks (B : Caller F.t) {c : Ask F.t → Bool} (hs : ∀ m, c (.send m) = false) (ha : ∀ y, c (.ask y) = false) :
    Law.Calls c ((toHide F).run B ()) 8 := by
  rw [run_toHide]
  refine ⟨by simp [hs], fun s => ?_⟩
  rw [hs]
  show Law.Calls _ ((B (s.rho, s.A)).via (route F) >>= closing F) 8
  refine calls_le (n := 0) (m := 8) ?_ (fun o => ⟨by simp [hs], fun s => ?_⟩) le_rfl
  · induction B (s.rho, s.A) with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask x k ih => cases x <;> exact ⟨by simp [hs, ha], fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
  · rw [hs]; exact calls_via (k := 1) (judge_calls o s) fun y => calls_one _
theorem passes (T : Tools) {v : Gains} {B : Caller F.t} (hv : v.Bounds Call.isOra B) {c : Ask F.t → Bool}
    (hs : ∀ m, c (.send m) = false) (ha : ∀ y, c (.ask y)) (hl : ∀ y, c (.look y) = false) : v.Bounds c ((toHide F).run B) := by
  have p : (toHide F).Profile Call.isOra c id := fun x s h => by
    cases x
    exacts [⟨_, rfl, fun k => ⟨ha _, le_rfl, fun _ => trivial⟩⟩, (Bool.false_ne_true h).elim, (Bool.false_ne_true h).elim,
      (Bool.false_ne_true h).elim]
  have z (m) : (onBelow (Z := Empty) c (.inl (.send m))).toNat ≤ 0 := by simp [hs]
  have := (T.passes _ _ _ _ _ _ _ _ (toHide F) _ _ _ p).1 ⟨()⟩ B v 0 (fun _ => ⟨z _, fun s => ?_⟩) hv
  · exact this
  rw [Nat.zero_sub]
  show (toHide F).Mine _ _ (B (s.rho, s.A)) () 0
  induction B (s.rho, s.A) with
  | ret o =>
    refine ⟨z _, fun s => ?_⟩
    rw [Nat.zero_sub]
    show Law.Calls _ (up ((judge o s).via fun y => (call (Hide.Call.look y) : Prog (Ask F.t) (Told' F.t) _))) 0
    rw [up, via_via]
    exact calls_via (k := 0) (judge_calls o s) fun y => ⟨by show (c (.look y)).toNat ≤ _; simp [hl], fun _ => trivial⟩
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih =>
    cases x
    · exact ih
    all_goals exact ⟨z _, fun r => by rw [Nat.zero_sub]; exact ih r⟩
def hosts (b : Bool) : (x : Call F.t) → Both → P (x.Reply × Both)
  | .f y, t => (·, t) <$> look b t y
  | x, t => send F x t
def haunted (b : Bool) (n : Bool → Bool) : Game (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) ((fun y => ((y.2.rho, y.2.A), y.2, fun _ => none, [])) <$> begin F φ) (hosts F b)
    fun o t => n <$> (judge o t.1).via (look b t)
theorem hide_eq (b : Bool) (n : Bool → Bool) (B : Caller F.t) :
    Hide.chance (ghostHost F φ) b ((toHide F).run B ()) (fun a _ => pure (n a)) = (haunted F φ b n).chance B := by
  rw [haunted, chance_on, Hide.chance, ghosts_answer, run_toHide]
  congr 3
  have h : (fun x t => (route F x).serve (serves F b) t) = hosts F b := by
    funext x t; cases x <;> exact serve_call ..
  have l (o t) : (closing F o).serve (serves F b) t = (·, t) <$> (judge o t.1).via (look b t) := by
    show ((judge o t.1).via _).serve (serves F b) t = _
    rw [serve_via]; exact serve_kept _ _ t (fun y => serve_call ..) _
  have o (t : Both) : (opening F).serve (serves F b) t = pure ((t.1.rho, t.1.A), t) := rfl
  simp only [ghostHost, play, bind_map_left, serve_seq, serve_via, h, l, o, pure_bind, bind_pure_comp, _root_.map_bind,
    Functor.map_map]
theorem haunted_not (b : Bool) (B : Caller F.t) : (haunted F φ b not).chance B = 1 - (haunted F φ b id).chance B := by
  simp only [haunted, chance_on, play_map, lazy_map, PMF.map_id]
  generalize lazy _ _ _ = p
  have := p.tsum_coe
  rw [tsum_bool] at this
  rw [PMF.map_apply, tsum_bool, eq_sub_iff_add_eq, ← ENNReal.toReal_add (by simp [PMF.apply_ne_top]) (PMF.apply_ne_top _ _)]
  simp [this]
theorem ideal_begin (m w) : ideal F φ false true m w = .on (fun _ : Bytes => unif Out) (begin F φ) (answer F m) (ending w) := rfl
variable {F φ}
theorem send_refuses {a : Try F.t} {t : Both} (h : t.1.dealt = none ∨ ¬ Admits F a t.1) : send F (.draw a) t = pure (none, t) := by
  simp only [send]
  split
  · rename_i hd _; exact if_neg (h.resolve_left (by simp [hd]))
  · rfl
theorem kept_le (B : Caller F.t) : (ideal F φ false true (.loop .kept) .unset).chance B ≤ (haunted F φ false id).chance B := by
  rw [ideal_begin]
  refine on_le _ (fun _ s t => t.1 = s ∧ ∃ g, s.g = some g) (fun G ψ ψ' h => ?_) (fun G x s t ψ ψ' r h => ?_)
    (fun G o s t r => ?_) B
  · rw [Lifted.fixed_map, avg_map]
    refine avg_mono_on fun y hy => ?_
    obtain ⟨⟨⟨g, hg, -⟩, -⟩, -, -, e⟩ := leaves_fixed G (begin_sound F φ) y hy
    rw [← e]; exact h _ _ _ ⟨rfl, g, hg⟩
  · obtain ⟨rfl, g, hg⟩ := r
    have plain (e : hosts F false x t = (fun r => (r.1, r.2, t.2)) <$> answer F (.loop .kept) x t.1) :
        avg (fixed G (answer F (.loop .kept) x t.1)) ψ ≤ avg (fixed G (hosts F false x t)) ψ' := by
      rw [e, Lifted.fixed_map, avg_map]
      exact avg_mono_on fun y hy => h _ _ _ ⟨rfl, g, (leaves_fixed G (answer_keeps _ x t.1) y hy).1.trans hg⟩
    cases x with
    | f y => exact plain (by simp only [hosts, look, answer, Functor.map_map, Bool.false_eq_true, false_and, if_false])
    | deal _ => exact plain rfl
    | peek _ _ => exact plain rfl
    | draw a =>
      by_cases k : t.1.dealt = none ∨ ¬ Admits F a t.1
      · exact plain (by rw [hosts, send_refuses k, answer_refuses F _ k]; exacts [rfl, nofun])
      push Not at k
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 k.1
      simp only [answer_draw F G _ hd hg k.2, hosts, send, hg, hd, if_pos k.2, fixed_sample, drawLaw, avg_bind', avg_map,
        ← joint_kept F _ g _ _ a G _ _ t.2.1 t.2.2]
      exact avg_mono fun c => avg_mono fun y => h _ _ _ ⟨rfl, g, by cases y <;> exact hg⟩
  · obtain ⟨rfl, -⟩ := r
    rw [id_map, ← judge_via]; exact le_rfl
theorem le_all (B : Caller F.t) : (haunted F φ true id).chance B ≤ (ideal F φ false true (.loop .all) .unset).chance B := by
  rw [ideal_begin]
  have see {t : Both} (a : Agree t.1.set t.2.1 t.2.2) : look true t = read t.1.g t.2.1 := funext fun y => by
    by_cases k : y ∈ t.2.2 <;> simp only [look, k, and_true, and_false, if_true, if_false]
    simp only [read, a y k]
  refine on_le _ (fun _ t s => s = { t.1 with set := t.2.1 } ∧ Agree t.1.set t.2.1 t.2.2 ∧ ∃ g, t.1.g = some g)
    (fun G ψ ψ' h => ?_) (fun G x t s ψ ψ' r h => ?_) (fun G o t s r => ?_) B
  · rw [Lifted.fixed_map, avg_map]
    refine avg_mono_on fun y hy => ?_
    obtain ⟨⟨⟨g, hg, -⟩, -⟩, -, z, e⟩ := leaves_fixed G (begin_sound F φ) y hy
    rw [← e]; exact h _ _ _ ⟨by rw [← z], fun _ _ => by rw [z], g, hg⟩
  · obtain ⟨rfl, ag, g, hg⟩ := r
    cases x with
    | f y =>
      simp only [hosts, answer, see ag, Lifted.fixed_map, avg_map]
      exact avg_mono fun _ => h _ _ _ ⟨rfl, ag, g, hg⟩
    | deal _ =>
      simp only [hosts, send, answer, map_pure, fixed_ret, avg_pure]
      split_ifs <;> exact h _ _ _ ⟨rfl, ag, g, hg⟩
    | peek i _ =>
      simp only [hosts, send, answer, map_pure, fixed_ret, avg_pure]
      cases t.1.atts[i]?
      · exact h _ _ _ ⟨rfl, ag, g, hg⟩
      · dsimp only; split_ifs <;> exact h _ _ _ ⟨rfl, ag, g, hg⟩
    | draw a =>
      by_cases k : t.1.dealt = none ∨ ¬ Admits F a t.1
      · rw [hosts, send_refuses k, answer_refuses F _ (s := { t.1 with set := t.2.1 }) k, fixed_ret, fixed_ret, avg_pure, avg_pure]
        exacts [h _ _ _ ⟨rfl, ag, g, hg⟩, nofun]
      push Not at k
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 k.1
      rw [answer_draw F G _ (s := { t.1 with set := t.2.1 }) hd hg k.2]
      simp only [hosts, send, hg, hd, if_pos k.2, fixed_sample, drawLaw, avg_bind', avg_map,
        ← joint_all F _ g _ _ a G t.1.set _ t.2.1 t.2.2]
      refine avg_mono fun c => avg_mono_on fun y hy => ?_
      cases y with
      | none => exact h _ _ _ ⟨by simp only [file, Option.map, Option.elim, hg, hd], ag, g, hg⟩
      | some y => exact h _ _ _ ⟨by simp only [file, Option.map, Option.elim, hg, hd, Haunt.all], joint_agree ag hy, g, hg⟩
  · obtain ⟨rfl, ag, -⟩ := r
    rw [id_map, ← judge_via, see ag]; exact le_rfl
theorem back {p q x e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ 1) (h : Near (1 - q) (1 - p) x e) :
    p ≤ q + (|e| + 2 * |x| * √(1 + |e|) + |x| ^ 2) := by
  have e0 := abs_nonneg e
  have x0 := abs_nonneg x
  have n : Near (1 - q) (1 - p) |x| |e| := chains.2.2.1 _ _ _ _ _ _ _ (by linarith [le_abs_self e]) (le_abs_self x) h
  have a := chains.2.2.2 _ _ _ _ (by linarith) n
  have b := Real.sq_sqrt (show 0 ≤ 1 - p + |e| by linarith)
  have c : √(1 - p + |e|) ≤ √(1 + |e|) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left c x0]
theorem ghosts (T : Tools) : Ghosts := fun F φ B fit v hv => by
  intro μ x e
  have m : 0 ≤ μ := mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans fit.1.e.1)) fit.1.signs.2.2.1
  have n := T.hides _ _ _ _ ((toHide F).run B) v 8 μ m (passes F T hv (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (looks F B (fun _ => rfl) fun _ => rfl) _ _ (ghostHost F φ) (fun a _ => pure (!a))
    (ghosts_ok F φ) (ghosts_hidden T fit)
  rw [hide_eq F φ true not, hide_eq F φ false not, haunted_not, haunted_not] at n
  exact (kept_le B).trans ((back (chance_nonneg _ B) (chance_le_one _ B) (chance_le_one _ B) n).trans
    (add_le_add (le_all B) le_rfl))
end Rime.Mldsa87.MaskedForm.Core
