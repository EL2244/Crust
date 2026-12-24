import Graupel.Flat.Proof.Fresh.All
import Graupel.Flat.Proof.Keys.All
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Tamper.Counts
/-! # Flat Graupel after a change: fresh values at the ranked points of the true key -/
noncomputable section
namespace Graupel.Flat.Tamper.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover eSmooth eApart)
open Graupel.Tamper (Named any upto upto_le upto_mono mm mb bm own_late profile_late)
open Graupel.Tamper.Phase (phases fixed_phases upto_split)
open Graupel.IdealKeygen (sampled serve_early chance_phases)
open Graupel.Lock (with_bind with_map with_sample)
open Graupel.Flat.Signer hiding late drawn Named Fresh Few
open Graupel.Flat.Signer.Anew hiding Below worth worth_le chance_mean chance_box box_eq
open scoped ENNReal
attribute [local irreducible] bestOffset offsetPoint firstGood

theorem with_phases {Q Z D α σ : Type} {R : Q → Type} {V : Z → Type} (h : (z : Z) → σ → PMF (V z × σ)) (t : σ)
    {ora : (x : Q) → Prog Z V (R x)} {a : (x : Q) → R x} (e : ∀ x, lawWith h (ora x) t = .pure (a x, t))
    (k : D → Prog Q R α → Prog Z V Bool) (p) : avg (lawWith h (phases ora k false p) t) (fun r => indB r.1) =
      upto a (fun d q => avg (lawWith h (k d q) t) fun r => indB r.1) p := by
  induction p with
  | ret b => exact avg_pure ..
  | draw q f ih => exact (Key.avg_bind' ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    rcases y with x | d
    · refine Eq.trans (congrArg (avg · _) ?_) (ih (a x))
      exact (with_bind ..).trans ((congrArg (PMF.bind · _) (e x)).trans (PMF.pure_bind ..))
    · rfl
/-- The replies before the change, at a fixed table. -/
def heard (g : (z : Inner) → z.Ans) : (x : Signer.Call Inner (Fin 8)) → InReply x | .ora z => g z | x => any x
theorem fixed_waiting (g x) : fixed g (waiting x) = .pure (heard g x) := by cases x <;> rfl

variable (C : Caps) (new : Bool) (ok : WMatrix → Prop) (B : Below) (k : Holder)
/-- The run against one holder, which is lost if the new matrix fails ok. -/
def running : Prog Inner Inner.Ans Bool := phases waiting (fun d q => sample (d.move k) >>= fun k' =>
  (· && decide (ok k'.wMatrix)) <$> run C new (fun _ => q) k') false (B k.toGiven)
def worth : ℝ≥0∞ := lazy Inner.dist (running C new ok B k) (fun _ => none) true
theorem fixed_running (g) : fixed g (running C new ok B k) true = upto (heard g) (fun d q => avg (d.move k) fun k' =>
    if ok d.wMatrix then fixed g (run C new (fun _ => q) k') true else 0) (B k.toGiven) := by
  refine (fixed_phases g (fixed_waiting g) ..).trans (congrArg (upto _ · _) (funext₂ fun d q => (bind_true ..).trans ?_))
  refine mean_congr _ fun k' m => ?_
  obtain ⟨Γ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine (congrArg (· true) (fixed_map ..)).trans ((map_true ..).trans ?_)
  split_ifs with h
  · simp only [h, decide_true, Bool.and_true]; exact avg_true _
  · simp only [h, decide_false, Bool.and_false]; exact avg_const ..
theorem chance_mean : (lateGame C (mode new)).chance B = (mean Signer.holders (worth C new (fun _ => True) B)).toReal := by
  refine (chance_phases Inner.dist (sample Signer.holders) Holder.toGiven (fun k => (k, Tries.start, fun _ => none, ()))
    (Signer.hosting C (Signer.lateCode C (mode new)) (·.pk)) _ _ (fun (d : Turn) s => d.move s.1) (fun _ b s => (b, s.2)) waiting
    (fun k x hx => ?_) (fun x hx => ?_) B).trans (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ?_
    rw [code_ora]
    refine (mm ..).trans ?_
    rcases z with (_ | _) | _ <;> rfl
  · cases x <;> first | rfl | exact (hx rfl).elim
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext₂ fun d q => bind_congr fun k' => ?_)
    simp only [decide_true, Bool.and_true, id_map']
    exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)

/-! ## The layer over the game that redraws values -/
def holding : Layer Signer.Given InReply Signer.Output Unit (Redraw.Call.Reply (X := Bytes) (S := Try) Out) Bool where
  σ := Holder × Tries PlainBlock (Slot Try) × Unit
  Z := Inner
  V := Inner.Ans
  ν := Inner.dist
  first _ := pure (k.toGiven, k, .start, ())
  host := Signer.hosting C (boxing C) (·.pk)
  last o s := (· && decide (Parting s.1.wMatrix)) <$> (boxing C s.1).forges s.1.pk o s.2
def redrawing := sampled (holding C k) Signer.Call.isOra any false (fun (d : Turn) s => d.move s.1) fun _ b s => (b, s.2)
def asked : (x : Signer.Call Inner (Fin 8)) → Prog Signer.Anew.Below Signer.Anew.Below.Ans (InReply x)
  | .ora z => asking z | x => pure (any x)
def boxed (q : Prog (Signer.Call Inner (Fin 8)) InReply Signer.Output) : Prog Signer.Anew.Below Signer.Anew.Below.Ans Bool :=
  q.serve ((boxing C k).serve C k.pk) (.start, ()) >>= fun r => (boxing C k).forges k.pk r.1 r.2
abbrev below (p : Prog Signer.Anew.Below Signer.Anew.Below.Ans Bool) : Prog Both Both.Ans Bool :=
  p.serve (under Inner.Ans (box C new)) (0, fun _ => none) >>= fun r => second (pure r.1)
theorem fixed_below (g p) : fixed g (below C new p) true = avg (down C g new (0, fun _ => none) p) fun r => indB r.1 := by
  rw [fixed_bind, fixed_under]; exact map_true ..
theorem chance_box : ENNReal.ofReal ((Redraw.game Out new C.tries eKey).chance ((redrawing C k).run B)) =
    lazy (laws Inner.dist fun _ : Bytes => unif Out) (below C new (phases asked (fun d q => sample (d.move k) >>= fun k' =>
      (· && decide (Parting k'.wMatrix)) <$> boxed C k' q) false (B k.toGiven))) (fun _ => none) true := by
  rw [Proof.Hops.Core.Anew.game_eq, comp_on, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine congrArg (lazy _ · _ true) ((Proof.Whole.Routed.play_nest ((redrawing C k).first ()) _ _ _ _ _ B).trans
    (congrArg (below C new) ((serve_early (holding C k) false _ _ (ora := asked) (fun x hx => ?_) (fun x hx => ?_) _).trans ?_)))
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans (mm ..)
  · cases x <;> first | rfl | exact (hx rfl).elim
  · refine congrArg (phases _ · false _) (funext₂ fun d q => bind_congr fun k' => ?_)
    show (q.serve (Signer.hosting C (boxing C) (·.pk)) (k', Tries.start, ()) >>= fun r => (holding C k).last r.1 r.2) = _
    rw [serve_hosting, boxed, mb]
    exact bm ..
variable {k}
theorem fixed_boxed (good : Good k) (g q) : fixed g (below C new (boxed C k q)) true = fixed (merged g) (run C new (fun _ => q) k) true := by
  refine (congrArg (fixed g · true) (Proof.Whole.Routed.play_nest (pure ((), Tries.start, ())) ((boxing C k).serve C k.pk)
    ((boxing C k).forges k.pk) _ _ _ fun _ => q).symm).trans ?_
  show fixed g (q.serve (hostBox C new k) ((.start, ()), 0, fun _ => none) >>= fun r => lastBox C new k r.1 r.2) true = _
  rw [run, fixed_run, fixed_run, ← proj_start new]
  refine Eq.trans ?_ (val_defer (code C k new) C k.pk (ahead k.toGiven) (merged g)
    (fun x b s => (code_fixes ..).trans (ahead_split ..))
    (fun o s => fixed (merged g) (forges k.pk ((code C k new).hash s.2) s.1 o) true) _ _).symm
  refine val_match (Inv := Inv C k g new) (fun x s i => ?_) (fun o s i => ?_) q _ ?_
  · rw [fixed_host]; exact serve_match Signer.spread good x s i
  · rw [code_hash, (yields_forges (yields_read _ _) _ _ _).fixed, fixed_last, ← i.same]; rfl
  · exact ⟨⟨(load_start rfl).le, Nat.zero_le _⟩, fun _ _ e => (nomatch e), by cases new <;> rfl⟩
variable (good : Proof.Sign.SetAt.Good k.A)
include good
theorem box_eq : ENNReal.ofReal ((Redraw.game Out new C.tries eKey).chance ((redrawing C k).run B)) = worth C new Parting B k := by
  rw [chance_box, worth,
    ← tables.1 _ _ _ _ Both.Ans _ (laws Inner.dist fun _ : Bytes => unif Out) Signer.Anew.place back _ place_injective back_law]
  have le (p p' : Prog Both Both.Ans Bool) (e : ∀ g, fixed g p true = fixed g p' true) (ν) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul, add_zero]; exact le_self_add
  refine (fun e => le_antisymm (le _ _ e _) (le _ _ (fun g => (e g).symm) _)) fun g => ?_
  rw [fixed_route, fixed_running, fixed_below, with_phases _ _ (a := heard (merged g)) fun x => ?_]
  · refine congrArg (upto _ · _) (funext₂ fun d q => ?_)
    rw [with_bind, with_sample, Key.avg_bind', avg_map]
    refine mean_congr _ fun k' m => ?_
    obtain ⟨same, named⟩ : k'.A = k.A ∧ k'.wMatrix = d.wMatrix := by
      obtain ⟨Γ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨rfl, rfl⟩
    simp only [comp_def, with_map, avg_map, named]
    split_ifs with h
    · simp only [h, decide_true, Bool.and_true]
      exact (fixed_below ..).symm.trans (fixed_boxed C new (k := k') ⟨same ▸ good.1, same ▸ good.2, named ▸ h⟩ g q)
    · simp only [h, decide_false, Bool.and_false]; exact avg_const ..
  · rcases x with z | _ | _
    · refine (down_of C g new (yields_ask C g new _ z)).trans ?_
      rcases z with (_ | _) | _ <;> rfl
    all_goals rfl
theorem worth_le {n : ℕ} (S : Sized C) (few : Calls B n) :
    worth C false Parting B k ≤ worth C true Parting B k + .ofReal ((n + 2 ^ 67) / 2 ^ 325) := by
  have own : (redrawing C k).Own (onBelow Signer.Call.isOra) Signer.Anew.asks B (66 * C.tries + 6) := by
    refine own_late (L := holding C k) (move := fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)) (fun s => left C s.2.1) (fun _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (serve_spends C s.1 x s.2.1 n hx h)) (fun _ _ _ l _ _ => l)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C s.1 ..) (Nat.le_add_left ..))) B
    show (C.tries - 0) * 66 + load cost .start + 6 ≤ 66 * C.tries + 6
    rw [load_start rfl]; omega
  have pr : (holding C k).Profile Signer.Call.isOra isAsk (max · 1) := fun x s hx =>
    let ⟨f, e, u⟩ := profile C s.1 x s.2 hx; ⟨f, (congrArg _ e).trans (mm ..), u⟩
  have pass := (passes _ _ _ _ _ _ _ _ (redrawing C k) _ isAsk _ (profile_late pr)).1 ⟨(none, k, .start, ())⟩ B _ _ own
    ((meets _ _ _ _ _).1 B n few)
  have pos : 0 ≤ eKey := by unfold eKey; positivity
  have near := redraws Bytes Try Out ((redrawing C k).run B) _ C.tries eKey false pos
    (by convert pass using 2 with x; cases x <;> rfl)
  have le := chains.2.2.2 _ _ _ _ (chance_nonneg ..) near
  simp only [Gains.under, Gains.counted, max_self, one_mul, zero_add, add_zero, Nat.cast_one] at le
  rw [Real.sq_sqrt (add_nonneg (chance_nonneg ..) (by positivity))] at le
  rw [← box_eq C false B good, ← box_eq C true B good, ← ENNReal.ofReal_add (chance_nonneg ..) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le.trans (add_le_add le_rfl ?_))
  have t : (C.tries : ℝ) ≤ 2 ^ 60 := by exact_mod_cast S.tries
  have o : ((66 * C.tries + 6 : ℕ) : ℝ) ≤ 2 ^ 67 := by push_cast; linarith
  refine le_trans (b := (n + 2 ^ 67) * 2 ^ 60 * eKey) (by gcongr) (le_of_eq ?_)
  rw [eKey, show (2 : ℝ) ^ 385 = 2 ^ 325 * 2 ^ 60 by rw [← pow_add]]
  field_simp
omit good

/-! ## The test on the new matrix -/
theorem worth_drop : worth C new Parting B k ≤ worth C new (fun _ => True) B k := by
  simpa [lazy_pure, worth] using lazy_le Inner.dist (running C new Parting B k) (running C new (fun _ => True) B k) (pure false) 1 0
    fun g => by
      rw [one_mul, add_zero, fixed_running, fixed_running]
      refine le_add_right (upto_mono _ fun d q => avg_le_avg fun _ _ => ?_)
      rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem worth_add {δ : ℝ} (h : Parted B δ) : worth C new (fun _ => True) B k ≤ worth C new Parting B k + .ofReal δ := by
  refine le_trans ?_ (add_le_add le_rfl (h k.toGiven))
  simpa [worth] using lazy_le Inner.dist (running C new (fun _ => True) B k) (running C new Parting B k)
    (phases waiting (fun d _ => pure (decide (¬ Parting d.wMatrix))) false (B k.toGiven)) 1 0 fun g => by
      rw [one_mul, add_zero, fixed_running, fixed_running, fixed_phases g (fixed_waiting g)]
      refine upto_split (P := fun _ => True) (fun d q _ => ?_) (leaves_true _)
      by_cases u : Parting d.wMatrix
      · simp only [u, if_true]; exact le_self_add
      · refine le_add_left ((avg_le_avg fun _ _ => ?_).trans (avg_const _ 1).le |>.trans ?_)
        · rw [if_pos trivial]; exact PMF.coe_le_one ..
        · rw [decide_eq_true u]; exact (PMF.pure_apply_self _).ge
end Anew
open Common Anew Graupel.Flat.Signer in
theorem fresh_holds : Fresh := fun C B n δ S few pos parted => by
  have one (new ok k) : worth C new ok B k ≤ 1 := PMF.coe_le_one ..
  refine (chance_mean C false B).trans_le (le_of_le_of_eq ?_ (congrArg (· + _ + _) (chance_mean C true B).symm))
  rw [add_assoc]
  refine toReal_le_add_ofReal (mean_ne_top _ (one true _)) (by positivity) ?_
  have few' : mean Signer.holders (fun k => ind (¬ Proof.Sign.SetAt.Good k.A)) ≤ .ofReal (1 / 2 ^ 199) :=
    (mean_ind_mono _ fun k _ h u => h ⟨u.1, u.2.1⟩).trans (Signer.Anew.good_few Signer.parts)
  rw [ENNReal.ofReal_add (by positivity) pos, ENNReal.ofReal_add (by positivity) (by positivity), add_right_comm (ENNReal.ofReal _),
    ← add_assoc, ← mean_add_const]
  refine (mean_le_add_bad _ (one false _) fun k _ h => ?_).trans (add_le_add le_rfl few')
  refine (worth_add C false B parted).trans ((add_le_add (worth_le C B (not_not.1 h) S few) le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add (worth_drop C true B) le_rfl
end Graupel.Flat.Tamper
