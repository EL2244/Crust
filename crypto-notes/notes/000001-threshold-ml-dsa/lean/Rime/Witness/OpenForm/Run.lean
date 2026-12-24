import Rime.Witness.OpenForm.Judge
open Rime.Live Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine val)
variable {ok tw : Bool} (off : Option Rule) (lie : Lie two (world ok tw))

theorem piece_zero (K lab) : gaussianSample (14689, 256) (557, 256) ((toyF tw).use K (.piece lab)) = some 0 := by
  have : (toyF tw).use K (.piece lab) = Live.zeroStr ((14689, 256), 557, 256) := by funext i; simp [Prf.use, toyF]
  rw [this]; exact Live.samp_zeroStr ((14689, 256), 557, 256) (by simp [Live.widths])
attribute [local irreducible] Live.Sure gaussianSample keyCheck
def p0 : Description (G ok tw) := ⟨[], fun _ => 0⟩
def pub0 : Public (G ok tw) := ⟨0, 0, fun _ => (0, [], some 0), 0⟩
def rec0 (v : Fin 256) : RecoveryData (G ok tw) :=
  ⟨fun _ => v, pub0, fun j => ((.replicate (32 * secretLength j) 0, 0), 0, context "certify", (0 : Dig).bytes)⟩
def held0 (ks : Key) : Held (G ok tw) := ⟨shr ks, 0, fun _ => 0⟩
theorem fx_check (v) : fixed (τ ok tw) (up (check p0 (rec0 v)).run) = PMF.pure (some (grp v)) := by
  have s : Live.Sure (check (T := signer two (world ok tw)) p0 (rec0 v)) :=
    (Live.Sure.test _).bind fun _ => (Live.Sure.H _).bind fun _ => (Live.Sure.H _).bind fun _ => (Live.Sure.H _).bind fun _ =>
      (Live.Sure.all _ fun _ => (Live.Sure.H _).bind fun _ => Live.Sure.test _).bind fun _ => (Live.Sure.expand _).bind fun _ => Live.Sure.pure _
  rw [fx_up, Live.fixed_of_noDraw _ (by unfold Live.Sure at s; exact s)]
  refine congrArg PMF.pure (show Live.val low _ = _ from ?_)
  simp [check, Live.val_test, Live.val_all, low, keygen, Live.zeroAns, rec0, pub0, p0, Listed, grp]
section
variable {G : Setting} {T : Signer G}
theorem sure_tries (key sid C) (l) : Live.Sure (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact Live.Sure.failure
  | cons r l ih =>
    rw [pieceTries]
    refine Live.Sure.bind (Live.Sure.H _) fun _ => Live.Sure.bind (Live.Sure.need _) fun _ => ?_
    with_reducible exact Live.Sure.ite (Live.Sure.pure _) ih
theorem sure_piece (seed sid C) : Live.Sure (piece (T := T) seed sid C) := by
  rw [piece]; generalize List.finRange 64 = l; exact Live.Sure.bind (Live.Sure.H _) fun _ => sure_tries _ _ _ _
theorem sure_load (P i x) : Live.Sure (load (T := T) P i x) := by
  have k : ∀ K sid i j, Live.Sure (keyId (T := T) K sid i j) := fun _ _ _ _ => (Live.Sure.H _).bind fun _ => Live.Sure.pure _
  have t : ∀ {α β : Type} {p : Y T α} {f : α → Y T β}, Live.Sure p → (∀ a, Live.Sure (f a)) → Live.Sure (p >>= f) := Live.Sure.bind
  refine t (Live.Sure.H _) fun _ => t (Live.Sure.expand _) fun _ => t (k _ _ _ _) fun _ => t (Live.Sure.test _) fun _ => ?_
  refine Live.Sure.ite (t (Live.Sure.all _ fun _ => t (k _ _ _ _) fun _ => Live.Sure.test _) fun _ => ?_) ?_ <;>
    exact t (Live.Sure.mapM _ fun _ => sure_piece _ _ _) fun _ => (t (Live.Sure.test _) fun _ =>
      t (Live.Sure.test _) fun _ => Live.Sure.pure _)
theorem val_piece (g : (z : Ora T) → z.Ans) (h : ∀ K lab, G.dist.draw (G.W.prf.use K (.piece lab)) = some 0)
    (h' : G.redraw 0 = true) (seed sid C) : Live.val g (piece seed sid C) = some (0, 0) := by
  rw [piece, List.finRange_succ]
  simp only [pieceTries, Live.val_bind, Live.val_H, Option.bind_some, Live.val_need, h]
  simp [h']
end
theorem check_zero (P : Place) : checkAt two P 0 = true := Live.keyCheck_zero _ _ _ _ (by decide)
theorem fx_load : fixed (τ ok tw) (up (load pub0 0 []).run) = PMF.pure (some (held0 0)) := by
  have e (K c lab) : (toyF tw).use K (.id c lab) = (0 : Dig) := by funext i; simp [Prf.use, toyF, Block.cut]
  have p := val_piece (low (ok := ok) (tw := tw)) piece_zero (check_zero (two.place 0))
  have z : ∀ i : Party (G ok tw), (fun C : PieceSet (G ok tw) =>
      ((((held i).map fun _ => ((0 : Fin 64), (0 : Pair)))[(held i).idxOf C]?).map (·.2)).getD 0) = fun _ => 0 := fun i => by
    funext C; rw [List.getElem?_map]; cases (held i)[(held i).idxOf C]? <;> rfl
  have s := sure_load (T := signer two (world ok tw)) pub0 0 []
  rw [fx_up, Live.fixed_of_noDraw _ (by unfold Live.Sure at s; exact s)]
  refine congrArg PMF.pure (show Live.val low _ = _ from ?_)
  simp only [load, keyId, e, Live.val_bind, Live.val_H, Live.val_expand, Live.val_test, Live.val_mapM', Option.bind_some,
    Live.ite_bind, Live.val_pure, p, Live.mapM_some, fun C => congrFun (z 0) C, Live.shareOf_zero, check_zero, low,
    keygen, Live.zeroAns, Live.image_zero, pub0, Bool.false_eq_true, if_false, false_and]
  simp [held0, shr]

abbrev C (ok tw : Bool) := OpenForm.Blame.Call two (world ok tw)
abbrev St (ok tw : Bool) := OpenForm.Blame.State two (world ok tw)
def script : List (C ok tw) → Prog (C ok tw) OpenForm.Blame.Call.Reply Unit
  | [] => .ret ()
  | x :: l => .ask x fun _ => script l
def Path : List (C ok tw) → St ok tw → St ok tw → Prop
  | [], s, t => t = s
  | x :: l, s, t => ∃ r ∈ (fixed (τ ok tw) (OpenForm.Blame.answer off lie x s)).support, Path l r.2 t
theorem path_iff (t : St ok tw) : ∀ (l : List (C ok tw)) s,
    ((), t) ∈ (fixed (τ ok tw) ((script l).serve (OpenForm.Blame.answer off lie) s)).support ↔ Path off lie l s t
  | [], s => (PMF.mem_support_pure_iff _ _).trans (by simp [Path])
  | x :: l, s => by
    change _ ∈ (fixed _ (OpenForm.Blame.answer off lie x s >>= fun r => (script l).serve (OpenForm.Blame.answer off lie) r.2)).support ↔ _
    rw [fx_bind, PMF.mem_support_bind_iff]
    exact exists_congr fun r => and_congr_right fun _ => path_iff t l r.2
theorem ends_iff (l : List (C ok tw)) (t) : Ends off lie (τ ok tw) (fun _ => script l) t ↔ Path off lie l .empty t := path_iff ..
variable {off lie}
theorem path_pure {x : C ok tw} {s r s'} (h : fixed (τ ok tw) (OpenForm.Blame.answer off lie x s) = PMF.pure (r, s')) (l t) :
    Path off lie (x :: l) s t ↔ Path off lie l s' t := by simp [Path, h]
def base : St ok tw := ⟨some ((p0, rec0 0), grp 0), [], false⟩
def st (l : Wire two (world ok tw)) (b : Bool) : St ok tw := ⟨some ((p0, rec0 0), grp 0), [l], b⟩
def wire (v : Fin 256) (ks : Key) (s : Open.Link two (world ok tw)) (out : List (Request two (world ok tw)))
    (back : List (Dig × Value two (world ok tw))) (o : Option (Request two (world ok tw))) (u : Option Dig)
    (b : Option (Batch two (world ok tw))) (drawn : List Seed) : Wire two (world ok tw) :=
  ⟨0, (p0, rec0 v), grp v, held0 ks, s, out, back, o, u, b, drawn⟩
variable (l : List (C ok tw)) (t : St ok tw)
theorem path_start : Path off lie (.start p0 (rec0 0) :: l) .empty t ↔ Path off lie l base t :=
  path_pure (r := ()) (by simp only [OpenForm.Blame.answer, fx_map, fx_check, PMF.pure_map]; rfl) l t
theorem path_link (v ks) : Path off lie (.link 0 p0 (rec0 v) [] (held0 ks) :: l) base t ↔ Path off lie l
    (if Holds off .gid (v = 0) then st (wire v (if off = some .load then ks else 0) ⟨none, none⟩ [] [] none none none []) false
      else base) t := by
  have e : Holds off .gid ((grp (ok := ok) (tw := tw) v).gid = (grp (ok := ok) (tw := tw) 0).gid) ↔ Holds off .gid (v = 0) :=
    holds_iff off (by simp [grp, tag_inj])
  refine path_pure (r := ()) ?_ l t
  by_cases h : off = some .load
  · simp only [OpenForm.Blame.answer, fx_bind, fx_check, PMF.pure_bind, if_pos h, fx_pure, base, e]; rfl
  · simp only [OpenForm.Blame.answer, fx_bind, fx_check, PMF.pure_bind, if_neg h, fx_pure, base, e]; erw [fx_load, PMF.pure_bind]
    simp only [e]; rfl
variable {v : Fin 256} {ks : Key} {s : Open.Link two (world ok tw)} {out : List (Request two (world ok tw))}
  {back : List (Dig × Value two (world ok tw))} {o : Option (Request two (world ok tw))} {u : Option Dig}
  {b : Option (Batch two (world ok tw))} {drawn : List Seed} {g : Bool}
theorem path_ask {x r u' b'} (h : (wire (ok := ok) (tw := tw) v ks s out back none u b drawn).order x =
      some (r, wire v ks s out back none u' b' drawn)) :
    Path off lie (.ask 0 x :: l) (st (wire v ks s out back none u b drawn) g) t ↔
      Path off lie l (st (wire v ks s (out ++ [r]) back (some r) u' b' drawn) g) t :=
  path_pure (r := ()) (by simp only [OpenForm.Blame.answer, st, List.getElem?_cons_zero, h]; rfl) l t
def isOffer : Note (G ok tw) → Bool | .offer => true | _ => false
theorem path_carry {k r μ} (h : out[k]? = some r) (hs : fixed tab (Open.step (grp v) (shr ks) yes r.1 s) = μ) :
    Path off lie (.carry 0 k yes :: l) (st (wire v ks s out back o u b drawn) g) t ↔ ∃ y ∈ μ.support,
      Path off lie l (st (wire v ks y.2.1 out (back ++ (y.1.map fun w => (echoOf r.1, lie (.of r.1 w))).toList) o u b
        ((if y.2.2.any isOffer then (y.2.1.offer.map (·.1)).toList else []) ++ drawn)) g) t := by
  have e : fixed (τ ok tw) (OpenForm.Blame.answer off lie (.carry 0 k yes) (st (wire v ks s out back o u b drawn) g)) = μ.map fun y =>
      (y.1.map fun w => (echoOf r.1, lie (.of r.1 w)), st (wire v ks y.2.1 out
        (back ++ (y.1.map fun w => (echoOf r.1, lie (.of r.1 w))).toList) o u b
        ((if y.2.2.any isOffer then (y.2.1.offer.map (·.1)).toList else []) ++ drawn)) g) := by
    simp only [OpenForm.Blame.answer, st, List.getElem?_cons_zero, wire, h, fx_bind, fx_up]
    erw [fx_held, hs]; refine congrArg μ.bind (funext fun y => ?_)
    rw [show fixed (τ ok tw) (echo (grp (ok := ok) (tw := tw) v).gid r) = PMF.pure (echoOf r.1) from rfl, PMF.pure_bind,
      (fun f h => congrArg y.2.2.any (funext h) : ∀ f, (∀ x, f x = isOffer x) → y.2.2.any f = y.2.2.any isOffer) _
        fun x => by cases x <;> rfl]
    rfl
  simp only [Path, e, PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, h⟩ => ⟨y, hy, by subst e; exact h⟩, fun ⟨y, hy, h⟩ => ⟨_, ⟨y, hy, rfl⟩, h⟩⟩
theorem path_bring {k r e w} {P : Prop} (h : back[k]? = some (e, w)) (hj : fixed low (judge off (grp 0) 0 r.1 b w) = PMF.pure P) :
    Path off lie (.bring 0 k :: l) (st (wire v ks s out back (some r) u b drawn) g) t ↔ Path off lie l
      (if Holds off .echo (e = echoOf r.1) then
        if P then st { (wire v ks s out back (some r) u b drawn).keep w with opened := none } g
        else st (wire v ks s out back (some r) u b drawn) true
      else st (wire v ks s out back (some r) u b drawn) g) t := by
  refine path_pure (r := ()) ?_ l t
  have he : fixed (τ ok tw) (echo (grp (ok := ok) (tw := tw) 0).gid r) = PMF.pure (echoOf r.1) := rfl
  simp only [OpenForm.Blame.answer, st, List.getElem?_cons_zero, wire, h, fx_bind, he, PMF.pure_bind]
  split
  · simp only [fx_bind, fx_up, hj, PMF.pure_bind, fx_pure]; split <;> rfl
  · rfl
end Rime.Witness.OpenForm
