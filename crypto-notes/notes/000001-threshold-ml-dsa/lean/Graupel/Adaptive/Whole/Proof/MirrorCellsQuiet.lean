import Graupel.Adaptive.Whole.Proof.MirrorPlan
/-! # Graupel under adaptive corruption: the real steps on single attempts draw nothing -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {Z σ γ α β : Type} {R : Z → Type} {E : Evaluator}

theorem noDraw_ite {b : Prop} [Decidable b] {p p' : Prog Z R α} (h : NoDraw p) (h' : NoDraw p') : NoDraw (if b then p else p') := by
  split_ifs <;> assumption
theorem noDraw_elim {x : Option β} {p : Prog Z R α} {f : β → Prog Z R α} (h : NoDraw p) (h' : ∀ y, NoDraw (f y)) :
    NoDraw (x.elim p f) := by cases x; exacts [h, h' _]
section
variable {up : (z : Top) → Prog Z R (z.Ans engine)} (hu : ∀ z, NoDraw (up z))
include hu
theorem noDraw_digest (k : PK) (m : Bytes) : NoDraw (digest (Up.hashing up) k m) :=
  noDraw_bind (hu _) fun _ => noDraw_bind (hu _) fun _ => noDraw_pure _
theorem noDraw_streams (tau : Dig) (nb : Fin 8) : NoDraw (Up.streams up tau nb) :=
  noDraw_each fun _ => noDraw_bind (hu _) fun _ => hu _
theorem noDraw_steer (A : Mat) (mu : Bytes) (wt : Rounded) : NoDraw (Up.steer up A mu wt) :=
  noDraw_bind (noDraw_each fun _ => hu _) fun _ => noDraw_map _ (noDraw_each fun _ => noDraw_map _ (hu _))
theorem noDraw_multipliers (τ : Name) (c : Seed) (l' : Fin P4) : NoDraw (Up.multipliers up τ c l') := noDraw_each fun _ => hu _
end
/-- No part of the code draws. -/
structure Code.Quiet (c : Code R E σ) : Prop where
  (up : ∀ z, NoDraw (c.up z)) (commit : ∀ st o s, NoDraw (c.commit st o s)) (coin : ∀ m t L p s, NoDraw (c.coin m t L p s))
  (gate : ∀ d i k a s, NoDraw (c.gate d i k a s)) (other : ∀ k x, NoDraw (c.other k x)) (edge : ∀ k x i j s, NoDraw (c.edge k x i j s))
  (value : ∀ e s, NoDraw (c.value e s)) (look : ∀ z, NoDraw (c.look z)) (key : ∀ p, NoDraw (c.key p))
  (lot : ∀ h j t d s, NoDraw (c.lot h j t d s)) (fix : ∀ h u s, NoDraw (c.fix h u s)) (bare : ∀ h j t d s, NoDraw (c.bare h j t d s))
  («unseal» : ∀ h u s, NoDraw (c.unseal h u s)) (test : ∀ st d o s, NoDraw (c.test st d o s))
  (settle : ∀ m W a s, NoDraw (c.settle m W a s)) (free : ∀ d j a o s, NoDraw (c.free d j a o s))
  (emit : ∀ j t W s, NoDraw (c.emit j t W s)) (tell : ∀ m y s, NoDraw (c.tell m y s))
  (close : ∀ m y v l s, NoDraw (c.close m y v l s)) (mark : ∀ i s, NoDraw (c.mark i s)) (sync : ∀ m x i s, NoDraw (c.sync m x i s))
variable {c : Code R E σ} (h : c.Quiet) (P : Setting E)
include h
theorem Code.Quiet.tests (stem L o) : ∀ l s, NoDraw (c.tests stem L o l s)
  | [], _ => trivial
  | _ :: l, _ => noDraw_bind (h.test ..) fun _ => noDraw_map _ (Code.Quiet.tests stem L o l _)
theorem Code.Quiet.shown (m s) (x : PrfInput) : NoDraw (c.shown P m s x) := by
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · exact noDraw_map _ (h.edge ..)
  · exact noDraw_map _ (h.value ..)
  · cases u <;> first | exact noDraw_map _ (h.look _) | exact noDraw_map _ (noDraw_elim (h.look _) fun _ => trivial)
theorem Code.Quiet.oracle (m s) (z : Query) : NoDraw (c.oracle P m s z) := by
  rcases z with z | ⟨k, x⟩
  · cases z <;> first | exact noDraw_map _ (h.up _) | exact noDraw_map _ (h.commit ..) | exact noDraw_map _ (h.coin ..) |
      exact noDraw_map _ (h.gate ..)
  · exact noDraw_ite (h.shown P m s x) (noDraw_map _ (h.other ..))
theorem Code.Quiet.serve (x : Call E) (s : Memory E × σ) : NoDraw (c.serve P x s) := by
  obtain ⟨m, s⟩ := s
  cases x with
  | ora z => exact h.oracle P m s z
  | coin j t k => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.lot ..)) trivial, trivial]
  | reveal j t L =>
    simp only [Code.serve]; split
    · split
      · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_bind (h.bare ..) fun _ => trivial) trivial
      · trivial
    · trivial
  | toss j t o =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (h.coin ..) fun _ =>
        noDraw_bind (noDraw_streams h.up ..) fun _ => trivial) trivial) trivial
    · trivial
  | bind j t => trivial
  | fix j B a => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.fix ..)) trivial, trivial]
  | ask j B x I msg => exact noDraw_ite (noDraw_map _ (noDraw_digest h.up ..)) trivial
  | settle W a => exact noDraw_ite (noDraw_map _ (h.settle ..)) trivial
  | bare j t => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.bare ..)) trivial, trivial]
  | «unseal» j B a =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial) fun _ =>
        noDraw_bind (noDraw_elim trivial fun _ => h.free ..) fun _ => trivial) trivial
    · trivial
  | emit j W => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.emit ..)) trivial, trivial]
  | steer j B a o =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial) fun _ =>
        noDraw_ite (noDraw_map _ (noDraw_steer h.up ..)) trivial) trivial) trivial
    · trivial
  | tell j B a => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.tell ..)) trivial, trivial]
  | close j B a v => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.close ..)) trivial, trivial]
  | mark i => exact noDraw_ite (noDraw_map _ (h.mark ..)) trivial
  | sync j B a k => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.sync ..)) trivial, trivial]
  | finish =>
    simp only [Code.serve]; split
    exacts [noDraw_ite (noDraw_map _ (noDraw_each fun _ => noDraw_elim (h.key _) fun _ => trivial)) trivial, trivial]
omit h
section
variable {read : (z : Place) → Prog Z R z.Ans} (hr : ∀ z, NoDraw (read z)) {up : (z : Top) → Prog Z R (z.Ans engine)}
  (hu : ∀ z, NoDraw (up z)) (v : RQ)
include hr
theorem noDraw_nonce (u : At E) : NoDraw (u.nonce P read v) := noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => trivial
theorem noDraw_value (y : Live E) : NoDraw (y.value P read v) := noDraw_map _ (hr _)
include hu
theorem noDraw_lock (y : Live E) (v' l') : NoDraw (y.lock P read up v v' l') :=
  noDraw_bind (noDraw_multipliers hu ..) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => trivial
theorem noDraw_response (y : Live E) (v' l') : NoDraw (y.response P read up v v' l') :=
  noDraw_bind (noDraw_nonce P hr v _) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hu _) fun _ => trivial
end
theorem noDraw_gate {value : Gate.Edge → Prog Z R Key} {mask : Digest × Party × Key × Attempt → Prog Z R Opener}
    (hv : ∀ e, NoDraw (value e)) (hm : ∀ z, NoDraw (mask z)) (x : Gate.Call) (s : Gate.Record) : NoDraw (Gate.realHost value mask x s) := by
  cases x with
  | ask => exact noDraw_map _ (hm _)
  | edge => exact noDraw_map _ (hv _)
  | send => exact noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hv _)) trivial) fun _ =>
      noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hv _)) trivial) fun _ =>
        noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hm _)) trivial) fun _ => trivial
  | free => trivial
theorem quiet_plain (κ : Dealt) {t : Tools R γ} (up : ∀ z, NoDraw (t.up z)) (sl : ∀ z, NoDraw (t.seal z)) (toss : ∀ z, NoDraw (t.toss z))
    (prf : ∀ x, NoDraw (t.prf x)) (other : ∀ k x, NoDraw (t.other k x)) (key : ∀ p, NoDraw (t.key p))
    (gate : ∀ x s, NoDraw (t.gate x s)) : (plain P κ t).Quiet := by
  have rd (z : Place) : NoDraw (t.read z) := prf _
  have pad (k x S i) : NoDraw (t.pad k x S i) := noDraw_map _ (noDraw_each fun _ => noDraw_ite (prf _) trivial)
  exact {
    up := up, commit := fun _ _ _ => sl _, coin := fun _ _ _ _ _ => noDraw_map _ (toss _), gate := fun _ _ _ _ _ => noDraw_map _ (gate ..)
    other := other, edge := fun _ _ _ _ _ => noDraw_map _ (prf _), value := fun _ _ => gate .., look := rd, key := key
    lot := fun _ _ _ _ _ => noDraw_bind (rd _) fun _ => noDraw_map _ (sl _)
    fix := fun _ _ _ => noDraw_bind (noDraw_nonce P rd ..) fun _ => noDraw_bind (pad ..) fun _ => noDraw_bind (rd _) fun _ =>
      noDraw_bind (sl _) fun _ => trivial
    bare := fun _ _ _ _ _ => noDraw_map _ (rd _), «unseal» := fun _ _ _ => noDraw_map _ (rd _), test := fun _ _ _ _ => noDraw_map _ (sl _)
    settle := fun _ _ _ _ => trivial, free := fun _ _ _ _ _ => noDraw_map _ (gate ..)
    emit := fun _ _ _ _ => noDraw_bind (noDraw_each fun _ => noDraw_ite (rd _) trivial) fun _ => gate ..
    tell := fun _ _ _ => noDraw_bind (noDraw_value P rd ..) fun _ => noDraw_map _ (pad ..)
    close := fun _ _ _ _ _ => noDraw_bind (noDraw_response P rd up ..) fun _ => noDraw_bind (pad ..) fun _ =>
      noDraw_bind (noDraw_lock P rd up ..) fun _ => noDraw_bind (pad ..) fun _ => trivial
    mark := fun _ _ => trivial, sync := fun _ _ _ _ => trivial }
/-- The layer on hidden keys answers each request with no draw. -/
theorem noDraw_keyed (F : Primitives E) (n N : ℕ) (rel : Bool) (x : Call E) (s) : NoDraw ((keyed F n N rel).host x s) :=
  noDraw_map _ ((quiet_plain _ _ (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _)
    (fun _ _ => noDraw_call _) (fun _ => noDraw_call _) (by intro x s; dsimp only; exact noDraw_gate (by exact fun _ _ => trivial) (by exact fun _ _ => trivial) x s)).serve _ x _)
end Graupel.Falls.Wide
