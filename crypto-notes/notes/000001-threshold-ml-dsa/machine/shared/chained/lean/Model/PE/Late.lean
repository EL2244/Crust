import Model.PE.Defs
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical

/-- The table u with the late coordinates of w. -/
def swapL (u w : Ix → FP) : Ix → FP := fun x => if x.2.1 = .late then w x else u x
def setL (ω : Om) (w : Ix → FP) : Om := (swapL ω.1 w, ω.2)
/-- The move Ψ, with the late coordinates of ω and of the fresh table exchanged. -/
def withLate {Φ : Type} (Ψ : Om × Φ → Om × Φ) (x : Om × Φ × (Ix → FP)) : Om × Φ × (Ix → FP) :=
  (setL (Ψ (x.1, x.2.1)).1 x.2.2, (Ψ (x.1, x.2.1)).2, swapL x.2.2 x.1.1)

theorem withLate_inj {Φ : Type} {Ψ : Om × Φ → Om × Φ} {x y : Om × Φ × (Ix → FP)}
    (hx : ∀ i : Ix, i.2.1 = .late → (Ψ (x.1, x.2.1)).1.1 i = x.1.1 i) (hy : ∀ i : Ix, i.2.1 = .late → (Ψ (y.1, y.2.1)).1.1 i = y.1.1 i)
    (e : withLate Ψ x = withLate Ψ y) : Ψ (x.1, x.2.1) = Ψ (y.1, y.2.1) ∧ x.2.2 = y.2.2 := by
  have a := fun i => congrFun (congrArg (·.1.1) e) i
  have b := fun i => congrFun (congrArg (·.2.2) e) i
  have c : (Ψ (x.1, x.2.1)).1.2 = (Ψ (y.1, y.2.1)).1.2 := congrArg (·.1.2) e
  have d : (Ψ (x.1, x.2.1)).2 = (Ψ (y.1, y.2.1)).2 := congrArg (·.2.1) e
  simp only [withLate, setL, swapL] at a b
  refine ⟨Prod.ext (Prod.ext (funext fun i => ?_) c) d, funext fun i => ?_⟩ <;> have a := a i <;> have b := b i <;>
    by_cases l : i.2.1 = Lab.late <;> simp only [l, if_true, if_false] at a b
  · rw [hx i l, hy i l, b]
  · exact a
  · exact a
  · exact b
theorem priv_zero {R : Par} (h : R.kind ≠ .batch) (a : Sec) (v : View) (i : Id) : a.add (R.priv v i) = a := by
  obtain ⟨p, q⟩ := a
  simp only [Sec.add, Par.priv, h, false_and, if_false, AddCommMonoid.add_zero]
theorem mix_label {F : Type} [Field F] {u u' : Ix → F} {l : Lab} (e : ∀ x : Ix, x.2.1 = l → u x = u' x) (C link : Id → Bool)
    (alt : Id → Alt) (i : Id) (kn : Lab → Id → Id → Nat → F) : mix C link alt i u kn l = mix C link alt i u' kn l := by
  funext a b n
  unfold mix rdS
  by_cases c : n < 2 ^ 22
  · simp only [dif_pos c]; rw [e _ rfl]
  · simp only [dif_neg c]
theorem priv_swap (R : Par) (ω ω' : Om) (u : Ix → FP) (t : RunSt) (i : Id) :
    R.priv (R.viewAt (swapL u ω.1, ω'.2) t i) i = R.priv (R.viewAt ω t i) i := by
  have e : (R.viewAt (swapL u ω.1, ω'.2) t i).s.p .late = (R.viewAt ω t i).s.p .late :=
    mix_label (fun x hx => if_pos hx) _ _ _ _ _
  simp only [Par.priv, padAt, keyAmong, e]

theorem nExt_ok {R : Par} (h : R.Ok) : nExt R.K R.S.length ≤ 184560 := by
  refine nExt_le ?_
  have := List.Nodup.length_le_of_subset (l₂ := (List.finRange 256).filter (·.val < 128)) (S_nodup h) fun i hi => by simp [h.S_old i hi]
  exact Nat.le_trans this (by decide +kernel)
theorem xNo_lt {R : Par} {n : Nat} (h : R.inX n) : R.xNo n < nExt R.K R.S.length := by
  have h := _root_.of_decide_eq_true h
  have := Nat.mul_le_mul_left (10 + 60 * R.S.length) (show (n - xb) / 8192 + 1 ≤ nPh from h.2.1)
  rw [Nat.mul_add, Nat.mul_one] at this
  unfold Par.xNo nExt; rw [Nat.mul_comm nPh]; omega
theorem xNo_inj {R : Par} {n m : Nat} (h : R.inX n) (h' : R.inX m) (e : R.xNo n = R.xNo m) : n = m := by
  simp only [Par.inX, decide_eq_true_eq] at h h'
  have a := congrArg (· / (10 + 60 * R.S.length)) e; have b := congrArg (· % (10 + 60 * R.S.length)) e
  simp only [Par.xNo, Index.divmod_div _ h.2.2, Index.divmod_div _ h'.2.2, Index.divmod_mod _ h.2.2, Index.divmod_mod _ h'.2.2] at a b
  omega
theorem inX_lt {R : Par} {n : Nat} (h : R.inX n) : xb ≤ n ∧ n - xb < 262144 := by
  have h := _root_.of_decide_eq_true h; unfold nPh at h; omega

/-- Two views that differ in the late streams modulo P only. -/
def Off (u v : View) : Prop := (∀ l, l ≠ .late → u.s.p l = v.s.p l) ∧ u.s.q = v.s.q ∧ u.blk = v.blk
theorem off_setL (C : Id → Bool) (ω : Om) (w : Ix → FP) (j : Id) (J : Join) : Off (view C (setL ω w) j J) (view C ω j J) :=
  ⟨fun _ hl => mix_label (fun x hx => if_neg (hx ▸ hl)) _ _ _ _ _, rfl, rfl⟩
theorem show_ne (r : Nat) : Lab.show r ≠ .late := fun e => by
  have := congrArg Fin.val (Sum.inr.inj e); have : r % 32 = 33 := this; omega

section
variable {R : Par} {u v : View} (o : Off u v)
include o
theorem Off.labels : (∀ k, u.s.p (.point k) = v.s.p (.point k)) ∧ (∀ k, u.s.p (.deal k) = v.s.p (.deal k)) ∧
    (∀ r, u.s.p (.show r) = v.s.p (.show r)) ∧ u.s.p .round = v.s.p .round :=
  ⟨fun _ => o.1 _ nofun, fun _ => o.1 _ nofun, fun r => o.1 _ (show_ne r), o.1 _ (by decide)⟩
theorem Off.shP : R.shP u = R.shP v := by
  funext i tr x; cases x <;> simp only [Par.shP, Par.share, Par.dpoly, o.labels.1, o.labels.2.1]
theorem Off.shQ : R.shQ u = R.shQ v := by funext i tr x; cases x <;> simp only [Par.shQ, o.2.1]
theorem Off.deal : R.dealMsg u = R.dealMsg v := by
  funext i; simp only [Par.dealMsg, Par.piece, Par.dpoly, o.labels.1, o.labels.2.1, o.2.1]
theorem Off.strms : R.strms u = R.strms v := by simp only [Par.strms, o.labels.1, o.labels.2.1]
theorem Off.pDeal : R.pDeal u = R.pDeal v := by funext i; simp only [Par.pDeal, o.labels.1, o.2.1, o.strms]
theorem Off.onS : R.onS u = R.onS v := by funext i tr n; simp only [Par.onS, o.labels.1]
theorem Off.onW : R.onW u = R.onW v := by funext i tr n; simp only [Par.onW, o.labels.1]
theorem Off.onQ : R.onQ u = R.onQ v := by funext i tr n; simp only [Par.onQ, o.2.1]
theorem Off.xsP : R.xsP u = R.xsP v := by funext i tr x; cases x <;> simp only [Par.xsP, o.onW]
theorem Off.addShare : R.addShare u = R.addShare v := by funext i s n; simp only [Par.addShare, padAt, o.labels.2.2.2]
theorem Off.rounded : R.rounded u = R.rounded v := by funext i s n; simp only [Par.rounded, Par.dither, o.addShare, o.2.2]
theorem Off.sendKB : R.sendKB u = R.sendKB v := by
  funext i tr
  simp only [Par.sendKB, Par.reveal, Par.rounding, addPad, padAt, o.shP, o.shQ, o.deal, o.rounded, o.labels.2.2.1, o.2.1, o.2.2]
theorem Off.sendP : R.sendP u = R.sendP v := by
  funext i tr
  simp only [Par.sendP, Par.gives, Par.zAt, addPad, padAt, o.onS, o.onW, o.onQ, o.xsP, o.pDeal, o.strms, o.rounded, o.labels.2.2.1,
    o.2.1, o.2.2]
end

variable {R : Par} (ω : Om) (w : Ix → FP) (t : RunSt)
theorem off_at (j : Id) : Off (R.viewAt (setL ω w) t j) (R.viewAt ω t j) := off_setL _ _ _ _ _
theorem setL_deal (J : Join) (j : Id) : R.dealMsg (view R.C (setL ω w) j J) j = R.dealMsg (view R.C ω j J) j ∧
    R.pDeal (view R.C (setL ω w) j J) j = R.pDeal (view R.C ω j J) j := by
  rw [(off_setL R.C ω w j J).deal, (off_setL R.C ω w j J).pDeal]; exact ⟨rfl, rfl⟩
theorem setL_send (j : Id) (tr : List Reply) : R.sendKB (R.viewAt (setL ω w) t j) j tr = R.sendKB (R.viewAt ω t j) j tr ∧
    R.sendP (R.viewAt (setL ω w) t j) j tr = R.sendP (R.viewAt ω t j) j tr := by
  rw [(off_at ω w t j).sendKB, (off_at ω w t j).sendP]; exact ⟨rfl, rfl⟩
theorem setL_out (cs : List Common) : R.outAt (setL ω w) t cs = R.outAt ω t cs := by
  funext j; have o := off_at (R := R) ω w t j
  simp only [Par.outAt, o.shP, o.shQ, o.onW, o.onQ]
theorem setL_kn (cs : List Common) (a : Sec) :
    R.xkn (setL ω w) t cs a = R.xkn ω t cs a ∧ R.ykn (setL ω w) t cs a = R.ykn ω t cs a := by
  have x : ∀ j, R.xsh (setL ω w) t j = R.xsh ω t j := fun j => by
    have o := off_at (R := R) ω w t j
    simp only [Par.xsh, o.shP, o.xsP]
  have e1 : R.xkn (setL ω w) t cs a = R.xkn ω t cs a := by
    funext n; simp only [Par.xkn, x, fun j => Off.addShare (R := R) (off_at (R := R) ω w t j)]
  have e2 : R.ykn (setL ω w) t cs a = R.ykn ω t cs a := by
    funext n; simp only [Par.ykn, x, fun j => Off.rounded (R := R) (off_at (R := R) ω w t j)]
  exact ⟨e1, e2⟩

end E2E.PE
