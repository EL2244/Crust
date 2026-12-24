import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.FollowFrame
/-! # Tools for the step of dealing -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α β : Type}

theorem pure_of_support {l : PMF α} {a : α} (h : ∀ b ∈ l.support, b = a) : l = .pure a := by
  conv_lhs => rw [← PMF.bind_pure l]
  exact (bind_congr_support l fun b hb => by rw [h b hb]).trans (PMF.bind_const _ _)
theorem lft_det {D} {c : Sim p π α} {s u : Shadow p π} {a} (h : Tri g D c s fun b v => b = a ∧ v = u) : lft g c s = .pure (a, u) :=
  pure_of_support fun b hb => Prod.ext (fixed_support h b hb).1 (fixed_support h b hb).2
theorem rgt_det {t} {c : Sim p π α} {s u : Shadow p π} {a} (h : Tri g (Disclosed t) c s fun b v => b = a ∧ v = u) :
    rgt g ω Γ H E c (s, t) = .pure (a, u, t) := by rw [rgt_quiet h, lft_det h, PMF.pure_map]
theorem tri_kappas {D} (k : Party p → Key) (sid : Batch p π) (j) (s : Shadow p π) :
    Tri g D (each p.N fun l => hidden (.kappa (k l) sid j l)) s fun b v => b = (fun l => gPriv g (.kappa (k l) sid j l)) ∧ v = s :=
  (Tri.each (R := Eq) (P := fun l (a : Digest) _ => a = gPriv g (.kappa (k l) sid j l)) Eq.trans (fun _ _ _ _ h _ => h)
    (fun _ _ _ => (Tri.hidden _).imp fun _ _ h => ⟨h.2.symm, rfl, h.1⟩) rfl).imp fun _ _ h => ⟨funext h.2.2, h.1.symm⟩
theorem getD_flatMap {γ : Type} (l : List γ) {k : ℕ} (f : γ → Fin k → Fq) (rest : List Fq) {i : ℕ} (hi : i < l.length) (t : Fin k) :
    (l.flatMap (fun a => List.ofFn (f a)) ++ rest).getD (i * k + t) 0 = f l[i] t := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), List.length_ofFn, show (i + 1) * k + t - k = i * k + t by
        rw [Nat.succ_mul]; omega]
      exact ih (by simpa using hi)
/-- The simulator reads the points of corrupt members and the coefficients from the ideal reply. -/
theorem decode (S : Finset (Party p)) (P : Party p → Rows p Fq) (σ : Fin (p.f + 1) → Ext Fq) :
    let o := S.toList.flatMap (fun i => List.ofFn (P i)) ++ (List.ofFn σ).flatMap List.ofFn
    (∀ l ∈ S, (fun t : Fin (p.rows + 16) => o.getD (S.toList.idxOf l * (p.rows + 16) + t.val) 0) = P l) ∧
      ∀ k : Fin (p.f + 1), Ext.read (o.getD · 0) (#S * (p.rows + 16) + 16 * k.val) = σ k := by
  refine ⟨fun l hl => funext fun t => ?_, fun k => funext fun c => ?_⟩
  · have h := List.idxOf_lt_length_of_mem (mem_toList.2 hl)
    rw [getD_flatMap _ _ _ h, List.getElem_idxOf]
  · have len : (S.toList.flatMap fun i => List.ofFn (P i)).length = #S * (p.rows + 16) := by simp [List.length_flatMap]
    have := getD_flatMap (List.ofFn σ) (fun a => a) [] (i := k) (by simpa using k.2) c
    simp only [List.append_nil, List.getElem_ofFn] at this
    simp only [Ext.read]
    rw [List.getD_append_right _ _ _ _ (by omega), len, ← this]; congr 1; omega
theorem admit_facts {ρ : Reader z (Shadow p π)} {σ} {n : ℕ} {x : Proc p π} {M e a b c links t t'}
    (run : ρ.Runs (checkList enc σ n x M e a b c) t (some links) t') : (∀ i, (M i).isSome → i ∈ x.job.com.members) ∧
      x.job.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.job.com.T + x.job.com.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ρ.Signed t i (enc (.hello m x.job (e i))) := by
  unfold checkList at run
  obtain ⟨ok, t₁, r1, run⟩ := run.bind
  obtain ⟨ob, t₂, r2, run⟩ := run.bind
  obtain ⟨lk, t₃, r3, run⟩ := run.bind
  have q1 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => .signedBy ..).old r1 (i := i) (m := m)
  have e1 := run.pure.1
  split at e1 <;> [skip; cases e1]
  rename_i hc
  refine ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, fun i hi m hm => ?_⟩
  obtain ⟨u, u', -, e1, l2⟩ := r1.each i
  rw [Option.mem_def.1 hm] at e1
  exact q1 _ _ (l2.2 _ _ (e1.le.2 _ _ (e1.signedBy (hc.2.2.2.2.2.1 i) hi)))
theorem calm_admit (σ n) (x : Proc p π) (M e a b c) : Calm (checkList enc σ n x M e a b c) := by
  have sb i m s : Calm (signedBy enc i m s) := by cases s; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
  refine (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun _ => sb ..).bind fun _ _ => (Path.each' fun l => ?_).bind fun _ _ => trivial
  · cases M i; exacts [trivial, sb ..]
  · split; · trivial
    split; swap; · trivial
    exact linkTo_ind (P := Calm) trivial (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) ..
/-- The code reads masks alone. -/
def masks : Service p.N π ⊕ In p π → Prop | .inr (.mask ..) | .inl _ => True | _ => False
theorem run_masks {c : Code p π α} (h : Path masks (fun _ _ => True) (fun _ => True) c) (s : Shadow p π) (t) :
    run z wd c (s.on t) = (fun y => (y.1, y.2.on t)) <$> run z wd c s := by
  induction c generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    rcases x with x | x
    · simp only [run_ask, simHost, bind_map_left, map_bind]
      exact congrArg _ (funext fun y => ih y.1 (h.2 _ trivial) { s with book := y.2 })
    · cases x <;> first | exact h.1.elim | skip
      simp only [run_ask, simHost, read]
      split <;> exact congrArg (Prog.ask _) (funext fun r => ih r (h.2 _ trivial) s)
theorem masks_publish (x : Proc p π) (M e links k coins mine κ item γ sigma) :
    Path masks (fun _ _ => True) (fun _ => True) (publish enc x M e links k coins mine κ item (fun _ => pure γ) sigma) := by
  refine (Path.each' fun l => ?_).bind fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  cases links l; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
theorem publish_shape (x : Proc p π) (M e links k coins mine κ item γ sigma) : Leaves (fun r => ∃ h, r.2 = { x with
      members := some (M, e), out := k, coins, own := some h, mine } ∧ h.gamma = γ ∧ h.sigma = sigma γ ∧
      ∀ l, ∀ w ∈ h.wires l, w.item = item l ∧ w.kappa = κ l)
      (publish enc x M e links k coins mine κ item (fun _ => pure γ) sigma) := by
  have one {n : ℕ} {f : Fin n → Code p π (Option (Wire p π))} {P : Fin n → Option (Wire p π) → Prop} (h : ∀ i, Leaves (P i) (f i)) :
      Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
    induction n with
    | zero => exact fun i => i.elim0
    | succ n ih => exact lv_bind (h 0) fun a ha => lv_bind (ih (P := fun i => P i.succ) fun i => h i.succ) fun v hv i => Fin.cases ha hv i
  refine lv_bind (one (P := fun l o => ∀ w ∈ o, w.item = item l ∧ w.kappa = κ l) fun l => ?_) fun w hw =>
    fun _ => ⟨_, rfl, rfl, rfl, hw⟩
  cases links l with
  | none => exact fun _ h => by cases h
  | some c => exact lv_map _ fun _ _ h => by cases h; exact ⟨rfl, rfl⟩
theorem publish_points (x : Proc p π) (v m M e links k coins mine mine' κ item γ sigma sigma') (h : sigma' γ = sigma γ) :
    publish enc { x with points := v, mine := m } M e links k coins mine' κ item (fun _ => pure γ) sigma' =
      (fun y => (y.1, { y.2 with points := v, mine := mine' })) <$> publish enc x M e links k coins mine κ item (fun _ => pure γ) sigma := by
  simp only [publish, map_bind, pure_bind, map_pure]; rw [h]
theorem ideal_deal {t : Reshare.State p} {n M x} (hx : t.procs[n]? = some x) (c : x.members = none ∧ M x.party = some n ∧
    (∀ i, (M i).isSome → i ∈ x.task.com.members) ∧ x.task.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f ∧
    ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ t.procs[m]?, y.party = i ∧ y.task = x.task) :
    let k := header (rowsOf (x.task, M)) (dealt ω x.task.com n) (gHash g ((x.task, M), .inl (x.party, none)))
    idealOn g ω Γ H E (.deal n M) t = ((p.C ∩ x.task.com.members).toList.flatMap
      (fun i => List.ofFn fun r => x.task.com.at (trim (rowsOf (x.task, M)) (dealt ω x.task.com n) r) i) ++
      (List.ofFn k.sigma).flatMap List.ofFn, { t with procs := t.procs.set n { x with members := some M, own := some k } }) := by
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hx, if_pos c]; rfl
end Gyre.Records
