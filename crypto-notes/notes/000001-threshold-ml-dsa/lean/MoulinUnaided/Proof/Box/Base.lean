import MoulinUnaided.Proof.Box.FrameMean
import MoulinUnaided.Proof.Box.Plan
open Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

instance lawfulProg : LawfulMonad (Prog Q R) := by
  refine LawfulMonad.mk' (Prog Q R) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih => exact (bind_congr fun r => ih r.1 r.2).trans (bind_assoc (h x s) _ _).symm
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact (bind_congr ih).trans (bind_assoc (h x) _ _).symm

section
variable (g : (z : Z) → V z)
@[simp] theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
@[simp] theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fixed_bind]; rfl
@[simp] theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
@[simp] theorem fixed_call (z : Z) : fixed g (call z) = PMF.pure (g z) := rfl
theorem fixed_ite (e : Prop) [Decidable e] (p p' : Prog Z V α) :
    fixed g (if e then p else p') = if e then fixed g p else fixed g p' := apply_ite ..
theorem fixed_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), fixed g (each n f) = each n fun i => fixed g (f i)
  | 0, _ => rfl
  | n + 1, f => by simp only [each, fixed_bind, fixed_each n, fixed_pure]; rfl
theorem each_pure : ∀ (n : ℕ) (a : Fin n → α), each n (fun i => PMF.pure (a i)) = PMF.pure a
  | 0, a => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, a => by
    refine ext_mean fun F => ?_
    simp only [each, each_pure n, mean_bind', mean_pure, mean_pure']
    exact congrArg F (Fin.cons_self_tail a)
theorem fixed_each_pure {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α} (h : ∀ i, fixed g (f i) = PMF.pure (a i)) :
    fixed g (each n f) = PMF.pure a := by rw [fixed_each, funext h, each_pure]
end

variable (O : Table)
@[simp] theorem fixed_hash (y : Bytes) : fixed O (hash y) = PMF.pure (O (.h y)) := rfl
theorem hash_eq : (fun y => call (Ora.h y) : Bytes → X Out) = hash := rfl
@[simp] theorem fixed_digest (pk : PK) (m : Bytes) : fixed O (digest hash pk m) = PMF.pure (O.mu pk m) := rfl
@[simp] theorem fixed_steer (row : Moulin.Proof.Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    fixed O (pickOffset row hash A mu wt) = PMF.pure (O.pick row A mu wt) := by
  unfold pickOffset
  rw [fixed_bind, fixed_each_pure O fun j => by rw [fixed_map, fixed_hash, PMF.pure_map], PMF.pure_bind, fixed_bind,
    fixed_each_pure O fun j => by rw [fixed_map, fixed_hash, PMF.pure_map], PMF.pure_bind]
  rfl

variable (G) in
def onBox (p : Boxed α) (l : List KeyState) : PMF (α × List KeyState) :=
  fixed O (p.serve (Moulin.Proof.Box.answer G.caps (step G.caps)) l)
variable (l : List KeyState)
@[simp] theorem onBox_pure (a : α) : onBox G O (pure a) l = PMF.pure (a, l) := rfl
@[simp] theorem onBox_bind (p : Boxed α) (f : α → Boxed β) :
    onBox G O (p >>= f) l = (onBox G O p l).bind fun r => onBox G O (f r.1) r.2 := by
  unfold onBox; rw [serve_bind, fixed_bind]
@[simp] theorem onBox_map (f : α → β) (p : Boxed α) :
    onBox G O (f <$> p) l = (onBox G O p l).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, onBox_bind]; rfl
@[simp] theorem onBox_sample (p : PMF α) : onBox G O (sample p) l = p.map (·, l) := rfl
theorem onBox_call (x : Moulin.Proof.Box.Call) :
    onBox G O (call x) l = fixed O (Moulin.Proof.Box.answer G.caps (step G.caps) x l) :=
  congrArg (fixed O) (bind_pure (Moulin.Proof.Box.answer G.caps (step G.caps) x l))
theorem onBox_ite (e : Prop) [Decidable e] (p p' : Boxed α) :
    onBox G O (if e then p else p') l = if e then onBox G O p l else onBox G O p' l := by split_ifs <;> rfl
@[simp] theorem onBox_boxed (p : X α) : onBox G O (boxed p) l = (fixed O p).map (·, l) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem onBox_under {of : ℕ} {k : KeyState} (hk : l[of]? = some k) (x : Step) (d : x.Value) :
    onBox G O (under of x d) l =
      (fixed O (step G.caps x k)).map fun o => o.elim (d, l) fun r => (r.1, l.set of r.2) := by
  rw [under, onBox_map, onBox_call]
  simp only [Moulin.Proof.Box.answer, hk, fixed_map, PMF.map_comp]
  congr 1; funext o; cases o <;> rfl
theorem onBox_key (cls : Moulin.Proof.Class) : onBox G O (call (Call.key cls)) l = if l.length < G.R then
    keyLaw.map fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) else PMF.pure (none, l) := by
  rw [onBox_call]
  show fixed O (if l.length < G.R then _ else _) = _
  split_ifs
  · rw [fixed_map, fixed_sample]
  · rfl

abbrev Duo.set (D : Duo G) (s : State G) : Duo G := ({ D.1 with s := s }, D.2)
theorem fixed_under (D : Duo G) {x : Call G} (p : Boxed (x.Reply × Sim G)) :
    fixed O (D.under p) = (onBox G O p D.2).map fun r => (r.1.1, r.1.2, r.2) := fixed_map ..
theorem fixed_both (x : Call G) (D : Duo G) :
    fixed O (both x D) = (onBox G O (Sim.judged D.Valid x D.1) D.2).map fun r => (r.1.1, r.1.2, r.2) := fixed_map ..
theorem onBox_play (m : Sim G) (x : Call G) :
    onBox G O (m.play x) l = (fixed O (answer x m.s)).map fun o => ((o.1, { m with s := o.2 }), l) := by
  rw [Sim.play, onBox_map, onBox_boxed, PMF.map_comp]; rfl
theorem both_play {x : Call G} {D : Duo G} (h : Sim.judged D.Valid x D.1 = D.1.play x) :
    fixed O (both x D) = (fixed O (answer x D.1.s)).map fun o => (o.1, D.set o.2) := by
  rw [fixed_both, h, onBox_play, PMF.map_comp]; rfl
theorem both_then {x : Call G} {D : Duo G} {p : Boxed (Sim G)}
    (h : Sim.judged D.Valid x D.1 = p >>= fun m => m.play x) :
    fixed O (both x D) = (onBox G O p D.2).bind fun r =>
      (fixed O (answer x r.1.s)).map fun o => (o.1, Duo.set r o.2) := by
  rw [fixed_both, h, onBox_bind, PMF.map_bind]
  congr 1; funext r; rw [onBox_play, PMF.map_comp]; rfl
theorem fixed_tried (s : State G) (p : X (Option (Msg × State G))) :
    fixed O (s.tried p) = (fixed O p).map fun o => (o.map (·.1), o.elim s (·.2)) := fixed_map ..

theorem lead_mem {P : Finset (Party G)} {h : Party G} (e : lead P = some h) : h ∈ P \ G.C :=
  (mem_sort _).1 (List.mem_of_head? e)
theorem lead_le {P : Finset (Party G)} {h : Party G} (e : lead P = some h) : ∀ i ∈ P \ G.C, h ≤ i := by
  intro i hi
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 e
  have hs := pairwise_sort (P \ G.C) (· ≤ ·)
  have hm := (mem_sort (· ≤ ·)).2 hi
  rw [ht] at hs hm
  rcases List.mem_cons.1 hm with rfl | hm
  · rfl
  · exact List.rel_of_pairwise_cons hs hm
theorem lead_isSome {P : Finset (Party G)} : (lead P).isSome ↔ (P \ G.C).Nonempty := by
  rw [lead, List.isSome_head?, Ne, ← List.length_eq_zero_iff, length_sort, card_eq_zero, nonempty_iff_ne_empty]
theorem State.leads_iff {s : State G} {r : ℕ} {u : Run G} (hu : s.runs[r]? = some u) {j : Party G} :
    s.Leads r j ↔ lead u.parties = some j := by simp [State.Leads, hu]
theorem State.Leads.unique {s : State G} {r : ℕ} {i j : Party G} (hi : s.Leads r i) (hj : s.Leads r j) : i = j := by
  obtain ⟨u, hu, e⟩ := hi
  rw [State.leads_iff hu, e] at hj
  exact Option.some.inj hj
end MoulinUnaided.Box
