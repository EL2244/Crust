import Gyre.Engine.Proof.ProgressVal
import Gyre.Engine.Proof.LuckShort
import Gyre.Engine.Proof.Slices
import Gyre.Engine.Proof.After
/-! # The events that an honest coordinator produces, in the clear -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Witness
variable {p : Setup} {α β : Type} (r : View p → Ext Fq) (m : Bytes)

/-- The true event at a node, if the coordinator goes on there. -/
def nextEvent (U : View p) : Plan Fq → Option (Event p)
  | .sum v _ => some (.sums v) | .coin _ => some (.coin (r U)) | .echo _ => some .echoed | .show v .. => some (.shown v)
  | .ask _ => some (.message m) | _ => none
def lastOf : Plan Fq → List Fq | .tell v _ => v | _ => []
def trail : ℕ → Plan Fq → View p → View p × List Fq
  | 0, _, U => (U, [])
  | n + 1, c, U => match nextEvent r m U c with
    | some e => trail n (c.after e).1 (U ++ [e])
    | none => (U, lastOf c)
theorem trail_some {c U e} (h : nextEvent r m U c = some e) (n) : trail r m (n + 1) c U = trail r m n (c.after e).1 (U ++ [e]) := by
  rw [trail, h]
theorem trail_none {c U} (h : nextEvent r m U c = none) (n) : trail r m (n + 1) c U = (U, lastOf c) := by rw [trail, h]
theorem trail_prefix (n c U) : U <+: (trail r m n c U).1 := by
  induction n generalizing c U with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    cases h : nextEvent r m U c with
    | none => rw [trail_none r m h]
    | some e => rw [trail_some r m h]; exact (List.prefix_append _ _).trans (ih _ _)

/-- Each path meets a lock or an end within d steps. -/
def Deep : Plan Fq → ℕ → Prop
  | .sum _ k, d => 0 < d ∧ ∀ o, Deep (k o) (d - 1)
  | .coin k, d => 0 < d ∧ ∀ o, Deep (k o) (d - 1)
  | .echo k, d => 0 < d ∧ Deep k (d - 1)
  | .show _ _ k, d => 0 < d ∧ ∀ o, Deep (k o) (d - 1)
  | _, _ => True
theorem Deep.mono {c : Plan Fq} {d d'} (h : Deep c d) (l : d ≤ d') : Deep c d' := by
  induction c generalizing d d' with
  | sum v k ih => exact ⟨by have := h.1; omega, fun o => ih o (h.2 o) (by omega)⟩
  | coin k ih => exact ⟨by have := h.1; omega, fun o => ih o (h.2 o) (by omega)⟩
  | echo k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | «show» v n k ih => exact ⟨by have := h.1; omega, fun o => ih o (h.2 o) (by omega)⟩
  | _ => trivial
theorem deep_fold {a n w l X Y Z k d} (hk : ∀ r X Y Z, Deep (k r X Y Z) d) : Deep (fold a n w l X Y Z k) (d + 2) :=
  ⟨by omega, fun _ => ⟨by omega, fun _ => hk ..⟩⟩
theorem deep_folds (τ k i n w X Y Z) : Deep (folds τ k i n w X Y Z) (2 * i + 4) := by
  have last (X Y Z) : Deep (lastFold τ k X Y Z) 4 := deep_fold (d := 2) fun r _ _ _ => by
    unfold ends; split
    · trivial
    · refine ⟨by omega, by omega, fun o => ?_⟩
      by_cases h : endsMeet o
      · rw [lockIf_pos _ h]; trivial
      · rw [lockIf_neg _ h]; trivial
  induction i generalizing n w X Y Z with
  | zero => rw [folds_last _ _ _ _ (.inl rfl)]; exact last X Y Z
  | succ i ih =>
    rcases n with _ | _ | n
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact (last X Y Z).mono (by omega)
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact (last X Y Z).mono (by omega)
    · rw [folds_succ]; exact deep_fold (d := 2 * i + 4) fun _ _ _ _ => ih ..
/-- At most d rounds with at most n opened values in all, on every branch. -/
def Slim : Circ Fq α → ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .ask x k, d, n => 0 < d ∧ (gatesOf x).length ≤ n ∧ ∀ o, Slim (k o) (d - 1) (n - (gatesOf x).length)
theorem deep_batch (τ) {c : Circ Fq α} {d n} (h : Slim c d n) (k) : Deep (batch τ c k) (d + 17) := by
  unfold batch
  generalize ([] : List (Claim Fq)) = cs
  induction c generalizing d n cs with
  | ret a =>
    show Deep (check τ cs (k a)) _
    unfold check; split
    · trivial
    · exact ⟨by omega, fun _ => (deep_folds ..).mono (by omega)⟩
  | ask x c ih => exact ⟨by omega, fun o => (ih o (h.2.2 o) _).mono (by have := h.1; omega)⟩
theorem Slim.total {c : Circ Fq α} {d n} (h : Slim c d n) : (c.run.1.map List.length).sum ≤ n := by
  induction c generalizing d n with
  | ret a => simp [Circ.run]
  | ask x k ih =>
    have := ih _ (h.2.2 x.value); have := h.2.1
    have e : x.value.length = (gatesOf x).length := by rw [← value_eq, List.length_map]
    simp only [Circ.run, List.map_cons, List.sum_cons]; omega
theorem Slim.mono {c : Circ Fq α} {d n d' n'} (h : Slim c d n) (l : d ≤ d') (l' : n ≤ n') : Slim c d' n' := by
  induction c generalizing d n d' n' with
  | ret a => trivial
  | ask x k ih => exact ⟨by have := h.1; omega, h.2.1.trans l', fun o => ih o (h.2.2 o) (by omega) (by omega)⟩
theorem Slim.bind {c : Circ Fq α} {f : α → Circ Fq β} {d n d' n'} (h : Slim c d n) (hf : ∀ a, Slim (f a) d' n') :
    Slim (c >>= f) (d + d') (n + n') := by
  induction c generalizing d n with
  | ret a => exact (hf a).mono (by omega) (by omega)
  | ask x k ih =>
    exact ⟨by have := h.1; omega, by have := h.2.1; omega, fun o => (ih o (h.2.2 o)).mono (by have := h.1; omega) (by have := h.2.1; omega)⟩
theorem slim_opens (a b : ℕ) (g v) : Slim (opens a g b v) 1 (a + b) := ⟨by omega, by simp [gatesOf], fun _ => trivial⟩
theorem slim_step {γ : Type} (a g) {x : (ℕ → Fq) → Option α} {k : (ℕ → Fq) → α → Circ Fq (Option γ)} {d n}
    (h : ∀ o y, Slim (k o y) d n) : Slim (opens a g >>= fun o => orVoid (x o) (k o)) (1 + d) (a + 0 + n) :=
  (slim_opens _ _ _ _).bind fun o => by cases x o; exacts [trivial, h _ _]
theorem slim_products (l g₀ a xy b v) : Slim (products l g₀ a xy b v) 1 (a * 1536 + b) :=
  ⟨by omega, by simp [gatesOf], fun _ => trivial⟩
theorem slim_key (κ) : Slim (keyPrepare κ) 2 11544 := by
  unfold keyPrepare
  dsimp only
  exact slim_step (d := 1) (n := 5640) _ _ fun _ _ => slim_step (d := 0) (n := 0) _ _ fun _ _ => trivial
theorem slim_rounding (l x u b) : Slim (rounding l x u b) 7 38400 := by
  unfold rounding
  refine (slim_products _ _ _ _ _ _).bind (d' := 6) (n' := 21504) fun ⟨_, _⟩ => ?_
  refine (slim_products _ _ _ _ _ _).bind (d' := 5) (n' := 12288) fun ⟨_, _⟩ => ?_
  refine (slim_products _ _ _ _ _ _).bind (d' := 4) (n' := 9216) fun ⟨_, _⟩ => ?_
  refine (slim_products _ _ _ _ _ _).bind (d' := 3) (n' := 6144) fun ⟨_, _⟩ => ?_
  refine (slim_products _ _ _ _ _ _).bind (d' := 2) (n' := 3072) fun ⟨_, _⟩ => ?_
  refine (slim_products _ _ _ _ _ _).bind (d' := 1) (n' := 1536) fun ⟨_, _⟩ => ?_
  exact (slim_products _ _ _ _ _ _).bind (d' := 0) (n' := 0) fun ⟨_, _⟩ => trivial
theorem slim_prepare (A τ) : Slim (prepare A τ) 10 138613 := by
  unfold prepare
  dsimp only
  refine slim_step (d := 9) (n := 52525) _ _ fun _ _ => ?_
  refine slim_step (d := 8) (n := 41230) _ _ fun _ _ => ?_
  refine slim_step (d := 7) (n := 38400) _ _ fun _ _ => ?_
  exact (slim_rounding _ _ _ _).bind (d' := 0) (n' := 0) fun _ => trivial
theorem together_total (n : ℕ) (cs : List (Circ Fq α)) :
    ((together true n cs).run.1.map List.length).sum ≤ (cs.map fun c => (c.run.1.map List.length).sum).sum := by
  induction n generalizing cs with
  | zero => simp [together_zero, Circ.run]
  | succ n ih =>
    by_cases hc : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ hc]; simp [Circ.run]
    rw [together_succ _ _ hc]
    simp only [Circ.run, List.map_cons, List.sum_cons, feed_joint]
    refine (Nat.add_le_add_left (ih _) _).trans (le_of_eq ?_)
    rw [joint_value, List.map_map]
    clear hc
    induction cs with
    | nil => rfl
    | cons c cs ih' =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ← ih', Function.comp_apply, stepTrue_run]
      cases c.run.1 <;> simp; omega
theorem deep_together (τ) (n : ℕ) (cs : List (Circ Fq α)) (k : List (Circ Fq α) → Plan Fq) (cl) :
    Deep (bySums (fun a cs => check τ cs (k a)) (together true n cs) cl) (n + 17) := by
  induction n generalizing cs cl with
  | zero =>
    show Deep (check τ cl (k cs)) _
    unfold check; split
    · trivial
    · exact ⟨by omega, fun _ => (deep_folds ..).mono (by omega)⟩
  | succ n ih =>
    by_cases hc : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ hc, ← together_ended true n hc]; exact (ih cs cl).mono (by omega)
    · rw [together_succ _ _ hc]; exact ⟨by omega, fun o => ih _ _⟩

/-- With no zero challenge the trail reaches the lock. -/
theorem trail_leads {c : Plan Fq} {P d} (h : Leads c P) (hd : Deep c d) (hc : ∀ k, c ≠ .lock k) (U : View p) :
    ∃ V : View p, V.length ≤ d ∧ (∀ n, trail r m (V.length + n) c U = trail r m n (c.run V).1 (U ++ V)) ∧
      (.coin 0 ∈ V ∨ c.LocksAt V ∧ P (c.run V).1) := by
  have go {c k : Plan Fq} {e : Event p} {d U} (f : nextEvent r m U c = some e) (hk : c.pre e = k) (h : Leads k P) (h0 : 0 < d)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, V.length ≤ d - 1 ∧
        (∀ n, trail r m (V.length + n) k (U ++ [e]) = trail r m n (k.run V).1 (U ++ [e] ++ V)) ∧
        (.coin 0 ∈ V ∨ k.LocksAt V ∧ P (k.run V).1)) :
      ∃ V : View p, V.length ≤ d ∧ (∀ n, trail r m (V.length + n) c U = trail r m n (c.run V).1 (U ++ V)) ∧
        (.coin 0 ∈ V ∨ c.LocksAt V ∧ P (c.run V).1) := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      have e' : c.run [e] = (x, true) := by simp [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle]
      refine ⟨[e], h0, fun n => ?_, .inr ⟨⟨by rw [e'], rfl⟩, by rw [e']; exact h⟩⟩
      rw [List.length_singleton, add_comm, trail_some r m f]; simp [Plan.run_cons, Plan.run_nil]
    · obtain ⟨V, h1, h2, h3⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      have e'' (W : View p) : c.run (e :: W) = k.run W := by simp [Plan.run_cons, e']
      refine ⟨e :: V, by simp; omega, fun n => ?_, h3.imp (List.mem_cons_of_mem _) fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by rwa [e''], ?_⟩, by rwa [e'']⟩⟩
      · rw [List.length_cons, Nat.add_right_comm, trail_some r m f, e', h2, e'']; simp
      · cases V with
        | nil => cases a
        | cons x V => rw [List.dropLast_cons_cons, e'']; exact b
  induction c generalizing d U with
  | sum v k ih => exact go rfl rfl h hd.1 fun x => ih v h (hd.2 v) x _
  | coin k ih =>
    by_cases hr : r U = 0
    · refine ⟨[.coin (r U)], hd.1, fun n => ?_, .inl (by simp [hr])⟩
      rw [List.length_singleton, add_comm, trail_some r m rfl]; simp [Plan.run_cons, Plan.run_nil]
    · exact go rfl rfl (h _ hr) hd.1 fun x => ih _ (h _ hr) (hd.2 _) x _
  | echo k ih => exact go rfl rfl h hd.1 fun x => ih h hd.2 x _
  | «show» v n k ih => exact go rfl rfl h hd.1 fun x => ih v h (hd.2 v) x _
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
end Gyre.Engine.Progress
