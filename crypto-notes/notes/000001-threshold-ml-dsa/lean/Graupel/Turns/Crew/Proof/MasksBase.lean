import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.WholeTop
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: xor, hosts with no draw, and strings that are drawn as masked openers -/
noncomputable section
namespace Graupel.Turns.Crew.Masks
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} {n : ℕ}

/-! ## Xor -/
theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor_comm' (a b : Fin n → Fin 256) : xor a b = xor b a :=
  funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_comm])
theorem xor_assoc' (a b c : Fin n → Fin 256) : xor (xor a b) c = xor a (xor b c) :=
  funext fun i => Fin.ext (by simp only [xor, xor_val, Nat.xor_assoc])
theorem xor_zero' (a : Fin n → Fin 256) : xor a 0 = a :=
  funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.xor_zero _)
theorem xor_twice (a b : Fin n → Fin 256) : xor (xor a b) b = a :=
  funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_xor_cancel_right])
theorem avg_xor (c : Fin n → Fin 256) (φ : (Fin n → Fin 256) → ℝ≥0∞) :
    avg (unif (Fin n → Fin 256)) (fun v => φ (xor v c)) = avg (unif (Fin n → Fin 256)) φ := by
  simp only [avg, PMF.uniformOfFintype_apply]
  exact (Involutive.toPerm (xor · c) fun v => xor_twice v c).tsum_eq fun v => _ * φ v
theorem foldl_xor (l : List Key) (a b : Key) : l.foldl xor (xor a b) = xor (l.foldl xor a) b := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ← ih, xor_assoc', xor_comm' b, ← xor_assoc']
/-- One entry may be taken out of the xor of all entries. -/
theorem xorAll_update (w : ByParty Key) (j : Party) (v : Key) : xorAll (update w j (some v)) = xor (xorAll (update w j none)) v := by
  have all (l : List Party) (nd : l.Nodup) (m : j ∈ l) (a : Key) : (l.filterMap (update w j (some v))).foldl xor a =
      xor ((l.filterMap (update w j none)).foldl xor a) v := by
    induction l generalizing a with
    | nil => cases m
    | cons k l ih =>
      obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
      by_cases e : k = j
      · subst e
        have same : l.filterMap (update w k (some v)) = l.filterMap (update w k none) :=
          List.filterMap_congr fun i u => by rw [update_of_ne (ne_of_mem_of_not_mem u no), update_of_ne (ne_of_mem_of_not_mem u no)]
        rw [List.filterMap_cons_some (update_self ..), List.filterMap_cons_none (update_self ..), List.foldl_cons, same, foldl_xor]
      · have m' : j ∈ l := (List.mem_cons.1 m).resolve_left fun u => e u.symm
        rw [List.filterMap_cons, List.filterMap_cons, update_of_ne e, update_of_ne e]
        cases w k
        · exact ih nd m' a
        · exact ih nd m' _
  exact all _ (List.nodup_finRange _) (List.mem_finRange _) 0

/-! ## Hosts -/
/-- A host whose replies at a fixed table do not depend on its state acts as a table. -/
theorem fixed_replies (g : (z : Z) → V z) {h : (x : Q) → σ → Prog Z V (R x × σ)} (a : (x : Q) → R x) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → ∃ s', fixed g (h x s) = .pure (a x, s') ∧ Inv s') (p : Prog Q R α) (s : σ) (i : Inv s) :
    fixed g (p.serve h s >>= fun r => pure r.1) = fixed a p := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s i)
  | ask x k ih =>
    obtain ⟨s', e, i'⟩ := e x s i
    refine (congrArg (fixed g) (Law.bind_assoc (h x s) _ _)).trans ((fixed_bind g (h x s) _).trans ?_)
    rw [e, PMF.pure_bind]; exact ih _ s' i'
theorem fixed_via (g : (z : Z) → V z) {r : (x : Q) → Prog Z V (R x)} {a : (x : Q) → R x} (e : ∀ x, fixed g (r x) = .pure (a x))
    (p : Prog Q R α) : fixed g (p.via r) = fixed a p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => refine (fixed_bind g (r x) _).trans ?_; rw [e, PMF.pure_bind]; exact ih _
/-- Code whose calls leave the host's state as it is. -/
theorem fixed_still (g : (z : Z) → V z) {h : (x : Q) → σ → Prog Z V (R x × σ)} {r : (x : Q) → Prog Z V (R x)} {P : Q → Prop} {s : σ}
    (e : ∀ x, P x → fixed g (h x s) = (fixed g (r x)).map (·, s)) {p : Prog Q R α} (u : Only P p) :
    fixed g (p.serve h s) = (fixed g (p.via r)).map (·, s) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, s) b).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (u b))).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (fixed_bind g (h x s) _).trans (Eq.trans ?_ (congrArg _ (fixed_bind g (r x) _)).symm)
    rw [e x u.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y (u.2 y))
/-- A loop whose passes add entries to a list. -/
theorem each_grows (g : (z : Z) → V z) {C : Type} {h : (x : Q) → List C × τ → Prog Z V (R x × List C × τ)} {f : Fin n → Prog Q R α}
    {v : Fin n → α} {new : Fin n → Option C} (t : τ)
    (e : ∀ i l, fixed g ((f i).serve h (l, t)) = .pure (v i, (new i).toList ++ l, t)) (l : List C) :
    ∃ l', fixed g ((each n f).serve h (l, t)) = .pure (v, l', t) ∧ ∀ c, c ∈ l' ↔ (∃ i, new i = some c) ∨ c ∈ l := by
  induction n generalizing l with
  | zero => exact ⟨l, congrArg (fun w => PMF.pure (w, l, t)) (Subsingleton.elim ..), fun c => by simp⟩
  | succ n ih =>
    obtain ⟨l', e', m⟩ := ih (f := fun i => f i.succ) (v := fun i => v i.succ) (new := fun i => new i.succ) (fun i => e i.succ)
      ((new 0).toList ++ l)
    refine ⟨l', ?_, fun c => ?_⟩
    · rw [each, Proof.Text.serve_then, fixed_bind, e, PMF.pure_bind, Proof.Text.serve_then, fixed_bind, e', PMF.pure_bind]
      exact congrArg (fun w => PMF.pure (w, l', t)) (Fin.cons_self_tail v)
    · rw [m, Fin.exists_fin_succ, List.mem_append, Option.mem_toList]; tauto
/-- A loop whose passes each read and write one entry of a function. -/
theorem each_local (g : (z : Z) → V z) {X W : Type} [DecidableEq X] {h : (x : Q) → τ × (X → W) → Prog Z V (R x × τ × (X → W))} {f : Fin n → Prog Q R α}
    {ι : Fin n → X} (inj : Injective ι) {v : Fin n → W → α} {new : Fin n → W → W} (t : τ)
    (e : ∀ i s, fixed g ((f i).serve h (t, s)) = .pure (v i (s (ι i)), t, update s (ι i) (new i (s (ι i))))) (s : X → W) :
    ∃ s', fixed g ((each n f).serve h (t, s)) = .pure (fun i => v i (s (ι i)), t, s') ∧ (∀ i, s' (ι i) = new i (s (ι i))) ∧
      ∀ x, (∀ i, ι i ≠ x) → s' x = s x := by
  induction n generalizing s with
  | zero => exact ⟨s, congrArg (fun w => PMF.pure (w, t, s)) (Subsingleton.elim ..), (·.elim0), fun _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : ι i.succ ≠ ι 0 := fun u => Fin.succ_ne_zero i (inj u)
    obtain ⟨s', e', a, b⟩ := ih (f := fun i => f i.succ) (ι := fun i => ι i.succ) (inj.comp (Fin.succ_injective n))
      (v := fun i => v i.succ) (new := fun i => new i.succ) (fun i => e i.succ) (update s (ι 0) (new 0 (s (ι 0))))
    refine ⟨s', ?_, fun i => ?_, fun x u => ?_⟩
    · rw [each, Proof.Text.serve_then, fixed_bind, e, PMF.pure_bind, Proof.Text.serve_then, fixed_bind, e', PMF.pure_bind]
      refine congrArg (fun w => PMF.pure (w, t, s')) (funext fun i => ?_)
      cases i using Fin.cases
      · rfl
      · exact congrArg _ (update_of_ne (ne _) ..)
    · cases i using Fin.cases
      · rw [b _ ne, update_self]
      · rw [a, update_of_ne (ne _)]
    · rw [b x fun i => u _, update_of_ne (u 0).symm]

/-! ## Strings that are drawn as masked openers -/
abbrev Spot := Session × Attempt
abbrev ownAt (x : Spot) : Cells := .inr (.inl (.own x.1 x.2))
/-- A call of a cell, or a request to mask an opener by the string of a spot. -/
abbrev Flip := Cells ⊕ Spot × Opener
abbrev Flip.Ans : Flip → Type := Two Cells.Ans fun _ => Opener
def plain : (c : Flip) → Here c.Ans | .inl c => call c | .inr (x, r) => xor r <$> ownCell (.own x.1 x.2)
/-- For each spot that was read, what its cell hides. -/
abbrev Flips := Spot → Option Opener
/-- The string of a spot that was not read is sent as the masked opener, and later reads add the opener. -/
def flip : (c : Flip) → Flips → Here (c.Ans × Flips)
  | .inl (.inr (.inl (.own x a))), f =>
    (fun y => (xor y ((f (x, a)).getD 0), update f (x, a) (some ((f (x, a)).getD 0)))) <$> ownCell (.own x a)
  | .inl c, f => (·, f) <$> call c
  | .inr (x, r), f => (fun y => ((f x).elim y fun h => xor r (xor y h), update f x (some ((f x).getD r)))) <$> ownCell (.own x.1 x.2)
structure Flipped (T T' : Tab Cells.Ans) (f : Flips) : Prop where
  other : ∀ c, (∀ x, c ≠ ownAt x) → T c = T' c
  new : ∀ x, f x = none → T (ownAt x) = none ∧ T' (ownAt x) = none
  old : ∀ x h, f x = some h → ∃ v : Opener, T' (ownAt x) = some v ∧ T (ownAt x) = some (xor v h)
theorem ownAt_ne {x y : Spot} (h : y ≠ x) : ownAt y ≠ ownAt x := fun e => h (by
  obtain ⟨a, b⟩ := Private.own.inj (Sum.inl.inj (Sum.inr.inj e)); exact Prod.ext a b)
theorem Flipped.put {T T' f} (r : Flipped T T' f) (x : Spot) (v h : Opener) :
    Flipped (update T (ownAt x) (some (xor v h))) (update T' (ownAt x) (some v)) (update f x (some h)) := by
  refine ⟨fun c u => by rw [update_of_ne (u x), update_of_ne (u x), r.other c u], fun y u => ?_, fun y k u => ?_⟩ <;>
    by_cases e : y = x
  · subst e; simp at u
  · rw [update_of_ne e] at u; rw [update_of_ne (ownAt_ne e), update_of_ne (ownAt_ne e)]; exact r.new y u
  · subst e; rw [update_self] at u; cases u; exact ⟨v, update_self .., update_self ..⟩
  · rw [update_of_ne e] at u; rw [update_of_ne (ownAt_ne e), update_of_ne (ownAt_ne e)]; exact r.old y k u
theorem flip_eq (p : Prog Flip Flip.Ans Bool) : ∀ T T' f, Flipped T T' f →
    lazy Cells.dist (p.via plain) T true = lazy Cells.dist (p.serve flip f >>= fun r => pure r.1) T' true := by
  induction p with
  | ret b => exact fun _ _ _ _ => rfl
  | draw q k ih => exact fun T T' f r => (bind_true ..).trans ((congrArg _ (funext fun b => ih b T T' f r)).trans (bind_true ..).symm)
  | ask c k ih =>
    intro T T' f r
    have read (x : Spot) (k : Opener → Prog Flip Flip.Ans Bool) (ih : ∀ y T T' f, Flipped T T' f →
        lazy Cells.dist ((k y).via plain) T true = lazy Cells.dist ((k y).serve flip f >>= fun r => pure r.1) T' true)
        (o : Opener) (out : Opener → Opener) (val : Opener → Opener) (old : ∀ h v, f x = some h → val v = out (xor v h))
        (new : f x = none → ∀ v, val v = out (xor v o)) :
        lazy Cells.dist (.ask (ownAt x) fun y => (k (out y)).via plain) T true = lazy Cells.dist (.ask (ownAt x) fun y =>
          (k (val y)).serve flip (update f x (some ((f x).getD o))) >>= fun r => pure r.1) T' true := by
      cases e : f x with
      | some h =>
        obtain ⟨v, a, b⟩ := r.old x h e
        rw [lazy_ask_some _ b, lazy_ask_some _ a, old h v e, Option.getD_some, ← e, update_eq_self]
        exact ih _ _ _ _ r
      | none =>
        obtain ⟨a, b⟩ := r.new x e
        rw [lazy_ask_none _ a, lazy_ask_none _ b, bind_true, bind_true]
        refine (avg_xor o _).symm.trans (congrArg _ (funext fun v => ?_))
        rw [new e v]; exact ih _ _ _ _ (r.put x v o)
    rcases c with c | ⟨x, o⟩
    · by_cases own : ∃ x, c = ownAt x
      · obtain ⟨x, rfl⟩ := own
        exact read x k ih 0 id (fun y => xor y ((f x).getD 0)) (fun h v e => by rw [e]; rfl) fun e v => by rw [e]; rfl
      · have no (x) : c ≠ ownAt x := fun e => own ⟨x, e⟩
        have e : flip (.inl c) f = (·, f) <$> call c := by
          rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> first | rfl | exact (no (x, a) rfl).elim
        show lazy _ (.ask c fun y => (k y).via plain) T true = lazy _ ((flip (.inl c) f >>= _) >>= _) T' true
        rw [e]
        show _ = lazy _ (.ask c fun y => (k y).serve flip f >>= fun r => pure r.1) T' true
        have same := r.other c no
        cases h : T c with
        | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (same ▸ h)]; exact ih v _ _ _ r
        | none =>
          rw [lazy_ask_none _ h, lazy_ask_none _ (same ▸ h), bind_true, bind_true]
          refine congrArg _ (funext fun v => ih v _ _ _ ⟨fun c' u => ?_, fun x u => ?_, fun x h u => ?_⟩)
          · by_cases e : c' = c
            · subst e; rw [update_self, update_self]
            · rw [update_of_ne e, update_of_ne e, r.other c' u]
          · rw [update_of_ne (no x).symm, update_of_ne (no x).symm]; exact r.new x u
          · rw [update_of_ne (no x).symm, update_of_ne (no x).symm]; exact r.old x h u
    · exact read x k ih o (xor o) (fun y => (f x).elim y fun h => xor o (xor y h)) (fun h v e => by rw [e]; rfl)
        fun e v => by rw [e, xor_comm' o, xor_twice]; rfl
end Graupel.Turns.Crew.Masks
