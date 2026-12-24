import SpongeKem.ReadsRd
import Oracle.Monad
/-! A program that reads few points, behind a wrapper that reads few points for each call. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y)
open Lang (Oracle)
open Perm (feed worth Reads)
variable {Q A Q' A' C B α β τ τ' σ : Type}

/-- The wrapper f answers; a query in h ends the run with b. -/
noncomputable def drive (h : Q → Prop) (b : β) (o : α → β) (f : τ → Q → Prog C B (A × τ)) : Prog Q A α → τ → Prog C B β
  | .ret x, _ => .ret (o x)
  | .coin d k, t => .coin d fun y => drive h b o f (k y) t
  | .ask q k, t => if h q then .ret b else (f t q).bind fun r => drive h b o f (k r.1) r.2
/-- f, as long as the budget lasts. -/
def lasting (c : Q → Nat) (f : τ → Q → Prog C B (A × τ)) (t : Nat × τ) (q : Q) : Prog C B (A × Nat × τ) :=
  if c q ≤ t.1 then (f t.2 q).map fun r => (r.1, t.1 - c q, r.2) else Prog.fail
variable {h : Q → Prop} {h' : Q' → Prop} {b : β} {o : α → β} {c : Q → Nat} {c' : Q' → Nat} (r : β → σ → Rat) (a : C → (B → σ → Rat) → σ → Rat)
theorem worth_bind (T : Prog C B α) (k : α → Prog C B β) : worth r a (T.bind k) = worth (fun x => worth r a (k x)) a T := by
  induction T with
  | ret x => rfl
  | ask q f ih => exact congrArg (a q) (funext ih)
  | coin d f ih => funext s; exact E_congr _ fun y => congrFun (ih y) s
theorem worth_drive (f : τ → Q → Prog C B (A × τ)) (T : Prog Q A α) : ∀ t s, worth r a (drive h b o f T t) s =
    worth (fun x z => r (o x) z.2) (fun q v z => if h q then r b z.2 else worth (fun y s => v y.1 (y.2, s)) a (f z.1 q) z.2) T (t, s) := by
  induction T with
  | ret x => exact fun _ _ => rfl
  | coin d k ih => exact fun t s => E_congr _ fun y => ih y t s
  | ask q k ih =>
    intro t s
    rw [drive, worth]
    split
    · rfl
    · rw [worth_bind]; exact congrArg (worth · a (f t q) s) (funext fun y => funext (ih y.1 y.2))
theorem drive_lasts (f : τ → Q → Prog C B (A × τ)) {T : Prog Q A α} : ∀ {n}, T.Budget c n → ∀ t,
    worth r a (drive h b o (lasting c f) T (n, t)) = worth r a (drive h b o f T t) := by
  induction T with
  | ret x => exact fun _ _ => rfl
  | coin d k ih => exact fun e t => funext fun s => E_congr_supp fun y m => congrFun (ih y (e y m) t) s
  | ask q k ih =>
    intro n e t
    rw [drive, drive]
    split
    · rfl
    · rw [lasting, if_pos e.1, Orc.map_bind', worth_bind, worth_bind]
      exact congrArg (worth · a (f t q)) (funext fun y => ih y.1 (e.2 y.1) y.2)
theorem drive_feed (O : Oracle) {p : Q → Q'} {g : A' → A} {ψ : τ' → τ} {f : τ → Q → Prog C B (A × τ)} {f' : τ' → Q' → Prog C B (A' × τ')}
    (e : ∀ q, (h' (p q) ↔ h q) ∧ c' (p q) = c q) (hf : ∀ t q v, worth v a (f (ψ t) q) = worth (fun y => v (g y.1, ψ y.2)) a (f' t (p q)))
    (P : Prog (Q ⊕ XQ) (A ⊕ Y) α) : ∀ n t, worth r a (drive h b o (lasting c f) (feed O id id P) (n, ψ t)) =
      worth r a (drive h' b o (lasting c' f') (feed O p g P) (n, t)) := by
  induction P with
  | ret x => exact fun _ _ => rfl
  | coin d k ih => exact fun n t => funext fun s => E_congr _ fun y => congrFun (ih y n t) s
  | ask q k ih =>
    intro n t
    cases q with
    | inr x => exact ih _ n t
    | inl q =>
      simp only [feed, drive, lasting, id, (e q).1, (e q).2]
      split
      · rfl
      · split
        · rw [Orc.map_bind', Orc.map_bind', worth_bind, worth_bind, hf]
          exact congrArg (worth · a (f' t (p q))) (funext fun y => ih _ _ y.2)
        · funext s; simp only [Prog.fail, Prog.bind, worth, E_zero_dist]
theorem drive_rd {w : Nat} {φ : τ → Nat} {P : Prog (Q ⊕ XQ) (A ⊕ Y) α} {f : Oracle → τ → Q → Prog C B (A × τ)}
    (hf : ∀ t q, Rd nil (fun y => φ y.2) (w * c q + φ t) (f · t q)) : ∀ {u}, P.Budget (Sum.elim (fun _ => 0) fun _ => 1) u → ∀ n t,
    Rd nil nil (u + w * n + φ t) fun O => drive h b o (lasting c (f O)) (feed O id id P) (n, t) := by
  induction P with
  | ret x => exact fun _ _ _ => .zero _
  | coin d k ih => exact fun e n t => .coin d fun y m => ih y (e y m) n t
  | ask q k ih =>
    intro u e n t
    cases q with
    | inr x =>
      have l : 1 ≤ u := e.1
      refine .more (.read x fun y => ?_) (show u - 1 + w * n + φ t + 1 ≤ _ by omega)
      simpa only [feed, setAt_self, Sum.elim_inr] using (ih _ (e.2 (.inr y)) n t).set x y
    | inl q =>
      simp only [feed, drive, lasting, id]
      refine .ite (.zero _) ?_
      split
      · next l =>
        simp only [Orc.map_bind']
        refine .more (((hf t q).frame (u + w * (n - c q))).bind fun y => .more (ih _ (e.2 (.inl y.1)) _ y.2) ?_) ?_
        · exact Nat.le_of_eq (Nat.add_comm ..)
        · have := Nat.mul_le_mul_left w l
          rw [Nat.mul_sub]; omega
      · exact .coin _ fun y _ => y.elim
theorem driven {Q' A' τ' : Oracle → Type} {p : ∀ O, Q → Q' O} {g : ∀ O, A' O → A} {D : ∀ O, Prog (Q' O) (A' O) α} {u n w : Nat} (hD : Reads p g u D)
    {h' : ∀ O, Q' O → Prop} {c' : ∀ O, Q' O → Nat} (hn : ∀ O, (D O).Budget (c' O) n) (e : ∀ O q, (h' O (p O q) ↔ h q) ∧ c' O (p O q) = c q)
    {ψ : ∀ O, τ' O → τ} {f : Oracle → τ → Q → Prog C B (A × τ)} {f' : ∀ O, τ' O → Q' O → Prog C B (A' O × τ' O)}
    (hf : ∀ O (σ : Type) a t q v, worth (σ := σ) v a (f O (ψ O t) q) = worth (fun y => v (g O y.1, ψ O y.2)) a (f' O t (p O q)))
    {φ : τ → Nat} (hφ : ∀ t q, Rd nil (fun y => φ y.2) (w * c q + φ t) (f · t q)) {t : τ} {t' : ∀ O, τ' O} (ht : ∀ O, t = ψ O (t' O)) :
    Reads (fun _ => id) (fun _ => id) (u + w * n + φ t) fun O => drive (h' O) b o (f' O) (D O) (t' O) := by
  obtain ⟨P, x, y⟩ := hD
  refine (drive_rd (h := h) (b := b) (o := o) hφ x n t).some.imp fun _ z => ⟨z.1, fun O σ r a => (z.2 O _ _ σ id id r a).trans ?_⟩
  refine Eq.trans ?_ (drive_lasts r a _ (hn O) _)
  rw [ht O]
  refine (drive_feed r a O (e O) (hf O σ a) P n _).trans (funext fun s => ?_)
  rw [worth_drive, worth_drive, y]
end Threshold.Moulin.Ora
