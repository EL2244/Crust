import OneOracle.Middle
/-! Further laws for families that read on credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM Quant Quant.Cnt
variable {X Z Q A Q' A' Q'' A'' α β γ τ σ : Type} {R : Reg X Z} {g : Q → Nat} {sm : Prop} {m : α → Nat} {k n j : Nat}

theorem loc_set {l : List Cnt.Key} {c : Cnt.Key} {v : Sb → γ} (h : ∀ sb sb' : Sb, (∀ z ∈ c :: l, sb z = sb' z) → v sb = v sb') (s) (sb sb' : Sb)
    (e : ∀ z ∈ l, sb z = sb' z) : v (setAt sb c s) = v (setAt sb' c s) := h _ _ fun z hz => by
  unfold setAt
  split
  · rfl
  · next a => exact e z ((List.mem_cons.1 hz).resolve_left a)
/-- A value that depends on the listed entries alone, and then the rest. -/
theorem RP.peeks (l : List Cnt.Key) {v : Sb → γ} (h : ∀ sb sb' : Sb, (∀ z ∈ l, sb z = sb' z) → v sb = v sb') {K : Sb → γ → Prog Q A α}
    (hK : ∀ x, RP g sm m k (K · x)) : RP g sm m (k + l.length) fun sb => K sb (v sb) := by
  induction l generalizing v K with
  | nil => rw [show (fun sb => K sb (v sb)) = fun sb => K sb (v sb0) from funext fun sb => congrArg _ (h _ _ fun _ a => nomatch a)]; exact hK _
  | cons c l ih => exact .read c fun s => ih (loc_set h s) (K := fun sb => K (setAt sb c s)) fun x => (hK x).set c s
theorem DP.peeks (l : List Cnt.Key) {v : Sb → γ} (h : ∀ sb sb' : Sb, (∀ z ∈ l, sb z = sb' z) → v sb = v sb') {K : Sb → γ → Dist α}
    (hK : ∀ x, DP m k (K · x)) : DP m (k + l.length) fun sb => K sb (v sb) := by
  induction l generalizing v K with
  | nil => rw [show (fun sb => K sb (v sb)) = fun sb => K sb (v sb0) from funext fun sb => congrArg _ (h _ _ fun _ a => nomatch a)]; exact hK _
  | cons c l ih => exact .read c fun s => ih (loc_set h s) (K := fun sb => K (setAt sb c s)) fun x => (hK x).set c s
theorem DP.map {D : Sb → Dist α} {m' : β → Nat} (h : DP m k D) (f : α → β) (l : ∀ a, m' (f a) ≤ m a) : DP m' k fun sb => (D sb).map f :=
  .eqv (h.then (K := fun _ a => .pure (f a)) fun a => .pure (f a) (l a)) fun _ G => by simp only [E_map, E_bind, E_pure]
theorem DP.zero : DP m k fun _ => (Dist.zero : Dist α) := .const _ fun _ ⟨_, h, _⟩ => nomatch h
theorem DP.prod {J : Type} [DecidableEq J] {f : Sb → J → Dist α} (e : J → α) (l : List J) (h : ∀ a ∈ l, DP none' k (f · a)) :
    DP none' (k * l.length) fun sb => prodF (f sb) e l := by
  induction l with
  | nil => exact .pure _ (Nat.zero_le _)
  | cons a l ih =>
    exact .more (((h a List.mem_cons_self).frame (k * l.length)).then fun x =>
      .more ((ih fun b hb => h b (List.mem_cons_of_mem _ hb)).map _ fun _ => Nat.le_refl _) (by omega)) (by rw [List.length_cons, Nat.mul_succ]; omega)
/-- A run against a fixed step. -/
theorem RP.run {P : Sb → Prog Q A α} (h : RP none' True m k P) (st : Step σ Q A) (s : σ) :
    DP (fun r => m r.1) k fun sb => (P sb).run st s := by
  induction h generalizing s with
  | ret x a => exact .pure _ a
  | ask q _ ih => exact .bind _ fun r _ => ih r.1 r.2
  | coin d _ ih => exact .bind d fun b hb => ih b hb s
  | more _ l ih => exact .more (ih s) l
  | read c _ ih => exact .read c fun x => ih x s
  | same _ e _ ih => exact .eqv (ih s) fun sb G => by rw [Prog.E_run_bind, Prog.E_run_bind]; exact (e sb).1 _ st s _
theorem via_noAsk (f : τ → Q → Prog Q' A' (A × τ)) {P : Prog Q A α} (h : NoAsk P) (t : τ) : NoAsk (P.via f t) := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact h.elim
  | coin d k ih => exact fun b => ih b (h b)
/-- A fixed wrapper. -/
theorem RP.under {P : Sb → Prog Q A α} (h : RP none' True m k P) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    RP none' True (fun r => m r.1) k fun sb => (P sb).via f t := by
  induction h generalizing t with
  | ret x a => exact .ret _ a
  | @ask k q _ _ ih => exact (RP.const (k := k) (f t q)).bind fun r => ih r.1 r.2
  | coin d _ ih => exact .coin d fun b hb => ih b hb t
  | more _ l ih => exact .more (ih t) l
  | read c _ ih => exact .read c fun x => ih x t
  | @same k β D D' K a e _ ih =>
    have := ih t
    simp only [prog_via_bind] at this ⊢
    exact .same a (fun sb => ⟨fun σ st s G => (Prog.E_run_via f st (D sb) t s fun r => G ((r.1, r.2.1), r.2.2)).trans
      (((e sb).1 _ _ _ _).trans (Prog.E_run_via f st (D' sb) t s fun r => G ((r.1, r.2.1), r.2.2)).symm), via_noAsk f (e sb).2 t⟩) this
theorem RP.lift {P : Sb → Prog Bytes Y α} (h : RP none' True m k P) : RP none' True m k fun sb => PF2.liftB (P sb) := by
  let f : Unit → Bytes → PF2.FB2 (Y × Unit) := fun _ x => .ask (.inl x) fun a => match a with | .inl y => .ret (y, ()) | _ => Prog.fail
  have e : ∀ T : Prog Bytes Y α, PF2.liftB T = (T.via f ()).map Prod.fst := fun T => by
    induction T with
    | ret x => rfl
    | ask x k ih =>
      simp only [PF2.liftB, Prog.via, Prog.map, f, Prog.bind]
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases a with
      | inl y => exact ih y
      | inr _ => exact congrArg (Prog.coin _) (funext fun b => b.elim)
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  simp only [e]
  exact (h.under f ()).map _ fun _ => Nat.le_refl _
/-- A fixed program with the budget n, under two wrappers whose steps cost c q and what the potential loses. -/
theorem two_rp {c : Q → Nat} {f : Sb → τ → Q → Prog Q' A' (A × τ)} {f' : Sb → σ → Q' → Prog Q'' A'' (A' × σ)} (Φ : τ → σ → Nat)
    (h : ∀ t s q, RP none' True (fun r => Φ r.1.2 r.2) (Φ t s + c q) fun sb => (f sb t q).via (f' sb) s) {T : Prog Q A α}
    (hb : T.Budget c n) (t s) : RP none' True (fun r => Φ r.1.2 r.2) (Φ t s + n) fun sb => (T.via (f sb) t).via (f' sb) s := by
  induction T generalizing n t s with
  | ret x => exact .ret _ (Nat.le_add_right ..)
  | coin d k ih => exact .coin d fun b x => ih b (hb b x) t s
  | ask q k ih =>
    simp only [Prog.via, prog_via_bind]
    exact .more (((h t s q).frame (n - c q)).bind fun r => ih r.1.1 (hb.2 _) r.1.2 r.2) (by have := hb.1; omega)
theorem ofProg_via (P : Prog Q A α) (K : α → QP R Q A β) (f : τ → Q → Prog Q' A' (A × τ)) (u : τ → Table X Z) (t : τ) :
    ((QP.ofProg P).bind K).via f u t = (QP.ofProg (P.via f t)).bind fun r => (K r.1).via f u r.2 := by
  induction P generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [QP.ofProg, QP.bind, QP.via, Prog.via, ofProg_bind, QP.bind_assoc, ih]
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t)
theorem ofProg_via' (f : τ → Q → Prog Q' A' (A × τ)) (u : τ → Table X Z) (T : Prog Q A α) (t : τ) :
    (QP.ofProg (T.via f t) : QP R Q' A' _) = (QP.ofProg T).via f u t := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.via, QP.ofProg, QP.via, ofProg_bind, ih]
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t)
/-- The last two wrappers; the second one is fixed. -/
theorem last₂ {T : Sb → QP R Q A α} (h : W any False n T) {c : Q → Nat} (hb : ∀ sb, (T sb).Budget c 0 j)
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Z) (Φ : τ → Nat)
    (hf : ∀ t q, RP none' True (fun r => Φ r.2) (Φ t + c q) (f · t q)) {fin : Sb → α × τ → Prog Q' A' β}
    (hfin : ∀ r, RP none' True none' (Φ r.2 + k) (fin · r)) (w : σ → Q' → Prog Q'' A'' (A' × σ)) (o : β × σ → γ) (t : τ) (s : σ) :
    W any True (n + j + Φ t + k) fun sb =>
      ((((T sb).via (f sb) u t).bind fun r => .ofProg (fin sb r)).via w (fun _ => []) s).map o := by
  induction h generalizing j t f fin s with
  | ret x =>
    have e : ∀ P : Prog Q' A' β, ((QP.ofProg P : QP R Q' A' β).via w (fun _ => []) s).map o =
        (QP.ofProg (P.via w s)).bind fun r => .ret (o r) := fun P => by
      rw [ofProg_via' w (fun _ => [])]; rfl
    simp only [QP.via, QP.bind, e]
    exact .more (((hfin (x, t)).under w s).toW (j := 0) fun r => .ret _) (by dsimp only; omega)
  | @ask n q g _ ih =>
    have cq : c q ≤ j := (hb sb0).1
    simp only [QP.via, QP.bind_assoc, ofProg_via, QP.map]
    exact .more (((hf t q).under w s).toW (j := n + (j - c q) + k) fun r =>
      .more (ih r.1.1 trivial (fun sb => (hb sb).2 r.1.1) hf hfin r.1.2 r.2) (by omega)) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x (fun sb => hb sb b x) hf hfin t s
  | meas I _ ih => exact .meas I fun o => ih o (fun sb => hb sb o) hf hfin t s
  | qry v _ ih => exact .qry (v ++ u t ++ []) (ih (fun sb => (hb sb).2) hf hfin t s)
  | more _ h ih => exact .more (ih hb hf hfin t s) (by omega)
  | same a => exact a.elim
  | read c' _ ih =>
    exact .more (.read c' fun x => ih x (fun _ => hb _) (f := fun sb => f (setAt sb c' x)) (fun t q => (hf t q).set c' x)
      (fun r => (hfin r).set c' x) t s) (by omega)
  | call a σ h _ ih => exact .more (.call a σ h (ih (fun sb => hb sb ()) hf hfin t s)) (by omega)
end Threshold.Moulin.OneOracle
