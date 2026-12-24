import Ogive.Proof.Three.RealEval
/-! # The plain vault draws and writes nothing, and the clerk runs on it as on a function -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α γ : Type}
abbrev v₀ : Way := plain 0
theorem tr {U : Ora .three Γ → Prop} (h : U = fun _ => True := by rfl) (pid S g x) : Streams U pid S g x := by subst h; exact ⟨trivial, fun _ => trivial⟩
theorem kt (pid : Hash) : Kitted (Γ := Γ) (fun _ => True) pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
theorem only_if {Z : Type} {V : Z → Type} {U : Z → Prop} {c : Prop} {d : Decidable c} {p q : Prog Z V α} (h : Only U p) (h' : Only U q) :
    Only U (@ite _ c d p q) := by cases d; exacts [h', h]
section
variable (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid d₁ : Hash) (a K : ℕ)
theorem calm_oddly (y : α) : Only NoWrite (oddly β e y) := trivial
theorem calm_commit : Only NoWrite (commit v₀ A β e i P pid a K) := by
  simp only [commit, drawnOf, plain, Bool.false_eq_true, if_false, false_and]
  exact only_bind (calm_sec trivial) fun _ => only_elim trivial fun _ _ => only_bind (only_each fun _ => only_each fun _ =>
    only_ite (fun _ => calm_run (only_drawn (tr rfl ..) (tr rfl ..))) fun _ => trivial) fun _ => trivial
theorem calm_open (cm sum) : Only NoWrite («open» v₀ A β e i P pid a K cm sum) := by
  simp only [«open», complete, plain, Bool.false_eq_true, if_false]
  exact only_ite (fun _ => only_bind (only_map _ (only_each fun _ => calm_sec trivial)) fun _ => only_bind (calm_run (only_H trivial)) fun _ =>
    only_ite (fun _ => only_bind (calm_sec trivial) fun _ => only_ite (fun _ => only_map _ (only_bind (calm_sec trivial) fun _ => trivial)) fun _ => trivial)
      fun _ => trivial) fun _ => trivial
theorem calm_take (o sd) : Only NoWrite (take β e i P pid a K o sd) := by
  simp only [take]
  refine only_bind (only_each fun _ => calm_open' (only_H trivial)) fun x => ?_
  generalize sums _ _ _ _ = y
  cases y
  · trivial
  · rw [Option.elim_some]; split_ifs <;> trivial
theorem calm_list (s t pk r places) : Only NoWrite (list v₀ A β e i P s t pk r places) := by
  simp only [list, plain, Bool.false_eq_true, if_false]
  have h (d) : Only NoWrite (run (own P.p fun g => halfOf r.pid P.S d g P.p)) := calm_run (only_own fun _ _ => only_halfOf (tr rfl ..))
  exact only_bind (calm_open' (only_naming (fun _ => trivial) fun _ _ => trivial)) fun _ => only_ite (fun _ => only_ite
    (fun _ => only_bind (calm_sec trivial) fun _ => only_map _ (h _)) fun _ => only_map _ (h _)) fun _ => trivial
theorem calm_coin (c) : Only NoWrite (coin β e i P pid d₁ c) :=
  only_ite (fun _ => only_map _ (calm_run (only_own fun _ _ => only_halves fun _ => tr rfl ..))) fun _ =>
    only_bind (calm_sec trivial) fun _ => only_ite (fun _ => trivial) fun _ => trivial
theorem calm_shows (l value) : Only NoWrite (shows β e i P d₁ l value) :=
  only_ite (fun _ => trivial) fun _ => only_bind (calm_sec trivial) fun _ => only_ite (fun _ => trivial) fun _ => trivial
variable (r : Γ.Party → Pair) (x₀ : Option Pair)
theorem calm_byDigest (rq c d₂ places noted) : Only NoWrite (scoreByDigest v₀ A β e i P pid r x₀ d₁ rq c d₂ places noted) := by
  simp only [scoreByDigest, plain, Bool.false_eq_true, if_false]
  refine only_bind ?_ fun _ => only_bind (calm_run (only_H trivial)) fun _ => only_ite (fun _ => only_bind (calm_run (only_own fun _ _ =>
    only_realO (fun _ _ => trivial) fun _ _ => ⟨tr rfl .., tr rfl ..⟩)) fun _ => only_bind (calm_run (only_bind (only_pieces (kt _)) fun _ =>
      only_bind (only_own fun _ _ => only_stream (tr rfl ..)) fun _ => trivial)) fun _ => trivial) fun _ => trivial
  split
  · exact calm_run (only_bind (only_toldOf (kt _)) fun _ => only_bind (only_H trivial) fun _ => trivial)
  · trivial
theorem calm_score (t l rq) : Only NoWrite (score v₀ A β e i P r x₀ t d₁ l rq) := by
  simp only [score, show v₀.named = false from rfl, Bool.false_eq_true, if_false]
  exact only_bind (calm_run (only_begin fun _ => trivial)) fun _ => only_bind (calm_run (only_H trivial)) fun _ =>
    only_bind (calm_open' (only_picks (fun _ => trivial) fun _ => trivial)) fun _ => only_bind (calm_byDigest ..) fun _ => only_elim trivial fun _ _ =>
      only_bind (calm_run (only_veils fun _ _ => tr rfl ..)) fun _ => only_bind (calm_run (only_veils fun _ _ => tr rfl ..)) fun _ => trivial
theorem calm_halves (x c lb) : Only NoWrite (realHalves A P pid r x₀ x c lb) :=
  only_bind (calm_run (only_each fun _ => only_map _ (only_nonce (tr rfl ..)))) fun _ => only_ite
    (fun _ => only_bind (calm_run (only_bind (only_F trivial) fun _ => only_H trivial)) fun _ => trivial) fun _ => only_bind (calm_sec trivial) fun _ => trivial
theorem calm_label (x c pb lb noted last) : Only NoWrite (onLabel v₀ A β i P pid r x₀ d₁ x c pb lb noted last) := by
  simp only [onLabel, plain, Bool.false_eq_true, if_false]
  exact only_bind (calm_run (only_covered (fun _ => trivial) fun _ => tr rfl ..)) fun _ => only_ite
    (fun _ => only_bind (calm_halves ..) fun _ => only_bind (calm_sec trivial) fun _ => only_bind (calm_open' (only_H trivial)) fun _ => trivial)
    fun _ => only_bind (calm_halves ..) fun _ => only_bind (calm_sec trivial) fun _ => trivial
theorem calm_release (l n told) : Only NoWrite (release v₀ A β e i P r x₀ d₁ l n told) := by
  simp only [release, releaseByDigest, show v₀.named = false from rfl, Bool.false_eq_true, if_false]
  exact only_bind (calm_run (only_H trivial)) fun _ => only_elim trivial fun _ _ => only_bind (calm_run (only_toldOf (kt _))) fun _ =>
    only_bind (calm_run (only_bind (only_H trivial) fun _ => only_H trivial)) fun _ => only_ite (fun _ => only_map _ (calm_label ..)) fun _ => trivial
end
variable (a : Rho × Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ)
theorem calm_step (x : Op Γ) : Only NoWrite (step v₀ a x₀ x β e) := by
  cases x with
  | ora z => exact only_map _ (calm_open' (only_answer trivial))
  | deal => trivial
  | toss => exact only_map _ (calm_sec trivial)
  | commit => exact only_elim trivial fun _ _ => calm_commit ..
  | «open» => exact only_elim trivial fun _ _ => calm_open ..
  | take => simp only [step]; split; exacts [calm_take .., trivial]
  | name => exact only_map _ (only_elim trivial fun _ _ => calm_open' (only_naming (fun _ => trivial) fun _ _ => trivial))
  | list => simp only [step]; split; exacts [calm_list .., trivial]
  | coin => exact only_elim trivial fun _ _ => calm_coin ..
  | score => simp only [step]; split; exacts [calm_score .., trivial]
  | release => simp only [step]; split; exacts [calm_release .., trivial]
  | shows => exact only_elim trivial fun _ _ => calm_shows ..
theorem calm_answer (x : Op Γ) : Only NoWrite (answer v₀ a x₀ x β e) :=
  only_ite (fun _ => trivial) fun _ => only_ite (fun _ => calm_step ..) fun _ => trivial
theorem calm_verdict (o : Forgery) : Only NoWrite (verdict v₀ a x₀ o β e) :=
  only_ite (fun _ => trivial) fun _ => only_ite (fun _ => trivial) fun _ => only_elim trivial fun _ _ =>
    calm_open' (only_bind (only_accepts (fun _ => trivial) ..) fun _ => only_bind (only_digest (fun _ => trivial) ..) fun _ => trivial)

/-! ## A program on a host that is a function -/
section
variable {Q τ σ : Type} {R : Q → Type} (h : (x : Q) → τ → R x × τ)
def onHost : Prog Q R α → τ → α × τ
  | .ret a, t => (a, t) | .draw p k, t => onHost (k p.support_nonempty.some) t | .ask x k, t => onHost (k (h x t).1) (h x t).2
variable (t : τ)
@[simp] theorem on_pure (y : α) : onHost h (pure y) t = (y, t) := rfl
@[simp] theorem on_call (x : Q) : onHost (α := no_index (R x)) h (call x) t = h x t := rfl
@[simp] theorem on_bind (p : Prog Q R α) (f : α → Prog Q R γ) : onHost h (p >>= f) t = onHost h (f (onHost h p t).1) (onHost h p t).2 := by
  show onHost h (p.bind f) t = _
  induction p generalizing t with
  | ret => rfl
  | draw _ _ ih | ask _ _ ih => exact ih ..
@[simp] theorem on_map (f : α → γ) (p : Prog Q R α) : onHost h (f <$> p) t = (f (onHost h p t).1, (onHost h p t).2) := on_bind h t p _
@[simp] theorem on_orElse (s : σ) (x : OptionT (Prog Q R) (α × σ)) :
    onHost h (orElse s x) t = ((onHost h x.run t).1.elim (none, s) fun r => (some r.1, r.2), (onHost h x.run t).2) := on_map ..
@[simp] theorem on_optionBind (p : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) γ) :
    onHost h (p >>= f).run t = (onHost h p.run t).1.elim (none, (onHost h p.run t).2) fun y => onHost h (f y).run (onHost h p.run t).2 := by
  refine (on_bind h t p.run _).trans ?_
  cases (onHost h p.run t).1 <;> rfl
@[simp] theorem on_need (o : Option α) : onHost h (need o : OptionT (Prog Q R) α).run t = (o, t) := rfl
@[simp] theorem on_test (p : Prop) : onHost h (test p : OptionT (Prog Q R) Unit).run t = (if p then some () else none, t) := rfl
@[simp] theorem on_mk (p : Prog Q R (Option α)) : onHost h (OptionT.mk p).run t = onHost h p t := rfl
@[simp] theorem on_lift (p : Prog Q R α) : onHost h (OptionT.lift p).run t = (some (onHost h p t).1, (onHost h p t).2) := on_bind h t p _
@[simp] theorem on_optionPure (y : α) : onHost h (pure y : OptionT (Prog Q R) α).run t = (some y, t) := rfl
@[simp] theorem on_fail : onHost h (failure : OptionT (Prog Q R) α).run t = (none, t) := rfl
end
/-- The plain vault on the table g. -/
def vaultOn (g : Table Γ) (x : Op Γ) (t : Books Γ × Extra Γ) : x.Reply × Books Γ × Extra Γ := eval (plainAns g) (answer v₀ a x₀ x t.1 t.2)
theorem fixed_clerk (g : Table Γ) {p : Clerk.Code Γ α} (h : NoDraw p) : fixed g (p.serve (host v₀) (a, x₀, β, e, W0)) =
    .pure ((onHost (vaultOn a x₀ g) p (β, e)).1, a, x₀, (onHost (vaultOn a x₀ g) p (β, e)).2.1, (onHost (vaultOn a x₀ g) p (β, e)).2.2, W0) := by
  induction p generalizing β e with
  | ret => rfl
  | draw => exact h.elim
  | ask x k ih =>
    show fixed g (host v₀ x _ >>= fun r => (k r.1).serve _ r.2) = _
    rw [fixed_bind, host, fixed_map, show v₀.mode = .plain from rfl, fixed_calm g a.2 (calm_answer ..), PMF.pure_map, PMF.pure_bind]
    exact ih _ _ _ (h _)
theorem vault_fine (g : Table Γ) (x : Op Γ) (h : e.Fine) : vaultOn a x₀ g x (β, e) = eval (plainAns g) (step v₀ a x₀ x β e) := by
  rw [vaultOn, answer, if_neg (not_or.2 h), if_pos]
  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
theorem vault_odd (g : Table Γ) (x : Op Γ) (h : e.odd) : vaultOn a x₀ g x (β, e) = (junk x, β, e) := by rw [vaultOn, answer, if_pos (.inl h)]; rfl
end Ogive.Three.Proof.RealStep
