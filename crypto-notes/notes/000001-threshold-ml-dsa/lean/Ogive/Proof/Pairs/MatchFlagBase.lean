import Ogive.Proof.Pairs.MatchPlan
import Ogive.Proof.Pairs.BaseRealB
/-! # Parts of Flags and Call at a party of B, on both sides -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β γ ι : Type}

/-! ## Steps that may refuse, as programs -/
section
variable {M : Type → Type 1} [Monad M] [LawfulMonad M]
omit [LawfulMonad M] in
theorem run_step (x : OptionT M α) (f : α → OptionT M β) : (x >>= f).run = x.run >>= fun o => o.elim (pure none) fun a => (f a).run := by
  show OptionT.bind x f = _
  unfold OptionT.bind OptionT.mk OptionT.run
  congr 1; funext o; cases o <;> rfl
theorem run_need (o : Option α) (f : α → OptionT M β) : (need o >>= f).run = o.elim (pure none) fun a => (f a).run := by
  rw [run_step]; exact pure_bind ..
theorem test_pos {p : Prop} (h : p) (f : Unit → OptionT M β) : (test p >>= f).run = (f ()).run := by rw [test, run_need, if_pos h]; rfl
theorem test_neg {p : Prop} (h : ¬ p) (f : Unit → OptionT M β) : (test p >>= f).run = pure none := by rw [test, run_need, if_neg h]; rfl
theorem run_lift (x : M α) (f : α → OptionT M β) : (OptionT.lift x >>= f).run = x >>= fun a => (f a).run := by
  rw [run_step]; exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => pure_bind ..)
omit [LawfulMonad M] in
theorem run_last (x : M α) : (OptionT.lift x).run = x >>= fun a => pure (some a) := rfl
end

/-! ## Code whose calls neither write, draw, sum nor place -/
def Mute (x : Code slots Γ α) : Prop := ∀ t, Only (fun y => Soft y ∧ Idle y) (x t)
namespace Mute
variable {x y : Code slots Γ α}
theorem pure (a : α) : Mute (Pure.pure a : Code slots Γ α) := fun _ => trivial
theorem bind {f : α → Code slots Γ β} (h : Mute x) (h' : ∀ a, Mute (f a)) : Mute (x >>= f) := fun t => (h t).bind fun r => h' r.1 r.2
theorem map (j : α → β) (h : Mute x) : Mute (j <$> x) := fun t => (h t).bind fun _ => trivial
theorem op (z : Op slots Γ) (h : Soft z ∧ Idle z := by exact ⟨trivial, trivial⟩) : Mute (Sym.op z) := fun _ => ⟨h, fun _ => trivial⟩
theorem mark (e : Event slots Γ) (h : Idle (.mark e) := by trivial) : Mute (Sym.mark e) := op _ ⟨trivial, h⟩
theorem check (p : Prop) : Mute (Sym.check p : Code slots Γ _) := op _
theorem ite {p : Prop} [Decidable p] (h : Mute x) (h' : Mute y) : Mute (if p then x else y) := by split_ifs <;> assumption
theorem elim {o : Option β} {f : β → Code slots Γ α} (h : Mute x) (h' : ∀ b, Mute (f b)) : Mute (o.elim x f) := by cases o; exacts [h, h' _]
theorem forM {l : List ι} {f : ι → Code slots Γ Unit} (h : ∀ i, Mute (f i)) : Mute (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem look (z : Ora slots Γ) : Mute (Sym.look z) := by
  rcases z with y | z
  exacts [op _, (op _).bind fun _ _ => trivial]
theorem run (p : Pairs.Code slots Γ α) : Mute (Sym.run p) := fun t => by
  induction p generalizing t with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b t
  | ask z k ih => exact (look z t).bind fun r => ih r.1 r.2
theorem step {x : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) β} (h : Mute x.run) (h' : ∀ a, Mute (f a).run) : Mute (x >>= f).run := by
  rw [run_step]; exact h.bind fun _ => (pure _).elim h'
theorem lift (h : Mute x) : Mute (OptionT.lift x).run := h.bind fun _ => pure _
variable (A : Mat) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ)
theorem seated (i : Γ.Party) : Mute (seated i pid S p) := (check _).bind fun _ => mark _
theorem via (u) : Mute (via pid S p x u) := ite (run _) ((op _).bind fun _ => ite ((mark _).bind fun _ => op _) (op _))
theorem pairOf (u) : Mute (pairOf pid S u) := (op _).bind fun _ => (op _).bind fun _ => pure _
theorem pieceOf (d) : Mute (pieceOf pid S d) := (op _).bind fun _ => (op _).bind fun _ => (pairOf _ _ _).bind fun _ => pure _
theorem response (y c) : Mute (response S y c) := (mark _).bind fun _ => (mark _).bind fun _ => op _
theorem passed (c y full) : Mute (passed A rest pid S p x c y full) :=
  .bind (.map _ (run _)) fun _ => (mark _).bind fun _ => (mark _).bind fun _ =>
    .ite ((pairOf _ _ _).bind fun _ => (run _).bind fun _ => (run _).bind fun _ => pure _)
      (.ite ((op _).bind fun _ => (pairOf _ _ _).bind fun _ => (run _).bind fun _ => pure _)
        ((pure _).bind fun _ => (pairOf _ _ _).bind fun _ => (run _).bind fun _ => pure _))
theorem alive (live l m r) : Mute (alive A rest pid S p x w live l m r) := by
  induction l generalizing m r with
  | nil => exact pure _
  | cons y l ih =>
    refine (check _).bind fun _ => (run _).bind fun _ => (via _ _ _ _ _).bind fun _ => ?_
    refine .ite ((response _ _ _).bind fun _ => ?_) ((pure _).bind fun _ => ?_) <;>
      exact .ite ((passed _ _ _ _ _ _ _ _ _).bind fun _ => ih _ _) (.bind (.map _ (run _)) fun _ => ih _ _)
theorem enterB (d₁ node c coin) : Mute (enterB pid S p x d₁ node c coin).run := by
  unfold Sym.enterB; split
  · exact .step (.lift (pieceOf _ _ _)) fun _ => .step (pure _) fun _ => .lift <| (run _).bind fun _ => (run _).bind fun _ =>
      (mark _).bind fun _ => (mark _).bind fun _ => (op _).bind fun _ => (via _ _ _ _ _).bind fun _ =>
      .ite ((op _).bind fun _ => (op _).bind fun _ => (pairOf _ _ _).bind fun _ => (run _).bind fun _ => pure _) (pure _)
  · exact pure _
  · exact pure _
end Mute
theorem quiet_of {p : Below slots Γ α} (n : NoDraw p) (o : Only (fun y => Soft y ∧ Idle y) p) : Quiet p := by
  induction p with
  | ret a => trivial
  | draw => exact n
  | ask x k ih => exact ⟨o.1.1, fun r => ih r (n r) (o.2 r)⟩

/-! ## One side at a time -/
variable {A : Mat} {s : Pair} {c : Cells slots Γ} {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
theorem Low.onLeft (h : Low s c t ℓ T t' κ) {x : Code slots Γ γ} {f : γ → Code slots Γ α} {q : Named.Below slots Γ β} {P}
    (g : Grows (said A s c T) (shown c T) NoCommit x) (m : Mute x)
    (k : ∀ t₂, Sound (asked (said A s c T) (x t) ++ ℓ) → Low s c t₂ (asked (said A s c T) (x t) ++ ℓ) T t' κ →
      Le A s c (f (eval (said A s c T) (x t)).1 t₂) (asked (said A s c T) (x t) ++ ℓ, T) q κ P) : Le A s c ((x >>= f) t) (ℓ, T) q κ P :=
  Le.left (p₁ := x t) (quiet_of (g.1 t) (m t)) fun n => k _ n (h.grows A g fun y a => ((m t).asked _ y a).2)
theorem Low.onRight (h : Low s c t ℓ T t' κ) {y : Pairs.Code slots Γ γ} {j : γ → Named.Code slots Γ β} {p : Below slots Γ α} {P} (n : NoDraw y)
    (o : Only NoCommit y) (k : ∀ t₂ u, Low s c t ℓ T t₂ (κ.1, u) → Le A s c p (ℓ, T) (j (eval (shown c T) y) t₂) (κ.1, u) P) :
    Le A s c p (ℓ, T) ((Named.run y >>= j) t') κ P := by
  obtain ⟨t₂, u, e, h'⟩ := h.right A o
  refine Le.right (q₁ := Named.run y t') (Firm.run n t') ?_
  rw [e]; exact k t₂ u h'
theorem Le.still {y : Named.Code slots Γ γ} {j : γ → Named.Code slots Γ β} {p : Below slots Γ α} {P l b} (n : Firm y) (e : evR A s c (y t') κ = ((b, t'), κ))
    (k : Le A s c p l (j b t') κ P) : Le A s c p l ((y >>= j) t') κ P := by
  refine Le.right (q₁ := y t') (n t') ?_
  rw [e]; exact k

/-! ## What the core releases -/
def relOf (κ : Core.State (model slots Γ)) (number : Hash × ℕ → Option ℕ) (x : Attempt) : Vec 5 ℤ :=
  (match κ.attempts[(number (x.pid, x.j)).getD 0]? with | some (_, _, .passed z) => some z | _ => none).getD 0
theorem evR_released (x : Attempt) : evR A s c (Named.released x t') κ = ((relOf κ.1 t'.number x, t'), κ) := rfl
theorem firm_released (x : Attempt) : Firm (Named.released (slots := slots) (Γ := Γ) x) := Firm.get.bind fun _ => .map _ (.low _)
theorem evR_each {n : ℕ} {f : Fin n → Named.Code slots Γ α} {v : Fin n → α} (h : ∀ i, evR A s c (f i t') κ = ((v i, t'), κ)) :
    evR A s c (each n f t') κ = ((v, t'), κ) := by
  induction n with
  | zero => exact congrArg (fun v => ((v, t'), κ)) (funext fun i => i.elim0)
  | succ n ih => simp only [each, evR_codeBind, h 0, ih fun i => h i.succ, evR_pure]; exact congrArg (fun v => ((v, t'), κ)) (Fin.cons_self_tail v)
theorem Low.released (h : Low s c t ℓ T t' κ) (n : Sound ℓ) {x : Attempt} {S e} (a : .mark (.seat x.pid S) ∈ ℓ) (b : .mark (.frees x.pid x.j e) ∈ ℓ) :
    relOf κ.1 t'.number x = said A s c T (.look (.resp x.pid S x.j e)) := by
  obtain ⟨w, mu, m⟩ := n.placed_of_frees b
  obtain ⟨S', k, a', f, u, -, v⟩ := h.staged _ _ _ (n.summed_of_placed m)
  cases n.seat_unique a a'
  simp only [relOf, h.number, u, Option.getD_some, v _ _ _ m, said, viewOf, eval_map, nonceOf, eval_bind, cell, eval_call, f, Bool.false_eq_true, if_false]

/-! ## The live places -/
section
variable (ans : Answers slots Γ) (A : Mat) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ) (live : List Bool)
theorem alive_marks (l m r) (t : Shade slots Γ) (ok : ∀ q, .check q ∈ asked ans (alive A rest pid S p x w live l m r t) → q) {y} (i : y ∈ l) :
    y.1 < 64 ∧ (live.getD y.1 false → .mark (.seat y.2.1.pid S) ∈ asked ans (alive A rest pid S p x w live l m r t) ∧
      .mark (.frees y.2.1.pid y.2.1.j y.2.2.c) ∈ asked ans (alive A rest pid S p x w live l m r t)) := by
  induction l generalizing m r t with
  | nil => cases i
  | cons z l ih =>
    rcases List.mem_cons.1 i with rfl | i
    · refine ⟨(ok (r.node = none ∧ y.1 < 64) (by simp only [alive, asked_codeBind, asked_check, List.mem_append, List.mem_singleton, or_true])).2, fun b => ?_⟩
      simp only [alive, b, if_true, asked_codeBind, response, asked_mark, List.mem_append, List.mem_singleton, or_true, true_or, and_self]
    · rw [alive] at ok ⊢
      cases b : live.getD z.1 false <;>
        simp only [b, Bool.false_eq_true, if_false, if_true, asked_codeBind, List.mem_append] at ok ⊢ <;>
        exact (ih _ _ _ (fun q m => ok q (.inl (.inl (.inl (.inl (.inl m)))))) i).imp_right fun k b =>
          ⟨.inl (.inl (.inl (.inl (.inl (k b).1)))), .inl (.inl (.inl (.inl (.inl (k b).2))))⟩
theorem alive_sym (l m) (r : Run) (t : Shade slots Γ) (h : ∀ n e, r.sym n ≠ some (.inr e)) :
    ∀ n e, (eval ans (alive A rest pid S p x w live l m r t)).1.sym n ≠ some (.inr e) := by
  induction l generalizing m r t with
  | nil => exact h
  | cons z l ih =>
    have k (o : Option Key) (v : Hash) n e : update r.sym z.1 (if o.isSome then none else some (.inl v)) n ≠ some (.inr e) := by
      rw [update_apply]; split_ifs; exacts [nofun, nofun, h n e]
    rw [alive]
    cases b : live.getD z.1 false <;> simp only [Bool.false_eq_true, if_false, if_true, eval_codeBind] <;> exact ih _ _ _ (k _ _)
end
theorem mem_picks {G : Table slots Γ} {Y : Type} {tv d₁} {l : Listed Y} {coin : Fin 2 → Key} {start n} {y : Place}
    (m : y ∈ eval G (picks (f := .pairs slots) A tv d₁ l coin start n)) : l.places[y.1]? = some y.2.1 := by
  rw [eval_picks] at m
  obtain ⟨k, -, e₁⟩ := List.mem_filterMap.1 m
  obtain ⟨z, e₂, e₃⟩ := Option.map_eq_some_iff.1 e₁
  rw [eval_pick] at e₂
  obtain ⟨x, a, e₄⟩ := Option.bind_eq_some_iff.1 e₂
  obtain ⟨u, -, e₅⟩ := Option.bind_eq_some_iff.1 e₄
  obtain ⟨v, -, e₆⟩ := Option.map_eq_some_iff.1 e₅
  rw [← e₃, ← e₆]; exact a
end Ogive.Pairs.Sym.Fit
