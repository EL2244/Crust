import Ogive.Proof.Pairs.MatchFlagBase
/-! # Call at a party of B, on both sides -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} (A : Mat) (s : Pair) (c : Cells slots Γ) (i : Γ.Party) (κ₀ : Core.State (model slots Γ))
/-- The ends of a step that may refuse, and of a step on a keeper. -/
def EndsOpt (r : Option (α × Keeper slots Γ) × Shade slots Γ) (l : Trace slots Γ × Written slots Γ) (r' : Option (α × Named.Keeper slots Γ) × Shade slots Γ)
    (κ : Named.Deep slots Γ) : Prop := r'.1 = r.1.map (onKeeper (After.read (held A s c))) ∧ (∀ y, r.1 = some y → Tidy i y.2) ∧ κ.1 = κ₀ ∧ Low s c r.2 l.1 l.2 r'.2 κ
def Ends (r : (α × Keeper slots Γ) × Shade slots Γ) (l : Trace slots Γ × Written slots Γ) (r' : (α × Named.Keeper slots Γ) × Shade slots Γ)
    (κ : Named.Deep slots Γ) : Prop := r'.1 = onKeeper (After.read (held A s c)) r.1 ∧ Tidy i r.1.2 ∧ κ.1 = κ₀ ∧ Low s c r.2 l.1 l.2 r'.2 κ
variable {A s c i κ₀} {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ} {k : Keeper slots Γ}
theorem Le.shut {x : OptionT (Code slots Γ) (α × Keeper slots Γ)} {y : OptionT (Named.Code slots Γ) (α × Named.Keeper slots Γ)} {l} (tidy : Tidy i k) (d)
    (h : Le A s c (x.run t) l (y.run t') κ (EndsOpt A s c i κ₀)) :
    Le A s c (orElse (k.setList d none) x t) l (orElse ((k.map (After.read (held A s c))).setList d none) y t') κ (Ends A s c i κ₀) := by
  refine Le.map (p := x.run t) (q := y.run t') (h.mono ?_)
  rintro ⟨_ | a, u⟩ l ⟨_, u'⟩ κ - ⟨rfl, b, e⟩
  exacts [⟨congrArg (Prod.mk _) (Keeper.map_shut _ k d).symm, tidy.shut d, e⟩, ⟨rfl, b a rfl, e⟩]
theorem Low.refused (h : Low s c t ℓ T t' κ) : Le A s c ((pure none : Code slots Γ (Option (α × Keeper slots Γ))) t) (ℓ, T)
    ((pure none : Named.Code slots Γ (Option (α × Named.Keeper slots Γ))) t') κ (EndsOpt A s c i κ.1) := Le.pure fun _ => ⟨rfl, nofun, rfl, h⟩
/-- A test that must fail is a refusal. -/
theorem Low.refuse (h : Low s c t ℓ T t' κ) (e : Test slots Γ) {γ : Type} {f : γ → OptionT (Code slots Γ) (α × Keeper slots Γ)} {q : Named.Below slots Γ _}
    (k : ¬ e.Holds (late A s c) → q = (pure none : Named.Code slots Γ (Option (α × Named.Keeper slots Γ))) t') :
    Le A s c ((Sym.refuse e >>= f).run t) (ℓ, T) q κ (EndsOpt A s c i κ.1) := by
  have r : (Sym.refuse e >>= f).run = (op (.test e) >>= fun b => check (b = false)) >>= fun _ => pure none := by
    rw [run_step, Sym.refuse, run_lift, LawfulMonad.bind_assoc]; exact bind_congr fun _ => pure_bind ..
  rw [r]
  refine h.onLeft (Grows.bind .op fun _ => .check _) ((Mute.op _).bind fun _ => .check _) fun t₂ n h₂ => ?_
  rw [k fun m => by
    have := n.check (p := said A s c T (.test e) = false) (by simp only [asked_codeBind, asked_check, eval_op, List.cons_append, List.mem_cons, true_or])
    simp only [said, decide_eq_false_iff_not] at this; exact this m]
  exact h₂.refused
theorem at_le {a : Rho × Mat} {σ : State slots Γ} {φ : Front.State slots Γ} (top : Upper a.2 s c σ φ κ.1.key) {rest} (key : σ.key = some rest)
    {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {step' : Named.Keeper slots Γ → Named.Code slots Γ (α × Named.Keeper slots Γ)} {l}
    (h : Le a.2 s c (step (σ.keepers i) t) l (step' ((σ.keepers i).map (After.read (held a.2 s c))) t') κ (Ends a.2 s c i κ.1)) :
    Le a.2 s c ((fun y => (y.1.1, y.1.2, y.2)) <$> σ.at i step t) l ((fun y => (y.1.1, y.1.2, y.2)) <$> Named.stepAt φ i step' t') κ
      fun (r : α × All slots Γ) l (r' : α × Named.All slots Γ) κ => r.1 = r'.1 ∧ (Lost r.2.1 ∨ Rel a.2 s c r.2 l r'.2 κ) := by
  refine Le.map (Le.map (p := step (σ.keepers i) t) (q := step' (φ.keepers i) t') ?_)
  rw [show φ.keepers i = _ from congrFun top.keepers i]
  refine h.mono ?_
  rintro ⟨⟨x, k⟩, u⟩ l ⟨_, u'⟩ κ' - ⟨rfl, b, e, w⟩
  exact ⟨rfl, .inr ⟨e ▸ top.at a.2 i b fun m => (Option.some_ne_none _ (key.symm.trans m)).elim, w⟩⟩
theorem call_le (h : Low s c t ℓ T t' κ) (tidy : Tidy i k) (d₁ n value) : Le A s c (callB k d₁ n value t) (ℓ, T)
    (Named.call (k.map (After.read (held A s c))) d₁ n value t') κ (Ends A s c i κ.1) := by
  refine Le.shut tidy d₁ ?_
  simp only [run_need, Keeper.map_lists, Keeper.map_pools]
  rcases e : k.lists d₁ with _ | l
  · exact h.refused
  obtain ⟨-, pid, seat, sym, -⟩ := tidy.2 d₁ l e
  simp only [Option.map_some, Option.elim_some]
  rcases e' : k.pools l.pid with _ | P
  · exact h.refused
  simp only [Option.elim_some, After.read_eq]
  rcases l.more.chain with _ | ch
  · exact h.refused
  simp only [Option.elim_some, Option.map_some, Option.bind_some, readChain]
  rcases (ch.kept n <|> l.more.gone n) with _ | y
  · exact h.refused
  simp only [Option.elim_some, Option.map_some]
  by_cases b : y.sent ∧ y.flag
  swap
  · rw [test_neg b, test_neg fun m => b ⟨m.1, m.2.2⟩]; exact h.refused
  rw [test_pos b]
  rcases e'' : l.more.sym n with _ | z
  · simp only [Option.elim_none]
    by_cases m : value = y.shown
    swap
    · rw [test_neg m, test_neg fun x => m x.2.1]; exact h.refused
    rw [test_pos m, test_pos (And.intro b.1 (And.intro m b.2)), run_lift, run_lift]
    refine h.onLeft (Reach.response ..) (.response _ _ _) fun t₂ n h₂ => Le.still (firm_released _) (evR_released _) (Le.pure fun _ => ⟨?_, ?_, rfl, h₂⟩)
    · rw [h₂.released (A := A) n (S := P.S) (e := y.pick.c) (by simp [response]) (by simp [response])]
      simp only [response, eval_codeBind, eval_op, Option.map_some, onKeeper, Keeper.map_release, Keeper.map_shut]
    · rintro _ ⟨⟩; exact (tidy.shut _).release _
  · simp only [Option.elim_some]
    refine h.refuse _ fun m => ?_
    obtain ⟨x, rfl⟩ : ∃ x, z = .inl x := by cases z; exacts [⟨_, rfl⟩, (sym n _ e'').elim]
    rw [test_neg fun x => m (x.2.1.trans (by rw [pid, ← seat P e']; exact (late_held A s c rfl).symm))]
theorem holdsCall : HoldsCall := by
  rintro slots Γ a s c (_ | m) ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ b ⟨top, low⟩
  · exact b.elim
  cases m with
  | call i d₁ n value =>
    simp only [reply, Named.reply, answer, Named.answer]
    rcases e : σ.key with _ | rest
    · rw [top.key, e]; exact Le.pure fun _ => ⟨rfl, .inr ⟨top, low⟩⟩
    · rw [top.key, e]
      simp only [Option.map_some, Option.elim_some, if_pos (show InB i from b)]
      exact at_le (σ := σ) (φ := φ) (i := i) top e (call_le low (top.tidy i) d₁ n value)
  | _ => exact b.elim
end Ogive.Pairs.Sym.Fit
