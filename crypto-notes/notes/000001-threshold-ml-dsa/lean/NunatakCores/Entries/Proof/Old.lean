import NunatakCores.Entries.Statement
import NunatakCores.Entries.Proof.Touch
import NunatakCores.Proof.Reader.Top
/-! # The acts that stay as they are -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type}

/-- The book without the fields that these acts neither read nor write. -/
def plain (B : Book p Γ) : Book p Γ := { B with entered := fun _ => none, tries := 0, shown := ∅ }
set_option maxRecDepth 8000 in
theorem step_plain {x : Call p Γ} (h : Stays x) (B : Book p Γ) :
    Book.step Q x (plain B) = (fun o => (o.1, plain o.2)) <$> Book.step Q x B := by
  have ite {β γ : Type} {c : Prop} {d d' : Decidable c} {f : β → γ} {a b : Adversary p γ} {a' b' : Adversary p β} (x : a = f <$> a')
      (y : b = f <$> b') : @ite _ c d a b = f <$> @ite _ c d' a' b' := by
    by_cases e : c <;> simp only [e, if_true, if_false, x, y]
  have ask {β γ : Type} {y : Ask p} {f : y.Reply → β} {f' : y.Reply → γ} {k : γ → β} (e : f none = k (f' none))
      (e' : ∀ o, f (some o) = k (f' (some o))) : f <$> vault y = k <$> f' <$> vault y :=
    congrArg (Prog.ask (R := Two (fun _ => Out) Ask.Reply) (.inr y)) (funext fun o => congrArg Prog.ret (by cases o; exacts [e, e' _]))
  cases x with
  | key | propose | restart => rfl
  | drop j y =>
    simp only [Book.step, show (plain B).kept = B.kept from rfl]
    split <;> rfl
  | act n x =>
    simp only [Book.step, show (plain B).key = B.key from rfl, show (plain B).requests = B.requests from rfl]
    split
    · cases x with
      | nonce | enter | round | showNonce | showBlock | showAttempt => exact h.elim
      | close => rfl
      | join | fail | pass | spoil => exact ite rfl rfl
      | block => exact ite (ask rfl fun _ => rfl) rfl
      | hear => simp only [Book.act, show (plain B).phase = B.phase from rfl]; split <;> rfl
      | tell =>
        simp only [Book.act, show (plain B).phase = B.phase from rfl]; split
        · refine ite (congrArg Prog.ret (congrArg (Prod.mk _) ?_)) rfl
          dsimp only; split_ifs <;> rfl
        · rfl
      | top =>
        simp only [Book.act, show (plain B).phase = B.phase from rfl, show (plain B).rounds = B.rounds from rfl]; split
        exacts [ite (ask rfl fun _ => rfl) rfl, rfl]
      | openBlock | openNonce =>
        simp only [Book.act, show (plain B).phase = B.phase from rfl]; split
        exacts [ite (ite (ask rfl fun _ => rfl) rfl) rfl, rfl]
      | finish =>
        simp only [Book.act, show (plain B).phase = B.phase from rfl]; split
        exacts [ite (ite (ite (ask rfl fun _ => rfl) rfl) rfl) rfl, rfl]
    · rfl

/-- The attempt whose dither a call may read. -/
def topName : Call p Γ → Book p Γ → Option Name
  | .act n (.top i ..), B => if B.rounds (n, i) = none then none else some (n, i)
  | _, _ => none
/-- The calls that these acts make, but for the release. -/
def Fit (a₀ : Option Name) : Bytes ⊕ Ask p → Prop
  | .inr (.settle a ..) => some a = a₀
  | .inl _ | .inr .key | .inr (.block ..) | .inr (.low ..) | .inr (.resp ..) => True
  | _ => False
def Finishes : Call p Γ → Prop | .act _ (.finish ..) => True | _ => False
theorem only_step {x : Call p Γ} (h : Stays x) (h' : ¬ Finishes x) (B : Book p Γ) : Only (Fit (topName x B)) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : Only P a) (y : Only P b) : Only P (if c then a else b) := by
    split <;> assumption
  cases x with
  | key => exact ⟨trivial, fun _ => trivial⟩
  | propose | restart | drop => trivial
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | nonce | enter | round | showNonce | showBlock | showAttempt => exact h.elim
      | finish => exact (h' trivial).elim
      | close => trivial
      | join | fail | pass | spoil => exact ite trivial trivial
      | block => exact ite ⟨trivial, fun _ => trivial⟩ trivial
      | hear =>
        simp only [Book.act]; split
        exacts [⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩, trivial]
      | tell => simp only [Book.act]; split; exacts [ite trivial trivial, trivial]
      | top =>
        simp only [Book.act]; split
        next e => exact ite ⟨by simp [Fit, topName, e], fun _ => trivial⟩ trivial
        next => trivial
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite ⟨trivial, fun _ => trivial⟩ trivial) trivial, trivial]
    · trivial

/-- What these acts keep of the book. -/
structure Grows (B B' : Book p Γ) : Prop where
  entered : B'.entered = B.entered
  tries : B'.tries = B.tries
  shown : B'.shown = B.shown
  rounds : B'.rounds = B.rounds
  nonce : ∀ m, .nonce m ∈ B'.made → .nonce m ∈ B.made
  made : B.made ⊆ B'.made
  spoiled : B.spoiled ⊆ B'.spoiled
  requests : ∀ n r, B.At n r → B'.At n r
  status : ∀ l n, B.status l n ≠ .idle → B'.status l n ≠ .idle
  passed : ∀ l n, B.status l n = .passed → B'.status l n = .passed
theorem Grows.refl (B : Book p Γ) : Grows B B := ⟨rfl, rfl, rfl, rfl, fun _ => id, le_rfl, le_rfl, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
set_option maxRecDepth 8000 in
theorem grows_step {x : Call p Γ} (h : Stays x) (B : Book p Γ) : Leaves (fun o => Grows B o.2) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  have ite' {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : c → Leaves P a) (y : Leaves P b) :
      Leaves P (if c then a else b) := by
    split; exacts [x ‹_›, y]
  have passed (j n k) (hk : B.status j n ≠ .passed) (l m) (e : B.status l m = .passed) : (B.setStatus j n k).status l m = .passed := by
    rw [Book.setStatus_status, if_neg (by rintro ⟨rfl, rfl⟩; exact hk e), e]
  have r := Grows.refl B
  have status (j n k) (hk : k ≠ .idle) (l m) (e : B.status l m ≠ .idle) : (B.setStatus j n k).status l m ≠ .idle := by
    rw [Book.setStatus_status]; split_ifs <;> assumption
  cases x with
  | key => exact fun _ => { r with }
  | propose r₀ => exact { r with requests := fun n r e => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e }
  | restart j =>
    refine { r with status := fun l n e => ?_, passed := fun l n e => ?_ } <;> by_cases z : l = j
    · subst z; simp only [update_self]; split_ifs <;> simp [e]
    · simpa only [update_of_ne z] using e
    · subst z; simp [e]
    · simpa only [update_of_ne z] using e
  | drop => simp only [Book.step]; split <;> exact { r with }
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | nonce | enter | round | showNonce | showBlock | showAttempt => exact h.elim
      | close => exact { r with }
      | join j => exact ite' (fun c => { r with status := status j n _ nofun, passed := passed j n _ (by simp [c.2.1]) }) r
      | fail j => exact ite' (fun c => { r with status := status j n _ nofun, passed := passed j n _ (by simp [c]) }) r
      | pass j => exact ite' (fun c => { r with status := status j n _ nofun, passed := passed j n _ (by simp [c.1]) }) r
      | spoil => exact ite { r with spoiled := Set.subset_insert _ _ } r
      | block =>
        refine ite (fun o => ?_) r
        cases o
        exacts [r, { r with nonce := fun m e => e.resolve_left nofun, made := Set.subset_insert _ _ }]
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => { r with }, r]
      | tell => simp only [Book.act]; split; exacts [ite (by show Grows _ _; split_ifs <;> exact { r with }) r, r]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o; exacts [r, { r with }]) { r with }, r]
      | openBlock | openNonce =>
        simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o; exacts [r, { r with }]) { r with }) r, r]
      | finish =>
        simp only [Book.act]; split
        exacts [ite (ite (ite (fun o => by cases o; exacts [r, { r with }]) { r with }) { r with }) r, r]
    · exact r

/-- Code that makes these calls reads one dither at most, and changes none. -/
theorem deep_dithers {a₀ : Option Name} {c : Adversary p α} (h : Only (fun x => Fit a₀ x ∨ ∃ a, x = .inr (.release a)) c)
    (X : Full p Γ) {U U' : Name → High} (e : ∀ a, some a = a₀ → U a = U' a) :
    fixed (V := fun _ => Out) g (c.serve (deep key) (X, U)) =
      (fixed (V := fun _ => Out) g (c.serve (deep key) (X, U'))).map fun r => (r.1, r.2.1, U) := by
  induction c generalizing X with
  | ret a => exact (PMF.pure_map (fun r : α × Full p Γ × (Name → High) => (r.1, r.2.1, U)) (a, X, U')).symm
  | draw l k ih =>
    show l.bind _ = (l.bind _).map _
    rw [PMF.map_bind]; exact bind_congr_support _ fun b hb => ih b (h b hb) X
  | ask x k ih =>
    have step (f : PMF (Two (fun _ => Out) Ask.Reply x × Full p Γ))
        (e1 : fixed (V := fun _ => Out) g (deep key x (X, U)) = f.map fun r => (r.1, r.2, U))
        (e2 : fixed (V := fun _ => Out) g (deep key x (X, U')) = f.map fun r => (r.1, r.2, U')) :
        fixed (V := fun _ => Out) g ((Prog.ask x k).serve (deep key) (X, U)) =
          (fixed (V := fun _ => Out) g ((Prog.ask x k).serve (deep key) (X, U'))).map fun r => (r.1, r.2.1, U) := by
      refine (fixed_seq g _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (fixed_seq g _ _)).symm)
      rw [e1, e2, PMF.bind_map, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
    rcases x with x | x
    · exact step (.pure (g x, X)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
    cases x with
    | block b v =>
      exact step ((newCore v).map fun c => (some (), { X with cores := update X.cores b c, named := update X.named b v }))
        (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl)
    | settle a msg ρ =>
      have := e a (h.1.resolve_right nofun)
      let w := (X.draw a (U' a)).top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans a).block b), 0⟩ ρ
      refine step (.pure (some (w, chalOf g key.pub.pk msg w), { X with grids := update X.grids a ρ.J })) ?_ ?_ <;>
        simp only [deep, digest, challengeOf, fixed_seq, fixed_ask, fixed_ret, PMF.pure_bind, PMF.pure_map, this, w, chalOf, muOf]
    | key => exact step (.pure (some key.pub, X)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
    | low a b c =>
      exact step (.pure (some (onSlot b ((X.draw a 0).low key.2 (X.grids a) c)), X)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
    | resp a c => exact step (.pure (some ((X.draw a 0).resp key.2 c), X)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
    | release a =>
      exact step (.pure (some (some (released (X.crews a) (X.masks a) (X.bits (X.plans a).nonce))), X))
        (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
    | _ => exact step (.pure (none, X)) (by rw [PMF.pure_map]; rfl) (by rw [PMF.pure_map]; rfl)
end NunatakCores.Entries
