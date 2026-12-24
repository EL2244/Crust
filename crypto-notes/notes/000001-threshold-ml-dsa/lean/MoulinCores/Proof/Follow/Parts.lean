import MoulinCores.Proof.Honest.After
import MoulinCores.Proof.Sampled.Game
import MoulinCores.Statement.Beside

/-! # Parts of a run beside any vault that differs from the true one at entries alone -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
variable {p : Profile} {α β : Type}

section All
variable {Q σ ι : Type} {R : Q → Type} {P : Q → Prop}
/-- Each call meets `P`. -/
def All (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, All P (k b)
  | .ask x k => P x ∧ ∀ r, All P (k r)
theorem All.bind {c : Prog Q R α} {f : α → Prog Q R β} (h : All P c) (hf : ∀ a, All P (f a)) : All P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem All.pure (a : α) : All P (pure a : Prog Q R α) := trivial
theorem All.map {c : Prog Q R α} (h : All P c) (f : α → β) : All P (f <$> c) := h.bind fun _ => .pure _
theorem All.call {x : Q} (h : P x) : All P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem All.forM {f : ι → Prog Q R Unit} (h : ∀ j, All P (f j)) (l : List ι) : All P (l.forM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j).bind fun _ => ih
theorem All.mapM {f : ι → Prog Q R α} (h : ∀ j, All P (f j)) (l : List ι) : All P (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => .pure _
theorem All.law {h h' : (x : Q) → σ → PMF (R x × σ)} (e : ∀ x, P x → h x = h' x) {c : Prog Q R α} (a : All P c) (s : σ) :
    lawWith h c s = lawWith h' c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (a b) s)
  | ask x k ih =>
    show (h x s).bind _ = (h' x s).bind _
    rw [e x a.1]; exact congrArg _ (funext fun r => ih r.1 (a.2 r.1) r.2)
end All

/-- A vault. -/
abbrev Answers (p : Profile) := (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
/-- The vault answers as the true one, but for entries. -/
def Alike (key : Key) (ans : Answers p) : Prop := ∀ x, ¬ Sampled.IsEntry x → ans x = Vault.answer key x
def besideBy (H : Bytes → Out) (ans : Answers p) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => ans x V
variable (H : Bytes → Out) (ans : Answers p) (N : Counts) (C : Finset p.Party)
def hostBy := under (besideBy H ans) (signers C N)
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (Hash.besideHost ans) V) = lawWith (besideBy H ans) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (besideBy H ans) (k r.1) r.2).symm
    | inr x => exact congrArg (ans x V).bind (funext fun r => ih r.1 r.2)
/-- `Seg` beside the vault `ans`. -/
def SegBy (m : Adversary p α) (B B' : Book p) (g : OnVault p α) : Prop :=
  ∀ V, lawWith (hostBy H ans N C) m (B, V) = (lawWith ans g V).map fun r => (r.1, B', r.2)
/-- The call is no entry. -/
def Calm : Bytes ⊕ Call p → Prop | .inl _ => True | .inr x => ¬ Sampled.Enters x

variable {H ans N C} {key : Key}
theorem code_eq (h : Alike key ans) {c : Code p α} (a : Sampled.Asks (¬ Sampled.IsEntry ·) c) (V : Vault p) :
    lawWith (besideBy H ans) c V = lawWith (Honest.beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (a b) V)
  | ask x k ih => cases x with
    | inl x => exact congrArg (PMF.bind _) (funext fun r => ih r.1 (a r.1) r.2)
    | inr x =>
      show (ans x V).bind _ = (Vault.answer key x V).bind _
      rw [h x a.1]; exact congrArg _ (funext fun r => ih r.1 (a.2 r.1) r.2)
theorem host_eq (ok : p.Ok) (h : Alike key ans) (x : Bytes ⊕ Call p) (hx : Calm x) : hostBy H ans N C x = host H key N C x := by
  funext s
  refine congrArg (PMF.map _) (code_eq h ?_ s.2)
  cases x with
  | inl x => exact (Sampled.Asks.hash x).map
  | inr x => exact (Sampled.asks_step C N ok x s.1).mono fun y a (en : Sampled.IsEntry y) => hx (a.2 en)
theorem SegBy.of (ok : p.Ok) (h : Alike key ans) {m : Adversary p α} {B B' : Book p} {g : OnVault p α} (s : Seg H key N C m B B' g)
    (a : All Calm m) (b : All (¬ Sampled.IsEntry ·) g) : SegBy H ans N C m B B' g := fun V => by
  rw [a.law (host_eq ok h), b.law h]; exact s V
theorem SegBy.pure (a : α) (B : Book p) : SegBy H ans N C (pure a) B B (pure a) := fun V => by
  show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]
theorem SegBy.bind {m : Adversary p α} {f : α → Adversary p β} {B B' B'' : Book p} {g : OnVault p α} {g' : α → OnVault p β}
    (h : SegBy H ans N C m B B' g) (h' : ∀ a, SegBy H ans N C (f a) B' B'' (g' a)) : SegBy H ans N C (m >>= f) B B'' (g >>= g') := fun V => by
  rw [lawWith_seq, lawWith_seq, h V, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem SegBy.map {m : Adversary p α} {B B' : Book p} {g : OnVault p α} (h : SegBy H ans N C m B B' g) (f : α → β) :
    SegBy H ans N C (f <$> m) B B' (f <$> g) := h.bind fun a => .pure (f a) B'
theorem SegBy.one {x : Call p} {B B' : Book p} {y : Ask p} {f : y.Reply → x.Reply}
    (h : Book.step C N x B = (fun r => (f r, B')) <$> vault y) : SegBy H ans N C (ask x) B B' (f <$> call y) := fun V => by
  rw [lawWith_call]
  show (lawWith _ (Book.step C N x B) V).map _ = _
  rw [h, lawWith_map, lawWith_map, vault, lawWith_call, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
theorem SegBy.mapM {ι : Type} {Inv : List ι → Book p → Prop} {f : ι → Adversary p α} {g : ι → OnVault p α} (l done : List ι)
    (step : ∀ d j rest B, done ++ l = d ++ j :: rest → Inv d B → ∃ B', Inv (d ++ [j]) B' ∧ SegBy H ans N C (f j) B B' (g j))
    {B : Book p} (h : Inv done B) : ∃ B', Inv (done ++ l) B' ∧ SegBy H ans N C (l.mapM f) B B' (l.mapM g) := by
  induction l generalizing done B with
  | nil => exact ⟨B, by simpa using h, by simpa using .pure _ B⟩
  | cons j l ih =>
    obtain ⟨B₁, i₁, s₁⟩ := step done j l B rfl h
    obtain ⟨B₂, i₂, s₂⟩ := ih (done ++ [j]) (fun d j' rest B e => step d j' rest B (by simpa using e)) i₁
    refine ⟨B₂, by simpa using i₂, ?_⟩
    rw [List.mapM_cons, List.mapM_cons]
    exact s₁.bind fun a => s₂.bind fun as => .pure _ _

theorem calm_ask {x : Call p} (h : ¬ Sampled.Enters x) : All Calm (ask x) := ⟨h, fun _ => trivial⟩
theorem calm_hash (x : Bytes) : All Calm (call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) := ⟨trivial, fun _ => trivial⟩
theorem calm_all (S : Finset p.Party) (n : ℕ) {x : p.Party → Act p} (h : ∀ j, ¬ Sampled.Enters (.act n (x j))) : All Calm (all S n x) := by
  unfold all; exact .forM (fun j => (calm_ask (h j)).bind fun _ => .pure _) _
theorem calm_batch (v : Choices p) (S : Finset p.Party) (n : ℕ) (g : Program) : All Calm (batch v S n g) := by
  unfold batch; exact (calm_ask (x := .propose _) fun h => h).bind fun _ => calm_all S n fun _ h => h

end MoulinCores.Follow
