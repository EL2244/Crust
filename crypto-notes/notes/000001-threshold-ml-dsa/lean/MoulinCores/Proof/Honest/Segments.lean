import MoulinCores.Statement.Honest
import Common.Tools.Law
import Common.Tools.Prog

/-! # Parts of a run with no corrupt party, under a fixed hash -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β γ : Type}

/-- A call of the signers. -/
abbrev ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
/-- A program that calls the vault alone. -/
abbrev OnVault (p : Profile) := Prog (Ask p) Ask.Reply
/-- The vault beside a fixed hash. -/
def beside (H : Bytes → Out) (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => Vault.answer key x V
/-- The code of the signers. -/
def signers (C : Finset p.Party) (N : Counts) :
    (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C N x B
theorem around_eq (C : Finset p.Party) (N : Counts) (A : Adversary p α) : around C N A = A.serve (signers C N) {} := by
  unfold around; congr 1

variable (H : Bytes → Out) (key : Key) (N : Counts) (C : Finset p.Party)
theorem fixed_serve (c : Code p α) (V : Vault p) : fixed H (c.serve (keeper key) V) = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b V)
  | ask x k ih => cases x with
    | inl x => exact (ih (H x) V).trans (PMF.pure_bind (H x, V) fun r => lawWith (beside H key) (k r.1) r.2).symm
    | inr x => exact congrArg (Vault.answer key x V).bind (funext fun r => ih r.1 r.2)
/-- Signers and vault as one host. -/
def host := under (beside (p := p) H key) (signers C N)
theorem honestRun_eq (v : Choices p) (msg : Bytes) : honestRun H key N v msg =
    (lawWith (host H key N ∅) (coordinate v msg) ({}, {})).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [honestRun, fixed_serve, around_eq, lawWith_serve]; rfl

/-- From the book `B`, the part `m` of a run makes the calls of `g` and ends in the book `B'`. -/
def Seg (m : Adversary p α) (B B' : Book p) (g : OnVault p α) : Prop :=
  ∀ V, lawWith (host H key N C) m (B, V) = (lawWith (Vault.answer key) g V).map fun r => (r.1, B', r.2)
/-- From the book `B` and the vault `V`, the part `m` of a run gives `a`, ends in the book `B'` and leaves the vault. -/
def Det (V : Vault p) (m : Adversary p α) (B B' : Book p) (a : α) : Prop := lawWith (host H key N C) m (B, V) = pure (a, B', V)

variable {H key N C}
theorem Seg.pure (a : α) (B : Book p) : Seg H key N C (pure a) B B (pure a) := fun V => by
  show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]
theorem Seg.bind {m : Adversary p α} {f : α → Adversary p β} {B B' B'' : Book p} {g : OnVault p α} {g' : α → OnVault p β}
    (h : Seg H key N C m B B' g) (h' : ∀ a, Seg H key N C (f a) B' B'' (g' a)) : Seg H key N C (m >>= f) B B'' (g >>= g') := fun V => by
  rw [lawWith_seq, lawWith_seq, h V, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem Seg.map {m : Adversary p α} {B B' : Book p} {g : OnVault p α} (h : Seg H key N C m B B' g) (f : α → β) :
    Seg H key N C (f <$> m) B B' (f <$> g) := h.bind fun a => .pure (f a) B'
/-- A part that calls no vault may be dropped from the calls. -/
theorem Seg.skip {m : Adversary p α} {f : Adversary p β} {B B' B'' : Book p} {a : α} {g : OnVault p β}
    (h : Seg H key N C m B B' (Pure.pure a)) (h' : Seg H key N C f B' B'' g) : Seg H key N C (m >>= fun _ => f) B B'' g := h.bind fun _ => h'
theorem Seg.quiet {x : Call p} {B B' : Book p} {a : x.Reply} (h : Book.step C N x B = Pure.pure (a, B')) :
    Seg H key N C (ask x) B B' (Pure.pure a) := fun V => by
  rw [lawWith_call]
  show (lawWith _ (Book.step C N x B) V).map _ = (PMF.pure _).map _
  rw [h]; show (PMF.pure _).map _ = _; rw [PMF.pure_map, PMF.pure_map]
theorem Seg.one {x : Call p} {B B' : Book p} {y : Ask p} {f : y.Reply → x.Reply}
    (h : Book.step C N x B = (fun r => (f r, B')) <$> vault y) : Seg H key N C (ask x) B B' (f <$> call y) := fun V => by
  rw [lawWith_call]
  show (lawWith _ (Book.step C N x B) V).map _ = _
  rw [h, lawWith_map, lawWith_map, vault, lawWith_call, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl

theorem Seg.det {m : Adversary p α} {B B' : Book p} {a : α} (h : Seg H key N C m B B' (Pure.pure a)) (V : Vault p) : Det H key N C V m B B' a := by
  rw [Det, h V]; exact PMF.pure_map _ _
theorem Det.pure (V : Vault p) (a : α) (B : Book p) : Det H key N C V (pure a) B B a := rfl
theorem Det.bind {V : Vault p} {m : Adversary p α} {f : α → Adversary p β} {B B' B'' : Book p} {a : α} {b : β}
    (h : Det H key N C V m B B' a) (h' : Det H key N C V (f a) B' B'' b) : Det H key N C V (m >>= f) B B'' b := by
  rw [Det, lawWith_seq, h]; exact (PMF.pure_bind _ _).trans h'
theorem Det.map {V : Vault p} {m : Adversary p α} {B B' : Book p} {a : α} (h : Det H key N C V m B B' a) (f : α → β) :
    Det H key N C V (f <$> m) B B' (f a) := h.bind (.pure V (f a) B')
theorem Det.step {V : Vault p} {x : Call p} {B B' : Book p} {a : x.Reply}
    (h : lawWith (beside H key) (Book.step C N x B) V = Pure.pure ((a, B'), V)) : Det H key N C V (ask x) B B' a := by
  rw [Det, lawWith_call]
  show (lawWith _ (Book.step C N x B) V).map _ = _
  rw [h]; exact PMF.pure_map _ _
theorem Det.hash (V : Vault p) (x : Bytes) (B : Book p) :
    Det H key N C V (call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) B B (H x) := by
  rw [Det, lawWith_call]
  show (lawWith _ ((·, B) <$> MoulinCores.hash x) V).map _ = _
  rw [lawWith_map, MoulinCores.hash, lawWith_call]
  show ((PMF.pure _).map _).map _ = _
  rw [PMF.pure_map, PMF.pure_map]; rfl

/-! ## Loops over a list with no repeats -/
section Loops
variable {ι : Type} {Inv : List ι → Book p → Prop}
theorem Seg.mapM {f : ι → Adversary p α} {g : ι → OnVault p α} (l done : List ι)
    (step : ∀ d j rest B, done ++ l = d ++ j :: rest → Inv d B → ∃ B', Inv (d ++ [j]) B' ∧ Seg H key N C (f j) B B' (g j))
    {B : Book p} (h : Inv done B) : ∃ B', Inv (done ++ l) B' ∧ Seg H key N C (l.mapM f) B B' (l.mapM g) := by
  induction l generalizing done B with
  | nil => exact ⟨B, by simpa using h, by simpa using .pure _ B⟩
  | cons j l ih =>
    obtain ⟨B₁, i₁, s₁⟩ := step done j l B rfl h
    obtain ⟨B₂, i₂, s₂⟩ := ih (done ++ [j]) (fun d j' rest B e => step d j' rest B (by simpa using e)) i₁
    refine ⟨B₂, by simpa using i₂, ?_⟩
    rw [List.mapM_cons, List.mapM_cons]
    exact s₁.bind fun a => s₂.bind fun as => .pure _ _
theorem Seg.forM {f : ι → Adversary p Unit} {g : ι → OnVault p Unit} (l done : List ι)
    (step : ∀ d j rest B, done ++ l = d ++ j :: rest → Inv d B → ∃ B', Inv (d ++ [j]) B' ∧ Seg H key N C (f j) B B' (g j))
    {B : Book p} (h : Inv done B) : ∃ B', Inv (done ++ l) B' ∧ Seg H key N C (l.forM f) B B' (l.forM g) := by
  induction l generalizing done B with
  | nil => exact ⟨B, by simpa using h, .pure _ B⟩
  | cons j l ih =>
    obtain ⟨B₁, i₁, s₁⟩ := step done j l B rfl h
    obtain ⟨B₂, i₂, s₂⟩ := ih (done ++ [j]) (fun d j' rest B e => step d j' rest B (by simpa using e)) i₁
    exact ⟨B₂, by simpa using i₂, s₁.bind fun _ => s₂⟩
theorem forM_pure (l : List ι) : l.forM (fun _ => (Pure.pure () : OnVault p Unit)) = Pure.pure () := by
  induction l with
  | nil => rfl
  | cons j l ih => exact ih
theorem Det.mapM {V : Vault p} {f : ι → Adversary p α} {Inv : List ι → List α → Book p → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o B, done ++ l = d ++ j :: rest → Inv d o B → ∃ B' a, Inv (d ++ [j]) (o ++ [a]) B' ∧ Det H key N C V (f j) B B' a)
    {B : Book p} (h : Inv done out B) : ∃ B' o, Inv (done ++ l) (out ++ o) B' ∧ Det H key N C V (l.mapM f) B B' o := by
  induction l generalizing done out B with
  | nil => exact ⟨B, [], by simpa using h, by simpa using .pure V _ B⟩
  | cons j l ih =>
    obtain ⟨B₁, a, i₁, s₁⟩ := step done j l out B rfl h
    obtain ⟨B₂, o, i₂, s₂⟩ := ih (done ++ [j]) (out ++ [a]) (fun d j' rest o B e => step d j' rest o B (by simpa using e)) i₁
    refine ⟨B₂, a :: o, by simpa using i₂, ?_⟩
    rw [List.mapM_cons]
    exact s₁.bind (s₂.bind (.pure _ _ _))
theorem Det.forM {V : Vault p} {f : ι → Adversary p Unit} (l done : List ι)
    (step : ∀ d j rest B, done ++ l = d ++ j :: rest → Inv d B → ∃ B', Inv (d ++ [j]) B' ∧ Det H key N C V (f j) B B' ())
    {B : Book p} (h : Inv done B) : ∃ B', Inv (done ++ l) B' ∧ Det H key N C V (l.forM f) B B' () := by
  induction l generalizing done B with
  | nil => exact ⟨B, by simpa using h, .pure V _ B⟩
  | cons j l ih =>
    obtain ⟨B₁, i₁, s₁⟩ := step done j l B rfl h
    obtain ⟨B₂, i₂, s₂⟩ := ih (done ++ [j]) (fun d j' rest B e => step d j' rest B (by simpa using e)) i₁
    exact ⟨B₂, by simpa using i₂, s₁.bind s₂⟩
end Loops

/-- In a split of the list of a finite set, the entry is a member and new, and each member is done, this entry or still to come. -/
theorem split_toList {ι : Type} {S : Finset ι} {d rest : List ι} {j : ι} (e : [] ++ S.toList = d ++ j :: rest) :
    j ∈ S ∧ j ∉ d ∧ j ∉ rest ∧ (∀ l, l ∈ S ↔ l ∈ d ∨ l = j ∨ l ∈ rest) ∧ ∀ l ∈ d, l ∉ rest := by
  have n := S.nodup_toList
  have m (l : ι) : l ∈ S ↔ l ∈ d ∨ l = j ∨ l ∈ rest := by rw [← mem_toList, ← List.nil_append S.toList, e]; simp
  rw [← List.nil_append S.toList, e, List.nodup_append, List.nodup_cons] at n
  exact ⟨(m j).2 (.inr (.inl rfl)), fun h => n.2.2 j h j (by simp) rfl, n.2.1.1, m, fun l hl hr => n.2.2 l hl l (by simp [hr]) rfl⟩

/-! ## The memory of one signer -/
variable (p) in
structure Loc where (status : ℕ → Status) (held : Item p → Option Hold) (phase : Name → Option (Phase × View))
def loc (B : Book p) (j : p.Party) : Loc p := ⟨B.status j, B.held j, B.phase j⟩
section
variable (B : Book p) {j l : p.Party} (h : l ≠ j)
include h
theorem loc_mark (P : Item p → Prop) (s : Hold) : loc (B.mark j P s) l = loc B l := by simp only [loc, Book.mark, update_of_ne h]
theorem loc_setStatus (n : ℕ) (s : Status) : loc (B.setStatus j n s) l = loc B l := by simp only [loc, Book.setStatus, update_of_ne h]
theorem loc_setPhase (a : Name) (s) : loc (B.setPhase j a s) l = loc B l := by simp only [loc, Book.setPhase, update_of_ne h]
theorem loc_close (a : Name) : loc (B.close j a) l = loc B l := by rw [Book.close, loc_setPhase _ h, loc_mark _ h]
theorem loc_pass (n : ℕ) (r : Request p) : loc (B.pass n r j) l = loc B l := by
  simp only [loc, Book.pass, Book.setStatus, update_of_ne h]
end

section Rounds
variable {S : Finset p.Party} {G : List p.Party → Book p → Prop} {L₀ L₁ : Loc p → Prop}
/-- A round: the done signers meet `L₁`, and the others `L₀`. -/
def Round (S : Finset p.Party) (G : List p.Party → Book p → Prop) (L₀ L₁ : Loc p → Prop) (d : List p.Party) (B : Book p) : Prop :=
  G d B ∧ ∀ l ∈ S, (l ∈ d → L₁ (loc B l)) ∧ (l ∉ d → L₀ (loc B l))
theorem Round.start {B : Book p} (g : G [] B) (h : ∀ l ∈ S, L₀ (loc B l)) : Round S G L₀ L₁ [] B :=
  ⟨g, fun l hl => ⟨fun e => absurd e (by simp), fun _ => h l hl⟩⟩
theorem Round.done {B : Book p} (h : Round S G L₀ L₁ ([] ++ S.toList) B) : G S.toList B ∧ ∀ l ∈ S, L₁ (loc B l) :=
  ⟨by simpa using h.1, fun l hl => (h.2 l hl).1 (by simpa using hl)⟩
theorem Round.either {d : List p.Party} {B : Book p} (h : Round S G L₀ L₁ d B) (l) (hl : l ∈ S) : L₀ (loc B l) ∨ L₁ (loc B l) :=
  (Classical.em (l ∈ d)).elim (fun e => .inr ((h.2 l hl).1 e)) fun e => .inl ((h.2 l hl).2 e)
theorem Round.next {d : List p.Party} {B B' : Book p} {j : p.Party} (h : Round S G L₀ L₁ d B) (g : G (d ++ [j]) B') (hj : L₁ (loc B' j))
    (ho : ∀ l, l ≠ j → loc B' l = loc B l) : Round S G L₀ L₁ (d ++ [j]) B' := ⟨g, fun l hl => by
  by_cases e : l = j
  · subst e; exact ⟨fun _ => hj, fun n => absurd (by simp) n⟩
  · rw [ho l e]; exact ⟨fun m => (h.2 l hl).1 (by simpa [e] using m), fun m => (h.2 l hl).2 (by simpa [e] using m)⟩⟩
end Rounds

theorem step_act {B : Book p} {k : Public} {n : ℕ} {r : Request p} (hk : B.key = some k) (hr : B.requests[n]? = some r)
    (x : Act p) : Book.step C N (.act n x) B = B.act C N k.pk n r x := by simp only [Book.step, hk, hr]

end MoulinCores.Honest
