import MoulinCores.Proof.Honest.Segments

/-! # The acts after the message leave the vault, and the list of signed messages only grows -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β : Type} (H : Bytes → Out) (key : Key) (N : Counts) (C : Finset p.Party)

/-- The code leaves the vault, and its result meets `P`. -/
def Still (c : Code p α) (P : α → Prop) : Prop := ∀ V, ∀ r ∈ (lawWith (beside H key) c V).support, r.2 = V ∧ P r.1
/-- The part of a run leaves the vault and keeps all signed messages. -/
def Keeps (m : Adversary p α) : Prop :=
  ∀ B V, ∀ r ∈ (lawWith (host H key N C) m (B, V)).support, r.2.2 = V ∧ B.signed ⊆ r.2.1.signed
/-- The calls of the vault that only read. -/
def Reads : Ask p → Prop | .top .. | .settle .. | .low .. | .mask .. | .check .. | .truth .. | .verdict .. => True | _ => False
/-- The acts after the message. -/
def Late : Act p → Prop | .top .. | .hear .. | .open .. | .tell .. | .release .. | .ask .. => True | _ => False

variable {H key N C}
theorem Still.pure {P : α → Prop} {a : α} (h : P a) : Still H key (pure a : Code p α) P := fun V r hr => by
  rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, h⟩
theorem Still.bind {c : Code p α} {f : α → Code p β} {Q : α → Prop} {P : β → Prop} (h : Still H key c Q)
    (h' : ∀ a, Still H key (f a) P) : Still H key (c >>= f) P := fun V r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have := h' x.1 x.2 r hr
  exact ⟨this.1.trans (h V x hx).1, this.2⟩
theorem Still.map {c : Code p α} {f : α → β} {Q : α → Prop} {P : β → Prop} (h : Still H key c Q) (h' : ∀ a, Q a → P (f a)) :
    Still H key (f <$> c) P := fun V r hr => by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨(h V x hx).1, h' _ (h V x hx).2⟩
theorem Still.ite {c c' : Code p α} {P : α → Prop} (t : Prop) {_ : Decidable t} (h : Still H key c P) (h' : Still H key c' P) :
    Still H key (if t then c else c') P := by split_ifs <;> assumption
theorem Still.vault {x : Ask p} (h : Reads x) : Still H key (vault x) fun _ => True := fun V r hr => by
  rw [MoulinCores.vault, lawWith_call] at hr
  cases x <;> first | exact h.elim | exact ⟨by rw [(PMF.mem_support_pure_iff _ _).1 hr], trivial⟩
theorem Still.hash (x : Bytes) : Still H key (hash (p := p) x) fun _ => True := fun V r hr => by
  rw [MoulinCores.hash, lawWith_call] at hr
  exact ⟨by rw [(PMF.mem_support_pure_iff _ _).1 hr], trivial⟩

theorem still_act (B : Book p) (pk : PK) (n : ℕ) (r : Request p) {x : Act p} (h : Late x) :
    Still H key (B.act C N pk n r x) fun o => B.signed ⊆ o.2.signed := by
  have same {γ : Type} (a : γ) : Still H key (pure (a, B) : Code p _) fun o => B.signed ⊆ o.2.signed := .pure fun _ h => h
  cases x <;> first | exact h.elim | skip
  case top i j msg =>
    refine .ite _ (.map (Q := fun o => B.signed ⊆ o.2.signed) (.ite _ ?_ ?_) fun _ h => h) (same _)
    · exact .map (.vault (by trivial)) fun _ _ => List.subset_cons_self _ _
    · exact .map (.vault (by trivial)) fun _ _ _ h => h
  case hear i j w =>
    simp only [Book.act]; split
    · simp only [digest, challengeOf, bind_assoc, pure_bind]
      refine (Still.hash _).bind fun _ => (Still.hash _).bind fun _ => (Still.hash _).bind fun _ => (Still.hash _).bind fun _ => .pure ?_
      dsimp only; split_ifs <;> exact fun _ h => h
    · exact same _
  case «open» i j kit =>
    simp only [Book.act]; split
    · refine .ite _ (.map (Q := fun o => B.signed ⊆ o.2.signed) (Still.bind (.vault (by trivial)) fun _ => .ite _ ?_ ?_) fun _ h => h) (same _)
      · exact Still.bind (.vault (by trivial)) fun _ => Still.bind (.vault (by trivial)) fun _ => .pure fun _ h => h
      · exact .pure fun _ h => h
    · exact same _
  case tell i j ψ D =>
    simp only [Book.act]; split
    · refine .pure ?_; dsimp only; split_ifs <;> exact fun _ h => h
    · exact same _
  case release i j =>
    simp only [Book.act]; split
    · refine .ite _ (.map (Q := fun o => B.signed ⊆ o.2.signed) (.ite _ ?_ ?_) fun _ h => h) (same _)
      · refine Still.bind (.vault (by trivial)) fun _ => .pure ?_; dsimp only; split_ifs <;> exact fun _ h => h
      · exact .pure fun _ h => h
    · exact same _
  case ask i =>
    simp only [Book.act]; split
    · exact .ite _ (.map (Q := fun o => B.signed ⊆ o.2.signed) (.map (.vault (by trivial)) fun _ _ _ h => h) fun _ h => h) (same _)
    · exact same _

theorem Keeps.pure (a : α) : Keeps H key N C (pure a : Adversary p α) := fun B V r hr => by
  rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ h => h⟩
theorem Keeps.bind {m : Adversary p α} {f : α → Adversary p β} (h : Keeps H key N C m) (h' : ∀ a, Keeps H key N C (f a)) :
    Keeps H key N C (m >>= f) := fun B V r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have a := h B V x hx; have b := h' x.1 x.2.1 x.2.2 r hr
  exact ⟨b.1.trans a.1, fun _ h => b.2 (a.2 h)⟩
theorem Keeps.map {m : Adversary p α} (h : Keeps H key N C m) (f : α → β) : Keeps H key N C (f <$> m) := h.bind fun _ => .pure _
theorem Keeps.act (n : ℕ) {x : Act p} (h : Late x) : Keeps H key N C (ask (.act n x)) := fun B V r hr => by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have : Still H key (Book.step C N (.act n x) B) fun o => B.signed ⊆ o.2.signed := by
    simp only [Book.step]; split
    · exact still_act _ _ _ _ h
    · exact .pure fun _ h => h
  exact this V y hy
theorem Keeps.hash (x : Bytes) : Keeps H key N C (call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)) := fun B V r hr => by
  rw [Det.hash V x B] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun _ h => h⟩
theorem Keeps.mapM {ι : Type} {f : ι → Adversary p α} (h : ∀ j, Keeps H key N C (f j)) (l : List ι) : Keeps H key N C (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => .pure _
theorem Keeps.forM {ι : Type} {f : ι → Adversary p Unit} (h : ∀ j, Keeps H key N C (f j)) (l : List ι) : Keeps H key N C (l.forM f) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (h j).bind fun _ => ih

/-! ## Code on a vault that stands still -/
theorem law_vault {V : Vault p} {x : Ask p} {r : x.Reply} (h : Vault.answer key x V = Pure.pure (r, V)) (f : x.Reply → Code p α) :
    lawWith (beside H key) (vault x >>= f) V = lawWith (beside H key) (f r) V := by
  show (Vault.answer key x V).bind _ = _
  rw [h]; exact PMF.pure_bind _ _
theorem law_hash (V : Vault p) (x : Bytes) (f : Out → Code p α) :
    lawWith (beside H key) (hash x >>= f) V = lawWith (beside H key) (f (H x)) V := PMF.pure_bind _ _

end MoulinCores.Honest
