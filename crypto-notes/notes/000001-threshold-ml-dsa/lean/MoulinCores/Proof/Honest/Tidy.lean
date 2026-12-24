import MoulinCores.Proof.Honest.Run

/-! # Facts on the book that hold at each end of a part of a run -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β : Type} {H : Bytes → Out} {key : Key} {N : Counts} {C : Finset p.Party}

/-- Each result of the code meets `P`, under all draws and replies. -/
def Leaves (P : α → Prop) : Code p α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Leaves P (k b)
  | .ask _ k => ∀ r, Leaves P (k r)
namespace Leaves
variable {P : α → Prop}
theorem pure_iff {a : α} : Leaves P (pure a : Code p α) ↔ P a := Iff.rfl
theorem bind_iff {c : Code p β} {f : β → Code p α} : Leaves P (c >>= f) ↔ Leaves (fun b => Leaves P (f b)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem map_iff {c : Code p β} {f : β → α} : Leaves P (f <$> c) ↔ Leaves (fun b => P (f b)) c := bind_iff
theorem ite_iff {t : Prop} {_ : Decidable t} {c c' : Code p α} : Leaves P (if t then c else c') ↔ (t → Leaves P c) ∧ (¬ t → Leaves P c') := by
  split_ifs with h <;> simp [h]
theorem vault {x : Ask p} {P : x.Reply → Prop} (h : ∀ r, P r) : Leaves P (vault x) := h
theorem hash_iff {x : Bytes} {P : Out → Prop} : Leaves P (hash (p := p) x) ↔ ∀ r, P r := Iff.rfl
theorem mono {Q : α → Prop} {c : Code p α} (h : Leaves P c) (h' : ∀ a, P a → Q a) : Leaves Q c := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem mem {c : Code p α} (h : Leaves P c) (V : Vault p) : ∀ r ∈ (lawWith (beside H key) c V).support, P r.1 := by
  induction c generalizing V with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) V r hr
  | ask x k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b.1 (h b.1) b.2 r hr
end Leaves

variable (H key N C) in
/-- The part of a run keeps `P`. -/
def Stays (P : Book p → Prop) (m : Adversary p α) : Prop :=
  ∀ B V, P B → ∀ r ∈ (lawWith (host H key N C) m (B, V)).support, P r.2.1
namespace Stays
variable {P : Book p → Prop}
theorem pure (a : α) : Stays H key N C P (pure a) := fun B V h r hr => by rw [mem_lawWith_pure.1 hr]; exact h
theorem bind {m : Adversary p α} {f : α → Adversary p β} (h : Stays H key N C P m) (h' : ∀ a, Stays H key N C P (f a)) :
    Stays H key N C P (m >>= f) := fun B V i r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  exact h' x.1 x.2.1 x.2.2 (h B V i x hx) r hr
theorem call {x : Call p} (h : ∀ B, P B → Leaves (fun o => P o.2) (Book.step C N x B)) : Stays H key N C P (ask x) := fun B V i r hr => by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact (h B i).mem V y hy
theorem mapM {ι : Type} {f : ι → Adversary p α} (h : ∀ j, Stays H key N C P (f j)) (l : List ι) : Stays H key N C P (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => .pure _
theorem forM {ι : Type} {f : ι → Adversary p Unit} (h : ∀ j, Stays H key N C P (f j)) (l : List ι) : Stays H key N C P (l.forM f) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (h j).bind fun _ => ih
/-- What each call keeps, each part of a run keeps. -/
theorem any (h : ∀ x B, P B → Leaves (fun o => P o.2) (Book.step C N x B)) (m : Adversary p α) : Stays H key N C P m := by
  induction m with
  | ret a => exact .pure a
  | draw l k ih => intro B V i r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b B V i r hr
  | ask x k ih =>
    have : Stays H key N C P (Common.call (R := Two (fun _ => Out) (Call.Reply (p := p))) x) := by
      cases x with
      | inl x => intro B V i r hr; rw [Det.hash V x B] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact i
      | inr x => exact .call (h x)
    exact this.bind ih
end Stays

/-- An act in batch `n` leaves the records of other batches. -/
structure Near (n : ℕ) (B B' : Book p) : Prop where
  requests : B'.requests = B.requests
  status : ∀ j m, m ≠ n → B'.status j m = B.status j m
  made : ∀ y ∈ B'.made, y ∈ B.made ∨ y.batch = n
  tries : ∀ a : Name, a.1 ≠ n → (a ∈ B'.started → a ∈ B.started) ∧ (a ∈ B'.rounded → a ∈ B.rounded) ∧ B'.entered a = B.entered a
  signed : B.signed ⊆ B'.signed
theorem Near.same {n : ℕ} {B B' : Book p} (h : B'.requests = B.requests) (h₁ : B'.status = B.status) (h₂ : B'.made = B.made)
    (h₃ : B'.started = B.started) (h₄ : B'.rounded = B.rounded) (h₅ : B'.entered = B.entered) (h₆ : B.signed ⊆ B'.signed) : Near n B B' :=
  ⟨h, fun _ _ _ => by rw [h₁], fun _ e => .inl (h₂ ▸ e), fun _ _ => by rw [h₃, h₄, h₅]; exact ⟨id, id, rfl⟩, h₆⟩
theorem near_act (B : Book p) (pk : PK) (n : ℕ) (r : Request p) (x : Act p) : Leaves (fun o => Near n B o.2) (B.act C N pk n r x) := by
  have same : Near n B B := .same rfl rfl rfl rfl rfl rfl fun _ h => h
  have st (j s) (B' : Book p) (e : B'.status = update B.status j (update (B.status j) n s)) (j' m) (hm : m ≠ n) : B'.status j' m = B.status j' m := by
    rw [e]; by_cases c : j' = j <;> simp [c, hm]
  have ne {a : Name} (ha : a.1 ≠ n) (i) : a ≠ (n, i) := fun e => ha (e ▸ rfl)
  cases x <;> simp only [Book.act] <;> (try split) <;>
    (try simp only [Leaves.ite_iff, Leaves.map_iff, Leaves.pure_iff, Leaves.bind_iff, Leaves.hash_iff, digest, challengeOf, bind_assoc, pure_bind]) <;>
    repeat' first
    | refine And.intro (fun _ => ?_) fun _ => ?_
    | refine Leaves.vault fun _ => ?_
    | intro _
    | (dsimp only; split_ifs)
    | split_ifs
    | exact same
    | exact .same rfl rfl rfl rfl rfl rfl fun _ h => h
    | exact .same rfl rfl rfl rfl rfl rfl (List.subset_cons_self _ _)
    | exact ⟨rfl, st _ _ _ rfl, fun _ e => .inl e, fun _ _ => ⟨id, id, rfl⟩, fun _ h => h⟩
    | exact ⟨rfl, fun _ _ _ => rfl, fun _ e => (Set.mem_insert_iff.1 e).elim (fun e => .inr (by rw [e]; rfl)) .inl, fun _ _ => ⟨id, id, rfl⟩, fun _ h => h⟩
    | exact ⟨rfl, fun _ _ _ => rfl, fun _ e => .inl e, fun _ ha => ⟨fun e => e.resolve_left (ne ha _), id, rfl⟩, fun _ h => h⟩
    | exact ⟨rfl, fun _ _ _ => rfl, fun _ e => .inl e, fun _ ha => ⟨id, fun e => e.resolve_left (ne ha _), rfl⟩, fun _ h => h⟩
    | exact ⟨rfl, fun _ _ _ => rfl, fun _ e => .inl e, fun _ ha => ⟨id, id, update_of_ne (ne ha _) _ _⟩, fun _ h => h⟩

/-- Nothing is recorded for a batch that has no request. -/
def Tidy (B : Book p) : Prop := ∀ n, B.requests.length ≤ n → (∀ j, B.status j n = .idle) ∧ (∀ y ∈ B.made, y.batch ≠ n) ∧
  ∀ i, (n, i) ∉ B.started ∧ (n, i) ∉ B.rounded ∧ B.entered (n, i) = ∅
theorem tidy_step (l : List Bytes) (x : Call p) (B : Book p) (h : Tidy B ∧ l ⊆ B.signed) :
    Leaves (fun o => Tidy o.2 ∧ l ⊆ o.2.signed) (Book.step C N x B) := by
  cases x with
  | key => simp only [Book.step, Leaves.ite_iff, Leaves.map_iff, Leaves.pure_iff]; exact ⟨fun _ => h, fun _ _ => h⟩
  | propose r => exact ⟨fun n hn => h.1 n (by simp at hn; omega), h.2⟩
  | act n x =>
    simp only [Book.step]; split
    · rename_i k r hk hr
      have lt : n < B.requests.length := (List.getElem?_eq_some_iff.1 hr).1
      refine (near_act B _ n r x).mono fun o e => ⟨fun m hm => ?_, fun _ a => e.signed (h.2 a)⟩
      rw [e.requests] at hm
      obtain ⟨a, b, c⟩ := h.1 m hm
      have t (i) := e.tries (m, i) (by simp; omega)
      exact ⟨fun j => (e.status j m (by omega)).trans (a j), fun y hy => (e.made y hy).elim (b y) (by omega),
        fun i => ⟨fun z => (c i).1 ((t i).1 z), fun z => (c i).2.1 ((t i).2.1 z), (t i).2.2.trans (c i).2.2⟩⟩
    · exact h
  | drop j y => simp only [Book.step, Leaves.pure_iff]; split <;> exact h
  | restart j =>
    refine ⟨fun n hn => ⟨fun l => ?_, (h.1 n hn).2⟩, h.2⟩
    by_cases e : l = j <;> simp [e, (h.1 n hn).1]
theorem Seg.tidy {m : Adversary p α} {B B' : Book p} {g : OnVault p α} (s : Seg H key N C m B B' g) (h : Tidy B) :
    Tidy B' ∧ B.signed ⊆ B'.signed := by
  obtain ⟨y, hy⟩ := (lawWith (Vault.answer key) g {}).support_nonempty
  exact Stays.any (tidy_step B.signed) m B {} ⟨h, fun _ h => h⟩ (y.1, B', y.2) (by rw [s]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩)
theorem Seg.mem {m : Adversary p α} {B B' : Book p} {g : OnVault p α} (s : Seg H key N C m B B' g) {V : Vault p} {x} :
    x ∈ (lawWith (host H key N C) m (B, V)).support ↔ ∃ y ∈ (lawWith (Vault.answer key) g V).support, (y.1, B', y.2) = x := by
  rw [s, PMF.mem_support_map_iff]

end MoulinCores.Honest
