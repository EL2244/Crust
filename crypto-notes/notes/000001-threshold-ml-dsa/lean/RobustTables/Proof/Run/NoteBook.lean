import RobustTables.Proof.Run.Plan

/-! # The run for `u`: what a step of the book does to the items that are made, the key and the nonces -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
namespace Note
section Ends
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}
/-- Each result that the program can return, on draws that can occur and on any answers, meets `P`. -/
def Ends (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Ends P (k b)
  | .ask _ k => ∀ v, Ends P (k v)
theorem Ends.bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Ends P c) (hf : ∀ a, P a → Ends P' (f a)) : Ends P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun v => ih v (h v)
theorem ends_true (c : Prog Q R α) : Ends (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem ends_pure {a : α} (h : P a) : Ends P (pure a : Prog Q R α) := h
theorem ends_seq (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Ends P' (f a)) : Ends P' (c >>= f) := (ends_true c).bind fun a _ => hf a
theorem Ends.map {c : Prog Q R α} {f : α → β} (h : Ends P c) (hf : ∀ a, P a → P' (f a)) : Ends P' (f <$> c) :=
  h.bind (f := fun a => pure (f a)) hf
theorem ends_map (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Ends P' (f <$> c) := (ends_true c).map fun a _ => hf a
theorem ends_ite {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : c → Ends P a) (hb : ¬ c → Ends P b) : Ends P (if c then a else b) := by
  split_ifs with h; exacts [ha h, hb h]
theorem Ends.mono {P₁ : α → Prop} {c : Prog Q R α} (h : Ends P c) (i : ∀ a, P a → P₁ a) : Ends P₁ c := by
  simpa using h.map (f := id) i
theorem Ends.via {c : Prog Q R α} (h : Ends P c) (g : (x : Q) → Prog Q' R' (R x)) : Ends P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ends_seq (g x) fun v => ih v (h v)
theorem Ends.lift {Z : Type} {V : Z → Type} {c : Prog Q R α} (h : Ends P c) : Ends P (lift (V := V) c) := h.via _
theorem Ends.law {c : Prog Q R α} (h : Ends P c) (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ r ∈ (lawWith g c s).support, P r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) s r hr
  | ask x k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (h _) _ r hr
theorem pmf_bind (l : PMF α) (f : α → PMF β) : (l >>= f) = l.bind f := rfl
theorem pmf_pure (a : α) : (pure a : PMF α) = .pure a := rfl
theorem calls_mapM {o : Q → Bool} {f : γ → Prog Q R α} (h : ∀ i, (f i).Calls o 0) (l : List γ) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => Prog.Calls.pure _ 0
end Ends

variable {p : Profile}
/-- The call that makes a nonce. -/
def makes : Bytes ⊕ MoulinTables.Ask p → Bool | .inr (.nonce ..) => true | _ => false
/-- Items, key and nonces stay. -/
structure Same (B B' : Book p) (V V' : Vault p) : Prop where (made : B'.made = B.made) (key : B'.key = B.key) (nonces : V'.nonces = V.nonces)
/-- What a call does to items, key and nonces. -/
def Booked (key : Key) (B B' : Book p) (V V' : Vault p) : (x : Call p) → x.Reply → Prop
  | .key, r => B'.made = B.made ∧ (B'.key ≠ none ↔ B.key ≠ none ∨ r ≠ none) ∧ V'.nonces = V.nonces
  | .coin c, _ => B'.made = (if B.key ≠ none then insert (.coin c) B.made else B.made) ∧ B'.key = B.key ∧ V'.nonces = V.nonces
  | .nonce .., none => Same B B' V V'
  | .nonce a k, some e => .attempt a ∉ B.made ∧ B'.made = insert (.attempt a) B.made ∧ B'.key = B.key ∧
      ∃ x h μ, V'.nonces = update V.nonces a ⟨⟨k, e⟩, x, h, μ⟩ ∧ e = (fun i => (product x key.2 i : Short)) - ∑ U, k U - h
  | .kit κ _, r => B'.made = (if r = none then B.made else insert (.kit κ) B.made) ∧ B'.key = B.key ∧ V'.nonces = V.nonces
  | _, _ => Same B B' V V'
theorem booked_refuse (key : Key) (B : Book p) (V : Vault p) (x : Call p) (h : B.key = none ∨ ∀ c, x ≠ .coin c) : Booked key B B V V x x.refuse := by
  cases x with
  | key => exact ⟨rfl, by simp [Call.refuse], rfl⟩
  | coin c => exact ⟨by simp [h.resolve_right fun k => k c rfl], rfl, rfl⟩
  | kit κ k => exact ⟨by simp [Call.refuse], rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

variable {R : Rings p}
/-- The vault below a step of the book. -/
def below (R : Rings p) (key : Key) : (x : Bytes ⊕ MoulinTables.Ask p) → Vault p →
    With R Bytes (fun _ => Out) (Two (fun _ => Out) MoulinTables.Ask.Reply x × Vault p)
  | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr z, V => if Wire.Stays z then sample (Vault.answer key z V) else pure (Wire.blank z, V)
theorem booked_eq (C F : Finset p.Party) (Q : ℕ) (key : Key) (x : Call p) (s : Desk R × Vault p) :
    booked C Q key F x s = (Book.step C F Q x s.1.book).serve (below R key) s.2 := by
  unfold booked; congr 1
theorem below_keeps (key : Key) (z : Bytes ⊕ MoulinTables.Ask p) (h : makes z = false) (V : Vault p) :
    Ends (fun r => r.2.nonces = V.nonces) (below R key z V) := by
  rcases z with z | z
  · exact ends_map _ fun _ => rfl
  · refine ends_ite (fun _ r hr => ?_) fun _ => rfl
    show r.2.nonces = V.nonces
    cases z with
    | nonce => cases h
    | plus κ l i => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    | key | complete | mask | verdict => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
    | kit | coin | commit =>
      simp only [Vault.answer, pmf_bind, pmf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, -, hr⟩ := hr
      first
        | (obtain rfl := hr; rfl)
        | (obtain ⟨_, -, _, -, _, -, rfl⟩ := hr; rfl)
theorem served_keeps {α : Type} {P : α → Prop} (key : Key) {c : MoulinTables.Code p α} (h : c.Calls makes 0) (e : Ends P c) (V : Vault p) :
    Ends (fun r => P r.1 ∧ r.2.nonces = V.nonces) (c.serve (below R key) V) := by
  induction c generalizing V with
  | ret a => exact ⟨e, rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b) (e b hb) V
  | ask x k ih =>
    have m : makes x = false := by have := h.1; cases _ : makes x <;> simp_all
    exact (below_keeps key x m V).bind fun r hr => (ih r.1 ((h.2 r.1).mono (Nat.sub_le _ _)) (e r.1) r.2).mono fun y hy => ⟨hy.1, hy.2.trans hr⟩
theorem calls_vault {x : MoulinTables.Ask p} (h : makes (.inr x) = false) : (vault x).Calls makes 0 := Prog.Calls.call_zero h 0
theorem calls_pick (k : Public) (l : Listing p) (toss : Toss) (i : ℕ) : (pick k l toss i).Calls makes 0 := by
  have hh (x : Bytes) : (MoulinTables.hash x : MoulinTables.Code p Out).Calls makes 0 := Prog.Calls.call_zero rfl 0
  unfold pick; split
  · trivial
  · exact (calls_vault rfl).bind fun _ => (Prog.Calls.digest hh _ _).bind fun _ =>
      (Prog.Calls.each fun _ => (Prog.Calls.challengeOf hh _ _).map).map

variable (C F : Finset p.Party) (Q : ℕ) (B : Book p) (k : Public)
/-- All calls but one make no nonce. -/
theorem act_calls (x : Call p) (h : ∀ a n, x ≠ .nonce a n) : (B.act C F Q k x).Calls makes 0 := by
  cases x with
  | nonce a n => exact absurd rfl (h a n)
  | kit | coin | commit => exact Prog.Calls.ite (by first | trivial | exact (calls_vault rfl).map) (by first | trivial | exact (calls_vault rfl).map)
  | plus => exact (calls_vault rfl).map
  | list => exact Prog.Calls.ite (Prog.Calls.ite (calls_vault rfl).map trivial) trivial
  | step j n toss reply more =>
    simp only [Book.act]
    cases B.lists j n with
    | none => trivial
    | some o =>
      refine Prog.Calls.ite ?_ trivial
      refine (calls_mapM (calls_pick k _ _) _).bind (b := 0) fun _ => ?_
      refine Prog.Calls.ite trivial ?_
      generalize Book.records _ n = r
      cases r with
      | none => trivial
      | some r =>
        refine Prog.Calls.ite ?_ trivial
        refine Prog.Calls.bind (a := 0) (b := 0) (calls_mapM (fun _ => ?_) _) fun _ => trivial
        exact calls_vault rfl
  | ask n =>
    simp only [Book.act]
    cases B.records n with
    | none => trivial
    | some r =>
      simp only [Option.elim_some]; split
      · exact Prog.Calls.ite (calls_vault rfl).map trivial
      · trivial
  | _ => trivial
/-- The calls that make no item keep the items and the key. -/
theorem act_ends (x : Call p) (h : (∀ a n, x ≠ .nonce a n) ∧ (∀ a n, x ≠ .kit a n) ∧ ∀ a, x ≠ .coin a) :
    Ends (fun r => r.2.made = B.made ∧ r.2.key = B.key) (B.act C F Q k x) := by
  cases x with
  | nonce a n => exact absurd rfl (h.1 a n)
  | kit a n => exact absurd rfl (h.2.1 a n)
  | coin a => exact absurd rfl (h.2.2 a)
  | key | close | restart => exact ⟨rfl, rfl⟩
  | commit => exact ends_ite (fun _ => ends_map _ fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  | plus => exact ends_map _ fun _ => ⟨rfl, rfl⟩
  | hold | take => refine ends_pure ?_; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | list => exact ends_ite (fun _ => ends_ite (fun _ => ends_map _ fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  | step j n toss reply more =>
    simp only [Book.act]
    cases B.lists j n with
    | none => exact ⟨rfl, rfl⟩
    | some o =>
      refine ends_ite (fun _ => ends_seq _ fun _ => ends_ite (fun _ => ⟨rfl, rfl⟩) fun _ => ?_) fun _ => ⟨rfl, rfl⟩
      generalize Book.records _ n = r
      cases r with
      | none => exact ⟨rfl, rfl⟩
      | some r => exact ends_ite (fun _ => ends_seq _ fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  | ask n =>
    simp only [Book.act]
    cases B.records n with
    | none => exact ⟨rfl, rfl⟩
    | some r =>
      simp only [Option.elim_some]; split
      · exact ends_ite (fun _ => ends_map _ fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | reclaim => refine ends_pure ?_; dsimp only; split; (split_ifs <;> exact ⟨rfl, rfl⟩); exact ⟨rfl, rfl⟩
  | spend => refine ends_pure ?_; dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem booked_ends (key : Key) (x : Call p) (s : Desk R × Vault p) :
    Ends (fun r => Booked key s.1.book r.1.2 s.2 r.2 x r.1.1) (booked C Q key F x s) := by
  rw [booked_eq]
  generalize s.1.book = B, s.2 = V
  rcases hk : B.key with _ | k
  swap
  · rw [show Book.step C F Q x B = B.act C F Q k x by simp only [Book.step, hk]]
    have plain (h : (∀ a n, x ≠ .nonce a n) ∧ (∀ a n, x ≠ .kit a n) ∧ ∀ a, x ≠ .coin a) :=
      (served_keeps (R := R) key (act_calls C F Q B k x h.1) (act_ends C F Q B k x h) V).mono
        (P₁ := fun r => Same B r.1.2 V r.2) fun r e => ⟨e.1.1, e.1.2, e.2⟩
    cases x with
    | key => exact ⟨rfl, by simp [hk], rfl⟩
    | nonce a n =>
      simp only [Book.act]
      split_ifs with m
      · exact ⟨rfl, rfl, rfl⟩
      · intro r hr
        simp only [Vault.answer, pmf_bind, pmf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨x, -, h, -, μ, -, rfl⟩ := hr
        exact ⟨m, rfl, rfl, x, h, μ, rfl, rfl⟩
    | kit κ n =>
      refine (served_keeps key (act_calls C F Q B k _ fun _ _ h => by cases h) (P := fun r => r.2.made = (if r.1 = none then B.made else insert (.kit κ) B.made) ∧
        r.2.key = B.key) (ends_ite (fun _ => ends_pure ⟨by simp, rfl⟩) fun _ => ends_map _ fun _ => ⟨by simp, rfl⟩) V).mono fun r e => ⟨e.1.1, e.1.2, e.2⟩
    | coin c =>
      refine (served_keeps key (act_calls C F Q B k _ fun _ _ h => by cases h) (P := fun r => r.2.made = insert (.coin c) B.made ∧ r.2.key = B.key)
        (ends_ite (fun m => ends_pure ⟨(Set.insert_eq_of_mem m).symm, rfl⟩) fun _ => ends_map _ fun _ => ⟨rfl, rfl⟩) V).mono fun r e => ⟨?_, e.1.2, e.2⟩
      rw [e.1.1, if_pos (by simp [hk])]
    | _ => exact plain ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · by_cases e : x = .key
    · subst e
      simp only [Book.step, hk]
      refine (served_keeps key (Prog.Calls.ite (Prog.Calls.pure _ 0) (calls_vault rfl).map) (P := fun r => r.2.made = B.made ∧ (r.2.key ≠ none ↔ B.key ≠ none ∨ r.1 ≠ none))
        (ends_ite (fun _ => ends_pure ⟨rfl, by simp⟩) fun _ => ends_map _ fun _ => ⟨rfl, by simp [hk]⟩) V).mono fun r e => ⟨e.1.1, e.1.2, e.2⟩
    · rw [show Book.step C F Q x B = pure (x.refuse, B) by cases x <;> first | exact absurd rfl e | simp only [Book.step, hk]]
      exact booked_refuse key B V _ (.inl hk)
end Note

end RobustTables.Run
