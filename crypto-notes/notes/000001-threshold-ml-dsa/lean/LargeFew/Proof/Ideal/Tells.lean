import LargeFew.Proof.Plan

/-! # The book calls the vault only under a key, and signs the message of each complete list -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
variable {p : Profile} {α β : Type} (C : Finset p.Helper) {Cs : Finset p.Signer} {Q : ℕ}

/-- What a call needs: a key that has shown, and at a Commit the true places of corrupt makers and shares that were put right. -/
def Needs : Bytes ⊕ Ask p → Prop → Prop
  | .inl _, _ | .inr .key, _ => True
  | .inr (.commit x a D s), k => k ∧ D = corrupt C x a ∧ ∃ s' : LargeTables.Split p.makers, s = s'.fixed D a
  | .inr _, k => k
def shows : (x : Bytes ⊕ Ask p) → Two (fun _ => Out) Ask.Reply x → Prop | .inr .key, r => r ≠ none | _, _ => False
def logs : Bytes ⊕ Ask p → List Bytes | .inr (.complete l ..) => [l.msg] | _ => []
/-- Each call has what it needs, and the result meets P beside whether a key has shown and the messages of complete lists. -/
def Tracks (P : α → Prop → List Bytes → Prop) : Code p α → Prop → List Bytes → Prop
  | .ret a, k, l => P a k l
  | .draw _ f, k, l => ∀ b, Tracks P (f b) k l
  | .ask x f, k, l => Needs C x k ∧ ∀ r, Tracks P (f r) (k ∨ shows x r) (logs x ++ l)
variable {C}
theorem Tracks.bind {P : α → Prop → List Bytes → Prop} {P' : β → Prop → List Bytes → Prop} {c : Code p α} {f : α → Code p β} {k l}
    (h : Tracks C P c k l) (hf : ∀ a k l, P a k l → Tracks C P' (f a) k l) : Tracks C P' (c >>= f) k l := by
  induction c generalizing k l with
  | ret a => exact hf a k l h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (C) in
/-- Under a key, the code completes no list. -/
def Calm (c : Code p α) : Prop := ∀ (k : Prop) l, k → Tracks C (fun _ k' l' => k' ∧ l' = l) c k l
theorem Calm.bind {c : Code p α} {f : α → Code p β} (h : Calm C c) (hf : ∀ a, Calm C (f a)) : Calm C (c >>= f) :=
  fun k l hk => (h k l hk).bind fun a k' _ i => i.2 ▸ hf a k' l i.1
theorem calm_pure (a : α) : Calm C (pure a : Code p α) := fun _ _ hk => ⟨hk, rfl⟩
theorem calm_each {n : ℕ} {f : Fin n → Code p α} (h : ∀ i, Calm C (f i)) : Calm C (each n f) := by
  induction n with
  | zero => exact calm_pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => calm_pure _
theorem calm_mapM {γ : Type} {f : γ → Code p α} (h : ∀ i, Calm C (f i)) (l : List γ) : Calm C (l.mapM f) := by
  induction l with
  | nil => exact calm_pure _
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => calm_pure _
attribute [local irreducible] each Calm in
theorem tracks_pick (pk l e i) : Calm C (pick (p := p) pk l e i) := by
  have hh (x) : Calm C (hash (p := p) x) := by unfold Calm; exact fun _ _ hk => ⟨trivial, fun _ => ⟨.inl hk, rfl⟩⟩
  have pl : Calm C (vault (p := p) (.plus e l i)) := by unfold Calm; exact fun _ _ hk => ⟨hk, fun _ => ⟨.inl hk, rfl⟩⟩
  unfold pick
  refine pl.bind fun y => Calm.bind ((hh _).bind fun _ => (hh _).bind fun _ => calm_pure _) fun mu => ?_
  exact (calm_each fun _ => (hh _).bind fun _ => (hh _).bind fun _ => calm_pure _).bind fun _ => calm_pure _

/-- A stored key has shown, and the messages of complete lists are signed. -/
def Tied (B : Book p) (k : Prop) (l : List Bytes) : Prop := (B.key ≠ none → k) ∧ ∀ m ∈ l, m ∈ B.signed
theorem onList_signed (B : Book p) (j n) {f : View p → Option (Book p)} (h : ∀ o, ∀ B' ∈ f o, B'.signed = B.signed) :
    (B.onList j n f).2.signed = B.signed := by
  unfold Book.onList
  cases B.lists j n with
  | none => rfl
  | some o =>
    simp only [Option.elim_some]
    cases e : f o with
    | none => rfl
    | some B' => exact h o B' e

theorem tracks_act (gate : Prop) (pk : Public) (x : Call p) {B : Book p} {k : Prop} {l} (hk : k) (h : ∀ m ∈ l, m ∈ B.signed) :
    Tracks C (fun r k l => k ∧ ∀ m ∈ l, m ∈ r.2.signed) (B.act C Cs Q gate pk x) k l := by
  have same {γ : Type} {r : γ} {B' : Book p} (e : B'.signed = B.signed) :
      Tracks C (fun (r : γ × Book p) k l => k ∧ ∀ m ∈ l, m ∈ r.2.signed) (pure (r, B')) k l := ⟨hk, e ▸ h⟩
  have same' {γ : Type} {r : γ × Book p} (e : r.2.signed = B.signed) :
      Tracks C (fun (r : γ × Book p) k l => k ∧ ∀ m ∈ l, m ∈ r.2.signed) (pure r) k l := ⟨hk, e ▸ h⟩
  cases x with
  | key | erase | forget | close | restart => exact same rfl
  | nonce | kit => simp only [Book.act]; split_ifs; exacts [same rfl, ⟨hk, fun _ => ⟨.inl hk, h⟩⟩]
  | commit => simp only [Book.act]; split_ifs; exacts [⟨⟨hk, rfl, _, rfl⟩, fun _ => ⟨.inl hk, h⟩⟩, same rfl]
  | plus => exact ⟨hk, fun _ => ⟨.inl hk, h⟩⟩
  | batch | hold | hand | draw | take | void => simp only [Book.act]; exact same' (by split_ifs <;> rfl)
  | list j n msg root pairs named =>
    simp only [Book.act]
    split_ifs
    · exact ⟨hk, fun _ => ⟨.inl hk, fun m hm => List.mem_cons.2 ((List.mem_cons.1 hm).imp_right (h m))⟩⟩
    · exact ⟨hk, fun _ => ⟨.inl hk, fun m hm => List.mem_cons.2 ((List.mem_cons.1 hm).imp_right (h m))⟩⟩
    · exact ⟨hk, fun _ => ⟨.inl hk, h⟩⟩
    · exact same rfl
  | seeds | respond | «show» =>
    refine same' (onList_signed _ _ _ fun o B' e => ?_)
    split_ifs at e <;> cases e <;> rfl
  | spend => exact same (by split <;> rfl)
  | step j n numbers count said =>
    simp only [Book.act]
    cases B.lists j n with
    | none => exact same rfl
    | some o =>
      simp only [Option.elim_some]
      split
      · split_ifs
        · refine (calm_mapM (tracks_pick _ _ _) _ k l hk).bind ?_
          rintro π k' _ ⟨hk', rfl⟩
          split_ifs <;> exact ⟨hk', h⟩
        · exact same rfl
      · exact same rfl
  | number n i π =>
    simp only [Book.act]
    cases B.records n with
    | none => exact same rfl
    | some r =>
      simp only [Option.elim_some]
      split_ifs
      exacts [⟨hk, fun _ => ⟨.inl hk, h⟩⟩, same rfl]
  | ask v =>
    simp only [Book.act]
    cases B.records v.list.coin with
    | none => exact same rfl
    | some r =>
      simp only [Option.elim_some]
      cases r.numbers r.asked with
      | none => exact same rfl
      | some y =>
        simp only [Option.elim_some]
        split_ifs
        exacts [⟨hk, fun _ => ⟨.inl hk, h⟩⟩, same rfl]

theorem tracks_step (gate : Prop) (x : Call p) {B : Book p} {k : Prop} {l} (h : Tied B k l) :
    Tracks C (fun r k l => Tied r.2 k l) (Book.step C Cs Q gate x B) k l := by
  unfold Book.step
  split
  · rename_i pk e
    have := (tracks_act (C := C) (Cs := Cs) (Q := Q) gate pk x (h.1 (by simp [e])) h.2).bind (f := pure)
      (P' := fun r k l => Tied r.2 k l) fun r k l i => ⟨fun _ => i.1, i.2⟩
    rwa [bind_pure] at this
  · split
    · split_ifs
      exacts [h, ⟨trivial, fun r => ⟨.inr, h.2⟩⟩]
    · exact h

theorem tracks_around (A : Adversary p α) : Tracks C (fun r k l => Tied r.2 k l) (around C Cs Q A) False [] := by
  unfold around
  suffices ∀ (B : Book p) k l, Tied B k l → Tracks C (fun r k l => Tied r.2 k l) (A.serve _ B) k l from this _ _ _ ⟨fun e => e rfl, nofun⟩
  induction A with
  | ret a => exact fun B k l h => h
  | draw q f ih => exact fun B k l h b => ih b B k l h
  | ask x f ih =>
    intro B k l h
    rcases x with x | x
    · exact ⟨trivial, fun r => ih r B _ _ ⟨fun e => .inl (h.1 e), h.2⟩⟩
    · have := (tracks_step (C := C) (Cs := Cs) (Q := Q) (B.Lets C x) x h).bind (f := fun r => pure (r, r.2))
        (P' := fun (r : (x.Reply × Book p) × Book p) k l => Tied r.2 k l) fun r k l i => i
      exact this.bind fun r k l i => ih r.1 r.2 k l i

theorem tells_serve {P : α → Prop → List Bytes → Prop} {F : α × Link p → (Bytes × Sig) × Prop}
    (hF : ∀ r k l, P r.1 k l → (F r).2 → k ∧ (F r).1.1 ∉ l) {c : Code p α} {k k' : Prop} {l l'} (h : Tracks C P c k l) (hk : k → k')
    (hl : ∀ m ∈ l', m ∈ l) (s : Link p) : Tells (F <$> c.serve adapt s) k' l' := by
  induction c generalizing k k' l l' s with
  | ret a => exact fun ok => ⟨hk (hF (a, s) k l h ok).1, fun m => (hF (a, s) k l h ok).2 (hl _ m)⟩
  | draw q f ih => exact fun b => ih b (h b) hk hl s
  | ask x f ih =>
    have plain (r) (e : ¬ shows x r) (s) : Tells (F <$> (f r).serve adapt s) k' l' :=
      ih r (h.2 r) (fun i => hk (i.resolve_right e)) (fun m hm => List.mem_append_right _ (hl m hm)) s
    rcases x with x | x
    · exact fun r => plain r id s
    cases x with
    | key => exact fun r => ih r (h.2 r) (fun i => i.imp_left hk) hl _
    | nonce | kit | seed | number | verdict => exact fun r => plain _ id _
    | commit x a D split =>
      simp only [Prog.serve, adapt]
      split_ifs
      exacts [fun r => plain _ id _, fun r => plain _ id _]
    | plus e L i =>
      simp only [Prog.serve, adapt]
      split
      · split_ifs
        exacts [fun r => plain _ id _, fun r => plain _ id _]
      · exact fun r => plain _ id _
    | complete L j known =>
      intro u
      cases known with
      | none => exact plain _ id _
      | some v => exact fun _ κ => ih _ (h.2 _) (fun i => hk (i.resolve_right id)) (fun m hm => List.mem_cons.2 ((List.mem_cons.1 hm).imp_right (hl m))) _

theorem stepTells : StepTells := fun p C Cs Q A => by
  refine tells_serve (P := fun r k l => Tied r.2 k l) ?_ (tracks_around (C := C) A) id (fun _ => id) {}
  exact fun _ _ _ i ok => ⟨i.1 ok.1, fun m => ok.2 (i.2 _ m)⟩

end LargeFew.Ideal
