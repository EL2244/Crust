import Cost.Proof.Wire
/-! # Routines that use no private oracle -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Library}

/-- Code of pairs, tests, operations and calls below. -/
def Code.simple : Code → Bool
  | .pair f g | .comp f g => f.simple && g.simple | .ite b t e => b.simple && t.simple && e.simple
  | .id | .fst | .snd | .num _ | .op _ | .ask => true | _ => false
def Below : Run β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Below (k b) | .ask x k => x.isLeft ∧ ∀ r, Below (k r)
theorem Below.bind {f : α → Run β} (h' : ∀ a, Below (f a)) : ∀ {p : Run α}, Below p → Below (p.bind f)
  | .ret a, _ => h' a | .draw _ _, h => fun b => bind h' (h b) | .ask _ _, h => ⟨h.1, fun r => bind h' (h.2 r)⟩
theorem Below.map {p : Run α} (f : α → β) (h : Below p) : Below (p.bind fun a => .ret (f a)) :=
  Below.bind (f := fun a => .ret (f a)) (fun _ => trivial) h
theorem below_run (E : Library) (c : Code) : c.simple → ∀ v, Below (run E c v) := by
  induction c with
  | id | fst | snd | num | op => exact fun _ _ => trivial
  | ask => exact fun _ _ => ⟨rfl, fun _ => trivial⟩
  | pair f g ih ih' =>
    intro h v; simp only [Code.simple, Bool.and_eq_true] at h
    exact (ih h.1 v).bind fun _ => (ih' h.2 v).map _
  | comp f g ih ih' =>
    intro h v; simp only [Code.simple, Bool.and_eq_true] at h
    exact (ih' h.2 v).bind fun y : Val × ℕ => (ih h.1 y.1).map fun z : Val × ℕ => (z.1, y.2 + z.2 + 1)
  | ite b t e ih ih' ih'' =>
    intro h v; simp only [Code.simple, Bool.and_eq_true] at h
    exact (ih h.1.1 v).bind fun _ => Below.map _ (by split_ifs; exacts [ih'' h.2 v, ih' h.1.2 v])
  | loop | draw | keep | box | serve => exact nofun
theorem plain_left {o} : ∀ {p : Run β} {k}, Law.Plain o p k → Below p → Law.Plain Sum.isLeft p k
  | .ret _, _, _, _ => trivial
  | .ask _ _, _, h, u => ⟨u.1, h.2.1, fun r => plain_left (h.2.2 r) (u.2 r)⟩
theorem plain_wider {o o' : Q → Bool} (e : ∀ x, o x → o' x) : ∀ {p : Prog Q R α} {k}, Law.Plain o p k → Law.Plain o' p k
  | .ret _, _, _ => trivial
  | .ask x _, _, h => ⟨e x h.1, h.2.1, fun r => plain_wider e (h.2.2 r)⟩
theorem plain_unmap {o : Q → Bool} {f : α → β} : ∀ {p : Prog Q R α} {k}, Law.Plain o (f <$> p) k → Law.Plain o p k
  | .ret _, _, _ => trivial
  | .ask _ _, _, h => ⟨h.1, h.2.1, fun r => plain_unmap (h.2.2 r)⟩
theorem pointwise_wider {o : Q → Bool} {V : Q' ⊕ Z → Type} {k} {h : (x : Q) → σ → Prog (Q' ⊕ Z) V (R x × σ)}
    (u : Law.Pointwise o Sum.isLeft k h) : Law.Pointwise o (Sum.elim (fun _ => true) fun _ => true) k h := fun x s hx =>
  let ⟨f, p, e⟩ := u x s hx; ⟨f, plain_wider (fun | .inl _, _ | .inr _, _ => rfl) p, e⟩
/-- The layer of a reduction whose routine is simple calls only the oracles below. -/
theorem Reduction.pointwise_below {I I' α' : Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
    [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (M : Reduction) (o : Q → Bool) {k : ℕ} {m} (h : Plain m M.ans k)
    (hs : M.ans.simple) : Law.Pointwise o Sum.isLeft k
      (M.layer (I := I) (R := R) (α := α) (I' := I') (R' := R') (α' := α') E o).host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (plain_left (h.out E _) (below_run E _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨rfl, Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link E M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
end Cost
