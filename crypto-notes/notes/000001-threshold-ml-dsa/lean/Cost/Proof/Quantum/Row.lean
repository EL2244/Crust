import Cost.Statement.Quantum
import Quantum.Proof.BaseTop
/-! # The proof of Row -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum Matrix
open Data (code)
variable {I Q α I' Q' α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type} [∀ x, Data (R' x)] {S : Regs}
  {E : Library} {ρ g : ℕ} {c : Q' ⊕ ℕ × Val → Bool}

/-! ## Paths whose replies fit -/
theorem Along.imp {P P' : β → ℕ → Prop} (H : ∀ a m, P a m → P' a m) :
    ∀ {p : Low R' β} {m}, Along E ρ c p m P → Along E ρ c p m P'
  | .ret _, _, h => H _ _ h
  | .draw _ _, _, h => fun b hb => Along.imp H (h b hb)
  | .ask _ _, _, h => fun r hr => Along.imp H (h r hr)
theorem along_bind {P : γ → ℕ → Prop} {f : β → Low R' γ} : ∀ {p : Low R' β} {m},
    Along E ρ c (p.bind f) m P ↔ Along E ρ c p m fun a m => Along E ρ c (f a) m P
  | .ret _, _ => Iff.rfl
  | .draw _ _, _ => forall₂_congr fun _ _ => along_bind
  | .ask _ _, _ => forall₂_congr fun _ _ => along_bind
theorem along_map {P : γ → ℕ → Prop} {f : β → γ} {p : Low R' β} {m} :
    Along E ρ c (f <$> p) m P ↔ Along E ρ c p m fun a m => P (f a) m := along_bind
theorem along_plain {a : Q' ⊕ ℕ × Val → Bool} {P : β → ℕ → Prop} : ∀ {p : Low R' β} {k m}, Law.Plain a p k →
    (∀ b j, j ≤ k → P b (m + j)) → Along E ρ c p m P
  | .ret b, _, _, _, H => H b 0 (Nat.zero_le _)
  | .draw .., _, _, h, _ => h.elim
  | .ask z _, k, m, h, H => fun r _ => along_plain (h.2.2 r) fun b j hj => by
    have := Bool.toNat_le (c z); have := h.2.1
    rw [add_assoc]; exact H b _ (by omega)
variable [Data Q']
/-- Each marked call of a run pays g or more, so the tolls bound the count. -/
theorem along_of_ends (hg : ∀ z, c z → g ≤ E.toll (z.map code id)) {P P' : β → ℕ → Prop} : ∀ {p : Run β} {u m},
    Ends R' E ρ P p u → (∀ a u' j, P a u' → u + g * j ≤ u' → P' a (m + j)) → Along E ρ c (R' := R') (p.via fun
      | .inl v => if h : Codes Q' v then code <$> call (R := Two R' fun _ => Val) (Sum.inl h.choose) else pure (.num 0)
      | .inr z => call (R := Two R' fun _ => Val) (Sum.inr z)) m P'
  | .ret a, u, _, h, H => H a u 0 h le_rfl
  | .draw _ _, _, _, h, H => fun b hb => along_of_ends hg (h b hb) H
  | .ask (.inl v) k, u, m, h, H => by
    refine along_bind.2 ((congrArg (Along E ρ c · m _) (dif_pos h.1)).mpr fun r hr => ?_)
    refine along_of_ends hg (h.2 _ h.1.choose_spec r hr) fun a u' j hP hu => ?_
    rw [add_assoc]; refine H a u' _ hP ?_
    have e : E.toll ((Sum.inl h.1.choose : Q' ⊕ ℕ × Val).map code id) = E.toll (.inl v) := congrArg (E.toll <| .inl ·) h.1.choose_spec
    cases hc : c (.inl h.1.choose)
    · simp only [Bool.toNat_false, zero_add]; omega
    · have := hg _ hc; simp only [Bool.toNat_true, mul_add, mul_one]; omega
  | .ask (.inr z) k, u, m, h, H => fun r hr => by
    refine along_of_ends hg (h r hr) fun a u' j hP hu => ?_
    rw [add_assoc]; refine H a u' _ hP ?_
    cases hc : c (.inr z)
    · simp only [Bool.toNat_false, zero_add]; omega
    · have : g ≤ E.toll (.inr z) := hg _ hc
      simp only [Bool.toNat_true, mul_add, mul_one]; omega
theorem along_of_pays (hg : ∀ z, c z → g ≤ E.toll (z.map code id)) (h0 : 0 < g) {d : Code} {v : Val} {u n m : ℕ}
    {P : Val → ℕ → Prop} {P' : Val × ℕ → ℕ → Prop} (h : Pays R' E ρ d v u n P)
    (H : ∀ a n' j, P a.1 n' → j + n' / g ≤ n / g → P' a (m + j)) : Along E ρ c (link (R' := R') E d v) m P' :=
  along_of_ends hg h fun a u' j hP hu => H a _ j hP.2 (by
    rw [add_comm, ← Nat.add_mul_div_left _ _ h0]; exact Nat.div_le_div_right (by have := hP.1; omega))

/-! ## The reduction as a wrap -/
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α']
  [Nonempty α'] {M : Reduction} {o : Q → Bool} {A : Attacker I Q R α} {i : I'} {below : Q' → Bool} {k j q d h b : ℕ}
theorem wrap_ok (i : I') (hk : Law.Pointwise o (Sum.elim below fun _ => true) k (M.layer E o : Layer I R α I' R' α').host) :
    (wrap I α α' R R' E M o i).Ok o below k := fun s x hx => by
  have e : (M.layer E o : Layer I R α I' R' α').host x s = (·, s) <$> (keeps R R' E M).ans s x :=
    (if_pos hx).trans (Functor.map_map (fun r : Val × ℕ => (decode r.1 : R x)) (·, s) _).symm
  obtain ⟨f, hf, e'⟩ := hk x s hx
  exact ⟨e, (plain_map (·, s)).1 ((e.symm.trans e').symm ▸ (plain_map (·, s)).2 hf)⟩
omit [∀ x, Data (R' x)] [Data Q'] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] in
theorem serve_via {G : Type} {RG : G → Type} {u : (x : Q) → σ → Prog G RG (R x × σ)} {a : (x : Q) → Prog G RG (R x)} {s : σ}
    (e : ∀ x, o x → u x s = (·, s) <$> a x) : ∀ {f : Prog Q R β} {j}, Law.Plain o f j → Prod.fst <$> f.serve u s = f.via a
  | .ret _, _, _ => rfl
  | .draw .., _, h => h.elim
  | .ask x f, _, h => by
    show Prod.fst <$> (u x s).bind _ = (a x).bind _
    rw [e x h.1, Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext fun r => serve_via e (h.2.2 r))
theorem lifted (hA : A.Caps o j q d h)
    (hk : Law.Pointwise o (Sum.elim below fun _ => true) k (M.layer E o : Layer I R α I' R' α').host) :
    Lifted α' R' E M o A i below k j q d :=
  have w := wrap_ok i hk
  have B := builds I Q Q' α α' R R' _ _ A A.shadow o _ j k q d h w hA fun _ => .refl _
  ⟨B.1, B.2.1, B.2.2.1, w, fun s _ => serve_via fun x hx => (w s x hx).1⟩

/-! ## The live branches -/
variable {ok : Val → Prop}
omit [Data I] [Nonempty I] [Data I'] [Nonempty α'] in
theorem own_ok : ∀ {p : Prog Q R α} {s n}, M.Own α' R' E o ρ b ok p s n → ok s
  | .ret _, _, _, h | .draw .., _, _, h | .ask .., _, _, h => h.1
omit [Data I] [Nonempty I] [Data I'] [Nonempty α'] in
theorem own_leaves {f : γ → Prog Q R α} {s n} : ∀ {p : Prog Q R γ}, Quantum.Live.Marked o p →
    M.Own α' R' E o ρ b ok (p.bind f) s n → Leaves (fun v => M.Own α' R' E o ρ b ok (f v) s n) p
  | .ret _, _, h => h
  | .draw .., hp, _ => hp.elim
  | .ask _ _, hp, h => fun r => own_leaves (hp.2 r) (((if_pos hp.1).mp h.2) r)
theorem live_of_own (hg : ∀ z, c z → g ≤ E.toll (z.map code id)) (h0 : 0 < g) (hw : (wrap I α α' R R' E M o i).Ok o below k)
    {N : ℕ} {t : Tree S Q R α} : ∀ {q d h ψ s n m}, t.Caps o (Law.Plain o · j) q d h →
    M.Own α' R' E o ρ b ok (t.shadow ψ) s n → m + n / g + k * h ≤ N →
    Live E ρ c ok N (wrap I α α' R R' E M o i).host (wrap I α α' R R' E M o i).last t ψ s m := by
  induction t with intro q d h ψ s n m ht u l
  | ret a => exact ⟨u.1, along_map.2 (along_of_pays hg h0 u.2 fun _ _ _ _ he => by have := le_of_add_le_left he; omega)⟩
  | draw p f ih => exact ⟨u.1, fun x hx => ih x (ht x hx) (u.2 x hx) l⟩
  | ask x f ih =>
    refine ⟨u.1, ?_⟩
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (congrArg (Along E ρ c · m _) (hw s x hx).1).mpr (along_map.2 (along_plain (hw s x hx).2 fun r e he => ?_))
      refine ih r (ht.2 r) ((if_pos hx).mp u.2 r) ?_
      simp only [hx, Bool.toNat_true, Nat.add_sub_cancel]; rw [mul_add, mul_one] at l; omega
    · refine (congrArg (Along E ρ c · m _) (if_neg hx)).mpr (along_map.2 (along_of_pays hg h0 ((if_neg hx).mp u.2) ?_))
      refine fun a n' e hP he => ih _ (ht.2 _) hP.2 ?_
      simp only [hx, Bool.toNat_false, Nat.sub_zero]; omega
  | act _ op f ih => exact ⟨u.1, fun x hx => ih x (ht.2 x) (u.2 x hx) l⟩
  | layer e f t ih =>
    exact ⟨own_ok u, Quantum.Live.imp (own_leaves (Quantum.Live.marked_every fun x => Quantum.Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv l⟩
omit [Data Q'] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] in
theorem Live.imp {ok ok' : σ → Prop} (H : ∀ s, ok s → ok' s) {n} {h : (x : Q) → σ → Low R' (R x × σ)} {fin : α → σ → Low R' β}
    {t : Tree S Q R α} : ∀ {ψ s m}, Live E ρ c ok n h fin t ψ s m → Live E ρ c ok' n h fin t ψ s m := by
  induction t with intro ψ s m u
  | ret a => exact ⟨H s u.1, u.2⟩
  | draw p k ih => exact ⟨H s u.1, fun b hb => ih b (u.2 b hb)⟩
  | ask x k ih => exact ⟨H s u.1, Along.imp (fun _ _ => ih _) u.2⟩
  | act _ op k ih => exact ⟨H s u.1, fun b hb => ih b (u.2 b hb)⟩
  | layer l f k ih => exact ⟨H s u.1, Quantum.Live.imp u.2 fun _ => ih⟩
theorem Lives.imp {ok' : Val → Prop} (H : ∀ s, ok s → ok' s) {n} (h : Lives α' R' E ρ c M o A i ok n) :
    Lives α' R' E ρ c M o A i ok' n := Along.imp (fun _ _ => Live.imp H) h
theorem lives {ι T : ℕ} (hA : A.Caps o j q d h)
    (hk : Law.Pointwise o (Sum.elim below fun _ => true) k (M.layer E o : Layer I R α I' R' α').host)
    (hT : M.Costs I' α' R' E o ρ b A.shadow ι T ok) (hi : (code i).size ≤ ι) (h0 : 0 < g)
    (hg : ∀ z, c z → g ≤ E.toll (z.map code id)) : Lives α' R' E ρ c M o A i ok (T / g + k * h) :=
  along_map.2 (along_of_pays hg h0 (hT i hi) fun _ _ _ hP he => live_of_own hg h0 (wrap_ok i hk) (hA.2 _) hP.2 (by omega))
theorem row : Row := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hk =>
  ⟨lifted hA hk, fun _ _ _ _ _ hT hi _ _ h0 hg => lives hA hk hT hi h0 hg⟩
end Cost.Superposed
