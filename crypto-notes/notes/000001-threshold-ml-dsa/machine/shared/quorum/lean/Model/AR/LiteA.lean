import Model.AR.SimA
/-! What each call does to handles, keys and labels. -/
namespace E2E.AR.Li
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {α β : Type}
attribute [local irreducible] unifT

def kp : KemQ K.toKem → Party | .ek p => p | .enc p => p | .dec p _ => p
/-- Only keys of parties in A are asked for, and p holds at the end. -/
def KA (A : Party → Prop) (p : α → Prop) : KP K α → Prop
  | .ret x => p x
  | .ask q k => A (kp q) ∧ ∀ a, KA A p (k a)
  | .coin _ k => ∀ b, KA A p (k b)
section
variable {A : Party → Prop} {p : α → Prop} {s : ISt K}
theorem ka_fail : KA A p (Prog.fail : KP K α) := fun b => b.elim
theorem ka_ite {c : Prop} {d : Decidable c} {a b : KP K α} (ha : KA A p a) (hb : KA A p b) : KA A p (@ite _ c d a b) := by
  split <;> assumption
theorem ka_under {n c f} (h : ∀ t b, t.names = s.names → KA A p (f t b)) : KA A p (s.under n c f) := fun _ => h _ _ rfl
theorem ka_call {c f} (h : ∀ t b, t.names = s.names → KA A p (f t b)) : KA A p (s.call c f) := by
  unfold ISt.call; split
  · exact ka_under h
  · exact h _ _ rfl
  · exact fun _ => ka_ite ka_fail (h _ _ rfl)
  · exact fun _ => ka_ite ka_fail (h _ _ rfl)
  · exact fun _ => h _ _ rfl
theorem ka_half {n c f} (h : ∀ t b, t.names = s.names → KA A p (f t b)) : KA A p (s.half n c f) := by
  unfold ISt.half; split
  · exact ka_call fun _ _ e => h _ _ e
  · exact h _ _ rfl
theorem ka_reveal (l) {f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact h _ rfl
  | cons x l ih => exact ka_ite ka_fail (ih h)
theorem ka_expose {n f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (s.expose n f) :=
  ka_ite (h _ rfl) fun _ => ka_reveal _ h
theorem ka_exposeAll (l) {f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact h _ rfl
  | cons x l ih => exact ka_expose fun _ e => ih fun t e' => h t (e'.trans e)
theorem ka_tie {a b f} (h : ∀ t d, t.names = s.names → KA A p (f t d)) : KA A p (s.tie a b f) :=
  ka_ite (h _ _ rfl) (ka_ite (fun _ => h _ _ rfl) (ka_expose fun _ e => ka_expose fun _ e' => h _ _ (e'.trans e)))
theorem ka_tieAll (l) {f} (h : ∀ t d, t.names = s.names → KA A p (f t d)) : KA A p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact h _ _ rfl
  | cons x l ih => exact ka_tie fun _ _ e => ih fun t _ e' => h t _ (e'.trans e)
theorem ka_comps {th i w} (l) {f} (h : ∀ t d, t.names = s.names → KA A p (f t d)) : KA A p (ISt.comps th i w l s f) := by
  induction l generalizing s f with
  | nil => exact h _ _ rfl
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    cases n with
    | val v => exact ka_call fun _ _ e => ih fun t _ e' => h t _ (e'.trans e)
    | _ => exact ih fun t _ e => h t _ e
theorem ka_unlock {cd n f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (s.unlock cd n f) := by
  unfold ISt.unlock; split
  · exact ka_exposeAll _ fun _ e => ka_ite ka_fail (h _ e)
  · exact h _ rfl
theorem ka_unlockAll {cd} (l) {f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact h _ rfl
  | cons x l ih => exact ka_unlock fun _ e => ih fun t e' => h t (e'.trans e)
theorem ka_send {cd n c f} (h : ∀ t b, t.names = s.names → KA A p (f t b)) : KA A p (s.send cd n c f) := by
  unfold ISt.send; split
  · exact h _ _ rfl
  · exact fun _ => ka_reveal _ fun _ e => ka_unlockAll _ fun t e' => h t _ (e'.trans e)
theorem ka_sendAll {cd} (l) {f} (h : ∀ t, t.names = s.names → KA A p (f t)) : KA A p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact h _ rfl
  | cons x l ih => exact ka_send fun _ _ e => ih fun t e' => h t (e'.trans e)
end
def hOf : BA K → Option Nat | .h n => some n | .ct _ n => some n | _ => none
/-- Names grow, and a handle that is given is new. -/
def Nm (n : Nat) (r : BA K × ISt K) : Prop := n ≤ r.2.names.length ∧ ∀ h, hOf r.1 = some h → n ≤ h ∧ h < r.2.names.length
def who : BQ K → Option Party | .ek p => some p | .enc _ _ _ _ p => some p | .dec p _ => some p | _ => none
section
variable {A : Party → Prop} {s t : ISt K}
theorem nm_push (e : t.names = s.names) (n) {a : BA K} (ha : hOf a = some t.names.length) : Nm s.names.length (a, t.push n) := by
  have : (t.push n).names.length = s.names.length + 1 := by simp [ISt.push, e]
  refine ⟨by dsimp only; omega, fun h q => ?_⟩
  dsimp only at q ⊢; rw [ha, e] at q; cases q; omega
theorem ka_give (e : t.names = s.names) (n) : KA A (Nm s.names.length) (t.give n) := nm_push e n rfl
theorem ka_again (e : t.names = s.names) (c) : KA A (Nm s.names.length) (t.again c) := nm_push e _ rfl
theorem ka_ret (e : t.names = s.names) {a : BA K} (ha : hOf a = none) : KA A (Nm s.names.length) (.ret (a, t) : KP K _) :=
  ⟨Nat.le_of_eq (congrArg _ e.symm), fun _ q => by rw [ha] at q; cases q⟩
end
theorem ka_boxI (cd kem) (s : ISt K) (q : BQ K) : KA (who q = some ·) (Nm s.names.length) (boxI cd kem s q) := by
  cases q with
  | hash x => exact fun _ => ⟨Nat.le_refl _, nofun⟩
  | ro c => exact ka_call fun _ _ e => ka_ret e rfl
  | ek p => exact ⟨rfl, fun a => by cases a <;> first | exact ⟨Nat.le_refl _, nofun⟩ | exact ka_fail⟩
  | mention y => exact ⟨Nat.le_refl _, nofun⟩
  | tell h => exact ka_ret rfl (by split <;> rfl)
  | hedge p => exact ka_give rfl _
  | derive h c =>
    simp only [boxI]; split
    · exact ka_call fun _ _ e => ka_give e _
    · exact ka_ite (ka_give rfl _) (ka_under fun _ _ e => ka_give e _)
    · split <;> exact ka_give rfl _
    · exact ka_give rfl _
  | enc sv tk i j p =>
    simp only [boxI]; split
    · exact ka_again rfl _
    · exact ⟨rfl, fun a => by cases a <;> first | exact ka_fail | exact ka_ite ka_fail (ka_again (by rfl) _)⟩
  | encTo sv tk i j e =>
    simp only [boxI]; split
    · exact ka_again rfl _
    · exact fun _ => ka_again (by rfl) _
  | dec p ct =>
    refine ⟨rfl, fun a => ?_⟩
    dsimp only; split
    · exact ka_give (by rfl) _
    · exact ka_give (by rfl) _
    · exact ka_fail
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine ka_half fun _ _ e => ka_half fun _ _ e' => ?_
    split <;> exact ka_give (e'.trans e) _
  | eval h c =>
    simp only [boxI]; split
    · exact ka_call fun _ _ e => ka_ret e rfl
    · exact ka_send fun _ _ e => ka_ret e rfl
    · split
      · exact ⟨Nat.le_refl _, nofun⟩
      · exact fun _ => ka_ite ka_fail ⟨Nat.le_refl _, nofun⟩
    · exact ka_under fun _ _ e => ka_ret e rfl
  | check h c n tag =>
    simp only [boxI]; split
    · exact ka_call fun _ _ e => ka_ret e rfl
    · exact ⟨Nat.le_refl _, nofun⟩
  | vkey th i w l =>
    exact ka_comps _ fun _ _ e => ka_ite (ka_give (by exact e) _) (ka_ite (ka_give e _) (ka_sendAll _ fun _ e' => ka_give (by exact e'.trans e) _))
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact ka_exposeAll _ fun _ e => ka_call fun _ _ e' => ka_ret (e'.trans e) rfl
    · exact ⟨Nat.le_refl _, nofun⟩
    · exact fun _ => ⟨Nat.le_refl _, nofun⟩
    · exact ka_ite (ka_tieAll _ fun _ _ e => ka_ret (by exact e) rfl) (ka_exposeAll _ fun _ e => ka_ret (by exact e) rfl)
  | sum sk b => exact ⟨Nat.le_refl _, nofun⟩
theorem ka_early (cd kem) (s : ISt K) (q : BQ K) : KA (who q = some ·) (Nm s.names.length) (RO.early (boxI cd kem) s q) := by
  cases q with
  | check h c n tag => exact ka_ite (fun _ => ka_ite ka_fail ⟨Nat.le_refl _, nofun⟩) (ka_boxI ..)
  | eval h c => exact ka_ite (fun _ => ⟨Nat.le_refl _, nofun⟩) (ka_boxI ..)
  | _ => exact ka_boxI cd kem s _

abbrev Keys (K : Kem1) := Party → Option (K.EK × K.DK)
def KStep (A : Party → Prop) (f g : Keys K) : Prop := (∀ q, (f q).isSome → (g q).isSome) ∧ ∀ q, (g q).isSome → (f q).isSome ∨ A q
theorem KStep.refl (A) (f : Keys K) : KStep A f f := ⟨fun _ h => h, fun _ h => .inl h⟩
theorem KStep.trans {A} {f g h : Keys K} (a : KStep A f g) (b : KStep A g h) : KStep A f h :=
  ⟨fun q u => b.1 q (a.1 q u), fun q u => (b.2 q u).elim (a.2 q) .inr⟩
theorem KStep.mono {A B : Party → Prop} {f g : Keys K} (a : KStep A f g) (h : ∀ q, A q → B q) : KStep B f g :=
  ⟨a.1, fun q u => (a.2 q u).imp id (h q)⟩
theorem no_zero {x : α} (h : (Dist.zero : Dist α).Supp x) : False := by obtain ⟨_, a, _⟩ := h; cases a
theorem with_key {nk} {s : RO.KSt K.toKem} {p f} {r : α} (h : (withKey K.toKem nk s p f).Supp r) :
    ∃ t k, KStep (· = p) s.keys t.keys ∧ (t.keys p).isSome ∧ (f t k).Supp r := by
  unfold withKey at h; split at h
  · next k e => exact ⟨s, k, .refl .., by rw [e]; rfl, h⟩
  · split at h
    · exact (no_zero h).elim
    · obtain ⟨k, _, h⟩ := supp_bind h
      refine ⟨_, k, ⟨fun q u => ?_, fun q u => ?_⟩, by simp [upd], h⟩ <;> by_cases c : q = p <;> simp_all [upd]
theorem kem_step {nk cm} {s : RO.KSt K.toKem} {q r} (h : ((kemSys K.toKem nk cm false).step s q).Supp r) :
    KStep (· = kp q) s.keys r.2.keys ∧ (r.2.keys (kp q)).isSome := by
  cases q <;> obtain ⟨t, k, a, b, h⟩ := with_key h
  · rw [supp_pure h]; exact ⟨a, b⟩
  · split at h
    · exact (no_zero h).elim
    · obtain ⟨_, _, h⟩ := supp_bind h
      obtain ⟨_, _, h⟩ := supp_map h
      rw [h]; exact ⟨a, b⟩
  · rw [supp_pure h]; exact ⟨a, b⟩
theorem kemX_step {nk cm} {s : AK.KX K} {q r} (h : (AK.kemX K nk cm s q).Supp r) : KStep (· = kp q) s.1.keys r.2.1.keys := by
  cases q with
  | enc p =>
    obtain ⟨t, k, a, b, h⟩ := with_key h
    split at h
    · exact (no_zero h).elim
    · obtain ⟨_, _, h⟩ := supp_bind h
      obtain ⟨_, _, h⟩ := supp_map h
      rw [h]; exact a
  | _ => obtain ⟨u, a, h⟩ := supp_map h; rw [h]; exact (kem_step a).1
theorem KA.run {τ : Type} {st : Step τ (KemQ K.toKem) (KemA K.toKem)} (key : τ → Keys K)
    (H : ∀ s q r, (st s q).Supp r → KStep (· = kp q) (key s) (key r.2)) {A p} {T : KP K α} (h : KA A p T) {s r}
    (hr : (T.run st s).Supp r) : p r.1 ∧ KStep A (key s) (key r.2) := by
  induction T generalizing s with
  | ret x => rw [supp_pure hr]; exact ⟨h, .refl ..⟩
  | ask q f ih =>
    obtain ⟨u, hu, hr⟩ := supp_bind hr
    exact ⟨(ih u.1 (h.2 _) hr).1, ((H _ _ _ hu).mono fun _ e => e ▸ h.1).trans (ih u.1 (h.2 _) hr).2⟩
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr

def whoX : AK.BQX K → Option Party | .q x => who x | .key p => some p | _ => none
structure Lo (A : Party → Prop) (x y : SB K) : Prop where
  len : x.1.names.length ≤ y.1.names.length
  keys : KStep A x.2.keys y.2.keys
theorem Lo.refl (A) (x : SB K) : Lo A x x := ⟨Nat.le_refl _, .refl ..⟩
theorem Lo.trans {A} {x y z : SB K} (a : Lo A x y) (b : Lo A y z) : Lo A x z := ⟨Nat.le_trans a.len b.len, a.keys.trans b.keys⟩
variable {bx : ISt K → BQ K → KP K (BA K × ISt K)} (hb : ∀ s q, KA (who q = some ·) (Nm s.names.length) (bx s q)) {nk cm : Nat}
include hb
theorem kx_step {x : SB K} {q r} (h : (kx bx nk cm x q).Supp r) : Lo (whoX q = some ·) x r.2 ∧
    ∀ a n, r.1 = .a a → hOf a = some n → x.1.names.length ≤ n ∧ n < r.2.1.names.length := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  have go : ∀ {T : KP K (BA K × ISt K)}, KA (whoX q = some ·) (Nm x.1.names.length) T →
      ((T.run (AK.kemX K nk cm) (x.2.toKSt, x.2.log)).map fun r => (AK.BAX.a r.1.1, r.1.2, r.2)).Supp u →
      (x.1.names.length ≤ u.2.1.names.length ∧ KStep (whoX q = some ·) x.2.keys u.2.2.1.keys) ∧
        ∀ a n, u.1 = .a a → hOf a = some n → x.1.names.length ≤ n ∧ n < u.2.1.names.length := fun a b => by
    obtain ⟨v, b', rfl⟩ := supp_map b
    obtain ⟨c, d⟩ := a.run (st := AK.kemX K nk cm) (fun s : AK.KX K => s.1.keys) (fun _ _ _ => kemX_step) b'
    exact ⟨⟨c.1, d⟩, fun _ n e => by cases e; exact c.2 n⟩
  suffices g : (x.1.names.length ≤ u.2.1.names.length ∧ KStep (whoX q = some ·) x.2.keys u.2.2.1.keys) ∧
        ∀ a n, u.1 = .a a → hOf a = some n → x.1.names.length ≤ n ∧ n < u.2.1.names.length from ⟨⟨g.1.1, g.1.2⟩, g.2⟩
  simp only [AK.boxX] at hu
  split at hu
  · split at hu
    · exact (no_zero hu).elim
    · exact go (hb x.1 (.enc ..)) hu
  · obtain ⟨v, b, rfl⟩ := supp_map hu
    obtain ⟨c, d⟩ := (hb ..).run (fun s : RO.KSt K.toKem => s.keys) (fun _ _ _ h => (kem_step h).1) b
    exact ⟨⟨c.1, d⟩, fun _ n e => by cases e; exact c.2 n⟩
  · exact go (ka_give rfl _) hu
  · exact go (ka_give rfl _) hu
  · exact go (ka_give rfl _) hu
  · exact go (ka_expose fun _ e => ka_ret e rfl) hu
  · split at hu
    · exact (no_zero hu).elim
    · split at hu
      · exact go (ka_again rfl _) hu
      · exact go (ka_again (by rfl) _) hu
  · rw [supp_pure hu]; exact ⟨⟨Nat.le_refl _, .refl ..⟩, nofun⟩
  · obtain ⟨t, k, a, _, hu⟩ := with_key hu
    rw [supp_pure hu]; exact ⟨⟨Nat.le_refl _, a.mono fun _ e => congrArg some e.symm⟩, nofun⟩
  · rw [supp_pure hu]; exact ⟨⟨Nat.le_refl _, .refl ..⟩, nofun⟩

end E2E.AR.Li
