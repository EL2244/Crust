import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
import MoulinMajority.Witness.Runs.Pass
open Common.Hop
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

def WSpends {Q : Type} {R : Q → Type} {α : Type} (w : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw d k, n, P => ∀ x ∈ d.support, WSpends w (k x) n P
  | .ask q k, n, P => w q ≤ n ∧ ∀ r, WSpends w (k r) (n - w q) P

section
variable {Q : Type} {R : Q → Type} {α β : Type} {w : Q → ℕ}
theorem WSpends.imp {p : Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (h : WSpends w p n P) (i : ∀ a m, P a m → P' a m) :
    WSpends w p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem WSpends.add {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : WSpends w p n P) (c : ℕ) :
    WSpends w p (n + c) fun a m => ∃ j, P a j ∧ m = j + c := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem wspends_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    WSpends w (p.bind f) n P ↔ WSpends w p n fun a m => WSpends w (f a) m P := by
  induction p generalizing n with
  | ret a => rfl
  | draw d k ih => exact forall₂_congr fun b _ => ih b
  | ask q k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem wspends_map {p : Prog Q R α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} :
    WSpends w (f <$> p) n P ↔ WSpends w p n fun a m => P (f a) m := wspends_bind
theorem calls_of_wspends {c : Q → Bool} (hw : ∀ q, (c q).toNat ≤ w q) {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop}
    (h : WSpends w p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => exact ⟨(hw q).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (hw q) n)⟩
theorem wspends_of_calls {c : Q → Bool} (hw : ∀ q, w q ≤ (c q).toNat) {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) :
    WSpends w p n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => exact ⟨(hw q).trans h.1, fun r => by
      have := ih r (h.2 r)
      have e : n - w q = n - (c q).toNat + ((c q).toNat - w q) := by have := h.1; have := hw q; omega
      rw [e]
      exact WSpends.imp (WSpends.add this _) fun _ _ _ => trivial⟩
end

def HostW {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (ok : Q → Prop)
    (I : σ → Prop) (wt : Q → ℕ) (w' : Q' → ℕ) : Prop :=
  ∀ y s, ok y → I s → WSpends w' (h y s) (wt y) fun r _ => I r.2

theorem wspends_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (y : Q) → σ → Prog Q' R' (R y × σ)}
    {ok : Q → Prop} {I : σ → Prop} {wt : Q → ℕ} {w' : Q' → ℕ} (H : HostW h ok I wt w') :
    ∀ (p : Prog Q R α) (s : σ) {n : ℕ} {P : α → ℕ → Prop}, AsksOnly ok p → I s → WSpends wt p n P →
      WSpends w' (p.serve h s) n fun r m => I r.2 ∧ ∃ j ≤ m, P r.1 j := by
  intro p
  induction p with
  | ret a => intro s n P _ hI hp; exact ⟨hI, n, le_rfl, hp⟩
  | draw d k ih => intro s n P hp hI hw; exact fun x hx => ih x s (hp x) hI (hw x hx)
  | ask y k ih =>
    intro s n P hp hI hw
    show WSpends w' ((h y s).bind fun r => (k r.1).serve h r.2) n _
    rw [wspends_bind]
    have e : n = wt y + (n - wt y) := (Nat.add_sub_cancel' hw.1).symm
    rw [e]
    refine WSpends.imp (WSpends.add (H y s hp.1 hI) (n - wt y)) fun r m ⟨j, hr, hm⟩ => ?_
    have := ih r.1 r.2 (hp.2 r.1) hr (hw.2 r.1)
    rw [hm, Nat.add_comm]
    exact WSpends.imp (WSpends.add this j) fun a m' ⟨i, ⟨h1, i', hi', h2⟩, hm'⟩ => ⟨h1, i', by omega, h2⟩

theorem wspends_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (φ : Q → Q') (e : ∀ q, R' (φ q) = R q)
    {w : Q → ℕ} {w' : Q' → ℕ} (hw : ∀ q, w' (φ q) = w q)
    (ρ : (q : Q) → Prog Q' R' (R q)) (hρ : ∀ q, ρ q = Prog.ask (φ q) fun r => Prog.ret (cast (e q) r)) :
    ∀ (p : Prog Q R α) {n : ℕ} {P : α → ℕ → Prop}, WSpends w p n P → WSpends w' (p.via ρ) n P := by
  intro p
  induction p with
  | ret a => intro n P h; exact h
  | draw d k ih => intro n P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n P h
    show WSpends w' ((ρ q).bind fun r => (k r).via ρ) n P
    rw [hρ q]
    exact ⟨(hw q).trans_le h.1, fun r => by rw [hw q]; exact ih _ (h.2 _)⟩
theorem wspends_raise {Z γ : Type} {V : Z → Type} {w : Empty ⊕ Z → ℕ} :
    ∀ (p : Prog (Empty ⊕ Z) (Two Nothing V) γ) {n : ℕ} {P : γ → ℕ → Prop}, WSpends w p n P →
      WSpends (fun z => w (.inr z)) (raise p) n P := by
  intro p
  induction p with
  | ret a => intro n P h; exact h
  | draw d k ih => intro n P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n P h
    rcases q with e | z
    · exact e.elim
    · show WSpends _ ((call z).bind fun r => raise (k r)) n P
      exact ⟨h.1, fun r => ih r (h.2 r)⟩
def liftW {Q'' Z₀ Z : Type} (w : Q'' ⊕ Z → ℕ) : Q'' ⊕ Z₀ ⊕ Z → ℕ
  | .inl x => w (.inl x) | .inr (.inl _) => 0 | .inr (.inr z) => w (.inr z)
theorem wspends_inner {I' Q' α' I'' Q'' α'' Z₀ : Type} {R' : Q' → Type} {R'' : Q'' → Type} (V₀ : Z₀ → Type)
    (M : Layer I' R' α' I'' R'' α'') {okM : Q' → Prop} {I : M.σ → Prop} {wt : Q' → ℕ} {w : Q'' ⊕ M.Z → ℕ}
    (H : HostW M.host okM I wt w) :
    HostW (M.inner V₀) (Sum.elim okM fun _ => True) I (Sum.elim wt fun _ => 0) (liftW w) := by
  intro y s hy hI
  rcases y with x | z
  · show WSpends _ (right (M.host x s)) _ _
    rw [right_eq_via]
    exact wspends_via (fun q : Q'' ⊕ M.Z => match q with | .inl g => (Sum.inl g : Q'' ⊕ Z₀ ⊕ M.Z) | .inr z => .inr (.inr z))
      (fun q => by cases q <;> rfl) (fun q => by cases q <;> rfl) (rightH V₀) (fun q => by cases q <;> rfl) (M.host x s)
      (H x s hy hI)
  · exact ⟨Nat.zero_le _, fun v => hI⟩
theorem wspends_comp {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (U : Layer I R α I' R' α') (M : Layer I' R' α' I'' R'' α'') {okU : Q → Prop} {okIn : Q' ⊕ U.Z → Prop}
    {I : M.σ → Prop} {wIn : Q' ⊕ U.Z → ℕ} {w : Q'' ⊕ U.Z ⊕ M.Z → ℕ} {wt : Q → ℕ} (H : HostW (M.inner U.V) okIn I wIn w)
    (hU : ∀ y su, okU y → AsksOnly okIn (U.host y su) ∧ WSpends wIn (U.host y su) (wt y) fun _ _ => True) :
    HostW (U.comp M).host okU (fun s => I s.2) wt w := by
  intro y s hy hI
  obtain ⟨ha, hw⟩ := hU y s.1 hy
  exact (wspends_map).2 (WSpends.imp (wspends_serve H (U.host y s.1) s.2 ha hI hw) fun r _ h => h.1)
end Refine.MoulinMajorityFull
