import Common.Hops.Proof.PassWeigh
import Graupel.Statement.Reductions.Lifting
import Quantum.Proof.BaseLive
open Quantum
noncomputable section
namespace Graupel.Proof.Solver
open Classical Function Common Quantum Matrix
open Common (Layer Game Sends onBelow)
open Common.Hop (Weigh)
variable {I Q α I' Q' α' Z β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
  {L : Layer I R α I' R' α'} {c : ℕ → ℕ} {A : Attacker I Q R α} {S : Regs} {j q d h n m k : ℕ}

theorem pointwise (hp : L.Profile o o' c) : Law.Pointwise o (oracles o') (c 1) L.host := fun x s hx =>
  let ⟨f, e, w⟩ := hp x s hx; ⟨f, Hop.Pass.weigh_plain (w 1), e⟩
theorem served_alike (hp : L.Profile o o' c) (hA : A.Caps o j q d h) (i : I') :
    Alike (L.run A.shadow i) (alone L.ν (served L A) i) := by
  refine Alike.aside L.ν ?_
  refine (congrArg (Alike _) (shadow_after (L.first i) (fun y => (A.tree y.1).serve L.host L.last y.2) A.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve L.last (hA.2 y.1) (fun _ => stays_plain (pointwise hp)) _ _
theorem served_caps (hp : L.Profile o o' c) (hA : A.Caps o j q d h) (i : I') :
    ((served L A).tree i).Caps (fun _ => false) (Law.Plain (oracles o') · (j * c 1)) q d 0 :=
  caps_after_none fun y => caps_serve _ (hA.2 y.1) (fun _ s u => plain_served (pointwise hp) u s) _

theorem mine_leaves {mark} {p : Prog Q R γ} {f : γ → Prog Q R α} {s} (hp : Live.Marked o p) (u : L.Mine o mark (p.bind f) s n) :
    Leaves (fun v => L.Mine o mark (f v) s n) p := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) (((if_pos hp.1).mp u) r)
theorem live_serve (hp : L.Profile o o' c) {t : _root_.Quantum.Tree S Q R α} {ψ s} (ht : t.Caps o (Law.Plain o · j) q d h)
    (u : L.Mine o (oracles o') (t.shadow ψ) s n) : (t.serve L.host L.last s).Live (oracles o') ψ (n + c 1 * h) := by
  induction t generalizing q d h ψ s n with
  | ret b => exact live_after ((Law.calls_iff.1 u).imp fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + c 1 * h = c 1 + (n + c 1 * (h - (o x).toNat)) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      rw [e]
      refine live_after ?_
      obtain ⟨g, pl, eq⟩ := pointwise hp x s hx
      rw [eq]
      refine Law.spends_map.2 ((Law.calls_iff.1 pl.calls).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) (((if_pos hx).mp u) r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp (mine_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) L.host s
    rw [serve_every fun x => stays_plain (pointwise hp) (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem served_live (hp : L.Profile o o' c) (hA : A.Caps o j q d h) (u : L.Own o (oracles o') A.shadow n) (i : I') :
    ((served L A).tree i).Live (oracles o') A.start (n + c 1 * h) :=
  live_after (Law.Spends.imp (u i) fun y _ v => live_serve hp (hA.2 y.1) v)

theorem plain_silent {f : Prog (Q' ⊕ Z) (Two R' V) β} (u : Law.Plain (oracles o') f k) : Law.Calls (messages o') f 0 := by
  induction f generalizing k with
  | ret a => trivial
  | draw p g ih => exact u.elim
  | ask y g ih =>
    have e : (messages (Z := Z) o' y).toNat = 0 := by
      rcases y with x | z
      · have : o' x = true := u.1
        simp [this]
      · rfl
    exact ⟨e.le, fun r => by rw [e]; exact ih r (u.2.2 r)⟩
theorem alike_bind_spends {mark : Q → Bool} {P : β → ℕ → Prop} {p : Prog Q R β} {f g : β → Prog Q R α}
    (u : Law.Spends mark p m P) (z : Law.Calls mark p 0) (e : ∀ v, P v m → Alike (f v) (g v)) : Alike (p.bind f) (p.bind g) := by
  induction p with
  | ret b => exact e b u
  | draw p k ih => exact Alike.draw p fun b hb => ih b (u b hb) (z b hb)
  | ask x k ih =>
    have h0 : (mark x).toNat = 0 := Nat.le_zero.1 z.1
    exact .ask x fun r => ih r (by simpa [h0] using u.2 r) (by simpa [h0] using z.2 r)
theorem cut_down (ν : (z : Z) → PMF (V z)) (a : α) {t : _root_.Quantum.Tree S (Q' ⊕ Z) (Two R' V) α} {mark ψ} {T : Side V}
    (ht : t.Caps mark (Law.Plain (oracles o') · k) q d h) (u : Law.Calls (!o' ·) (down ν (t.shadow ψ) T) m) :
    Alike (down ν ((t.cut (messages o') a m).shadow ψ) T) (down ν (t.shadow ψ) T) := by
  induction t generalizing q d h ψ T m with
  | ret b => exact .refl _
  | draw p f ih => exact Alike.draw p fun b hb => ih b (ht b hb) (u b hb)
  | ask y f ih =>
    unfold Tree.cut
    rcases y with x | z
    · obtain ⟨u1, u2⟩ := u
      by_cases hx : messages (Z := Z) o' (.inl x)
      · have hx' : (!o' x) = true := hx
        have hm : m ≠ 0 := by intro e; subst e; simp [hx'] at u1
        rw [if_pos hx, if_neg hm]
        exact .ask x fun r => ih r (ht.2 r) (by simpa [hx'] using u2 r)
      · have hx' : (!o' x) = false := by simpa using hx
        rw [if_neg hx]
        exact .ask x fun r => ih r (ht.2 r) (by simpa [hx'] using u2 r)
    · rw [if_neg (show ¬ messages (Z := Z) o' (.inr z) = true from Bool.false_ne_true), shadow_ask, shadow_ask]
      rw [shadow_ask] at u
      cases e : T z with
      | some v => rw [down_some _ _ e] at u ⊢; rw [down_some _ _ e]; exact ih v (ht.2 v) u
      | none =>
        rw [down_none _ _ e] at u ⊢; rw [down_none _ _ e]
        exact Alike.draw _ fun v hv => ih v (ht.2 v) (u v hv)
  | act n op f ih => exact Alike.draw _ fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    show Alike (down ν ((every f).bind fun v => (t.cut (messages o') a m).shadow (shift l v ψ)) T) _
    rw [shadow_layer, down_bind] at u ⊢
    rw [down_bind]
    have z := spends_down ν (Law.calls_iff.1 (calls_every fun x => plain_silent (ht.1 x))) T
    exact alike_bind_spends (Law.calls_bind.1 u) (Law.calls_iff.2 z) fun v hv => ih ht.2.2.2 hv
end Graupel.Proof.Solver
