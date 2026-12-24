import Quantum.Statement.Logged
import Quantum.Proof.BaseTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Counts along the answers that a host can give -/
noncomputable section
namespace Quantum.Log
open Classical Common Matrix
variable {Q α β σ : Type} {R : Q → Type} {S : Regs}

theorem tagged_ret (b : Bool) (a : β) : tagged b (.ret a : Prog Q R β) = .ret a := rfl
theorem tagged_draw {γ : Type} (b : Bool) (p : PMF γ) (k : γ → Prog Q R β) :
    tagged b (.draw p k) = .draw p fun c => tagged b (k c) := rfl
theorem tagged_ask (b : Bool) (x : Q) (k : R x → Prog Q R β) :
    tagged b (.ask x k) = .ask (b, x) fun r => tagged b (k r) := rfl
theorem tagged_map (b : Bool) (g : α → β) (p : Prog Q R α) : tagged b (g <$> p) = g <$> tagged b p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := fun y : Bool × Q => R y.2) (b, x)) (funext ih)
theorem every_tagged (b : Bool) (f : S.X → Prog Q R S.V) : (every fun x => tagged b (f x)) = tagged b (every f) := by
  unfold tagged
  rw [serve_every (fun _ => stays_unit _), Functor.map_map]; exact (id_map _).symm
theorem tag_after (p : Prog Q R β) (k : β → Tree S Q R α) : (after p k).tag = after (tagged false p) fun b => (k b).tag := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask (R := fun y : Bool × Q => R y.2) (false, x)) (funext ih)
theorem shadow_tag_layer (l) (f : S.X → Prog Q R S.V) (k : Tree S Q R α) (ψ) :
    (Tree.layer l f k).tag.shadow ψ = (tagged true (every f)).bind fun v => k.tag.shadow (shift l v ψ) :=
  congrArg (Prog.bind · _) (every_tagged true f)

/-- Law.Spends on the paths whose answers lie in L. -/
def Along (L : (x : Q) → R x → Prop) (c : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p k, n, P => ∀ b ∈ p.support, Along L c (k b) n P
  | .ask x k, n, P => (c x).toNat ≤ n ∧ ∀ r, L x r → Along L c (k r) (n - (c x).toNat) P
variable {L : (x : Q) → R x → Prop} {c : Q → Bool}
theorem Along.imp {p : Prog Q R α} {n} {P P' : α → ℕ → Prop} (h : Along L c p n P) (i : ∀ a m, P a m → P' a m) :
    Along L c p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem along_bind {p : Prog Q R α} {f : α → Prog Q R β} {n} {P : β → ℕ → Prop} :
    Along L c (p.bind f) n P ↔ Along L c p n fun a m => Along L c (f a) m P := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall₂_congr fun r _ => ih r
theorem Along.two {c₂ c' : Q → Bool} {p : Prog Q R α} {n k d N : ℕ} {P : α → ℕ → Prop} (h : Along L c p n P)
    (h₂ : Law.Calls c₂ p k) (sub : ∀ x, c' x → c x ∨ c₂ x) (l : n + k + d ≤ N) :
    Along L c' p N fun a m => ∃ j, P a j ∧ j + d ≤ m := by
  induction p generalizing n k N with
  | ret a => exact ⟨n, h, by omega⟩
  | draw p f ih => exact fun b hb => ih b (h b hb) (h₂ b hb) l
  | ask x f ih =>
    have e : (c' x).toNat ≤ (c x).toNat + (c₂ x).toNat := by
      have := sub x; revert this; cases c' x <;> cases c x <;> cases c₂ x <;> simp
    have a := h.1; have b := h₂.1
    exact ⟨by omega, fun r hr => ih r (h.2 r hr) (h₂.2 r) (by omega)⟩
/-- The mark of classical calls. -/
abbrev first (c : Q → Bool) (y : Bool × Q) : Bool := !y.1 && c y.2
theorem along_tagged {b : Bool} {p : Prog Q R α} {n} {P : α → ℕ → Prop} (h : Along L (fun x => !b && c x) p n P) :
    Along (R := fun y : Bool × Q => R y.2) (fun y => L y.2) (first c) (tagged b p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem along_of_leaves {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) (n) :
    Along L (fun _ => false) p n fun a m => P a ∧ m = n := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨Nat.zero_le _, fun r _ => ih r (h r)⟩
theorem along_of_live {t : Tree S Q R α} {ψ n} (h : t.Live c ψ n) :
    Along (R := fun y : Bool × Q => R y.2) (fun y => L y.2) (first c) (t.tag.shadow ψ) n fun _ _ => True := by
  induction t generalizing ψ n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r)⟩
  | act m op k ih => exact fun i hi => ih i (h i hi)
  | layer l f k ih =>
    rw [shadow_tag_layer]
    exact along_bind.2 ((along_tagged (along_of_leaves h n)).imp fun v m e => e.2 ▸ ih e.1)
/-- The host that also counts the calls that c marks. -/
def counting (c : Q → Bool) (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (u : σ × ℕ) : PMF (R x × σ × ℕ) :=
  (h x u.1).map fun r => (r.1, r.2, u.2 + (c x).toNat)
theorem count_le {h : (x : Q) → σ → PMF (R x × σ)} (hL : ∀ x s, ∀ r ∈ (h x s).support, L x r.1) {p : Prog Q R α} {n P}
    (u : Along L c p n P) (s m) : ∀ y ∈ (lawWith (counting c h) p (s, m)).support, y.2.2 ≤ m + n := by
  induction p generalizing n s m with
  | ret a => intro y hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact Nat.le_add_right ..
  | draw p k ih =>
    intro y hy; obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih b (u b hb) s m y hy
  | ask x k ih =>
    intro y hy
    obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := ih _ (u.2 _ (hL x s r' hr')) _ _ y hy
    have := u.1
    omega
theorem counting_forget (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s m) :
    (lawWith (counting c h) p (s, m)).map (fun y => (y.1, y.2.1)) = lawWith h p s := by
  induction p generalizing s m with
  | ret a => exact PMF.pure_map _ _
  | draw p k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b s m))
  | ask x k ih =>
    refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun r => ?_)))
    exact ih r.1 r.2 _
theorem law_tagged (h : (x : Q) → σ → PMF (R x × σ)) (b) (p : Prog Q R α) (s) :
    lawWith (R := fun y : Bool × Q => R y.2) (fun y => h y.2) (tagged b p) s = lawWith h p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact congrArg _ (funext fun r : R x × σ => ih r.1 r.2)
theorem law_tag (h : (x : Q) → σ → PMF (R x × σ)) (t : Tree S Q R α) (ψ s) :
    lawWith (R := fun y : Bool × Q => R y.2) (fun y => h y.2) (t.tag.shadow ψ) s = lawWith h (t.shadow ψ) s := by
  induction t generalizing ψ s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b ψ s)
  | ask x k ih => exact congrArg _ (funext fun r : R x × σ => ih r.1 ψ r.2)
  | act m op k ih => exact congrArg _ (funext fun i => ih i _ s)
  | layer l f k ih =>
    rw [shadow_tag_layer, lawWith_bind, law_tagged]
    exact (congrArg _ (funext fun r : (S.X → S.V) × σ => ih _ r.2)).trans 
      (lawWith_bind (h := h) (every f) (fun v => k.shadow (shift l v ψ)) s).symm
theorem counted_eq (t : Tree S Q R α) (c) (h : (x : Q) → σ → PMF (R x × σ)) (ψ s) : t.counted c h ψ s =
    lawWith (counting (R := fun y : Bool × Q => R y.2) (first c) fun y => h y.2) (t.tag.shadow ψ) (s, 0) := rfl
theorem counts : Counts := fun _ _ _ _ _ t c h ψ s =>
  ⟨(counting_forget _ _ s 0).trans (law_tag h t ψ s), fun n u y hy => by
    simpa using count_le (L := fun _ _ => True) (fun _ _ _ _ => trivial) (along_of_live (L := fun _ _ => True) u) s 0 y hy⟩
end Quantum.Log
