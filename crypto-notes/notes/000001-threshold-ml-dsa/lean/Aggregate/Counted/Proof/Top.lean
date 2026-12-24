import Aggregate.Counted.Proof.Last
import Aggregate.Counted.Proof.Same
/-! # The certificate, and the counted claim -/
noncomputable section
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val Form Function Cost.Gyre
open Cost.Data (code)
variable {X : Ctx} {U : ℕ}

theorem lifted {β γ : Type} {P : β → γ → ℕ → Prop} {p : Low X.Γ β} {m : Cost.Run γ} (h : Sim 0 X.J P p m) :
    Sim 0 (low' X.E (Signs X.Γ)) P (p.via (up' (Signs X.Γ))) m := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u k k' hc _ ih => exact Sim.ask (J := low' X.E (Signs X.Γ)) (x := Sum.inl x) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem charged {Q α : Type} {R : Q → Type} [Data Q] {o₀ o₁ o₂ o : Q → Bool} {f₀ f₁ f₂ e e' b : ℕ} {φ : Q → ℕ} {out : α → ℕ}
    (hφ : ∀ x, φ x ≤ (o₀ x).toNat * f₀ + (o₁ x).toNat * f₁ + (o₂ x).toNat * f₂) :
    ∀ {p : Prog Q R α} {n₀ n₁ n₂ t m : ℕ}, p.Calls o₀ n₀ → p.Calls o₁ n₁ → p.Calls o₂ n₂ →
      Sends (fun _ => true) p t → Sends o p m → Leaves (out · ≤ b) p → Charged (fun _ => false)
        (fun x => φ x + (code x).size * e + (o x).toNat * (code x).size * e') out p (n₀ * f₀ + n₁ * f₁ + n₂ * f₂ + t * e + m * e' + b)
  | .ret _, _, _, _, _, _, _, _, _, _, _, h => le_trans h (Nat.le_add_left _ _)
  | .draw _ _, _, _, _, _, _, h0, h1, h2, g, g', h => fun x _ => charged hφ (h0 x) (h1 x) (h2 x) (g x) (g' x) (h x)
  | .ask x k, n₀, n₁, n₂, t, m, ⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨g, g₁⟩, ⟨g', g₂⟩, h => by
    obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le h0
    obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨n₂, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le g
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le g'
    rw [Nat.add_sub_cancel_left] at h0' h1' h2' g₁ g₂
    have := hφ x
    simp only [Bool.toNat_true, Nat.one_mul]
    refine (if_neg Bool.false_ne_true).mpr ⟨by ring_nf at *; omega, fun y =>
      (charged hφ (h0' y) (h1' y) (h2' y) (g₁ y) (g₂ y) (h y)).mono (by ring_nf at *; omega)⟩
theorem leaves_mono {Q α : Type} {R : Q → Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' p
  | .ret a, u => h a u | .draw _ _, u => fun b => leaves_mono h (u b) | .ask _ _, u => fun r => leaves_mono h (u r)
def program (u : Fin U) : Reduction := ⟨(first_made U u).code, .id, hostCode u, lastCode u⟩
def Ctx.start (X : Ctx) (U : ℕ) : ℕ := (U + 1) * (X.p.keygen + 2 ^ 10 + 2 ^ 5 * U.size) + 2 ^ 16 + X.p.index
theorem certified (u : Fin U) : Certified X.E 0 (program u) (fun _ => false)
    (hosted (R := Reply X.F U) (first X.F u) (host u) (last X.said u)) (low' X.E (Signs X.Γ)) (credited X U) (2 ^ 16) (X.start U)
    ((U + 1) * 2 ^ 17) (fun _ => 0) (fun x => X.base u x + (code x).size * (4 * X.p.index + 8) + x.isLeft.toNat * (code x).size * X.p.bit)
    fun y => X.ends U (code y).size where
  first i hi := (lifted ((first_made U u).spec X ⟨i, _, rfl, hi⟩).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨h1, X.p.index, ⟨1, h2, by omega⟩, by unfold Ctx.start; omega⟩
  ans x s t k hx := nomatch hx
  host x s t k _ hS := (lifted (host_sim u x s t k hS)).mono fun y z g ⟨h1, h2⟩ => ⟨sized_le (by omega) h1, h2⟩
  last y s t k hS := lifted (last_sim u y s t k hS)
theorem ends_mono {a b : ℕ} (h : a ≤ b) : X.ends U a ≤ X.ends U b := by unfold Ctx.ends; gcongr
instance : Inj Empty := ⟨fun e => e.elim⟩
instance : ∀ x, Inj (Reply X.F U x)
  | .inl _ => inferInstanceAs (Inj (Option X.Γ.Sig)) | .inr (.inl _) => inferInstanceAs (Inj X.Γ.SK)
  | .inr (.inr _) => inferInstanceAs (Inj X.F.proof.Out)
theorem played (u : Fin U) {x : Caps} {B : Player X.F U X.Y} (hB : Capped B x) :
    Runs X.said X.p (program u) B (steps X.p U X.c X.s X.v x) ∧ ∀ pk, (code pk).size ≤ 2 ^ 16 →
      Close (R' := Signs X.Γ) (2 ^ 16) 0 (layered X.said u B pk) (around X.said X.p (program u) B pk) := by
  have top : X.start U + (x.q * (X.p.sign + (X.p.bit + 1) * 2 ^ 17 + 2 ^ 3 * U.size) +
      x.n * (X.p.draw + X.p.index * (X.v + 3) + 2 ^ 8) + x.k * X.p.request + x.t * (4 * X.p.index + 8) + x.m * X.p.bit + X.ends U x.o) ≤ steps X.p U X.c X.s X.v x := by
    have : U.size ≤ U := Nat.size_le.2 Nat.lt_two_pow_self
    unfold Ctx.start Ctx.ends Ctx.each steps; ring_nf; omega
  have K := (certified (X := X) u).sound (A := B) (N := steps X.p U X.c X.s X.v x - X.start U) Lands.rfl (fun z => z.elim) (fun z => z.elim)
    fun pk => (charged (f₀ := X.p.sign + (X.p.bit + 1) * 2 ^ 17 + 2 ^ 3 * U.size) (f₁ := X.p.draw + X.p.index * (X.v + 3) + 2 ^ 8) (f₂ := X.p.request)
      (fun y => by unfold Ctx.base; cases hashes y <;> simp) (hB pk).1 (hB pk).2.1 ((hB pk).2.2.2.2.1 u) (hB pk).2.2.1 (hB pk).2.2.2.2.2
      (leaves_mono (fun _ => ends_mono) (hB pk).2.2.2.1)).mono (by omega)
  rw [show X.start U + (steps X.p U X.c X.s X.v x - X.start U) = steps X.p U X.c X.s X.v x by omega] at K
  refine ⟨K.1 _ fun _ _ _ _ _ => trivial, fun pk h => ?_⟩
  have := K.2 pk h
  rwa [zero_mul, run_hosted] at this
theorem gap_bind {Q α β : Type} {R : Q → Type} {P : α → Prop} {f f' : α → Prog Q R β} (h : ∀ a, P a → Gap 0 (f a) (f' a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Gap 0 (p.bind f) (p.bind f')
  | .ret a, u => h a u
  | .draw l _, u => Gap.right (sample l) fun b => gap_bind h (u b)
  | .ask x _, u => Gap.right (call x) fun r => gap_bind h (u r)
theorem euf_eq {B B' : X.Γ.Forger (Bytes × X.Γ.Sig)}
    (h : ∀ pk, (code pk).size ≤ 2 ^ 16 → Close (R' := Signs X.Γ) (2 ^ 16) 0 (B pk) (B' pk)) : X.Γ.euf .closed B' = X.Γ.euf .closed B := by
  have G := gap_bind (f := fun k => ((B k.1).serve (X.Γ.oracle k.2) []).bind fun r =>
      (X.Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ r.1.1 ∉ r.2.map Prod.fst))
    (f' := fun k => ((B' k.1).serve (X.Γ.oracle k.2) []).bind fun r =>
      (X.Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ r.1.1 ∉ r.2.map Prod.fst))
    (fun k hk => Gap.left (Gap.served (R := Signs X.Γ) (h k.1 (le_pair hk).1) (fun
      | .inl e, _ => e.elim
      | .inr m, s => Ladder.leaves_bind (fun _ u => u) (X.fits.signed k.2 m)) []) _) X.fits.keys
  rw [← ENNReal.ofReal_zero] at G
  exact le_antisymm ((G.symm.pr le_rfl _).trans_eq (add_zero _)) ((G.pr le_rfl _).trans_eq (add_zero _))
theorem counted : Counted := fun U u => ⟨program u, by
    have h1 : (first_made U u).code.size ≤ _ := Sized.out
    have h2 := hostCode_size u; have h3 := lastCode_size u
    change (first_made U u).code.size + 1 + (hostCode u).size + (lastCode u).size ≤ _; omega,
  fun Γ _ F _ Y said _ _ _ _ _ _ _ _ _ c s v fits p x B hB =>
    have h := played (X := ⟨Γ, F, Y, said, c, s, v, fits, p⟩) u hB
    ⟨h.1, (euf_eq (X := ⟨Γ, F, Y, said, c, s, v, fits, p⟩) h.2).trans (same said u B)⟩⟩
end Aggregate.Forgers
