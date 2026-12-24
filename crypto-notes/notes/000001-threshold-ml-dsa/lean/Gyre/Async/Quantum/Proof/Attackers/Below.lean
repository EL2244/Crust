import Gyre.Async.Quantum.Proof.Attackers.Code
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G Z α α' β γ σ : Type} {R : Q → Type} {RA : A → Type} {RG : G → Type} {V : Z → Type}

theorem plain_routeBeside {a : A → Bool} {a' : G → Bool} {pass : (x : A) → Prog G RG (RA x)}
    (hp : ∀ x, a x → Law.Plain a' (pass x) 1) {p : Prog (A ⊕ Z) (Two RA V) α} {k : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => true) p k) : Law.Plain (Sum.elim a' fun _ => true) (routeBeside pass p) k := by
  have a1 : Law.Pointwise (Sum.elim a fun _ : Z => true) (Sum.elim a' fun _ : Z => true) 1
      (beside (V := V) fun x (_ : Unit) => (·, ()) <$> pass x) := by
    rintro (x | z) s hx
    · exact ⟨up (pass x), plain_up (hp x hx), up_map _ _⟩
    · exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  obtain ⟨g, hg, e⟩ := Law.Plain.serve a1 u ()
  unfold routeBeside
  rw [e, Functor.map_map, mul_one] at *
  simpa using hg
theorem serve_plain {a : A → Bool} {pass : (x : A) → Prog G RG (RA x)} {h : (x : A) → σ → Prog G RG (RA x × σ)} {t : σ}
    (hh : ∀ x, a x → h x t = (·, t) <$> pass x) {p : Prog (A ⊕ Z) (Two RA V) α} {k : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => true) p k) : p.serve (beside h) t = (·, t) <$> routeBeside pass p := by
  induction p generalizing k with
  | ret y => rfl
  | draw q f ih => exact u.elim
  | ask x f ih =>
    rcases x with x | z
    · change (up (h x t)).bind _ = _ <$> _ <$> (up ((·, ()) <$> pass x)).bind _
      rw [hh x u.1, up_map, up_map]
      simp only [← bind_eq, bind_map_left, _root_.map_bind]
      exact bind_congr fun r => ih r (u.2.2 r)
    · exact congrArg (Prog.ask (R := Two RG V) (.inr z)) (funext fun r => ih r (u.2.2 r))

variable {w : Code' U A RA α' G RG β} {a : A → Bool} {pass : Bool → (x : A) → Prog G RG (RA x)} {f c l l' : ℕ}
theorem Code'.Ok.step (ok : w.Ok a pass f c l l') (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c)
    (x : A) {t j} (ht : w.Inv t j) : Bills (w.host x t) c fun r => w.Inv r.2 (j + 1) := by
  by_cases hx : a x
  · rw [ok.call x t hx]; exact Bills.map.2 ((hp _ x hx).mono hc fun _ _ => ok.mono _ _ ht)
  · exact ok.host x t j hx ht
theorem spends_beside (ok : w.Ok a pass f c l l') (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c)
    (μ : G ⊕ Z → Bool) {J B : ℕ} {P₁ P₂ : γ → ℕ → Prop} {q : Prog (A ⊕ Z) (Two RA V) γ} {n₁ n₂ m j : ℕ} {t : w.σ}
    (u₁ : Law.Spends Sum.isLeft q n₁ P₁) (u₂ : Law.Spends Sum.isRight q n₂ P₂) (ht : w.Inv t j) (hJ : j + n₁ ≤ J)
    (hm : n₂ + c * n₁ + B ≤ m) : Law.Spends μ (q.serve (beside w.host) t) m fun r m' => ∃ n₁ n₂ j,
      P₁ r.1 n₁ ∧ P₂ r.1 n₂ ∧ w.Inv r.2 j ∧ j + n₁ ≤ J ∧ n₂ + c * n₁ + B ≤ m' := by
  induction q generalizing n₁ n₂ m j t with
  | ret y => exact ⟨n₁, n₂, j, u₁, u₂, ht, hJ, hm⟩
  | draw p k ih => exact fun b hb => ih b (u₁ b hb) (u₂ b hb) ht hJ hm
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨n, rfl⟩ : ∃ n, n₁ = n + 1 := ⟨n₁ - 1, (Nat.sub_add_cancel u₁.1).symm⟩
      refine spends_bind.2 (spends_imp ((ok.step hp hc x ht).up.spends μ (X := n₂ + c * n + B) (by
        rw [Nat.mul_succ] at hm; omega)) fun r m' v => ih r.1 (n₁ := n) (n₂ := n₂) (u₁.2 r.1) (u₂.2 r.1) v.1 (by omega) v.2)
    · have h1 : 1 ≤ n₂ := u₂.1
      have h2 : (μ (.inr z)).toNat ≤ 1 := Bool.toNat_le _
      exact ⟨by omega, fun v => ih v (n₁ := n₁) (n₂ := n₂ - 1) (u₁.2 v) (u₂.2 v) ht hJ (by omega)⟩

variable {K : Keeps R RA}
@[reducible] def Code'.under (w : Code' U A RA α' G RG β) (pass : Bool → (x : A) → Prog G RG (RA x)) (v : U → Wrap K I α α') :
    Wrap (K.via pass) I α β where
  σ := (u : U) × (v u).σ × w.σ
  first := up w.first >>= fun y => (fun r => (r.1.1, ⟨y.1, r.1.2, r.2⟩)) <$> (v y.1).first.serve (beside w.host) y.2
  host x s := (fun r => (r.1.1, ⟨s.1, r.1.2, r.2⟩)) <$> ((v s.1).host x s.2.1).serve (beside w.host) s.2.2
  last y s := ((v s.1).last y s.2.1).serve (beside w.host) s.2.2 >>= fun r => up (w.last r.1 r.2)
  data s := ((v s.1).data s.2.1, w.stop s.2.2)
theorem under_serve (v : U → Wrap K I α α') (p : Prog Q R α) (u : U) (s : (v u).σ) (t : w.σ) :
    p.serve (w.under pass v).host ⟨u, s, t⟩ = (fun r => (r.1.1, ⟨u, r.1.2, r.2⟩)) <$>
      (p.serve (v u).host s).serve (beside w.host) t := by
  induction p generalizing s t with
  | ret y => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    change (_ <$> _ : Prog _ _ _) >>= _ = _ <$> (Prog.bind _ _).serve _ _
    rw [Law.serve_bind, bind_map_left, ← bind_eq, _root_.map_bind]
    exact bind_congr fun r => ih _ _ _
theorem under_own (ok : w.Ok a pass f c l l') (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c)
    (v : U → Wrap K I α α') {o : Q → Bool} (μ : G ⊕ K.Z → Bool) {J : ℕ} (p : Prog Q R α) {u : U} {s : (v u).σ} {t : w.σ}
    {n₁ n₂ j m : ℕ} (u₁ : (v u).Own o Sum.isLeft p s n₁) (u₂ : (v u).Own o Sum.isRight p s n₂) (ht : w.Inv t j)
    (hJ : j + n₁ ≤ J) (hm : n₂ + c * n₁ + (l + l' * J) ≤ m) : (w.under pass v).Own o μ p ⟨u, s, t⟩ m := by
  induction p generalizing s t n₁ n₂ j m with
  | ret y =>
    refine ⟨u₁.1, calls_of_spends (P := fun _ _ => True) (spends_bind.2 (spends_imp (spends_beside ok hp hc μ
      (spends_of_calls' u₁.2) (spends_of_calls' u₂.2) ht hJ hm) fun r m' ⟨_, _, j', _, _, h, hj, hm'⟩ => ?_))⟩
    have := Nat.mul_le_mul_left l' (show j' ≤ J by omega)
    exact spends_imp ((ok.last r.1 r.2 j' h).up.spends μ (X := 0) (by omega)) fun _ _ _ => trivial
  | draw q k ih => exact fun b hb => ih b (u₁ b hb) (u₂ b hb) ht hJ hm
  | ask x k ih =>
    by_cases hx : o x
    · have v₁ := (if_pos hx).mp u₁; have v₂ := (if_pos hx).mp u₂
      exact (if_pos hx).mpr ⟨v₁.1, fun r => ih r (v₁.2 r) (v₂.2 r) ht hJ hm⟩
    · exact (if_neg hx).mpr (spends_map'.2 (spends_imp (spends_beside ok hp hc μ ((if_neg hx).mp u₁) ((if_neg hx).mp u₂)
        ht hJ hm) fun r m' ⟨_, _, _, h₁, h₂, h, hj, hm'⟩ => ih _ h₁ h₂ h hj hm'))
theorem under_run (v : U → Wrap K I α α') (p : I → Prog Q R α) :
    (w.under pass v).run p = w.run fun u => (v u).run p := by
  unfold Wrap.run Code'.run
  change aside K.ν ((up w.first >>= _) >>= _) = _
  rw [LawfulMonad.bind_assoc, bind_eq, aside_up_bind]
  refine congrArg (Prog.bind w.first) (funext fun y => ?_)
  dsimp only
  rw [aside_serve, bind_eq (aside _ _), ← aside_bind_up]
  congr 1
  rw [bind_map_left, bind_eq (v y.1).first, Law.serve_bind, ← bind_eq, ← bind_eq, LawfulMonad.bind_assoc]
  refine bind_congr fun r => ?_
  rw [under_serve, bind_map_left, bind_eq (Prog.serve (v y.1).host _ _), Law.serve_bind, ← bind_eq, LawfulMonad.bind_assoc]
end Quantum
