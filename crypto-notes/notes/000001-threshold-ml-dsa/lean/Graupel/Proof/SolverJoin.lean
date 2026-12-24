import Common.Hops.Proof.PassWeigh
import Common.Tools.Prog
import Graupel.Statement.Reductions.Lifting
import Quantum.Proof.BuiltOwn
open Common.Hop
noncomputable section
namespace Graupel.Proof.Solver
open Classical Function Common Quantum
open Common (Layer Game Sends onBelow)
open Common.Hop (Weigh)
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool} {L : Layer I R α I' R' α'}
  {L' : Layer I' R' α' I'' R'' α''} {c' : ℕ → ℕ} {Inv : L'.σ → Prop} {A : I → Prog Q R α} {K n m w N : ℕ}
  {a : Q' → Bool} {b : Q'' → Bool} {e : Bool}

theorem spends_right {p : Prog (Q'' ⊕ Z) (Two R'' V) β} {P : β → ℕ → Prop} (u : Law.Spends (Sum.elim b fun _ => e) p n P) :
    Law.Spends (Sum.elim b fun _ => e) (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret y => exact u
  | draw q g ih => exact fun y hy => ih y (u y hy)
  | ask y g ih => rcases y with x | z <;> exact ⟨u.1, fun r => ih r (u.2 r)⟩
def Charges (L' : Layer I' R' α' I'' R'' α'') (o' a : Q' → Bool) (b : Q'' → Bool) (e : Bool) (K : ℕ) : Prop :=
  (e → 1 ≤ K) ∧ ∀ x t, o' x → ∃ f, L'.host x t = (·, t) <$> f ∧ Law.Calls (Sum.elim b fun _ => e) f (K * (a x).toNat)
theorem spends_inner (ch : Charges L' o' a b e K) (st : L'.Steps o' (Sum.elim b fun _ => e) Inv w)
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P P' : β → ℕ → Prop} {d : ℕ} {t : L'.σ}
    (u : Law.Spends (Sum.elim a fun _ => e) p n P) (v : Law.Spends (messages o') p m P') (ht : Inv t) (l : K * n + w * m + d ≤ N) :
    Law.Spends (Sum.elim b fun _ => e) (p.serve (L'.inner V₀) t) N fun r j =>
      ∃ n m, P r.1 n ∧ P' r.1 m ∧ Inv r.2 ∧ K * n + w * m + d ≤ j := by
  induction p generalizing n m N t with
  | ret y => exact ⟨n, m, u, v, ht, l⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) ht l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 : (a x).toNat ≤ n := u.1
      have u2 : ∀ r, Law.Spends _ (g r) (n - (a x).toNat) P := u.2
      have v1 : (!o' x).toNat ≤ m := v.1
      have v2 : ∀ r, Law.Spends _ (g r) (m - (!o' x).toNat) P' := v.2
      have k1 := Nat.mul_le_mul_left K u1
      have k2 := Nat.mul_sub K n (a x).toNat
      cases hx : o' x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at v1 v2
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' v1
        rw [Nat.mul_succ] at l
        exact Pass.spends_up (st.host x t (by simp [hx]) ht) (by omega) fun r _ j hr lj =>
          ih r.1 (u2 r.1) (v2 r.1) hr (by rw [Nat.add_sub_cancel]; omega)
      · obtain ⟨f, eq, cf⟩ := ch.2 x t hx
        rw [eq, Law.spends_map]
        exact Law.spends_of_calls cf (by omega) fun r j lj => ih r (u2 r) (v2 r) ht (by omega)
    · have u1 : e.toNat ≤ n := u.1
      have k1 : e.toNat ≤ K * e.toNat := by cases e; exacts [Nat.zero_le _, (ch.1 rfl).trans (mul_one K).ge]
      have k2 := Nat.mul_le_mul_left K u1
      have k3 := Nat.mul_sub K n e.toNat
      exact ⟨show e.toNat ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) ht
        (show K * (n - e.toNat) + w * m + d ≤ N - e.toNat by omega)⟩
theorem own_join (ch : Charges L' o' a b e K) (st : L'.Steps o' (Sum.elim b fun _ => e) Inv w)
    (u : L.Own o (Sum.elim a fun _ => e) A n) (v : L.Own o (messages o') A m) :
    (L.comp L').Own o (Sum.elim b fun _ => e) A (K * n + w * (m + 2)) := by
  have mine (p : Prog Q R α) : ∀ s t n m N, L.Mine o (Sum.elim a fun _ => e) p s n → L.Mine o (messages o') p s m → Inv t →
      K * n + w * m + w ≤ N → (L.comp L').Mine o (Sum.elim b fun _ => e) p (s, t) N := by
    induction p with
    | ret y =>
      exact fun s t n m N u v ht l => Law.calls_bind.2 ((spends_inner ch st (Law.calls_iff.1 u) (Law.calls_iff.1 v) ht l).imp
        fun r j ⟨_, _, _, _, hr, lj⟩ => Law.calls_iff.2 (spends_right (Law.calls_iff.1
          (Law.calls_mono (st.last r.1 r.2 hr) (by omega)))))
    | draw q g ih => exact fun s t n m N u v ht l y hy => ih y s t n m N (u y hy) (v y hy) ht l
    | ask x g ih =>
      intro s t n m N u v ht l
      unfold Layer.Mine at u v
      show (if o x then _ else _)
      split_ifs at u v ⊢
      · exact fun r => ih r s t n m N (u r) (v r) ht l
      · exact Law.spends_map.2 ((spends_inner ch st u v ht l).imp fun r j ⟨n, m, u, v, hr, lj⟩ => ih _ _ _ n m j u v hr lj)
  intro i
  refine Law.spends_bind.2 (spends_right (Pass.spends_up (st.first i) (by rw [Nat.mul_add]; omega) fun y _ j hy lj => ?_))
  exact Law.spends_map.2 ((spends_inner (d := w) ch st (u y.1) (v y.1) hy (by rw [Nat.mul_add] at lj; omega)).imp
    fun r j ⟨n, m, u, v, hr, lj⟩ => mine _ _ _ n m j u v hr lj)
theorem own_oracles (pr : L'.Profile o' o'' c') (one : c' 1 ≤ 1) (st : L'.Steps o' (oracles o'') Inv w)
    (u : L.Own o (oracles o') A n) (v : L.Own o (messages o') A m) : (L.comp L').Own o (oracles o'') A (n + w * (m + 2)) := by
  have := own_join (K := 1) ⟨fun _ => le_rfl, fun x t hx => let ⟨f, eq, wf⟩ := pr x t hx
    ⟨f, eq, Law.calls_mono (Pass.weigh_plain (wf 1)).calls (by simpa [hx] using one)⟩⟩ st u v
  rwa [one_mul] at this
theorem own_weaker {mark mark' : Q' ⊕ L.Z → Bool} (l : ∀ y, mark y → mark' y) (u : L.Own o mark' A n) : L.Own o mark A n := by
  have spends {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} {P P' : γ → ℕ → Prop} {n : ℕ} (u : Law.Spends mark' p n P)
      (up : ∀ y i j, P y i → i ≤ j → P' y j) : Law.Spends mark p n P' :=
    (spends_two (d := 0) u (calls_none p) (fun y hy => .inl (l y hy)) le_rfl).imp fun y j ⟨i, h, e⟩ => up y i j h e
  have mine (p : Prog Q R α) : ∀ s n, L.Mine o mark' p s n → L.Mine o mark p s n := by
    induction p with
    | ret y => exact fun s n u => Law.calls_iff.2 (spends (Law.calls_iff.1 u) fun _ _ _ _ _ => trivial)
    | draw q g ih => exact fun s n u y hy => ih y s n (u y hy)
    | ask x g ih =>
      intro s n u
      unfold Layer.Mine at u ⊢
      split_ifs at u ⊢
      · exact fun r => ih r s n (u r)
      · exact spends u fun y i j h e => Pass.mine_mono (ih _ _ _ h) e
  exact fun i => spends (u i) fun y i j h e => Pass.mine_mono (mine _ _ _ h) e
theorem own_messages (pr : L'.Profile o' o'' c') (st : L'.Steps o' (messages o'') Inv w) (v : L.Own o (messages o') A m) :
    (L.comp L').Own o (messages o'') A (w * (m + 2)) := by
  have := own_join (K := 0) (a := fun _ => false) ⟨fun h => (Bool.false_ne_true h).elim, fun x t hx =>
    let ⟨f, eq, wf⟩ := pr x t hx; ⟨f, eq, Pass.weigh_silent (wf 0)⟩⟩ st
    (own_weaker (by rintro (_ | _) h <;> exact (Bool.false_ne_true h).elim) v) v
  rwa [zero_mul, zero_add] at this
end Graupel.Proof.Solver
