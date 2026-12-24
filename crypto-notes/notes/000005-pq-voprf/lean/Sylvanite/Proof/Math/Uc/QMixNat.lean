import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
import Sylvanite.Proof.Math.Uc.QMixWorld
/-! The ideal world commutes with a translation of the simulator's effects. -/
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp
variable {Q O Leak α κ : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R} {W W' : World Q R O}
  {X : Simulator M W Leak} {X' : Simulator M W' Leak} {free : Q → Prop}
  {τ : ∀ q : W.M.E ⊕ (Q ⊕ Point), κ → W'.M.Prog (SumR W.M.RE (SumR R fun _ => O) q × κ)}
  (e : X'.σ ≃ X.σ × κ)

@[local simp] private theorem map_pure' {Q R β γ} (f : β → γ) (a : β) :
    f <$> (Comp.pure a : Comp Q R β) = Comp.pure (f a) := rfl

/-- Splits the state of `X'`. -/
def unpack {β} (o : β × X'.σ × Fn) : (β × X.σ × Fn) × κ := ((o.1, (e o.2.1).1, o.2.2), (e o.2.1).2)

variable (hτ : ∀ x k, τ (.inr x) k =
    (·, k) <$> ask (Q := W'.M.E ⊕ (Q ⊕ Point)) (R := SumR W'.M.RE (SumR R fun _ => O)) (.inr x))
  (hb : W.bytes = W'.bytes)
  (hs : ∀ q y f, (sim X q ((e y).1, f)).sim τ (e y).2 = unpack e <$> sim X' q (y, f))

include hτ in
theorem sim_read (p k) : (read (W := W) p).sim τ k = (·, k) <$> read (W := W') p := by
  simp only [read, hon, subst_ask, sim_ask, hτ]
include hτ in
theorem sim_hash (q k) : (hash (W := W) q).sim τ k = (·, k) <$> hash (W := W') q := by
  simp only [hash, hon, subst_ask, sim_ask, hτ]

include hτ hb in
theorem sim_reads (t : Bytes) (l : List (Index × Bytes)) (k) :
    (l.mapM fun p => W.bytes <$> read (W := W) (p.1, t, p.2)).sim τ k =
      (·, k) <$> l.mapM fun p => W'.bytes <$> read (W := W') (p.1, t, p.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [hb] at ih; simp [sim_read hτ, ih, hb]

include hτ hb hs in
theorem functionality_sim (v lim) (q : Call free) (y f) :
    (functionality S X v lim q ((e y).1, f)).sim τ (e y).2 = unpack e <$> functionality S X' v lim q (y, f) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp only [functionality]
  · simp [sim_hash hτ, unpack]
  · simp only [sim_bind, hs, bind_map_left, map_bind]; rfl
  · split_ifs; exacts [rfl, hs ..]
  · split_ifs; exacts [rfl, hs ..]
  · split_ifs
    · rfl
    simp only [sim_bind, hs, bind_map_left, map_bind, unpack]
    congr 1; funext ⟨⟨l, ok⟩, t, f⟩
    cases ok
    · rfl
    · simp [hs, unpack]
  · split_ifs
    · rfl
    simp only [sim_bind, hs, bind_map_left, map_bind, unpack]
    congr 1; funext ⟨⟨l, ok⟩, t, f⟩
    cases ok
    · rfl
    · simp [sim_read hτ, unpack, hb]
  · split_ifs
    · rfl
    simp only [sim_bind, hs, bind_map_left, map_bind, unpack]
    congr 1; funext ⟨⟨l, ok⟩, t, f⟩
    cases ok <;> simp [sim_read hτ, hs, unpack, hb]
    refine congrArg _ (funext fun a => ?_)
    rw [hb]
  · simp [hs, unpack]
  · split
    · rfl
    · simp [hs, unpack]
  · split
    · rfl
    split_ifs
    · rfl
    all_goals
      simp only [sim_bind, hs, bind_map_left, map_bind, unpack]
      refine congrArg _ (funext fun ⟨⟨l, ok⟩, t, f⟩ => ?_)
      dsimp only
      try split
      all_goals first | rfl | simp [sim_reads hτ hb, unpack]

include hτ hb hs in
theorem idealProg_sim (v lim) (Z : Env M free Leak α) (h₀ : (e X'.init).1 = X.init) :
    Prod.fst <$> (idealProg S X v lim Z).sim τ (e X'.init).2 = idealProg S X' v lim Z := by
  have : ∀ {h h'}, (∀ q y f, (h q ((e y).1, f)).sim τ (e y).2 = unpack e <$> h' q (y, f)) →
      ∀ (Z : Env M free Leak α) y f, (Z.sim h ((e y).1, f)).sim τ (e y).2 = unpack e <$> Z.sim h' (y, f) := by
    intro h h' hh Z
    induction Z with
    | pure a => intros; rfl
    | query q k ih => intro y f; simp [hh, unpack, ← ih]
    | sample p k ih => intro y f; simp only [sim_sample, ih]; rfl
  rw [idealProg, idealProg, sim_map, ← h₀, this, Functor.map_map, Functor.map_map]
  · rfl
  rintro (q | q) y f
  exacts [hs .., functionality_sim S e hτ hb hs ..]

end Sylvanite.Final.Uc
