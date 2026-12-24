import Fips204.ReadsOn.Parts.Statement
import Fips204.ReadsOn.Proof.More
import Fips204.ReadsOn.Proof.Hosted
import Fips204.ReadsOn.Proof.Threshold
import Common.KeyOnly.ReadsOn.Proof
import Common.Hops.Proof.ExpandA.Exact
noncomputable section
namespace ReadsOn.Parts
open Common Common.Hop Common.Threshold Classical
open Common.KeyOnly.ReadsOn (lazy_decide)

/-- The chance of a game whose last step decides a proposition. -/
theorem chance_decide {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Prop) (A) :
    (Game.on ν f h fun a s => (decide ·) <$> l a s).chance A = (Env.random ν).Pr (play f h l A) := by
  rw [chance_on, Env.Pr, Env.law_random, ← lazy_decide]
  simp only [Hop.play, _root_.map_bind]
theorem calls_of_spends {Z α : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {P} {n : ℕ} (h : Law.Spends c p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
section
variable {I Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)}
  {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {o : Q → Bool}
theorem profile_on (one : Law.Pointwise o (fun _ => true) 1 h) : (Game.on ν f h l).Profile o (fun _ => false) fun _ => 1 := fun x s e => by
  obtain ⟨p, u, e⟩ := one x s e
  refine ⟨lower p, (congrArg lower e).trans (Hop.via_map ..), fun _ => ?_⟩
  rcases p with a | _ | ⟨z, k⟩
  · trivial
  · exact u.elim
  · refine ⟨le_rfl, fun r => ?_⟩
    have := u.2.2 r
    rcases e : k r with a | _ | _ <;> rw [e] at this
    · show Weigh _ _ (lower (k r)) _
      rw [e]; trivial
    exacts [this.elim, absurd this.2.1 (by omega)]
/-- A game that answers an oracle call by at most one call, and makes at most w calls of H in each other step from states that meet Inv. -/
theorem within_kept (H : HashAt ν) {w N : ℕ} {v : Gains} {A : I → Prog Q R α} (Inv : σ → Prop)
    (one : Law.Pointwise o (fun _ => true) 1 h) (first : Law.Spends H.isH f w fun y _ => Inv y.2)
    (step : ∀ x s, ¬ o x → Inv s → Law.Spends H.isH (h x s) w fun y _ => Inv y.2) (last : ∀ a s, Inv s → Law.Calls H.isH (l a s) w)
    (b : v.Bounds o A) (n : Sends o A N) :
    WithinGames (Game.on ν f h l) H o A ((Game.on ν f h l).chance A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 425))) :=
  within_gains (Γ := Game.on ν f h l) H (profile_on one) b ((owns _ _ _ _ _ _ _ _ (Game.on ν f h l) o _ A N n).1 Inv w
    ⟨fun _ => spends_lowered first, fun x s e i => spends_lowered (step x s e i), fun a s i => calls_lowered (last a s i)⟩) le_rfl
end
theorem pointwise_all {Q O Z σ : Type} {R : Q → Type} {V : O ⊕ Z → Type} {o : Q → Bool} {h : (x : Q) → σ → Prog (O ⊕ Z) V (R x × σ)} {k : ℕ}
    (u : Law.Pointwise o (Sum.elim (fun _ => true) fun _ => true) k h) : Law.Pointwise o (fun _ => true) k h :=
  (funext fun | .inl _ => rfl | .inr _ => rfl : (Sum.elim (fun _ => true) fun _ => true : O ⊕ Z → Bool) = fun _ => true) ▸ u
/-- Fewer marks need no more calls of a layer's own. -/
theorem own_less {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o} {c c' : Q' ⊕ L.Z → Bool}
    (e : ∀ z, c z → c' z) {A n} (h : L.Own o c' A n) : L.Own o c A n := by
  have less {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} {P P' : β → ℕ → Prop} (i : ∀ a m m', m ≤ m' → P' a m → P a m') {n n'} (l : n ≤ n')
      (h : Law.Spends c' p n P') : Law.Spends c p n' P := by
    induction p generalizing n n' with
    | ret a => exact i a _ _ l h
    | draw p k ih => exact fun b hb => ih b l (h b hb)
    | ask x k ih =>
      have t : (c x).toNat ≤ (c' x).toNat := by have := e x; revert this; cases c x <;> cases c' x <;> simp
      exact ⟨t.trans (h.1.trans l), fun r => ih r (by omega) (h.2 r)⟩
  have mine (p : Prog Q R α) (s m m') (l : m ≤ m') (h : L.Mine o c' p s m) : L.Mine o c p s m' := by
    induction p generalizing s m m' with
    | ret a => exact Law.calls_mono (calls_less e h) l
    | draw p k ih => exact fun b hb => ih b s m m' l (h b hb)
    | ask x k ih =>
      unfold Layer.Mine at h ⊢
      split_ifs at h ⊢
      exacts [fun r => ih r s m m' l (h r), less (fun a _ _ l h => ih a.1 a.2 _ _ l h) l h]
  exact fun i => less (fun a _ _ l h => mine (A a.1) a.2 _ _ l h) le_rfl (h i)
theorem closedStep : Closed := by
  intro I Q O α R RO ν H L A
  have e : (closed ν L).chance A = (Env.random ν).Pr (L.run A ()) := by
    rw [closed, chance_decide, Env.Pr, Env.Pr, Env.law_random, Env.law_random, Layer.run, ExpandA.Swap.lazy_aside,
      show both ν L.ν = laws ν L.ν from funext fun | .inl _ => rfl | .inr _ => rfl]
    rfl
  refine ⟨e, fun _ _ => Iff.rfl, fun o v n one own b => within_gains (Γ := closed ν L) (left H L.ν) (profile_on one) b (fun _ => ?_) e.le⟩
  have mine (p : Prog Q R α) (s m) (h : L.Mine o (left H L.ν).isH p s m) : (closed ν L).Mine o (onSide (left H L.ν).isH) p s m := by
    induction p generalizing s m with
    | ret a => exact calls_lowered (Law.calls_map.2 h)
    | draw p k ih => exact fun b hb => ih b s m (h b hb)
    | ask x k ih =>
      unfold Layer.Mine at h
      show ite _ _ _
      split_ifs at h ⊢
      exacts [fun r => ih r s m (h r), spends_lowered (spends_weaken h fun a _ h => ih a.1 a.2 _ h)]
  exact spends_lowered (spends_weaken (own ()) fun a _ h => mine _ _ _ h)
theorem thresholdStep : Threshold := by
  intro τ O α RO S ν H M C win A
  have e : (threshold ν M C win).chance A = M.adv (.random ν) C win A := by
    rw [threshold, chance_decide, Model.adv]
    congr 1
    simp only [Hop.play, Model.game, Model.play, bind_map_left, LawfulMonad.bind_assoc]
  refine ⟨e, fun v w N first step last b n => e ▸ within_on H (fun x hx => ?_) (Law.calls_map.2 first) step (fun a g => Law.calls_map.2 (last a g)) b n⟩
  cases x with
  | oracle z => exact ⟨z, id, fun _ => rfl⟩
  | _ => cases hx
/-- The calls of one move, from those of a step. -/
theorem calls_answer {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {c : O → Bool} (M : Model S) {w : ℕ}
    (step : ∀ i run x r s, Law.Calls (Sum.elim c fun _ => false) (S.step i run x r s) w) (ideal : ∀ bad i x z, Law.Calls c (S.ideal bad i x z) 0)
    (x g) (hx : ¬ x.isOracle) : Law.Calls c (M.answer x g) w := by
  cases x with
  | oracle x => exact absurd rfl hx
  | step i run x =>
    refine calls_ite (fun r _ => calls_add (m := 0) (p := Prog.serve _ _ _) (calls_host (fun y z => ?_) (step i run x r _) _) fun _ => trivial) trivial
    cases y with
    | inl y => exact Law.calls_map.2 (calls_call y le_rfl)
    | inr y => exact ideal ..
  | corrupt i => trivial
  | ideal i x => exact calls_ite (Law.calls_map.2 (Law.calls_mono (ideal ..) (Nat.zero_le _))) trivial
theorem «private» : Private := by
  intro I Q Z α R V ν o 𝒜 q d h u
  let L : Layer I (Two R V) α I R α := ⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩
  have pass (p : Prog (Q ⊕ Z) (Two R V) α) : p.serve (fun x (s : Unit) => (·, s) <$> call x) () = (·, ()) <$> p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  have run : L.run 𝒜.shadow = fun i => aside ν (𝒜.shadow i) := funext fun i => by
    refine congrArg (aside ν) ?_
    show (𝒜.shadow i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
    rw [pass]; exact (bind_map_left ..).trans (bind_pure _)
  have all (p : Prog _ (Two R V) α) : L.Mine (Sum.elim o fun _ => true) (onBelow o) p () 0 := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact ih
      · rcases x with x | z
        · have e : o x = false := by simpa using hx
          exact ⟨(congrArg Bool.toNat e).le, fun y => by rw [Nat.zero_sub]; exact ih y⟩
        · exact absurd rfl hx
  refine ⟨(Gains.quantum q d h).under (max · 1) 0, run ▸ (passes _ _ _ _ _ _ _ _ L _ o _ ?_).1 ⟨()⟩ 𝒜.shadow (.quantum q d h) 0 (fun i => all _)
    ((meets _ _ _ _ _).2 𝒜 q d h u), fun n ε => by simp [Gains.under]⟩
  rintro (x | z) s hx
  · exact ⟨call _, rfl, fun k => ⟨hx, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨call _, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
/-- From any gains to those of a quantum adversary. -/
theorem quantum_of {I Q α : Type} {R : Q → Type} {Γ : Game I R α} {H : HashAt Γ.ν} {o A} {x y : ℝ} {v : Gains} {q d h n : ℕ}
    (s : WithinGames Γ H o A (x + max 0 (v.search 1 n (1 / 2 ^ 425)))) (e : x ≤ y)
    (g : ∀ n ε, v.search 1 n ε = (Gains.quantum q d h).search 1 n ε := by exact fun _ _ => rfl) :
    WithinGames Γ H o A (y + (Gains.quantum q d h).search 1 n (1 / 2 ^ 425)) := s.mono (add_le_add e (by rw [g]; exact (max_eq_right (sq_nonneg _)).le))
end ReadsOn.Parts
