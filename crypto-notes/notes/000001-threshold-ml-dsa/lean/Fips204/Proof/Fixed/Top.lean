import Fips204.Proof.Fixed.Uniform
/-! # The derived values under fixed hash functions -/
noncomputable section
namespace Fips204.Fixed
open Common Common.Prog Fips204.Derived Common.Threshold.Witness Function
open scoped ENNReal
set_option maxRecDepth 10000
variable {X : Xof} {b : Bound} {strong full : Bool}

def idealSigner (X : Xof) (L : ℕ) (a : Rho × Mat) (s : Common.Pair) : (x : Empty ⊕ Bytes) → IdealLog →
    Closed (Two (fun _ => Unit) (fun _ => Option Sig) x × IdealLog)
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun σ => (σ, (m, σ) :: log)) <$> Stock.sign (hash X) 55 L a s m
/-- The ideal game after the draws of the matrix and the key. -/
def idealAt (X : Xof) (b : Bound) (strong full : Bool) (B : IdealForger) (a : Rho × Mat) (s : Common.Pair) : Closed Prop :=
  (fun r => idealVerdict X strong (PK.of a (shown full (image a.2 s))) r.1.1 r.1.2 r.2) <$>
    (B (a, shown full (image a.2 s))).serve (idealSigner X b.tries a s) []
theorem ideal_eq (B : IdealForger) : ideal X b strong full B = (mean ((unif Rho).bind fun rho => Stock.key.bind fun s =>
    val (idealAt X b strong full B (rho, matrixOf X.G b rho) s)) ind).toReal := by
  have e (a s) : idealSigner X b.tries a s = ((plain X b).mldsa full Stock.key b.tries 55).oracle (a, s) :=
    funext fun x => funext fun log => by cases x <;> rfl
  have : ideal X b strong full B = Env.closed.Pr (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      idealAt X b strong full B (rho, matrixOf X.G b rho) s) := by
    simp only [idealAt, e]
    cases strong <;> rfl
  rw [this, pr_val, mean_ind_true]; rfl
/-- The game on uniform draws. -/
def uniformLaw (X : Xof) (b : Bound) (strong full : Bool) (B : Forger) : PMF (Prop × List Bytes) :=
  (unif Rho).bind fun rho => Stock.key.bind fun s =>
    val (play X b strong full B (uniform b) (List.ofFn rho) (some (ofVec s.1, ofVec s.2)))
theorem val_uniform (B : Forger) : val (onUniformKey X b strong full B (uniform b)) = uniformLaw X b strong full B :=
  congrArg _ (funext fun rho => PMF.bind_map Stock.key _ fun s => val (play X b strong full B (uniform b) (List.ofFn rho) s))
theorem pr_uniform (B : Forger) (E : Prop × List Bytes → Prop) : Env.closed.Pr (E <$> onUniformKey X b strong full B (uniform b)) =
    (mean (uniformLaw X b strong full B) fun r => ind (E r)).toReal := by
  rw [pr_val, val, fixed_map, ← mean_ind_true, mean_map, ← val_uniform]

/-- The key of the standard for a seed at which ExpandA ends and a short pair. -/
theorem exists_key {rho : Rho} {A} (hA : expandA ml65 X b (List.ofFn rho) = some A) {s} (hs : s ∈ Stock.key.support) :
    ∃ k : Key, k.Fits X.G b ∧ rho = k.rho ∧ (k.rho, matrixOf X.G b k.rho) = k.a ∧ s = k.s ∧
      (ofVec k.s.1, ofVec k.s.2) = (k.s1, k.s2) := by
  rw [expand_G] at hA
  have := Stock.key_short hs
  refine ⟨⟨rho, A, ofVec s.1, ofVec s.2⟩, ⟨hA, ?_, ?_⟩, rfl, by rw [matrixOf, hA]; rfl, ?_, ?_⟩
  · rw [norm_eq_size, ← toVec_eq, toVec_ofVec]; exact this.1
  · rw [norm_eq_size, ← toVec_eq, toVec_ofVec]; exact this.2
  · simp only [Key.s, toVec_ofVec]
  · simp only [Key.s, ofVec_toVec]

theorem forward_key (hb : b.ball ≤ 256) (B : IdealForger) (k : Key) (h : k.Fits X.G b) :
    Coupled (fun (w : Prop) r => w → r.1 ∨ Miss X b r.2) 1 0 (val (idealAt X b strong full B k.a k.s))
      (val (play X b strong full (toReal X b B) (uniform b) (List.ofFn k.rho) (some (k.s1, k.s2)))) := by
  rw [play_key k (by rw [expand_G]; exact h.1), idealAt, toReal, k.keyOf_eq h, k.image_eq, k.of_shown, serve_map, serve_via,
    Functor.map_map, val, val, fixed_map, fixed_map]
  refine Coupled.map ?_
  rw [← val, ← val, val_serve, val_serve]
  refine (run_until (Bad := fun st => Miss X b st.2) (Inv := Logs) (fun x st w => ?_) (fun x st log i => ?_) _
    (s := ([], [])) (t := []) ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).2.mono ?_ le_rfl le_rfl
  · obtain x | M := x
    · exact x.elim
    · intro r hr
      simp only [serve_map, serve_call, val, fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      exact stays k M st w r hr
  · obtain x | M := x
    · exact x.elim
    · simp only [serve_map, serve_call, val, fixed_map, idealSigner]
      exact sign_both k hb M (Option.map decodeSig) id (fun s v => by
        cases s with
        | none => rfl
        | some s => exact congrArg some (decode_encode (v s rfl))) i
  · rintro ⟨⟨m, s⟩, log⟩ ⟨_, st⟩ (⟨ct, a, w⟩ | ⟨rfl, i⟩) v
    · exact .inr ⟨ct, List.mem_cons_of_mem _ a, w⟩
    · exact last_forward k hb h i m s v
theorem back_key (hb : b.ball ≤ 256) (B : Forger) (k : Key) (h : k.Fits X.G b) :
    Coupled (fun r (w : Prop) => r.1 ∧ ¬ Miss X b r.2 → w) 1 0
      (val (play X b strong full B (uniform b) (List.ofFn k.rho) (some (k.s1, k.s2))))
      (val (idealAt X b strong full (toIdeal full B) k.a k.s)) := by
  rw [play_key k (by rw [expand_G]; exact h.1), idealAt, toIdeal, k.image_eq, k.pkOf_eq, k.of_shown, serve_map, serve_via,
    Functor.map_map, val, val, fixed_map, fixed_map]
  refine Coupled.map ?_
  rw [← val, ← val, val_serve, val_serve]
  refine (run_until (Bad := fun st => Miss X b st.2) (Inv := Logs) (fun x st w => ?_) (fun x st log i => ?_) _
    (s := ([], [])) (t := []) ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).1.mono ?_ le_rfl le_rfl
  · obtain x | M := x
    · exact x.elim
    · exact stays k M st w
  · obtain x | M := x
    · exact x.elim
    · simp only [serve_map, serve_call, val, fixed_map, idealSigner, PMF.map_comp]
      have := sign_both (X := X) k hb M id (Option.map encodeSig) (fun _ _ => rfl) i
      rwa [show (fun r : Option Bytes × State => (id r.1, r.2)) = id from rfl, PMF.map_id] at this
  · rintro ⟨⟨m, s⟩, st⟩ ⟨_, log⟩ (⟨ct, a, w⟩ | ⟨rfl, i⟩) v
    · exact absurd ⟨ct, List.mem_cons_of_mem _ a, w⟩ v.2
    · exact last_back k hb h i m s v.1 v.2

theorem ideal_le (hb : b.ball ≤ 256) (B : IdealForger) : ideal X b strong full B ≤
    wins X b strong full (toReal X b B) (uniform b) + matrixFails X.G b + runsOut X b strong full (toReal X b B) := by
  have c := ((Both.off (unif Rho) (Bad := fun rho => expandA ml65 ⟨fun _ _ => 0, X.G⟩ b (List.ofFn rho) = none) le_rfl).1.bind
    (Rel₂ := fun (w : Prop) r => w → r.1 ∨ Miss X b r.2) (k₂ := 1) (ε₂ := 0)
    (f := fun rho => Stock.key.bind fun s => val (idealAt X b strong full B (rho, matrixOf X.G b rho) s))
    (f' := fun rho => Stock.key.bind fun s => val (play X b strong full (toReal X b B) (uniform b) (List.ofFn rho)
      (some (ofVec s.1, ofVec s.2)))) (by
      rintro rho _ ⟨rfl, h⟩
      obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.1 h
      refine ((coupled_supp (Coupled.refl _)).bind ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
      rintro s _ ⟨rfl, hs, -⟩
      obtain ⟨k, fit, rfl, e, rfl, e'⟩ := exists_key ((expand_G X _).trans hA) hs
      rw [e, e']
      exact forward_key hb B k fit))
    ind (fun r => ind r.1 + ind (Miss X b r.2)) ind_le_one fun _ _ r => (ind_mono r).trans (ind_or_le _ _)
  rw [one_mul, one_mul, add_zero, mean_add, mean_ind (unif Rho)] at c
  rw [ideal_eq, wins, runsOut, pr_uniform, pr_uniform, matrixFails, add_right_comm,
    ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  exact toReal_le_add (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩)
    (by rw [← mean_ind]; exact mean_ind_ne_top _ _) c
theorem le_ideal (hb : b.ball ≤ 256) (B : Forger) : wins X b strong full B (uniform b) ≤
    ideal X b strong full (toIdeal full B) + runsOut X b strong full B := by
  have c := ((Coupled.refl (unif Rho)).bind (Rel₂ := fun r (w : Prop) => r.1 ∧ ¬ Miss X b r.2 → w) (k₂ := 1) (ε₂ := 0)
    (f := fun rho => Stock.key.bind fun s => val (play X b strong full B (uniform b) (List.ofFn rho) (some (ofVec s.1, ofVec s.2))))
    (f' := fun rho => Stock.key.bind fun s => val (idealAt X b strong full (toIdeal full B) (rho, matrixOf X.G b rho) s)) (by
      rintro rho _ rfl
      refine ((coupled_supp (Coupled.refl _)).bind ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
      rintro s _ ⟨rfl, hs, -⟩
      cases hA : expandA ml65 X b (List.ofFn rho) with
      | none =>
        rw [play_none (.inl hA)]
        exact (both_left _ fun a ha _ w => by rw [(PMF.mem_support_pure_iff _ _).1 ha] at w; exact w.1.elim).1
      | some A =>
        obtain ⟨k, fit, rfl, e, rfl, e'⟩ := exists_key hA hs
        rw [e, e']
        exact back_key hb B k fit))
    (fun r => ind (r.1 ∧ ¬ Miss X b r.2)) ind (fun _ => ind_le_one _) fun _ _ r => ind_mono r
  rw [one_mul, one_mul, add_zero, add_zero] at c
  rw [ideal_eq, wins, runsOut, pr_uniform, pr_uniform]
  refine toReal_le_add (mean_ne_top _ ind_le_one) (mean_ind_ne_top _ _) (le_trans ?_ (add_le_add c le_rfl))
  refine (mean_ind_mono _ fun r _ w => ?_).trans (mean_ind_or_le _ _ _)
  exact (Classical.em _).symm.imp (⟨w, ·⟩) id

theorem forward : Forward := fun X b strong full qS B hb hB => by
  have calls (pk) : (toReal X b B pk).Calls (·.isRight) qS := by
    refine Calls.map ((Calls.via (k := 1) (fun x => ?_) (hB _)).mono (by omega))
    obtain x | m := x
    · exact x.elim
    · exact (Calls.call_one _).map
  refine ⟨?_, calls⟩
  have := (abs_le.1 (chance_uniform (X := X) (b := b) (strong := strong) (full := full) calls)).1
  have := ideal_le (X := X) (strong := strong) (full := full) hb B
  linarith
theorem back : Back := fun X b strong full qS B hb hB => by
  refine ⟨?_, nonce_calls hB⟩
  have := (abs_le.1 (chance_uniform (X := X) (b := b) (strong := strong) (full := full) hB)).2
  have := le_ideal (X := X) (strong := strong) (full := full) hb B
  linarith
end Fips204.Fixed
