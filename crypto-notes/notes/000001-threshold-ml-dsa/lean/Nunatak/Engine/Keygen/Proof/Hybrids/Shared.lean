import Nunatak.Engine.Keygen.Proof.Hybrids.Host
/-! # The shared secrets

The game in which each run's honest pair takes a uniform shared secret is the real side of the solver against `F` under the
shared secrets (`shared_real`), and the game in which the pair key comes from a random function is its random side
(`shared_random`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Common.Channels Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb ω : Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
  (expandA : Rho → Mat) (o : (x : Call G κ) → ω → PMF (x.Reply × ω))

/-- A uniform shared secret, and `F` for the pair key and the records. -/
abbrev modeU {X : Type} {RX : X → Type} : Mode G κ Yb X RX := ⟨.uniform, .byF, .byF⟩
/-- A random function for the pair key, and `F` for the records. -/
abbrev modeV {X : Type} {RX : X → Type} : Mode G κ Yb X RX := ⟨.uniform, .random, .byF⟩
/-- The modes of the solver against `F` under the shared secrets. -/
abbrev modeS (k : ℕ) : Mode G κ Yb (PrfCall ℕ) fun _ => Yb × KRec G := ⟨.uniform, .outer fun _ x => outerCall (k, x), .byF⟩

omit [Fintype Yb] [Nonempty Yb] in
/-- The starts of runs keep the relation of two games. -/
def Starts {X X' τ τ' : Type} {RX : X → Type} {RX' : X' → Type} (Glob : ℕ → τ → τ' → Prop)
    (Loc : ℕ → Run G κ Yb → τ → Run G κ Yb → τ' → Prop) (S : GSides G κ X RX τ X' RX' τ' ω) : Prop :=
  ∀ ρ s s' w t t', Rel Glob Loc s (w, t) s' (w, t') →
    S.Tie (fun a u a' u' => Rel Glob Loc (s ++ [a]) u (s' ++ [a']) u') (Run.draw ρ) (w, t) (Run.draw ρ) (w, t')

/-! ## The random side -/

/-- The outer table is empty at the runs that have not started. -/
abbrev SharedGlob (G : FieldQ) (Yb : Type) : ℕ → Unit → (PrfCall ℕ → Option (Yb × KRec G)) → Prop :=
  fun n _ U => ∀ k ≥ n, ∀ x, U (k, x) = none
/-- The run's table of pair keys is the outer table at the run. -/
abbrev SharedLoc (G : FieldQ) (κ : Kem) (Yb : Type) :
    ℕ → Run G κ Yb → Unit → Run G κ Yb → (PrfCall ℕ → Option (Yb × KRec G)) → Prop := fun k r _ r' U =>
  r' = { r with tables := r'.tables } ∧ ∀ x, r.tables.1 x = U (k, x)
theorem shared_random_plan :
    Plan (SharedGlob G Yb) (SharedLoc G κ Yb) F c expandA (plainSides o noCalls tabled) (fun _ => modeV) modeS := by
  let Glob := SharedGlob G Yb
  let Loc := SharedLoc G κ Yb
  have ho : Oracles (plainSides o noCalls (tabled (N := PrfCall ℕ) (Y := Yb × KRec G))) := oracles_of rfl rfl
  refine ⟨ho, ?_, ?_, ?_⟩
  · rintro k r t r' U ⟨e, -⟩
    exact .of_eq (by rw [e]) (by rw [e])
  · rintro n k r t ⟨_, _, _, _, _, T'⟩ U w i bad honest lt g ⟨⟨⟩, l⟩ hi
    refine (tie_same (Inv := fun T _ _ U' => (∀ x, T.1 x = U' (k, x)) ∧ Keeps Glob Loc n k () U () U') ?_ _
      ⟨l, .same g⟩).map ?_
    · rintro x w T t T' U' ⟨l, kp⟩
      cases x with
      | oracle x => exact tie_oracle ho (Inv := fun T _ _ U' => (∀ x, T.1 x = U' (k, x)) ∧ Keeps Glob Loc n k () U () U') x ⟨l, kp⟩
      | derive p ss s =>
        simp only [answer, pairRec]
        split
        · simp only [Functor.map_map]
          refine (tie_lookup T.1 (.inr s) U' (k, .inr s) (l _) w t).map ?_
          rintro a u _ ⟨_, U''⟩ ⟨rfl, rfl, rfl, p₁, p₂⟩
          refine ⟨rfl, rfl, fun x => ?_, kp.trans ⟨fun j hj x => ?_, fun j hj _ r r' l => ⟨l.1, fun x => ?_⟩⟩⟩
          · by_cases e : x = .inr s
            · rw [e]; exact p₁.1.trans p₂.1.symm
            · exact (p₁.2.1 x e).trans ((l x).trans (p₂.2.1 _ fun h => e (congrArg Prod.snd h)).symm)
          · exact (p₂.2.1 _ fun h => by cases h; omega).trans (kp.1 j hj x)
          · exact (l.2 x).trans (p₂.2.1 _ fun h => hj (congrArg Prod.fst h)).symm
        · exact .pure ⟨rfl, rfl, l, kp⟩
      | seed p k s =>
        simp only [answer, valsRec, map_pure, ite_self]
        exact .pure ⟨rfl, rfl, l, kp⟩
      | decaps j ct =>
        simp only [answer]
        split <;> exact .pure ⟨rfl, rfl, l, kp⟩
      | _ => exact .pure ⟨rfl, rfl, l, kp⟩
    · rintro ⟨a, T⟩ u ⟨_, T'⟩ u' ⟨rfl, e, l, kp⟩
      refine ⟨rfl, e, ?_, kp⟩
      rcases a with _ | ⟨out, st⟩ <;> exact ⟨rfl, l⟩
  · rintro n k r t ⟨_, _, _, _, _, T'⟩ U w i x lt g ⟨⟨⟩, l⟩ hi -
    exact .pure ⟨rfl, rfl, ⟨rfl, l⟩, .same g⟩
theorem shared_random_start : Starts (SharedGlob G Yb) (SharedLoc G κ Yb) (plainSides o noCalls tabled) := by
  intro ρ s s' w t U h
  unfold Run.draw
  refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure ?_
  exact h.append (fun k hk => h.2.2.1 k (by omega)) ⟨rfl, fun x => (h.2.2.1 _ le_rfl x).symm⟩ fun _ _ _ _ l => l
theorem shared_random (A : Adversary G κ Yb) (w : ω) :
    wins (both o noCalls) (playWith F c expandA (fun _ => modeV) A) (w, ()) =
      wins (both o (tabled (N := PrfCall ℕ))) (playWith F c expandA modeS A) (w, fun _ => none) :=
  (shared_random_plan F c expandA o).wins_eq (shared_random_start o) A
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ h => by simp at h⟩

/-! ## The real side -/

/-- The table of keys is empty at the runs that have not started. -/
abbrev SecretGlob : ℕ → Unit → (ℕ → Option Str32) → Prop := fun n _ T => ∀ k ≥ n, T k = none
/-- The run's uniform secret is the key of its handle. -/
abbrev SecretLoc (G : FieldQ) (κ : Kem) (Yb : Type) : ℕ → Run G κ Yb → Unit → Run G κ Yb → (ℕ → Option Str32) → Prop :=
  fun k r _ r' T => r' = { r with key := r'.key } ∧ T k = some r.key ∧ Named r
theorem shared_real_plan : Plan SecretGlob (SecretLoc G κ Yb) F c expandA (keySides o noCalls F) (fun _ => modeU) modeS := by
  have ho : Oracles (keySides (H := ℕ) o noCalls F) := oracles_of rfl rfl
  refine ⟨ho, ?_, ?_, ?_⟩
  · rintro k r t r' U ⟨e, -⟩
    exact .of_eq (by rw [e]) (by rw [e])
  · rintro n k r t ⟨_, _, _, key, _, _⟩ Kt w i bad honest lt g ⟨⟨⟩, l, nm⟩ hi
    generalize inboxOf c r i bad honest = ib
    let r' : Run G κ Yb := { r with key := key }
    have late (K : Party → Str32) (s : Str64) (q : Prog (PCall G κ) PCall.Reply (Option (Outbox G κ × PState G κ))) w T
        (st : PState G κ) (hst : st.me = i) : (keySides (H := ℕ) o noCalls F).Tie
        (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ u'.2 = Kt ∧ ∀ x, a.1 = some x → x.2.me = i)
        ((fun o => (o.1.map (settle st), o.2)) <$> q.serve (lateAns F c modeU r i K s) T) (w, t)
        ((fun o => (o.1.map (settle st), o.2)) <$> q.serve (lateAns F c (modeS k) r' i K s) T) (w, Kt) := by
      refine (tie_late ho (Inv := fun T _ T' U => T = T' ∧ U = Kt) ?_ q ⟨rfl, rfl⟩).map ?_
      · rintro p w T t _ _ ⟨rfl, rfl⟩
        simp only [answer, valsRec, map_pure, ite_self]
        exact .pure ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨a, T⟩ u ⟨_, _⟩ u' ⟨rfl, e, rfl, e'⟩
        refine ⟨rfl, e, e', fun x hx => ?_⟩
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact hst
    have main : (keySides (H := ℕ) o noCalls F).Tie
        (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ u'.2 = Kt ∧ ∀ x, a.1 = some x → x.2.me = i)
        (((r.party i).step (fun _ => none) expandA ib).run.serve (answer F c modeU r i) r.tables) (w, t)
        (((r.party i).step (fun _ => none) expandA ib).run.serve (answer F c (modeS k) r' i) r.tables) (w, Kt) := by
      rcases (by omega : (r.party i).stage = 0 ∨ (r.party i).stage = 1 ∨ (r.party i).stage = 2 ∨ 3 ≤ (r.party i).stage)
        with h | h | h | h
      · rw [step_zero (h := h), step_zero (h := h)]
        exact .pure ⟨rfl, rfl, rfl, fun x hx => by cases hx; exact nm i⟩
      · rw [step_one (h := h), step_one (h := h)]
        refine .pure ⟨?_, rfl, rfl, fun x hx => ?_⟩
        · congr 3; funext j ek; simp only [en]; split <;> rfl
        · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
          exact nm i
      · have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
        rw [step_two (h := h) (hme := nm i) (hi := hi) (K := r.key), step_two (h := h) (hme := nm i) (hi := hi) (K := key)]
        · cases other₂ c (r.party i) ib (r.coins i c) with
          | none => exact .pure ⟨rfl, rfl, rfl, nofun⟩
          | some so =>
            refine ho.bind fun sid w => Sides.Tie.bind (Rel := fun a u a' u' => a = a' ∧ u = (w, t) ∧ u' = (w, Kt)) ?_ ?_
            · intro Φ Φ' _ e
              simp only [answer, if_true, pairRec, map_pure, mean_lawWith_map, outerCall, lawWith_call, keySides, both, keyed,
                mean_map, peek_some l, mean_pure, mean_lawWith_pure]
              exact e _ _ _ _ ⟨rfl, rfl, rfl⟩
            · rintro b _ _ _ ⟨rfl, rfl, rfl⟩
              exact .of_eq (tail_late₀ ..) (tail_late₀ ..) (late _ _ _ w _ _ (nm i))
        all_goals simp only [answer, en, n₂, if_true, map_pure, implies_true, r']
      · exact .of_eq (step_late₀ (h := h) ..) (step_late₀ (h := h) ..) (late _ _ _ w _ _ (nm i))
    refine main.map ?_
    rintro ⟨a, T⟩ u _ ⟨_, _⟩ ⟨rfl, e, rfl, me⟩
    refine ⟨rfl, e, ⟨?_, ?_, Named.after (r := { r with tables := T }) nm _ me⟩, .same g⟩
    all_goals rcases a with _ | ⟨out, st⟩
    exacts [rfl, rfl, l, l]
  · rintro n k r t ⟨_, _, _, _, _, _⟩ U w i x lt g ⟨⟨⟩, l⟩ hi -
    exact .pure ⟨rfl, rfl, ⟨rfl, l⟩, .same g⟩
theorem shared_real_start : Starts SecretGlob (SecretLoc G κ Yb) (keySides o noCalls F) := by
  intro ρ s s' w t Kt h
  unfold Run.draw
  refine .sample _ fun fresh => .sample _ fun coins => .sample_right _ fun key' =>
    tie_key _ id (PMF.map_id _) s.length (h.2.2.1 _ le_rfl) fun key T p => ?_
  refine h.append (fun k hk => ?_) ⟨rfl, p.1, fun _ => rfl⟩ fun j hj _ _ l => ⟨l.1, ?_, l.2.2⟩
  · exact (p.2.1 k (by omega)).trans (h.2.2.1 k (by omega))
  · exact (p.2.1 j (by omega)).trans l.2.1
theorem shared_real (A : Adversary G κ Yb) (w : ω) :
    wins (both o noCalls) (playWith F c expandA (fun _ => modeU) A) (w, ()) =
      wins (both o (keyed (H := ℕ) F)) (playWith F c expandA modeS A) (w, fun _ => none) :=
  (shared_real_plan F c expandA o).wins_eq (shared_real_start F o) A
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ h => by simp at h⟩

end Nunatak.Engine.Keygen.Hybrids
