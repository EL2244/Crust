import Nunatak.Engine.Keygen.Proof.Hybrids.Shared
/-! # The pair keys

The game in which the honest pair's pair key comes from a random function is the real side of the solver against `F` under
the pair keys (`pair_real`): the pair key at a run's name is the field `pair` of a fresh record, which the parties read only
through `F`. The game in which the records come from random functions too is its random side (`pair_random`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Common.Channels Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb ω : Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
  (expandA : Rho → Mat) (o : (x : Call G κ) → ω → PMF (x.Reply × ω))

/-- The modes of the solver against `F` under the pair keys. -/
abbrev modeP (k : ℕ) : Mode G κ Yb (PrfCall (ℕ × Str64)) fun _ => Yb × KRec G :=
  ⟨.uniform, .random, .outer fun s x => outerCall ((k, s), x)⟩

theorem tie_lookup_same {Q Q' υ υ' N : Type} {R : Q → Type} {R' : Q' → Type} (S : Sides Q R υ Q' R' υ')
    (T : N → Option (Yb × KRec G)) (x : N) (u : υ) (u' : υ') :
    S.Tie (fun a t a' t' => a = a' ∧ t = u ∧ t' = u') (lookupRec T x) u (lookupRec T x) u' := by
  unfold lookupRec
  cases T x with
  | some v => exact .pure ⟨rfl, rfl, rfl⟩
  | none => exact .sample _ fun _ => .pure ⟨rfl, rfl, rfl⟩

/-! ## The random side -/

/-- The outer table is empty at the runs that have not started. -/
abbrev RecGlob (G : FieldQ) (Yb : Type) : ℕ → Unit → (PrfCall (ℕ × Str64) → Option (Yb × KRec G)) → Prop := fun n _ U =>
  ∀ k ≥ n, ∀ s x, U ((k, s), x) = none
/-- The run's tables of records are the outer table at the run. -/
abbrev RecLoc (G : FieldQ) (κ : Kem) (Yb : Type) :
    ℕ → Run G κ Yb → Unit → Run G κ Yb → (PrfCall (ℕ × Str64) → Option (Yb × KRec G)) → Prop := fun k r _ r' U =>
  r' = { r with tables := r'.tables } ∧ r'.tables.1 = r.tables.1 ∧ ∀ s x, r.tables.2 s x = U ((k, s), x)
theorem tie_rec {n k : ℕ} (lt : k < n) (key key' : Str32) (s : Str64) (x : Name) (T T' : Tables G Yb) (w : ω) (t : Unit) U
      (g : RecGlob G Yb n t U) (l₁ : T'.1 = T.1) (l₂ : ∀ s x, T.2 s x = U ((k, s), x)) :
      (plainSides o noCalls (tabled (N := PrfCall (ℕ × Str64)))).Tie (fun a u a' u' => a.1 = a'.1 ∧ u.1 = u'.1 ∧
        a'.2.1 = a.2.1 ∧ (∀ s x, a.2.2 s x = u'.2 ((k, s), x)) ∧ Keeps (RecGlob G Yb) (RecLoc G κ Yb) n k () U () u'.2)
      (valsRec F (Mode.sim : Mode G κ Yb Empty fun e => e.elim).vals key s x T) (w, t)
      (valsRec F (modeP k).vals key' s x T') (w, U) := by
    refine (tie_lookup (T.2 s) x U ((k, s), x) (l₂ _ _) w t).map ?_
    rintro a u _ ⟨_, U'⟩ ⟨rfl, rfl, rfl, p₁, p₂⟩
    refine ⟨rfl, rfl, l₁, fun s' x' => ?_, fun j hj s' x' => ?_, fun j hj _ r r' l => ⟨l.1, l.2.1, fun s' x' => ?_⟩⟩
    · by_cases e : s' = s
      · subst e
        dsimp only
        rw [update_self]
        by_cases e : x' = x
        · rw [e]; exact p₁.1.trans p₂.1.symm
        · exact (p₁.2.1 x' e).trans ((l₂ _ _).trans (p₂.2.1 _ fun h => e (congrArg Prod.snd h)).symm)
      · dsimp only
        rw [update_of_ne e]
        exact (l₂ _ _).trans (p₂.2.1 _ fun h => e (congrArg (·.1.2) h)).symm
    · exact (p₂.2.1 _ fun h => by cases h; omega).trans (g j hj _ _)
    · exact (l.2.2 _ _).trans (p₂.2.1 _ fun h => hj (congrArg (·.1.1) h)).symm
theorem pair_random_plan :
    Plan (RecGlob G Yb) (RecLoc G κ Yb) F c expandA (plainSides o noCalls tabled) (fun _ => .sim) modeP := by
  let Glob := RecGlob G Yb
  let Loc := RecLoc G κ Yb
  have ho : Oracles (plainSides o noCalls (tabled (N := PrfCall (ℕ × Str64)) (Y := Yb × KRec G))) := oracles_of rfl rfl
  refine ⟨ho, ?_, ?_, ?_⟩
  · rintro k r t r' U ⟨e, -⟩
    exact .of_eq (by rw [e]) (by rw [e])
  · rintro n k r t ⟨_, _, _, _, _, T'⟩ U w i bad honest lt g ⟨⟨⟩, l₁, l₂⟩ hi
    let Inv : Tables G Yb → Unit → Tables G Yb → (PrfCall (ℕ × Str64) → Option (Yb × KRec G)) → Prop := fun T _ T' U' =>
      T'.1 = T.1 ∧ (∀ s x, T.2 s x = U' ((k, s), x)) ∧ Keeps Glob Loc n k () U () U'
    refine (tie_same (Inv := Inv) ?_ _ ⟨l₁, l₂, .same g⟩).map ?_
    · rintro x w T t T' U' ⟨l₁, l₂, kp⟩
      cases x with
      | oracle x => exact tie_oracle ho (Inv := Inv) x ⟨l₁, l₂, kp⟩
      | derive p ss s =>
        simp only [answer, pairRec, Mode.sim]
        split
        · simp only [Functor.map_map, l₁]
          refine (tie_lookup_same _ T.1 (.inr s) _ _).map ?_
          rintro a _ _ _ ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, l₂, kp⟩
        · exact .pure ⟨rfl, rfl, l₁, l₂, kp⟩
      | seed p key s =>
        simp only [answer]
        split
        · refine (tie_rec F o lt key key s _ T T' w t U' kp.1 l₁ l₂).map ?_
          rintro a u a' u' ⟨e₁, e₂, e₃, e₄, e₅⟩
          exact ⟨congrArg Prod.snd e₁, e₂, e₃, e₄, kp.trans e₅⟩
        · exact .pure ⟨rfl, rfl, l₁, l₂, kp⟩
      | decaps j ct =>
        simp only [answer, Mode.sim]
        split <;> exact .pure ⟨rfl, rfl, l₁, l₂, kp⟩
      | _ => exact .pure ⟨rfl, rfl, l₁, l₂, kp⟩
    · rintro ⟨a, T⟩ u ⟨_, T'⟩ u' ⟨rfl, e, l₁, l₂, kp⟩
      refine ⟨rfl, e, ?_, kp⟩
      rcases a with _ | ⟨out, st⟩ <;> exact ⟨rfl, l₁, l₂⟩
  · rintro n k r t ⟨_, _, _, _, _, T'⟩ U w i x lt g ⟨⟨⟩, l₁, l₂⟩ hi -
    refine (tie_rec F o lt _ _ _ _ _ _ w t U g l₁ l₂).mono ?_
    rintro a u a' u' ⟨e₁, e₂, e₃, e₄, e₅⟩
    exact ⟨congrArg Prod.fst e₁, e₂, ⟨rfl, e₃, e₄⟩, e₅⟩
theorem pair_random_start : Starts (RecGlob G Yb) (RecLoc G κ Yb) (plainSides o noCalls tabled) := by
  intro ρ s s' w t U h
  unfold Run.draw
  refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure ?_
  exact h.append (fun k hk => h.2.2.1 k (by omega)) ⟨rfl, rfl, fun _ _ => (h.2.2.1 _ le_rfl _ _).symm⟩
    fun _ _ _ _ l => l
theorem pair_random (A : Adversary G κ Yb) (w : ω) :
    wins (both o noCalls) (playWith F c expandA (fun _ => .sim) A) (w, ()) =
      wins (both o (tabled (N := PrfCall (ℕ × Str64)))) (playWith F c expandA modeP A) (w, fun _ => none) :=
  (pair_random_plan F c expandA o).wins_eq (pair_random_start o) A
    ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ h => by simp at h⟩

/-! ## The real side -/

omit [Nonempty Yb] in
/-- The field `pair` of a uniform record is uniform. -/
theorem unif_pair [Nonempty Yb] : (unif (Yb × KRec G)).map (·.2.pair) = unif Str32 := ext_mean fun φ => by
  rw [mean_map, mean_unif_prod]
  simp only [mean_const]
  refine (mean_unif_congr KRec.equiv fun x => φ x.1).trans ?_
  rw [mean_unif_prod]
  simp only [mean_const]
omit [Fintype Yb] [Nonempty Yb] in
/-- The party holds its pair keys. -/
def Ready (st : PState G κ) : Prop := 3 ≤ st.stage ∨ st.kept.isSome
omit [Fintype Yb] [Nonempty Yb] in
/-- At each name, both tables of run `k` and the table of keys are drawn together, and the key is the left pair key. -/
def Tabs (k : ℕ) (T T' : Tables G Yb) (Kt : ℕ × Str64 → Option Str32) : Prop := ∀ s,
  (T.1 (.inr s) = none ∧ T'.1 (.inr s) = none ∧ Kt (k, s) = none) ∨
    ∃ v v', T.1 (.inr s) = some v ∧ T'.1 (.inr s) = some v' ∧ Kt (k, s) = some v.2.pair
/-- The table of keys grows at handles of run `k` alone. -/
def Grows (k : ℕ) (Kt Kt' : ℕ × Str64 → Option Str32) : Prop :=
  (∀ h, h.1 ≠ k → Kt' h = Kt h) ∧ ∀ h v, Kt h = some v → Kt' h = some v
omit [Fintype Yb] [Nonempty Yb] in
/-- A party's states in the two games: they differ in the honest pair's key alone, which on the left is the key of the
handle. -/
def Twin (c : Party) (k : ℕ) (j : Party) (st st' : PState G κ) (Kt : ℕ × Str64 → Option Str32) : Prop :=
  st' = rekey st st'.keys ∧ (∀ p ≠ c, st'.keys p = st.keys p) ∧ st.me = j ∧ (Ready st → Kt (k, st.sid) = some (st.keys c))

theorem tie_derive {k : ℕ} {r r' : Run G κ Yb} {i : Party} (ss : Str32) (s : Str64) {T T' : Tables G Yb}
    {Kt : ℕ × Str64 → Option Str32} (h : Tabs k T T' Kt) (w : ω) (t : Unit) :
    (keySides o noCalls F).Tie (fun a u a' u' => u = (w, t) ∧ u'.1 = w ∧ Tabs k a.2 a'.2 u'.2 ∧ u'.2 (k, s) = some a.1 ∧
        Grows k Kt u'.2)
      (answer F c modeV r i (.derive c ss s) T) (w, t) (answer F c (modeP k) r' i (.derive c ss s) T') (w, Kt) := by
  simp only [answer, if_true, pairRec, Functor.map_map, lookupRec]
  rcases h s with ⟨e₁, e₂, e₃⟩ | ⟨v, v', e₁, e₂, e₃⟩ <;> simp only [e₁, e₂, map_bind, map_pure]
  · refine .sample_right _ fun v' => tie_key _ _ unif_pair (k, s) e₃ fun v Kt' p => ⟨rfl, rfl, fun s' => ?_, p.1, ?_, ?_⟩
    · by_cases e : s' = s
      · subst e
        exact .inr ⟨v, v', (puts_new e₁ v).1, (puts_new e₂ v').1, p.1⟩
      · have n : (Sum.inr s' : Name) ≠ .inr s := fun x => e (Sum.inr.inj x)
        have n' : Kt' (k, s') = Kt (k, s') := p.2.1 _ fun x => e (congrArg Prod.snd x)
        dsimp only
        rw [(puts_new e₁ v).2.1 _ n, (puts_new e₂ v').2.1 _ n, n']
        exact h s'
    · exact fun h hh => p.2.1 _ fun x => hh (congrArg Prod.fst x)
    · exact fun h v hv => (p.2.1 _ fun x => by rw [x, e₃] at hv; cases hv).trans hv
  · exact .pure ⟨rfl, rfl, h, e₃, fun _ _ => rfl, fun _ _ x => x⟩
theorem tie_vals {k : ℕ} (key key' : Str32) (s : Str64) (x : Name) (T T' : Tables G Yb) {Kt : ℕ × Str64 → Option Str32}
    (h : Kt (k, s) = some key) (w : ω) (t : Unit) :
    (keySides o noCalls F).Tie (fun a u a' u' => a.1 = a'.1 ∧ a.2 = T ∧ a'.2 = T' ∧ u = (w, t) ∧ u' = (w, Kt))
      (valsRec F .byF key s x T) (w, t) (valsRec F (modeP (κ := κ) k).vals key' s x T') (w, Kt) := fun Φ Φ' _ e => by
  simp only [valsRec, mean_lawWith_map, outerCall, lawWith_call, keySides, both, keyed, mean_map, peek_some h, mean_pure,
    mean_lawWith_pure]
  exact e _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The table of keys is empty at the runs that have not started. -/
abbrev KeyGlob : ℕ → Unit → (ℕ × Str64 → Option Str32) → Prop := fun n _ Kt => ∀ k ≥ n, ∀ s, Kt (k, s) = none
/-- The parties of the two runs are twins, and the tables are drawn together. -/
abbrev KeyLoc (G : FieldQ) (κ : Kem) (Yb : Type) :
    ℕ → Run G κ Yb → Unit → Run G κ Yb → (ℕ × Str64 → Option Str32) → Prop := fun k r _ r' Kt =>
  r' = { r with party := r'.party, tables := r'.tables } ∧ (∀ j, Twin c k j (r.party j) (r'.party j) Kt) ∧
    Tabs k r.tables r'.tables Kt
theorem pair_real_plan : Plan KeyGlob (KeyLoc c G κ Yb) F c expandA (keySides o noCalls F) (fun _ => modeV) modeP := by
  have ho : Oracles (keySides (H := ℕ × Str64) o noCalls F) := oracles_of rfl rfl
  refine ⟨ho, ?_, ?_, ?_⟩
  · rintro k r t r' U ⟨e, tw, -⟩
    refine ⟨by rw [e], fun i => ?_⟩
    rw [(tw i).1]
    exact ⟨rfl, rfl, rfl, rfl, (tw i).2.1⟩
  · rintro n k r t ⟨_, _, P', _, _, T'⟩ Kt w i bad honest lt g ⟨⟨⟩, tw, tb⟩ hi
    generalize inboxOf c r i bad honest = ib
    let r' : Run G κ Yb := { r with party := P', tables := T' }
    let Out : Option (Outbox G κ × PState G κ) × Tables G Yb → ω × Unit → Option (Outbox G κ × PState G κ) × Tables G Yb →
        ω × (ℕ × Str64 → Option Str32) → Prop := fun a u a' u' =>
      (∃ K, a'.1 = a.1.map (fun x => (x.1, rekey x.2 K)) ∧ ∀ x, a.1 = some x → Twin c k i x.2 (rekey x.2 K) u'.2) ∧
        u.1 = u'.1 ∧ Tabs k a.2 a'.2 u'.2 ∧ Grows k Kt u'.2
    have late (st : PState G κ) (K : Party → Str32) (q : Prog (PCall G κ) PCall.Reply (Option (Outbox G κ × PState G κ)))
        w T T' Kt' (hK : ∀ p ≠ c, K p = st.keys p) (hst : st.me = i) (hc : Kt' (k, st.sid) = some (st.keys c))
        (tb : Tabs k T T' Kt') (gr : Grows k Kt Kt') : (keySides o noCalls F).Tie Out
        ((fun o => (o.1.map (settle st), o.2)) <$> q.serve (lateAns F c modeV r i st.keys st.sid) T) (w, t)
        ((fun o => (o.1.map (settle (rekey st K)), o.2)) <$> q.serve (lateAns F c (modeP k) r' i K st.sid) T') (w, Kt') := by
      refine (tie_late ho (Inv := fun T₁ _ T₁' U => T₁ = T ∧ T₁' = T' ∧ U = Kt') ?_ q ⟨rfl, rfl, rfl⟩).map ?_
      · rintro p w _ t _ _ ⟨rfl, rfl, rfl⟩
        simp only [answer]
        split
        · rename_i e
          subst e
          refine (tie_vals F o _ _ _ _ _ _ hc w t).map ?_
          rintro a _ a' _ ⟨e, rfl, rfl, rfl, rfl⟩
          exact ⟨congrArg Prod.snd e, rfl, rfl, rfl, rfl⟩
        · rename_i e
          rw [hK p e]
          exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨a, _⟩ u ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, e, rfl, rfl, rfl⟩
        refine ⟨⟨K, by cases a <;> rfl, fun x hx => ?_⟩, e, tb, gr⟩
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact ⟨rfl, hK, hst, fun _ => hc⟩
    obtain ⟨e, hK, hme, hr⟩ := tw i
    have same : Grows k Kt Kt := ⟨fun _ _ => rfl, fun _ _ x => x⟩
    have main : (keySides o noCalls F).Tie Out
        (((r.party i).step (fun _ => none) expandA ib).run.serve (answer F c modeV r i) r.tables) (w, t)
        (((rekey (r.party i) (P' i).keys).step (fun _ => none) expandA ib).run.serve (answer F c (modeP k) r' i) T') (w, Kt) := by
      rcases (by omega : (r.party i).stage = 0 ∨ (r.party i).stage = 1 ∨ (r.party i).stage = 2 ∨ 3 ≤ (r.party i).stage)
        with h | h | h | h
      · rw [step_zero (h := h), step_zero (st := rekey (r.party i) (P' i).keys) (h := h)]
        refine .pure ⟨⟨(P' i).keys, rfl, fun x hx => ?_⟩, rfl, tb, same⟩
        cases hx
        exact ⟨rfl, hK, hme, fun x => hr (.inr (x.resolve_left (by simp [out₀])))⟩
      · rw [step_one (h := h), step_one (st := rekey (r.party i) (P' i).keys) (h := h)]
        refine .pure ⟨⟨(P' i).keys, ?_, fun x hx => ?_⟩, rfl, tb, same⟩
        · dsimp only
          rw [Option.map_map]; rfl
        · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
          exact ⟨rfl, hK, hme, fun x => hr (.inr (x.resolve_left (by simp [out₁])))⟩
      · have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
        rw [step_two (h := h) (hme := hme) (hi := hi) (K := r.key),
          step_two (st := rekey (r.party i) (P' i).keys) (h := h) (hme := hme) (hi := hi) (K := r.key)]
        · show Sides.Tie _ _ _ _ ((other₂ c (r.party i) ib (r.coins i c)).elim _ _) _
          cases other₂ c (r.party i) ib (r.coins i c) with
          | none => exact .pure ⟨⟨0, rfl, nofun⟩, rfl, tb, same⟩
          | some so =>
            refine ho.bind fun sid w => (tie_derive F c o r.key sid tb w t).bind ?_
            rintro b _ b' ⟨_, Kt'⟩ ⟨rfl, rfl, tb', hc, gr⟩
            refine .of_eq (tail_late₀ ..) (tail_late F c _ _ i (state₂ (r.party i) ib sid
              (keys₂ c i b.1 (F so (.inr sid)).2.pair)) _ (keys₂ c i b'.1 (F so (.inr sid)).2.pair))
              (late _ _ _ _ _ _ _ (fun p hp => ?_) hme ?_ tb' gr)
            · simp only [state₂, keys₂, if_neg hp]
            · simpa only [state₂, keys₂, if_true] using hc
        all_goals simp only [answer, en, n₂, if_true, map_pure, implies_true, r']
      · exact .of_eq (step_late₀ (h := h) ..) (step_late (h := h) ..) (late _ _ _ _ _ _ _ hK hme (hr (.inl h)) tb same)
    unfold runStep
    rw [show (r'.party i) = rekey (r.party i) (P' i).keys from e]
    refine main.map ?_
    rintro ⟨a, T⟩ u ⟨_, T''⟩ ⟨_, Kt'⟩ ⟨⟨K, rfl, hx⟩, e', tb', gr⟩
    have old (j : Party) : Twin c k j (r.party j) (P' j) Kt' :=
      ⟨(tw j).1, (tw j).2.1, (tw j).2.2.1, fun x => gr.2 _ _ ((tw j).2.2.2 x)⟩
    refine ⟨by cases a <;> rfl, e', ?_, fun j hj s => (gr.1 _ (by dsimp only; omega)).trans (g j hj s),
      fun j hj _ r r' l => ⟨l.1, fun p => ⟨(l.2.1 p).1, (l.2.1 p).2.1, (l.2.1 p).2.2.1, fun x => ?_⟩, fun s => ?_⟩⟩
    · rcases a with _ | ⟨out, st⟩ <;> refine ⟨rfl, fun j => ?_, tb'⟩ <;> simp only [Run.after, Option.map_some, Option.map_none] <;>
        by_cases b : j = i
      · subst b
        rw [update_self, update_self]
        exact ⟨congrArg PState.stop (old j).1, (old j).2⟩
      · rw [update_of_ne b, update_of_ne b]; exact old j
      · subst b
        rw [update_self, update_self]
        exact hx _ rfl
      · rw [update_of_ne b, update_of_ne b]; exact old j
    · exact (gr.1 _ hj).trans ((l.2.1 p).2.2.2 x)
    · rw [gr.1 (j, s) hj]; exact l.2.2 s
  · rintro n k r t ⟨_, _, P', _, _, T'⟩ Kt w i x lt g ⟨⟨⟩, tw, tb⟩ hi kept
    refine (tie_vals F o _ _ _ _ _ _ ((tw i).2.2.2 (.inr kept)) w t).mono ?_
    rintro a _ a' _ ⟨e, e₁, e₂, rfl, rfl⟩
    exact ⟨congrArg Prod.fst e, rfl, ⟨rfl, tw, e₁ ▸ e₂ ▸ tb⟩, .same g⟩
theorem pair_real_start : Starts KeyGlob (KeyLoc c G κ Yb) (keySides o noCalls F) := by
  intro ρ s s' w t Kt h
  unfold Run.draw
  refine .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure ?_
  refine h.append (fun k hk => h.2.2.1 k (by omega)) ⟨rfl, fun j => ⟨rfl, fun _ _ => rfl, rfl, fun x => ?_⟩,
    fun s' => .inl ⟨rfl, rfl, h.2.2.1 _ le_rfl _⟩⟩ fun _ _ _ _ l => l
  simp [Ready, PState.init] at x
theorem pair_real (A : Adversary G κ Yb) (w : ω) :
    wins (both o noCalls) (playWith F c expandA (fun _ => modeV) A) (w, ()) =
      wins (both o (keyed (H := ℕ × Str64) F)) (playWith F c expandA modeP A) (w, fun _ => none) :=
  (pair_real_plan F c expandA o).wins_eq (pair_real_start F c o) A
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ h => by simp at h⟩

end Nunatak.Engine.Keygen.Hybrids
