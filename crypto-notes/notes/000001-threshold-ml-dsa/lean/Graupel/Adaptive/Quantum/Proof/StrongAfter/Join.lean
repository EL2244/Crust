import Graupel.Adaptive.Quantum.Proof.StrongAfter.JoinScene
/-! # The strong form after influenced keys: padded messages are formed from sums, and each listed point is noted -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Adaptive.After.Steady.Join (leftExtra bareAt rest_route law_valuesBelow)
open Graupel.Adaptive.Strong (Note Taken noted)
open Graupel.Falls.Wide.Pointed (star run_against free_all)
open Graupel.Falls.Wide.Pointed.Later (sums_star side raised ups)
open Graupel.Falls.Wide.Steady (Cache eagerExtra)
open Graupel.Falls.Wide.Steady.Join (Bare)
open Graupel.Proof.Up (beside)
open Graupel.Release.Marks (Points)
open Graupel.Tamper (any above)
open scoped ENNReal
namespace Joining
theorem fixed_eq {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) α) :
    fixed g (raise p) = (lawWith (beside g bottom.host) p ()).map Prod.fst := by
  exact Eq.symm ((congrArg _ (lawWith_bottom g p)).trans ((PMF.map_comp ..).trans (PMF.map_id _)))
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (g : (z : Table') → z.Ans) (junk : Bytes → Digest)
/-- The two games at fixed tables. -/
abbrev leftFix := Game.fix (idealPads S F n N noted) (seen g junk)
abbrev rightFix := (sums S E n).fix (lowT g)
/-- The steps of the layer noting after the change. -/
abbrev notes (x : Wide.Call E) (s : Digest × Table × Taken E × List (Note E)) :
    Prog (((Wide.Call E ⊕ Change) ⊕ S.Choice) ⊕ Empty) (Two (Asked S E) Nothing) (x.Reply × Digest × Table × Taken E × List (Note E)) :=
  ((fun r => (r.1, s.1, r.2)) <$> (Adaptive.Strong.noting (named F s.1) n N).host x s.2).via widen
/-- If the change did not pass, the left game is lost. -/
theorem left_lost (p s u) : rest (beside (V := Nothing) (·.elim) (leftFix S F n N g junk).host) (leftFix S F n N g junk).fin (notes S F n N)
    (fun o s => pure (o, s.2.2.2)) p s (.inr (false, u)) = 0 := by
  let L := leftFix S F n N g junk
  refine Up.val_lost (fun (s : _ × L.σ) => ∃ u, s.2 = .inr (false, u)) ?_ ?_ p _ ⟨u, rfl⟩
  · intro x s d r v
    obtain ⟨r₀, v₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    refine ((free_all _).holds (H := beside (V := Nothing) (·.elim) L.host) (T := fun t : L.σ => ∃ u, t = .inr (false, u)) ?_ s.2 d r₀ v₀).2
    rintro (((x | d) | c) | e) - _ ⟨u, rfl⟩ r v
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·)
        ((congrArg _ (raise_map ..)).trans (fixed_map ..))).mp v)
      exact ⟨_, rfl⟩
    · exact ⟨u, congrArg (·.2) ((PMF.mem_support_pure_iff ..).1 v)⟩
    · exact ⟨u, congrArg (·.2) ((PMF.mem_support_pure_iff ..).1 v)⟩
    · exact e.elim
  · rintro a ⟨s, _⟩ ⟨u, rfl⟩
    exact (val_ret ..).trans (PMF.pure_apply_of_ne false true nofun)
theorem left_none (t) : (leftFix S F n N g junk).fin (none, []) t = 0 := by
  rcases t with _ | ⟨_ | _, h, κ, m, s, v⟩
  iterate 2 exact PMF.pure_apply_of_ne false true nofun
  exact (congrArg (· true) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (PMF.pure_map ..)))).trans
    (PMF.pure_apply_of_ne false true nofun)
/-- After the change the left game is the left game with an unaltered dealer on the covered table. -/
theorem left_le (h κ K p) (s : Table × Taken E × List (Note E)) (t) : let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
    rest (beside (V := Nothing) (·.elim) (leftFix S F n N g junk).host) (leftFix S F n N g junk).fin (notes S F n N)
      (fun o s => pure (o, s.2.2.2)) p (h, s) (.inr (true, (h, padsOf g K), κ, t)) ≤
    rest (σ := Table × Taken E × List (Note E)) (beside (V := Nothing) (·.elim) (Pointed.Later.left G)) (Pointed.Later.endLeft G)
      (Adaptive.Strong.noting G.F G.n G.N).host (fun o s => pure (o, s.2.2)) p s t := by
  intro G
  let L := leftFix S F n N g junk
  let φ (t : Memory E × Bare E × Cache) : L.σ := .inr (true, (h, padsOf g K), κ, t)
  have host (x t) : L.host (.inl (.inl x)) (φ t) = (Pointed.Later.left G x t).map fun r => (r.1, φ r.2) := by
    have e : fixed (seen g junk) (raise (Wide.Steady.serve G.P ((Wide.Steady.Join.code G).via (ahead (written (padsOf g K))))
        ((Wide.Steady.Join.extra G).via (ahead (written (padsOf g K)))) x t)) = Pointed.Later.left G x t := by
      rw [fixed_eq, ← Steady.Join.serve_via]
      refine (congrArg _ (lawWith_ahead ..)).trans ?_
      rw [seen_cover]
      exact (fixed_eq ..).symm.trans (fixed_raise G _)
    refine (congrArg _ ((raise_map ..).trans (congrArg _ ((raise_map ..).trans (congrArg _ (raise_map ..)))))).trans ?_
    refine (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ e))))).trans ?_)
    exact (congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..)
  refine val_le_rel (fun (a : (Digest × Table × Taken E × List (Note E)) × L.σ) b => a = ((h, b.1), φ b.2)) ?_ ?_ p _ _ rfl
  · rintro o _ ⟨ns, m, w, v⟩ rfl
    refine (val_ret ..).trans_le (le_of_eq (Eq.trans ?_ (val_ret ..).symm))
    let G₀ : Scene E := ⟨named F h, n, N, κ, g, junk⟩
    have key (p) (b d : Bool) (u : G₀.L.run p b) : fixed (seen g junk) (raise ((· && d) <$> p)) true = indB (b && d) :=
      (congrArg (· true) ((fixed_raise G₀ _).trans (G₀.L.map _ u))).trans ((avg_true _).symm.trans (avg_pure ..))
    exact (key _ _ _ (run_against G₀.left_top κ.1.table.pk _ o)).trans (congrArg (indB <| _ && ·) (decide_eq_decide.2 Iff.rfl))
  · rintro x _ b F₁ F₂ rfl l
    refine (avg_map ..).trans_le ((congrArg (avg · _) ((lawWith_widen φ host _ _ b.2).trans (congrArg _ (lawWith_map ..)))).trans_le ?_)
    exact ((avg_map ..).trans (avg_map ..)).trans_le (le_of_le_of_eq (by exact avg_le_avg fun r _ => l _ _ _ rfl) (avg_map ..).symm)
attribute [local irreducible] After.rest Wide.Steady.serve in
/-- The order on the last stages. -/
theorem moved_le (h) (κ : Dealt) (d : Change) {C f} (p) (v : Cache) (few : #C < n) (same : ∀ i ∈ C, f i = κ.2 i) : let K := picked d C
    let γ : Falls.Gate.State := { Falls.Gate.State.start with value := valuesOf g K }
    rest (beside (V := Nothing) (·.elim) (leftFix S F n N g junk).host) (leftFix S F n N g junk).fin (notes S F n N)
      (fun o s => pure (o, s.2.2.2)) p (h, .above κ.1.table, fun _ _ _ => none, [])
      (.inr (true, (h, padsOf g K), κ, fresh C K, { bareAt C with gate := γ }, v)) ≤
    rest (σ := (Setting E × Picked) × Memory E × Store E × Cache) (beside (ownT g) (rightFix (E := E) S n g).host) (rightFix (E := E) S n g).fin
      (fun x s => ((fun r => (r.1, s.1, r.2)) <$>
        (Wide.Steady.serve s.1.1 (imitating s.1.1) (eagerExtra s.1.1) x s.2).via (After.route s.1.2)).via widen)
      (fun a _ => pure a) p ((⟨named F h, n, N, .above κ.1.table⟩, K), fresh C K, { storeAt f with gate := γ }, v)
      (.inr (true, (κ, lowAt C), .start)) := by
  intro K γ
  let M := rightFix (E := E) S n g
  let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
  let w : Bare E := { bareAt C with gate := γ }
  have low : G.low = lowT g := funext fun z => by cases z <;> rfl
  let φ (t : Scene.Low × Points) : M.σ := .inr (true, (κ, t.1), t.2)
  have late (x t) : M.host (.inl (.inl x)) (φ t) = (star G x t).map fun r => (r.1, φ r.2) :=
    (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ((congrArg _ (low ▸ sums_star G x t.1 t.2)).trans (PMF.map_comp ..)))
  have inv : G.Inv (fresh C K) (Wide.Steady.Join.noted w) { storeAt f with gate := γ } (lowAt C) :=
    ⟨(good_fresh G.P few d).2, ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, same, nofun⟩,
      ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp [storeAt], rfl⟩, nofun⟩, ⟨nofun, nofun, nofun⟩,
      ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ c => (nomatch c.1), nofun, nofun, nofun, rfl⟩⟩
  refine (left_le S F n N g junk h κ K p _ _).trans ((Pointed.Later.scene_le G p (u := .start) (c := []) v inv ⟨nofun, nofun, nofun⟩).trans ?_)
  rw [Pointed.under, ← own_eq]
  refine le_trans (le_of_eq ?_) (rest_widen (μ := M.σ) φ late (ownT g) M.fin _ p
    ((G.P, K), fresh C K, { storeAt f with gate := γ }, v) (lowAt C, .start))
  refine Eq.trans ?_ (rest_kept _ _ (fun (k : Setting E × Picked) x s =>
    (Wide.Steady.serve k.1 (imitating k.1) (eagerExtra k.1) x s).via (After.route k.2)) (fun _ a _ => pure a) (G.P, K) p _ _).symm
  have e : Pointed.Later.endRight G = fun a t => M.fin a (φ t) := funext₂ fun o t => by
    have e : fixed (side G) _ = _ := run_against (ups G) κ.1.table.pk t.2.Spent o
    have e' := (raised G _).trans e
    rw [low] at e'
    exact Eq.symm ((congrArg (· true) e').trans ((avg_true _).symm.trans (avg_pure ..)))
  rw [e]
  exact rest_route g (star G) _ K _ p _ _
attribute [local irreducible] Tamper.Change.passes each After.rest Steady.valuesBelow in
theorem worth (n1 : 1 ≤ n) (B) : ((leftFix S F n N g junk).under (noting S F n N) (·.elim)).worth B ≤
    ((rightFix (E := E) S n g).under (Steady.eager S F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let L := leftFix S F n N g junk
  let M := rightFix (E := E) S n g
  let H := beside (V := Nothing) (·.elim) L.host
  have early (b κ x t) : M.host (.inl (.inl x)) (.inl (b, (κ, t), .start)) =
      (earlySums (G κ) x t).map fun r => (r.1, .inl (b, (κ, r.2), .start)) := by
    refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
    unfold earlySums
    by_cases u : isEarly x
    · refine (congrArg (fun p => PMF.map _ (fixed (lowT g) (raise p))) (if_pos u)).trans (Eq.trans ?_ (congrArg _ (if_pos u)).symm)
      refine (congrArg _ ((low_eq (G κ)).symm ▸ sums_star (G κ) x t .start)).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ?_))
      cases x <;> first | rfl | cases u
    · refine (congrArg (fun p => PMF.map _ (fixed (lowT g) (raise p))) (if_neg u)).trans (Eq.trans ?_ (congrArg _ (if_neg u)).symm)
      exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  have ask (b κ x) (s : Memory E × Bare E) : L.host (.inl (.inl x)) (.inl (b, κ, s)) = (lawWith (beside (seen g junk) bottom.host)
      (Steady.before (G κ).P (Steady.Join.leftCode (G κ).P κ) (leftExtra (G κ).P) x s) ()).map fun r => (r.1.1, .inl (b, κ, r.1.2)) := by
    refine (congrArg _ ((raise_map ..).trans (congrArg _ (raise_map ..)))).trans ((fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans
      (congrArg _ (fixed_eq ..)))).trans ?_))
    exact (congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..)
  let Pre (b : Bool) (T : Table) (t' : Table × Memory E × Store E) (w : L.σ × M.σ) : Prop :=
    ∃ κ C f, #C < n ∧ w.1 = .inl (b, κ, fresh C, bareAt C) ∧ t' = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧
      w.2 = .inl (b, (κ, lowAt C), .start) ∧ (∀ y, fill y T = fill y (.above κ.1.table)) ∧ (b → T = .above κ.1.table)
  have run (p b t t' u u') (h : Pre b t t' (u, u')) : val (L.under (noting S F n N) (·.elim)).host (L.under (noting S F n N) (·.elim)).fin p (.inl (b, t), u) ≤
      val (M.under (Steady.eager S F n N) (ownT g)).host (M.under (Steady.eager S F n N) (ownT g)).fin p (.inl (b, t'), u') := by
    unfold noting Steady.eager
    refine staged_val (V := Nothing) L (fun e : Empty => e.elim) M (ownT g) Pre (left_none S F n N g junk) ?_ ?_ ?_ p b t t' u u' h
    · rintro b x T _ ⟨u₁, u₂⟩ ⟨κ, C, f, few, (rfl : u₁ = _), rfl, same, (rfl : u₂ = _), e1, e2⟩ F₁ F₂ l
      have a : lawWith H (((·, T) <$> wide x).via widen) (.inl (b, κ, fresh C, bareAt C)) = _ :=
        (congrArg (lawWith H · _) (Common.via_map ..)).trans ((lawWith_map ..).trans (congrArg _ ((lawWith_call ..).trans (ask ..))))
      refine (congrArg (avg · F₁) a).trans_le ((avg_map ..).trans_le ((avg_map ..).trans_le ?_))
      refine sim_widen (μ := M.σ) (fun t => .inl (b, (κ, t), .start)) (early b κ) (ownT g)
        (Judge.mapR _ (Steady.Join.early_step (G κ) T x few same)
        (post := fun (a : _ × Memory E × Bare E) (a' : _ × Table × Memory E × Store E) (w : Unit × Scene.Low) => a.1 = a'.1 ∧ ∃ C f, #C < n ∧
          a.2 = (fresh C, bareAt C) ∧ a'.2 = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧ w.2 = lowAt C)
        fun _ _ _ ⟨u, C, f, a1, a2, a3, a4⟩ => ⟨u, C, f, a1, a2, congrArg _ a3, a4⟩) _ _ ?_
      rintro ⟨⟨y, _⟩, ⟨⟩⟩ ⟨a', _⟩ ⟨_, rfl, u, C, f, a1, rfl, a3, a4, rfl⟩
      exact l _ _ ⟨u, κ, C, f, a1, rfl, a3, a4, rfl, e1, e2⟩
    · rintro c T _ ⟨u₁, u₂⟩ ⟨κ, C, f, few, (rfl : u₁ = _), rfl, same, (rfl : u₂ = _), e1, -⟩
      refine sim_of (S.draw c (above κ.1)) (fun y => ((y.1, fill y.1 T), .inl (true, (put κ.1 y, κ.2), fresh C, bareAt C)))
        (fun y => ((y.1, fill y.1 T, fresh C, storeAt f), .inl (true, ((put κ.1 y, κ.2), lowAt C), .start))) ?_ ?_
        fun y => ⟨rfl, _, C, f, few, rfl, rfl, same, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
      · have e : L.host (.inr c) (.inl (false, κ, fresh C, bareAt C)) =
          (S.draw c (above κ.1)).map fun y => (some y.1, .inl (true, (put κ.1 y, κ.2), fresh C, bareAt C)) := rfl
        exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
      · have e : M.host (.inr c) (.inl (false, (κ, lowAt C), .start)) =
          (S.draw c (above κ.1)).map fun y => (some y.1, .inl (true, ((put κ.1 y, κ.2), lowAt C), .start)) := rfl
        exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
    · rintro d T _ ⟨u₁, u₂⟩ ⟨κ, C, f, few, (rfl : u₁ = _), rfl, same, (rfl : u₂ = _), -, e2⟩
      obtain rfl := e2 rfl
      let K := picked d C; let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
      let G' : Scene E := ⟨named F h, n, N, κ', covered g K, junk⟩
      let γ : Falls.Gate.State := { Falls.Gate.State.start with value := valuesOf g K }
      let v : Cache := fun e => (valuesOf g K e).getD 0
      refine sim_of (.pure ()) (fun _ => ((true, h, .above κ'.1.table, fun _ _ _ => none, []),
          .inr (d.passes κ.1, (h, padsOf g K), κ', fresh C K, { bareAt C with gate := γ }, v)))
        (fun _ => ((true, (G'.P, K), fresh C K, { storeAt (f + d.shares) with gate := γ }, v), .inr (d.passes κ.1, (κ', lowAt C), .start))) ?_ ?_
        fun _ _ => ⟨rfl, fun p => ?_⟩
      · have e : L.host (.inl (.inr d)) (.inl (true, κ, fresh C, bareAt C)) =
            .pure ((), .inr (d.passes κ.1, (h, padsOf g K), κ', fresh C K, { bareAt C with gate := γ }, v)) := by
          refine (fixed_eq ..).trans ((congrArg _ ((lawWith_map ..).trans (congrArg _ (?_ : _ = PMF.pure ((d.passes κ.1, (h, padsOf g K), κ',
            fresh C K, { bareAt C with gate := γ }, v), ()))))).trans ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))
          refine (lawWith_map ..).trans ((congrArg _ ((lawWith_seq ..).trans ((congrArg (PMF.bind · _) (law_padsAt (seen g junk) K ..)).trans
            ((PMF.pure_bind ..).trans ((lawWith_seq ..).trans ((congrArg (PMF.bind · _) (law_valuesAt (seen g junk) K ..)).trans
              (PMF.pure_bind ..))))))).trans ?_)
          exact PMF.pure_map ..
        exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      · have e : lawWith (beside (ownT g) M.host) ((Steady.valuesBelow K).via widen) (.inr (d.passes κ.1, (κ', lowAt C), .start)) =
            .pure (valuesOf g K, .inr (d.passes κ.1, (κ', lowAt C), .start)) :=
          (lawWith_widen (H₁ := fun x t => M.host (.inl (.inl x)) t) id (fun _ _ => (PMF.map_id _).symm) _ _ _).trans
            ((congrArg _ (law_valuesBelow g _ K _)).trans (PMF.pure_map ..))
        refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (lawWith_call ..)).trans ((PMF.pure_bind ..).trans ?_))
        exact (lawWith_map ..).trans ((congrArg _ e).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      dsimp only
      generalize d.passes κ.1 = u
      cases u
      · exact (left_lost S F n N g junk ..).trans_le zero_le
      · exact moved_le S F n N g junk h κ' d (f := f + d.shares) p v few fun i m => congrArg (· + d.shares i) (same i m)
  let top (z : Top) := g (.top z)
  obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
  have e : L.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), fresh ∅, bareAt ∅)) :=
    (fixed_raise (G (κ₀, 0)) _).trans ((congrArg _ ((congrArg _ (_root_.map_bind ..)).trans (_root_.map_bind ..))).trans ((fixed_bind ..).trans rfl))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, ((κ, shares n (ringElement κ.x') a), lowAt ∅), .start)) := by
    have a : fixed (lowT g) (raise ((Sums.sums E n true).first ())) = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, []) := (Up.first_on ..).trans ((fixed_bind ..).trans rfl)
    refine (congrArg (fixed (lowT g)) ((raise_map ..).trans (congrArg _ ((raise_map ..).trans (congrArg _ (raise_map ..)))))).trans ?_
    refine (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ a))))).trans ?_)
    refine (congrArg _ (PMF.map_comp ..)).trans ((PMF.map_comp ..).trans ?_)
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))
  refine (Up.first_under L (noting S F n N) _ _).trans_le (le_of_le_of_eq ?_ (Up.first_under M (Steady.eager S F n N) (ownT g) _).symm)
  rw [e, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  let κ : Dealt := (k, shares n (ringElement k.x') a)
  have up {α : Type} (z t) (c : _ → Prog _ _ α) (φ) : val (beside (ownT g) M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) c) (.inl (false, t)) =
      val (beside (ownT g) M.host) φ (c (top z)) (.inl (false, t)) := (val_ask ..).trans (avg_pure ..)
  have up' {α : Type} (z : Oracle) (y) (c : _ → Prog _ _ α) (φ)
      (r : L.host (.inl (.inl (.ora (.inl z)))) (.inl (false, κ, fresh ∅, bareAt ∅)) = .pure (y, .inl (false, κ, fresh ∅, bareAt ∅))) :
      val H φ (.ask (.inl (.inl (.inl (.ora (.inl z))))) c) (.inl (false, κ, fresh ∅, bareAt ∅)) = val H φ (c y) (.inl (false, κ, fresh ∅, bareAt ∅)) :=
    (val_ask ..).trans ((congrArg (avg · _) r).trans (avg_pure ..))
  let T : Table := .above ⟨blank k.table.toPublic, top (.inr (.a k.table.rho)), top (.inr (.main k.table.seed)), top (.inr (.sub k.table.seed))⟩
  have fills (y) : fill y T = fill y (.above k.table) := by
    conv_rhs => rw [← start_table u]
    rfl
  have pre : Pre false T (T, fresh ∅, storeAt 0) (.inl (false, κ, fresh ∅, bareAt ∅), .inl (false, (κ, lowAt ∅), .start)) :=
    ⟨κ, ∅, _, n1, rfl, rfl, nofun, rfl, fills, nofun⟩
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (run (B (blank k.table.toPublic)) false T _ _ _ pre) (Eq.symm ?_))
  · exact (up' (.expandA _) _ _ _ rfl).trans ((up' (.halvesSk _) _ _ _ rfl).trans ((up' (.halvesOk _) _ _ _ rfl).trans (val_ret ..)))
  · exact (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
end Joining
theorem joins : Joins := fun S E F n N _ B n1 _ _ => by
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  let L := leftTables F n N true; let R := rightTables F n N true
  have : IsEmpty (noting S F n N).Z := inferInstanceAs (IsEmpty Empty)
  let L' : Up.Part (idealPads S F n N noted) Joint.law := ⟨L.e, L.m, L.inj, L.law⟩
  refine Up.compare' (L'.bare (noting S F n N)) (Γ' := (Steady.eager S F n N).comp (sums S E n)) ⟨R.e, R.m, R.inj, R.law⟩ B B fun g => ?_
  convert Joining.worth S F n N (fun z => g (.inl z)) (fun x => g (.inr x)) n1 B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => (Game.fix (idealPads S F n N noted) a).under (noting S F n N) b) (funext fun z => ?_)
      (funext fun z => z.elim))
    rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((sums S E n).fix a).under (Steady.eager S F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Adaptive.After.Strong
