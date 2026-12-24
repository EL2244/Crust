import Graupel.Adaptive.Keys.Proof.JoinAfter
/-! # After influenced keys: padded messages are formed from sums -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Proof.Up (beside)
open Graupel.Tamper (any above)
open scoped ENNReal

/-! ## A layer above a game in one of its stages -/
section
variable {Q Q' Q₀ D C Z α β σ μ μ' τ : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {V : Z → Type}
  {H : (x : (Q' ⊕ D) ⊕ C) → μ → PMF (Staged R' D C x × μ)} {H₁ : (x : Q') → μ' → PMF (R' x × μ')} (φ : μ' → μ)
  (h : ∀ x s, H (.inl (.inl x)) (φ s) = (H₁ x s).map fun r => (r.1, φ r.2)) (g : (z : Z) → V z)
include h
theorem sim_widen {L : (x : Q₀) → τ → PMF (R₀ x × τ)} {u t} {p : Prog Q₀ R₀ α} {q : Prog (Q' ⊕ Z) (Two R' V) β} {post}
    (j : (simJudge L (beside g H₁)).J (u, t) p q post) :
    (simJudge L (beside g H)).J (u, φ t) p (q.via widen) fun a b w => ∃ t', w.2 = φ t' ∧ post a b (w.1, t') := fun F F' l => by
  dsimp only
  rw [lawWith_widen φ h, avg_map]
  exact j F _ fun a b r => l a (b.1, φ b.2) ⟨b.2, rfl, r⟩
theorem rest_widen (fin : α → μ → ℝ≥0∞) (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (p : Prog Q R α) (s t) :
    rest (beside g H₁) (fun a t => fin a (φ t)) host (fun a _ => pure a) p s t ≤
      rest (beside g H) fin (fun x s => (host x s).via widen) (fun a _ => pure (id a)) p s (φ t) := by
  refine val_le_rel (fun (a : σ × μ') (b : σ × μ) => b = (a.1, φ a.2)) ?_ ?_ p _ _ rfl
  · rintro o a _ rfl; exact ((val_ret _ _ o a.2).trans (val_ret (beside g H) fin o (φ a.2)).symm).le
  · rintro x a _ F F' rfl l
    dsimp only
    rw [lawWith_widen φ h, avg_map, avg_map, avg_map]
    exact avg_le_avg fun r _ => l _ _ _ rfl
end

variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) (g : (z : Table') → z.Ans) (junk : Bytes → Digest)
/-- The states before the change: nothing but the corrupted parties, their shares and the record on coins. -/
def leftAt (C : Finset Party) (r : Toss.Record Wide.coins) : Scene.Left E :=
  ⟨.start _, 0, fun _ => none, .start, fun _ => none, ({ Book.start with marked := C }, fun _ => none, 0), r⟩
def storeAt (f : Party → RQ) : Store E := ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, f, fun _ => none, 0⟩
def lowAt (C : Finset Party) : Scene.Low := ({ Sums.Tries.start with fallen := C }, [])
/-- The game on sums before the change. -/
def earlySums (G : Scene E) (x : Sums.Call) (t : Scene.Low) : PMF (x.Reply × Scene.Low) := if isEarly x then G.sums x t else .pure (any x, t)
attribute [local irreducible] each in
theorem early_step (G : Scene E) (T : Table) (x : Wide.Call E) {C r f} (few : #C < G.n) (same : ∀ i ∈ C, f i = G.κ.2 i) :
    (simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))).J ((), lowAt C)
      (beforeChange G.P G.codeL x (fresh C, leftAt C r)) (beforeChange ⟨G.F, G.n, G.N, T⟩ (imitating ⟨G.F, G.n, G.N, T⟩) x (fresh C, storeAt f))
      fun a b w => a.1 = b.1 ∧ ∃ C r f, #C < G.n ∧ a.2 = (fresh C, leftAt C r) ∧ b.2 = (fresh C, storeAt f) ∧
        (∀ i ∈ C, f i = G.κ.2 i) ∧ w.2 = lowAt C := by
  let j := simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))
  let T₀ (w : Unit × Scene.Low) : Prop := w.2 = lowAt C
  have less : ∀ (k k' : ℕ) w, k ≤ k' → T₀ w → T₀ w := fun _ _ _ _ => id
  have up (z) (h : Plain z) : j.Still (fun _ => T₀) 0 (table (.top z)) (Wide.top z) := by
    refine still_pure (G.top z) (fun _ => (lawWith_call ..).trans ?_) fun _ => lawWith_call ..
    rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
  have still {α β : Type} {p : Prog _ (Two Nothing Table'.Ans) α} {p'} (e : α → β) (u : j.Still (fun _ => T₀) 0 p p') :
      j.J ((), lowAt C) ((fun y => (e y, fresh C, leftAt C r)) <$> p) ((fun y => (e y, fresh C, storeAt f)) <$> p')
        fun (a : β × Memory E × Scene.Left E) (b : β × Memory E × Store E) w => a.1 = b.1 ∧ ∃ C r f, #C < G.n ∧
          a.2 = (fresh C, leftAt C r) ∧ b.2 = (fresh C, storeAt f) ∧ (∀ i ∈ C, f i = G.κ.2 i) ∧ w.2 = lowAt C :=
    j.map (u 0 _ rfl) fun _ _ _ u => ⟨congrArg e u.1, C, r, f, few, rfl, rfl, same, u.2⟩
  have own (z) : j.Still (fun _ => T₀) 0 (table (.own z)) (cell (.seal z)) :=
    still_pure (G.g (.own z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  have sealing (st o) : j.Still (fun _ => T₀) 0 (G.codeL.commit st o (leftAt C r)) ((imitating ⟨G.F, G.n, G.N, T⟩).commit st o (storeAt f)) :=
    .read (S := seals caps engine) less (.start _) (cell' := Wide.sealed) (fun _ => .via less own _) st o
  cases x
  case ora z =>
    rcases z with (_ | _ | _ | _ | _ | ⟨tid, L, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _) | ⟨κ, x⟩
    iterate 4 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (sealing _ _)
    · have c : j.Still (fun _ => T₀) 0 (table (.coin (tid, L, p))) (cell (.coin (tid, L, p))) :=
        still_pure (G.g (.coin (tid, L, p))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      exact j.map (j.map (j.mapL (c 0 _ rfl)
        (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) (post := fun (a : _ × Scene.Left E) (b : _ × Store E) w =>
          a.1 = b.1 ∧ (∃ r, a.2 = leftAt C r) ∧ b.2 = storeAt f ∧ T₀ w) fun _ _ _ u => ⟨u.1, ⟨_, rfl⟩, rfl, u.2⟩)
        fun _ _ _ ⟨u, ⟨r, a⟩, b, c⟩ => ⟨u, C, r, f, few, congrArg _ a, congrArg _ b, same, c⟩
    iterate 2 exact still id (up _ trivial)
    · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (sealing _ _)
    · have c (z) : j.Still (fun _ => T₀) 0 (table (.gate z)) (cell (.gate z)) :=
        still_pure (G.g (.gate z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      exact still id fun k w u => j.mapL (j.mapL (Judge.Still.ask less c .start d i κ a k w u)
        (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) fun _ _ _ u => u
    iterate 2 exact still id (up _ trivial)
    · simp only [beforeChange, Wide.Code.serve, Wide.Code.oracle]
      rw [if_neg nofun, if_neg nofun]
      exact still id (still_pure (G.g (.prf κ x)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
  case mark i =>
    rw [before_mark, before_mark]
    by_cases u : i ∉ C ∧ #C + 1 < G.n
    swap; · erw [if_neg u, if_neg u]; exact j.ret ⟨rfl, C, r, f, few, rfl, rfl, same, rfl⟩
    erw [if_pos u, if_pos u]
    refine sim_of (.pure ()) (fun _ => ((some (G.κ.2 i), fresh (insert i C), leftAt (insert i C) r), ()))
      (fun _ => ((some (G.κ.2 i), fresh (insert i C), storeAt (update f i (G.κ.2 i))), lowAt (insert i C))) (Eq.symm (PMF.pure_map ..)) ?_
      fun _ => ⟨rfl, _, r, _, by rw [card_insert_of_notMem u.1]; exact u.2, rfl, rfl, fun k m => ?_, rfl⟩
    · have e : lawWith (beside (ownT G.g) (earlySums G)) (below (.fall i)) (lowAt C) = .pure (some (G.κ.2 i), lowAt (insert i C)) :=
        (lawWith_call ..).trans (Scene.law_fall u)
      refine (lawWith_map ..).trans ((congrArg _ ((lawWith_map ..).trans ((congrArg _ e).trans (PMF.pure_map ..)))).trans ?_)
      exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
    · by_cases c : k = i
      · subst c; exact update_self ..
      · exact (update_of_ne c ..).trans (same k ((mem_insert.1 m).resolve_left c))
  all_goals exact j.ret ⟨rfl, C, r, f, few, rfl, rfl, same, rfl⟩
theorem seen_cover (W) : cover (written W) (seen g junk) = seen (cover (written W) g) junk := by
  funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
/-- The code of the left game. -/
def leftCode (P : Setting E) (κ : Dealt) : Wide.Code (Two Nothing Table'.Ans) E (Scene.Left E) :=
  Wide.waiting P κ (Scene.padding P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
/-- The left game after the change is the base left game on the covered table. -/
theorem left_after (h κ K p m w s₀) : let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
    let L := bottom.under (Wide.vault (named F h) n N rel Table'.law (fun z => table (.top z))
      (fun P κ => (leftCode P κ).via (ahead (written (padsOf g K)))) s₀
      fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad ∧ ¬ s.coins.bad) (seen g junk)
    val L.host L.fin p ((κ, m, w), ()) ≤ val (fun x s => fixed G.left (G.codeL.serve G.P x s)) (endLeft G rel) p (m, w) := by
  intro G L
  refine val_le_rel (fun a b => a = ((κ, b), ())) ?_ ?_ p _ _ rfl
  · rintro o _ ⟨m, w⟩ rfl
    have r := run_forges (r := onHost (beside (seen g junk) bottom.host) ()) (t := G.top) (up := fun z => table (.top z)) (fun z u =>
      (lawWith_call ..).trans (by rcases z with (_ | _ | _ | _) | _ <;> first | exact u.elim | rfl)) κ.1.table o (if rel then m.freed else m.mus)
    refine le_of_eq ((congrArg (avg · fun r : Bool × Unit => indB r.1) ((lawWith_map ..).trans ((congrArg _ r).trans (PMF.pure_map ..)))).trans ?_)
    exact (avg_pure ..).trans (congrArg (indB <| _ && ·) (decide_eq_decide.2 Iff.rfl))
  · rintro x _ s F₁ F₂ rfl l
    refine (Up.avg_under ..).trans_le ?_
    have e : lawWith (beside (seen g junk) bottom.host) ((G.codeL.via (ahead (written (padsOf g K)))).serve G.P x s) () =
        (fixed G.left (G.codeL.serve G.P x s)).map (·, ()) := by
      rw [← Wide.Code.serve_via]
      refine (lawWith_ahead ..).trans ?_
      rw [seen_cover]; exact (lawWith_bottom ..).trans (congrArg _ (fixed_raise G _))
    refine (congrArg (avg · _) ((lawWith_map ..).trans (congrArg _ e))).trans_le ((avg_map ..).trans_le ((avg_map ..).trans_le ?_))
    exact avg_le_avg fun r _ => l _ _ _ rfl
theorem sums_host (G : Scene E) (e : G.low = lowT g) (x t) :
    ((Sums.sums E G.n rel).fix (lowT g)).host x (G.κ, t) = (G.sums x t).map fun r => (r.1, G.κ, r.2) := by
  rw [Scene.sums, e, ← fixed_map]; exact Up.host_on ..
/-- The order on the last stages. -/
theorem moved_le (h) (κ : Dealt) (d : Change) {C f} (r p s₀) (few : #C < n) (same : ∀ i ∈ C, f i = κ.2 i) : let K := picked d C
    let L := bottom.under (Wide.vault (named F h) n N rel Table'.law (fun z => table (.top z))
      (fun P κ => (leftCode P κ).via (ahead (written (padsOf g K)))) s₀
      fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad ∧ ¬ s.coins.bad) (seen g junk)
    let M := (sums S E n rel).fix (lowT g)
    val L.host L.fin p ((κ, fresh C K, { leftAt C r with gate := { Falls.Gate.State.start with value := valuesOf g K } }), ()) ≤
      rest (σ := (Setting E × Picked) × Memory E × Store E) (beside (ownT g) M.host) M.fin
        (fun x s => ((fun r => (r.1, s.1, r.2)) <$> ((picking s.1.2 s.1.1).serve s.1.1 x s.2).via (route s.1.2)).via widen)
        (fun a _ => pure (id a)) p ((⟨named F h, n, N, .above κ.1.table⟩, K), fresh C K, storeAt f) (.inr (true, κ, lowAt C)) := by
  intro K L M
  let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
  let w : Scene.Left E := { leftAt C r with gate := { Falls.Gate.State.start with value := valuesOf g K } }
  have low : G.low = lowT g := funext fun z => by cases z <;> rfl
  have late (x t) : M.host (.inl (.inl x)) (.inr (true, κ, t)) = (G.sums x t).map fun r => (r.1, .inr (true, κ, r.2)) :=
    (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ((congrArg _ (sums_host rel g G low x t)).trans (PMF.map_comp ..)))
  have inv : G.Inv (fresh C K) w { storeAt f with gate := w.gate } (lowAt C) :=
    ⟨(good_fresh G.P few d).2, ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, same, nofun⟩,
      ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp [storeAt], rfl⟩, nofun⟩, ⟨nofun, nofun, nofun⟩,
      ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ c => (nomatch c.1), nofun, nofun, nofun, rfl⟩⟩
  refine (left_after F n N rel g junk h κ K p _ _ s₀).trans ((scene_le G rel p inv).trans ?_)
  rw [Scene.right, ← own_eq]
  refine (late_le g K G.sums _ G.P p _ (storeAt f) _ rfl).trans (le_trans (le_of_eq ?_)
    (rest_widen (μ := M.σ) (fun t => .inr (true, κ, t)) late (ownT g) M.fin _ p ((G.P, K), fresh C K, storeAt f) (lowAt C)))
  refine Eq.trans ?_ (rest_kept _ _ (fun (k : Setting E × Picked) x s => ((picking k.2 k.1).serve k.1 x s).via (route k.2))
    (fun _ a _ => pure a) (G.P, K) p _ _).symm
  refine congrArg (rest _ · _ _ _ _ _) (funext₂ fun o t => ?_)
  have e : fixed G.low _ = _ := run_forges G.low_top κ.1.table o (if rel then t.2 else t.1.mus)
  rw [low] at e
  refine Eq.symm ((show M.fin o (.inr (true, κ, t)) = ((Sums.sums E n rel).fix (lowT g)).fin o (κ, t) from rfl).trans ((Up.fin_on ..).trans ?_))
  exact (congrArg (· true) e).trans ((avg_true _).symm.trans (avg_pure ..))
attribute [local irreducible] Tamper.Change.passes each rest in
theorem worth_joined (n1 : 1 ≤ n) (B) : (Game.fix (idealPads S F n N rel) (seen g junk)).worth B ≤
    (((sums S E n rel).fix (lowT g)).under (imitate S F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let M := (sums S E n rel).fix (lowT g)
  have early (b κ x t) : M.host (.inl (.inl x)) (.inl (b, κ, t)) = (earlySums (G κ) x t).map fun r => (r.1, .inl (b, κ, r.2)) := by
    refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
    unfold earlySums; dsimp only; split_ifs
    · exact (congrArg _ (sums_host rel g (G κ) (low_eq _).symm x t)).trans (PMF.map_comp ..)
    · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  let Pre (b : Bool) (t : Dealt × Memory E × Scene.Left E) (t' : Table × Memory E × Store E) (w : Unit × M.σ) : Prop :=
    ∃ κ C r f T, #C < n ∧ t = (κ, fresh C, leftAt C r) ∧ t' = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧
      w.2 = .inl (b, κ, lowAt C) ∧ (∀ y, fill y T = fill y (.above κ.1.table)) ∧ (b → T = .above κ.1.table)
  have run (p b t t' u) (h : Pre b t t' ((), u)) : val (bottom.under (idealPads S F n N rel) (seen g junk)).host
      (bottom.under (idealPads S F n N rel) (seen g junk)).fin p (.inl (b, t), ()) ≤
      val (M.under (imitate S F n N) (ownT g)).host (M.under (imitate S F n N) (ownT g)).fin p (.inl (b, t'), u) := by
    let j := simJudge (beside (seen g junk) bottom.host) (beside (ownT g) M.host)
    refine staged_val bottom (seen g junk) M (ownT g) Pre (fun _ => rfl) ?_ ?_ ?_ p b t t' () u h
    · rintro b x _ _ ⟨⟨⟩, _⟩ ⟨κ, C, r, f, T, few, rfl, rfl, same, ⟨⟩, e1, e2⟩
      refine j.mapL (sim_widen (μ := M.σ) (fun t => .inl (b, κ, t)) (early b κ) (ownT g) (Judge.mapR _ (early_step (G κ) T x few same)
        (post := fun (a : _ × Memory E × Scene.Left E) (a' : _ × Table × Memory E × Store E) (w : Unit × Scene.Low) => a.1 = a'.1 ∧ ∃ C r f, #C < n ∧
          a.2 = (fresh C, leftAt C r) ∧ a'.2 = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧ w.2 = lowAt C)
        fun _ _ _ ⟨u, C, r, f, a1, a2, a3, a4⟩ => ⟨u, C, r, f, a1, a2, congrArg _ a3, a4⟩)) ?_
      rintro a a' w ⟨_, e, u, C, r, f, a1, a2, a3, a4, rfl⟩
      exact ⟨u, κ, C, r, f, T, a1, congrArg _ a2, a3, a4, e, e1, e2⟩
    · rintro c _ _ ⟨⟨⟩, _⟩ ⟨κ, C, r, f, T, few, rfl, rfl, same, ⟨⟩, e1, -⟩
      refine sim_of (S.draw c (above κ.1)) (fun y => ((y.1, (put κ.1 y, κ.2), fresh C, leftAt C r), ()))
        (fun y => ((y.1, fill y.1 T, fresh C, storeAt f), .inl (true, (put κ.1 y, κ.2), lowAt C))) rfl ?_
        fun y => ⟨rfl, _, C, r, f, _, few, rfl, rfl, same, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
      have e : M.host (.inr c) (.inl (false, κ, lowAt C)) =
        (S.draw c (above κ.1)).map fun y => (some y.1, .inl (true, (put κ.1 y, κ.2), lowAt C)) := rfl
      exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
    · rintro d _ _ ⟨⟨⟩, _⟩ ⟨κ, C, r, f, _, few, rfl, rfl, same, ⟨⟩, -, e2⟩
      obtain rfl := e2 rfl
      let K := picked d C; let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
      let G' : Scene E := ⟨named F h, n, N, κ', covered g K, junk⟩
      let w' : Scene.Left E := { leftAt C r with gate := { Falls.Gate.State.start with value := valuesOf g K } }
      refine sim_of (.pure ()) (fun _ => ((d.passes κ.1, (h, padsOf g K), κ', fresh C K, w'), ()))
        (fun _ => ((true, (G'.P, K), fresh C K, storeAt (f + d.shares)), .inr (d.passes κ.1, κ', lowAt C))) ?_ ?_ fun _ u => ⟨rfl, fun p => ?_⟩
      · rw [lawWith_map, lawWith_seq, law_padsAt, PMF.pure_bind, lawWith_seq, law_valuesAt, PMF.pure_bind]
        exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
      · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      have u : d.passes κ.1 = true := u
      dsimp only; rw [u]
      exact (rest_vault (code := fun W P κ => (leftCode P κ).via (ahead (written W))) F n N rel bottom (seen g junk) (h, padsOf g K) p
        (κ', fresh C K, w') ()).trans_le (moved_le S F n N rel g junk h κ' d r p _ few fun i m => congrArg (· + d.shares i) (same i m))
  let top (z : Top) := g (.top z)
  obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
  have e : (Game.fix (idealPads S F n N rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), fresh ∅, leftAt ∅ (.start _))) :=
    (fixed_raise (G (κ₀, 0)) _).trans ((congrArg _ ((congrArg _ (_root_.map_bind ..)).trans (_root_.map_bind ..))).trans ((fixed_bind ..).trans rfl))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), lowAt ∅)) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans ((congrArg _ (raise_lower _)).trans (_root_.map_bind ..)))).trans
      (_root_.map_bind ..)))).trans ((fixed_bind ..).trans rfl)
  refine le_of_le_of_eq ?_ (Up.first_under M (imitate S F n N) (ownT g) _).symm
  rw [Up.Fix.worth, e, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  refine (avg_pure ..).trans_le (le_of_le_of_eq ((val_bottom ..).trans_le ?_) (avg_pure ..).symm)
  have up {α : Type} (z t) (k : _ → Prog _ _ α) (φ) : val (beside (ownT g) M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, t)) =
      val (beside (ownT g) M.host) φ (k (top z)) (.inl (false, t)) := (val_ask ..).trans (avg_pure ..)
  refine le_of_le_of_eq (run _ false _ (.above ⟨blank k.table.toPublic, k.table.A, k.table.a, k.table.a'⟩, fresh ∅, storeAt 0) _
    ⟨_, ∅, _, _, _, n1, rfl, rfl, nofun, rfl, fun _ => rfl, nofun⟩) (Eq.symm ?_)
  rw [← start_table u]
  exact (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
theorem joins_le : Joins := fun S E F n N rel B n1 _ _ => by
  beta_reduce
  rw [← chance_comp]
  let L := leftTables F n N rel; let R := rightTables F n N rel
  refine Up.compare' (Γ := idealPads S F n N rel) (Γ' := (imitate S F n N).comp (sums S E n rel)) ⟨L.e, L.m, L.inj, L.law⟩
    ⟨R.e, R.m, R.inj, R.law⟩ B B fun g => ?_
  convert worth_joined S F n N rel (fun z => g (.inl z)) (fun x => g (.inr x)) n1 B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((sums S E n rel).fix a).under (imitate S F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Adaptive.After
