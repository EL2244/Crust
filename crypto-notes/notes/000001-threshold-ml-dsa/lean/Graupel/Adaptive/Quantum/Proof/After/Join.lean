import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.JoinTop
/-! # After influenced keys, with steady oracle calls: padded messages are formed from sums -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Falls.Wide.Steady (Cache Extra eagerExtra)
open Graupel.Falls.Wide.Steady.Join (Bare noted Dead)
open Graupel.Proof.Up (beside)
open Graupel.Tamper (any above)
open scoped ENNReal
namespace Join

/-! ## The rules under a relay -/
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (r : (x : Q) → Prog Q' R' (R x)) (P : Setting E)
theorem oracle_via (t : Wide.Steady.Reads R) (m : Memory E) (z : Query) : (t.oracle P m z).via r = (t.via r).oracle P m z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | rfl | exact Common.via_map ..
  simp only [Wide.Steady.Reads.oracle]
  split_ifs
  swap; · rfl
  rcases x with _ | _ | ⟨i, s, u, x⟩
  · rfl
  · rfl
  · cases u <;> first | rfl | exact via_elim ..
variable (c : Wide.Code R E σ) (q : Extra R E σ)
theorem gather_via (m : Memory E) : ∀ (l : List Falls.Gate.Edge) s,
    (Wide.Steady.gather c m l s).via r = Wide.Steady.gather (c.via r) m l s
  | [], _ => rfl
  | e :: l, s => by
    simp only [Wide.Steady.gather, Common.via_bind]
    refine congrArg₂ (· >>= ·) ?_ (funext fun s => gather_via m l s)
    split_ifs; exacts [Common.via_map .., rfl]
theorem serve_via (x : Wide.Call E) (s) : (Wide.Steady.serve P c q x s).via r = Wide.Steady.serve P (c.via r) (q.via r) x s := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact (Common.via_map ..).trans (congrArg _ (oracle_via r P ..))
  rw [Wide.Steady.serve_message _ _ _ hx, Wide.Steady.serve_message _ _ _ hx]
  simp only [Wide.Steady.message, Common.via_bind, Wide.Code.serve_via]
  refine bind_congr fun a => bind_congr fun y => bind_congr fun b => (Common.via_map ..).trans (congrArg _ ?_)
  split_ifs; exacts [gather_via r c _ _ _, rfl]
end

/-! ## From the change on -/
variable {E : Evaluator}
/-- The verdict of the left game. -/
def endLeft (G : Scene E) (rel : Bool) (o : Wide.Output) (s : Memory E × Bare E × Cache) : ℝ≥0∞ :=
  indB (forgesV G.top G.κ.1.table o (if rel then s.1.freed else s.1.mus) &&
    decide (¬ s.1.bad ∧ ¬ s.1.book.bad ∧ ¬ s.2.1.seals.clash ∧ ¬ s.2.1.pads.1.bad))
/-- The simulation from any states that meet the invariant and have equal caches. -/
theorem scene_le (G : Scene E) (rel : Bool) (p) {m w s t} (v : Cache) (z : G.Inv m (noted w) s t) :
    val (fun x s => fixed G.left (Wide.Steady.serve G.P (Wide.Steady.Join.code G) (Wide.Steady.Join.extra G) x s)) (endLeft G rel) p (m, w, v) ≤
      rest G.right (endRight G rel) (Wide.Steady.serve G.P G.codeR (eagerExtra G.P)) (fun o _ => pure o) p (m, s, v) t := by
  have := worth_le (I := Unit) ⟨_, .pure ((), (m, w, v)),
      fun x s => fixed G.left (Wide.Steady.serve G.P (Wide.Steady.Join.code G) (Wide.Steady.Join.extra G) x s), endLeft G rel⟩
    ⟨(Memory E × Store E × Cache) × Scene.Low, .pure ((), (m, s, v), t),
      fun x s => (lawWith G.right (Wide.Steady.serve G.P G.codeR (eagerExtra G.P) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun a s => val G.right (endRight G rel) (pure a) s.2⟩
    (fun a b => ∃ l, b.1.1 = { a.1 with freed := l } ∧ a.2.2 = b.1.2.2 ∧ G.Inv a.1 (noted a.2.1) b.1.2.1 b.2) (fun a => Dead a.1 a.2.1)
    (fun x a d => Wide.Steady.Join.dead_stays x d a.2.2) ?_ (.pure (.inr ⟨rfl, m.freed, rfl, rfl, z⟩)) ?_ ?_ fun _ => p
  · simpa only [Up.Fix.worth, avg_pure, rest] using this
  · intro o ⟨m, w, v⟩ d
    have : ¬ (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ w.seals.clash ∧ ¬ w.pads.1.bad) := fun c => d.elim c.1 fun d => d.elim c.2.1 c.2.2.1
    simp only [endLeft, decide_eq_false this, Bool.and_false]; rfl
  · rintro x ⟨m, w, v⟩ ⟨⟨_, s, _⟩, t⟩ ⟨l, rfl, rfl, z⟩ d
    refine Sim.congr (Sim.map (f := id) (Sim.mono (Wide.Steady.Join.step (l := l) (Wide.Steady.Join.goals G) x z d v) ?_))
      (PMF.map_id _).symm rfl
    rintro a ⟨⟨r, m', s', v'⟩, t'⟩ (h | ⟨h, ⟨f, e⟩, u, z⟩)
    exacts [.inl h, .inr ⟨h, f, e, u, z⟩]
  · rintro o ⟨m, w, v⟩ ⟨⟨_, s, _⟩, t⟩ ⟨l, rfl, -, z⟩ -
    refine le_of_le_of_eq (b := endRight G rel o t) (indB_le fun c => ?_) (Eq.symm (val_ret ..))
    exact forgesV_mono (by cases rel; exacts [z.flags.mus, z.flags.freed]) (Bool.and_eq_true_iff.1 c).1
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool) (g : (z : Table') → z.Ans) (junk : Bytes → Digest)
/-- The code of the left game, and what it adds. -/
def leftCode (P : Setting E) (κ : Dealt) : Wide.Code (Two Nothing Table'.Ans) E (Bare E) :=
  Wide.waiting P κ (Scene.padding P) Wide.Steady.fresh
def leftExtra (P : Setting E) : Extra (Two Nothing Table'.Ans) E (Bare E) :=
  Wide.Steady.waitingExtra P Wide.Steady.fresh (fun p _ => Wide.table (.coin p))
    (fun z s => if Wide.Steady.Readable P s.1 z then (s.2.1 z).elim (Wide.table (.pad z)) pure else pure 0) (fun _ _ => pure) fun _ => pure
/-- The left layer after the change. -/
abbrev leftAfter (h : Digest) (W : Edge → Option Pads) (s₀ : Bare E) :=
  Wide.Steady.vault (named F h) n N rel Table'.law (fun z => Wide.table (.top z)) (fun P κ => (leftCode P κ).via (ahead (written W)))
    (fun P => (leftExtra P).via (ahead (written W))) s₀ fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad
/-- The left game after the change is the left game with an unaltered dealer on the covered table. -/
theorem left_after (h κ K p s s₀) : let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
    let L := bottom.under (leftAfter F n N rel h (padsOf g K) s₀) (seen g junk)
    val L.host L.fin p ((κ, s), ()) ≤
      val (fun x s => fixed G.left (Wide.Steady.serve G.P (Wide.Steady.Join.code G) (Wide.Steady.Join.extra G) x s)) (endLeft G rel) p s := by
  intro G L
  refine val_le_rel (fun a b => a = ((κ, b), ())) ?_ ?_ p _ _ rfl
  · rintro o _ ⟨m, w, v⟩ rfl
    have r := run_forges (r := onHost (beside (seen g junk) bottom.host) ()) (t := G.top) (up := fun z => Wide.table (.top z)) (fun z u =>
      (lawWith_call ..).trans (by rcases z with (_ | _ | _ | _) | _ <;> first | exact u.elim | rfl)) κ.1.table o (if rel then m.freed else m.mus)
    refine le_of_eq ((congrArg (avg · fun r : Bool × Unit => indB r.1) ((lawWith_map ..).trans ((congrArg _ r).trans (PMF.pure_map ..)))).trans ?_)
    exact (avg_pure ..).trans (congrArg (indB <| _ && ·) (decide_eq_decide.2 Iff.rfl))
  · rintro x _ s F₁ F₂ rfl l
    refine (Up.avg_under ..).trans_le ?_
    have e : lawWith (beside (seen g junk) bottom.host) (Wide.Steady.serve G.P ((Wide.Steady.Join.code G).via (ahead (written (padsOf g K))))
        ((Wide.Steady.Join.extra G).via (ahead (written (padsOf g K)))) x s) () =
        (fixed G.left (Wide.Steady.serve G.P (Wide.Steady.Join.code G) (Wide.Steady.Join.extra G) x s)).map (·, ()) := by
      rw [← serve_via]
      refine (lawWith_ahead ..).trans ?_
      rw [seen_cover]; exact (lawWith_bottom ..).trans (congrArg _ (fixed_raise G _))
    refine (congrArg (avg · _) ((lawWith_map ..).trans (congrArg _ e))).trans_le ((avg_map ..).trans_le ((avg_map ..).trans_le ?_))
    exact avg_le_avg fun r _ => l _ _ _ rfl
/-- Pads of picked pairs that are read by route are those of the covered table. -/
theorem rest_route {σ τ : Type} (L : (x : Sums.Call) → τ → PMF (x.Reply × τ)) (fin : Wide.Output → τ → ℝ≥0∞) (K : Picked)
    (host : (x : Wide.Call E) → σ → Wide.Below (x.Reply × σ)) (p s t) :
    rest (beside (ownT (covered g K)) L) fin host (fun o _ => pure o) p s t =
      rest (beside (ownT g) L) fin (fun x s => (host x s).via (After.route K)) (fun o _ => pure o) p s t := by
  unfold rest
  simp only [law_route]
  exact congrArg (val _ · p _) (funext₂ fun a s => (val_ret ..).trans (val_ret ..).symm)
/-- The left state before the change. -/
def bareAt (C : Finset Party) : Bare E :=
  ⟨.start _, 0, fun _ => none, .start, fun _ => none, ({ Book.start with marked := C }, fun _ => none, 0), ()⟩
attribute [local irreducible] rest Wide.Steady.serve in
/-- The order on the last stages. -/
theorem moved_le (h) (κ : Dealt) (d : Change) {C f} (p s₀) (v : Cache) (few : #C < n) (same : ∀ i ∈ C, f i = κ.2 i) : let K := picked d C
    let L := bottom.under (leftAfter F n N rel h (padsOf g K) s₀) (seen g junk)
    let M := (sums S E n rel).fix (lowT g)
    let γ : Falls.Gate.State := { Falls.Gate.State.start with value := valuesOf g K }
    val L.host L.fin p ((κ, fresh C K, { bareAt C with gate := γ }, v), ()) ≤
      rest (σ := (Setting E × Picked) × Memory E × Store E × Cache) (beside (ownT g) M.host) M.fin
        (fun x s => ((fun r => (r.1, s.1, r.2)) <$>
          (Wide.Steady.serve s.1.1 (imitating s.1.1) (eagerExtra s.1.1) x s.2).via (After.route s.1.2)).via widen)
        (fun a _ => pure a) p ((⟨named F h, n, N, .above κ.1.table⟩, K), fresh C K, { storeAt f with gate := γ }, v) (.inr (true, κ, lowAt C)) := by
  intro K L M γ
  let G : Scene E := ⟨named F h, n, N, κ, covered g K, junk⟩
  let w : Bare E := { bareAt C with gate := γ }
  have low : G.low = lowT g := funext fun z => by cases z <;> rfl
  have late (x t) : M.host (.inl (.inl x)) (.inr (true, κ, t)) = (G.sums x t).map fun r => (r.1, .inr (true, κ, r.2)) :=
    (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ((congrArg _ (sums_host rel g G low x t)).trans (PMF.map_comp ..)))
  have inv : G.Inv (fresh C K) (noted w) { storeAt f with gate := γ } (lowAt C) :=
    ⟨(good_fresh G.P few d).2, ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, same, nofun⟩,
      ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp [storeAt], rfl⟩, nofun⟩, ⟨nofun, nofun, nofun⟩,
      ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ c => (nomatch c.1), nofun, nofun, nofun, rfl⟩⟩
  refine (left_after F n N rel g junk h κ K p _ s₀).trans ((scene_le G rel p v inv).trans ?_)
  rw [Scene.right, ← own_eq]
  refine le_trans (le_of_eq ?_) (rest_widen (μ := M.σ) (fun t => .inr (true, κ, t)) late (ownT g) M.fin _ p
    ((G.P, K), fresh C K, { storeAt f with gate := γ }, v) (lowAt C))
  refine Eq.trans ?_ (rest_kept _ _ (fun (k : Setting E × Picked) x s =>
    (Wide.Steady.serve k.1 (imitating k.1) (eagerExtra k.1) x s).via (After.route k.2)) (fun _ a _ => pure a) (G.P, K) p _ _).symm
  have e : endRight G rel = fun a t => M.fin a (.inr (true, κ, t)) := funext₂ fun o t => by
    have e : fixed G.low _ = _ := run_forges G.low_top κ.1.table o (if rel then t.2 else t.1.mus)
    rw [low] at e
    refine Eq.symm ((show M.fin o (.inr (true, κ, t)) = ((Sums.sums E n rel).fix (lowT g)).fin o (κ, t) from rfl).trans ((Up.fin_on ..).trans ?_))
    exact (congrArg (· true) e).trans ((avg_true _).symm.trans (avg_pure ..))
  rw [e]
  exact rest_route g G.sums _ K _ p _ _

/-! ## Before the change -/
attribute [local irreducible] each in
theorem early_step (G : Scene E) (T : Table) (x : Wide.Call E) {C f} (few : #C < G.n) (same : ∀ i ∈ C, f i = G.κ.2 i) :
    (simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))).J ((), lowAt C)
      (before G.P (leftCode G.P G.κ) (leftExtra G.P) x (fresh C, bareAt C))
      (before ⟨G.F, G.n, G.N, T⟩ (imitating ⟨G.F, G.n, G.N, T⟩) (eagerExtra ⟨G.F, G.n, G.N, T⟩) x (fresh C, storeAt f))
      fun a b w => a.1 = b.1 ∧ ∃ C f, #C < G.n ∧ a.2 = (fresh C, bareAt C) ∧ b.2 = (fresh C, storeAt f) ∧
        (∀ i ∈ C, f i = G.κ.2 i) ∧ w.2 = lowAt C := by
  let j := simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))
  cases x
  case ora z =>
    let T₀ (w : Unit × Scene.Low) : Prop := w.2 = lowAt C
    have less : ∀ (k k' : ℕ) w, k ≤ k' → T₀ w → T₀ w := fun _ _ _ _ => id
    have up (z) (h : Plain z) : j.Still (fun _ => T₀) 0 (Wide.table (.top z)) (Wide.top z) := by
      refine still_pure (G.top z) (fun _ => (lawWith_call ..).trans ?_) fun _ => lawWith_call ..
      rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
    have own (z) : j.Still (fun _ => T₀) 0 (Wide.table (.own z)) (cell (.seal z)) :=
      still_pure (G.g (.own z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
    have sealing (st o) : j.Still (fun _ => T₀) 0 (((leftExtra G.P).reads (fresh C) (bareAt C) 0).commit st o)
        (((eagerExtra ⟨G.F, G.n, G.N, T⟩).reads (fresh C) (storeAt f) 0).commit st o) :=
      .read (S := seals caps engine) less (.start _) (cell' := Wide.sealed) (fun _ => .via less own _) st o
    have all : j.Still (fun _ => T₀) 0 (((leftExtra G.P).reads (fresh C) (bareAt C) 0).oracle G.P (fresh C) z)
        (((eagerExtra ⟨G.F, G.n, G.N, T⟩).reads (fresh C) (storeAt f) 0).oracle ⟨G.F, G.n, G.N, T⟩ (fresh C) z) := by
      rcases z with (_ | _ | _ | _ | _ | ⟨tid, L, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _) | ⟨κ, x⟩
      iterate 4 exact up _ trivial
      · exact (sealing _ _).map _
      · exact still_pure (G.g (.coin (tid, L, p))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      iterate 2 exact up _ trivial
      · exact (sealing _ _).map _
      · have c (z) : j.Still (fun _ => T₀) 0 (Wide.table (.gate z)) (cell (.gate z)) :=
          still_pure (G.g (.gate z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
        exact Judge.Still.ask less c .start d i κ a
      iterate 2 exact up _ trivial
      · simp only [Wide.Steady.Reads.oracle]
        rw [if_neg nofun, if_neg nofun]
        exact still_pure (G.g (.prf κ x)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
    exact j.map (all 0 _ rfl) fun _ _ _ u => ⟨u.1, C, f, few, rfl, rfl, same, u.2⟩
  case mark i =>
    simp only [before]
    rw [before_mark, before_mark]
    by_cases u : i ∉ C ∧ #C + 1 < G.n
    swap; · erw [if_neg u, if_neg u]; exact j.ret ⟨rfl, C, f, few, rfl, rfl, same, rfl⟩
    erw [if_pos u, if_pos u]
    refine sim_of (.pure ()) (fun _ => ((some (G.κ.2 i), fresh (insert i C), bareAt (insert i C)), ()))
      (fun _ => ((some (G.κ.2 i), fresh (insert i C), storeAt (update f i (G.κ.2 i))), lowAt (insert i C))) (Eq.symm (PMF.pure_map ..)) ?_
      fun _ => ⟨rfl, _, _, by rw [card_insert_of_notMem u.1]; exact u.2, rfl, rfl, fun k m => ?_, rfl⟩
    · have e : lawWith (beside (ownT G.g) (earlySums G)) (below (.fall i)) (lowAt C) = .pure (some (G.κ.2 i), lowAt (insert i C)) :=
        (lawWith_call ..).trans (Scene.law_fall u)
      refine (lawWith_map ..).trans ((congrArg _ ((lawWith_map ..).trans ((congrArg _ e).trans (PMF.pure_map ..)))).trans ?_)
      exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
    · by_cases c : k = i
      · subst c; exact update_self ..
      · exact (update_of_ne c ..).trans (same k ((mem_insert.1 m).resolve_left c))
  all_goals exact j.ret ⟨rfl, C, f, few, rfl, rfl, same, rfl⟩
theorem law_valuesBelow {τ : Type} (H : (x : Sums.Call) → τ → PMF (x.Reply × τ)) (K t) :
    lawWith (beside (ownT g) H) (valuesBelow K) t = .pure (valuesOf g K, t) :=
  law_everywhere fun z => by
    unfold valuesOf; cases K z.1
    exacts [rfl, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
attribute [local irreducible] Tamper.Change.passes each rest valuesBelow in
theorem worth (n1 : 1 ≤ n) (B) : (Game.fix (idealPads S F n N rel) (seen g junk)).worth B ≤
    (((sums S E n rel).fix (lowT g)).under (eager S F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let M := (sums S E n rel).fix (lowT g)
  have early (b κ x t) : M.host (.inl (.inl x)) (.inl (b, κ, t)) = (earlySums (G κ) x t).map fun r => (r.1, .inl (b, κ, r.2)) := by
    refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
    unfold earlySums; dsimp only; split_ifs
    · exact (congrArg _ (sums_host rel g (G κ) (low_eq _).symm x t)).trans (PMF.map_comp ..)
    · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  let Pre (b : Bool) (t : Dealt × Memory E × Bare E) (t' : Table × Memory E × Store E) (w : Unit × M.σ) : Prop :=
    ∃ κ C f T, #C < n ∧ t = (κ, fresh C, bareAt C) ∧ t' = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧
      w.2 = .inl (b, κ, lowAt C) ∧ (∀ y, fill y T = fill y (.above κ.1.table)) ∧ (b → T = .above κ.1.table)
  have run (p b t t' u) (h : Pre b t t' ((), u)) : val (bottom.under (idealPads S F n N rel) (seen g junk)).host
      (bottom.under (idealPads S F n N rel) (seen g junk)).fin p (.inl (b, t), ()) ≤
      val (M.under (eager S F n N) (ownT g)).host (M.under (eager S F n N) (ownT g)).fin p (.inl (b, t'), u) := by
    let j := simJudge (beside (seen g junk) bottom.host) (beside (ownT g) M.host)
    refine staged_val bottom (seen g junk) M (ownT g) Pre (fun _ => rfl) ?_ ?_ ?_ p b t t' () u h
    · rintro b x _ _ ⟨⟨⟩, _⟩ ⟨κ, C, f, T, few, rfl, rfl, same, ⟨⟩, e1, e2⟩
      refine j.mapL (sim_widen (μ := M.σ) (fun t => .inl (b, κ, t)) (early b κ) (ownT g) (Judge.mapR _ (early_step (G κ) T x few same)
        (post := fun (a : _ × Memory E × Bare E) (a' : _ × Table × Memory E × Store E) (w : Unit × Scene.Low) => a.1 = a'.1 ∧ ∃ C f, #C < n ∧
          a.2 = (fresh C, bareAt C) ∧ a'.2 = (T, fresh C, storeAt f) ∧ (∀ i ∈ C, f i = κ.2 i) ∧ w.2 = lowAt C)
        fun _ _ _ ⟨u, C, f, a1, a2, a3, a4⟩ => ⟨u, C, f, a1, a2, congrArg _ a3, a4⟩)) ?_
      rintro a a' w ⟨_, e, u, C, f, a1, a2, a3, a4, rfl⟩
      exact ⟨u, κ, C, f, T, a1, congrArg _ a2, a3, a4, e, e1, e2⟩
    · rintro c _ _ ⟨⟨⟩, _⟩ ⟨κ, C, f, T, few, rfl, rfl, same, ⟨⟩, e1, -⟩
      refine sim_of (S.draw c (above κ.1)) (fun y => ((y.1, (put κ.1 y, κ.2), fresh C, bareAt C), ()))
        (fun y => ((y.1, fill y.1 T, fresh C, storeAt f), .inl (true, (put κ.1 y, κ.2), lowAt C))) rfl ?_
        fun y => ⟨rfl, _, C, f, _, few, rfl, rfl, same, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
      have e : M.host (.inr c) (.inl (false, κ, lowAt C)) =
        (S.draw c (above κ.1)).map fun y => (some y.1, .inl (true, (put κ.1 y, κ.2), lowAt C)) := rfl
      exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
    · rintro d _ _ ⟨⟨⟩, _⟩ ⟨κ, C, f, _, few, rfl, rfl, same, ⟨⟩, -, e2⟩
      obtain rfl := e2 rfl
      let K := picked d C; let h := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
      let G' : Scene E := ⟨named F h, n, N, κ', covered g K, junk⟩
      let γ : Falls.Gate.State := { Falls.Gate.State.start with value := valuesOf g K }
      let v : Cache := fun e => (valuesOf g K e).getD 0
      refine sim_of (.pure ()) (fun _ => ((d.passes κ.1, (h, padsOf g K), κ', fresh C K, { bareAt C with gate := γ }, v), ()))
        (fun _ => ((true, (G'.P, K), fresh C K, { storeAt (f + d.shares) with gate := γ }, v), .inr (d.passes κ.1, κ', lowAt C))) ?_ ?_
        fun _ u => ⟨rfl, fun p => ?_⟩
      · rw [lawWith_map, lawWith_seq, law_padsAt, PMF.pure_bind, lawWith_seq, law_valuesAt, PMF.pure_bind]
        exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
      · have e : lawWith (beside (ownT g) M.host) ((valuesBelow K).via widen) (.inr (d.passes κ.1, κ', lowAt C)) =
            .pure (valuesOf g K, .inr (d.passes κ.1, κ', lowAt C)) :=
          (lawWith_widen (H₁ := fun x t => M.host (.inl (.inl x)) t) id (fun _ _ => (PMF.map_id _).symm) _ _ _).trans
            ((congrArg _ (law_valuesBelow g _ K _)).trans (PMF.pure_map ..))
        refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (lawWith_call ..)).trans ((PMF.pure_bind ..).trans ?_))
        exact (lawWith_map ..).trans ((congrArg _ e).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      have u : d.passes κ.1 = true := u
      dsimp only; rw [u]
      exact (rest_kept (σ := Dealt × Memory E × Bare E × Cache) _ _
        (fun h : Digest × (Edge → Option Pads) => (leftAfter F n N rel h.1 h.2 (.start (.start, fun _ => none, 0) ())).host)
        (fun h : Digest × (Edge → Option Pads) => (leftAfter F n N rel h.1 h.2 (.start (.start, fun _ => none, 0) ())).last)
        (h, padsOf g K) p _ ()).trans_le ((rest_under bottom (leftAfter F n N rel h (padsOf g K) _) (seen g junk) p _ ()).trans_le
        (moved_le S F n N rel g junk h κ' d (f := f + d.shares) p _ v few fun i m => congrArg (· + d.shares i) (same i m)))
  let top (z : Top) := g (.top z)
  obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
  have e : (Game.fix (idealPads S F n N rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), fresh ∅, bareAt ∅)) :=
    (fixed_raise (G (κ₀, 0)) _).trans ((congrArg _ ((congrArg _ (_root_.map_bind ..)).trans (_root_.map_bind ..))).trans ((fixed_bind ..).trans rfl))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, (κ, shares n (ringElement κ.x') a), lowAt ∅)) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans ((congrArg _ (raise_lower _)).trans (_root_.map_bind ..)))).trans
      (_root_.map_bind ..)))).trans ((fixed_bind ..).trans rfl)
  refine le_of_le_of_eq ?_ (Up.first_under M (eager S F n N) (ownT g) _).symm
  rw [Up.Fix.worth, e, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  refine (avg_pure ..).trans_le (le_of_le_of_eq ((val_bottom ..).trans_le ?_) (avg_pure ..).symm)
  have up {α : Type} (z t) (k : _ → Prog _ _ α) (φ) : val (beside (ownT g) M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, t)) =
      val (beside (ownT g) M.host) φ (k (top z)) (.inl (false, t)) := (val_ask ..).trans (avg_pure ..)
  refine le_of_le_of_eq (run _ false _ (.above ⟨blank k.table.toPublic, k.table.A, k.table.a, k.table.a'⟩, fresh ∅, storeAt 0) _
    ⟨_, ∅, _, _, n1, rfl, rfl, nofun, rfl, fun _ => rfl, nofun⟩) (Eq.symm ?_)
  rw [← start_table u]
  exact (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
end Join
theorem joins_le : Joins := fun S E F n N rel B n1 _ _ => by
  beta_reduce
  rw [← chance_comp]
  let L := leftTables F n N rel; let R := rightTables F n N rel
  refine Up.compare' (Γ := idealPads S F n N rel) (Γ' := (eager S F n N).comp (sums S E n rel)) ⟨L.e, L.m, L.inj, L.law⟩
    ⟨R.e, R.m, R.inj, R.law⟩ B B fun g => ?_
  convert Join.worth S F n N rel (fun z => g (.inl z)) (fun x => g (.inr x)) n1 B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((sums S E n rel).fix a).under (eager S F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Adaptive.After.Steady
