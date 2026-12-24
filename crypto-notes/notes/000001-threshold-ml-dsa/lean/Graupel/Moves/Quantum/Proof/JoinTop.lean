import Graupel.Moves.Quantum.Proof.JoinSteps
/-! # Across resharing, the join with calls that keep the state: padded messages are formed from sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Scene
open Graupel.Adaptive.After (staged_val sim_widen blank lawWith_widen)
open Graupel.Proof.Up (beside)
open Graupel.Tamper (any above)
open scoped ENNReal
namespace Join
variable {E : Evaluator} {L : Line}

/-! ## From the change on -/
/-- The answers of the left game, and those of the layer on the right. -/
abbrev lefts (F : Primitives E) : (x : Both E L) → Floor E L (Bare E L) → Above L (x.Reply × Floor E L (Bare E L)) :=
  answering F (fun z => table (.deal z)) code extra
def rights (F : Primitives E) : (x : Both E L) → Table × Memory E L × Store E L → Below L (x.Reply × Table × Memory E L × Store E L)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> serve ⟨F, s.1⟩ (imitating ⟨F, s.1⟩) (eager ⟨F, s.1⟩) x s.2
  | .inr y, s => (fun r => (r, s.1, s.2.1.stored y r, s.2.2)) <$> below (.deal y)
/-- The test on the state of the left code, and the verdict of the left game. -/
def Fine (w : Bare E L) : Prop := ¬ w.seals.clash ∧ ∀ c, ¬ (w.pads.1 c).bad
def verdict (rel : Bool) (o : Output) (s : Floor E L (Bare E L)) : Above L Bool :=
  (· && decide (¬ s.2.2.1.bad ∧ (∀ c, ¬ (s.2.2.1.book c).bad) ∧ Fine s.2.2.2)) <$>
    Up.forges s.1.table (fun z => table (.top z)) o (if rel then s.2.2.1.freed else s.2.2.1.mus)
/-- The states of the two layers after the change. -/
def Late (G : Scene E L) (a : Floor E L (Bare E L)) (b : Table × Memory E L × Store E L) (t : Scene.Low L) : Prop :=
  ∃ ρ m w l s, a = (G.keys, ρ, m, w) ∧ b = (G.P.T, { m with freed := l }, s) ∧ (G.after ρ).Inv m (noted w) s t
theorem late_step (G : Scene E L) (x : Both E L) {a b t} (r : Late G a b t) (d : ¬ Dead a.2.2.1 a.2.2.2) :
    G.J t (lefts G.F x a) (rights G.F x b) fun a b t => Dead a.2.2.2.1 a.2.2.2.2 ∨ a.1 = b.1 ∧ Late G a.2 b.2 t := by
  obtain ⟨ρ, m, w, l, s, rfl, rfl, z⟩ := r
  rcases x with x | y
  · refine .after ρ ((step (l := l) x z d).map ?_)
    rintro a ⟨_, _, s'⟩ t' (u | ⟨u, ⟨f, rfl⟩, z⟩)
    exacts [.inl u, .inr ⟨u, _, _, _, f, s', rfl, rfl, z⟩]
  · refine .after ρ (((G.after ρ).goal_deal y m _ s t z).map ?_)
    rintro a _ t' ⟨rfl, z⟩
    refine .inr ⟨rfl, _, _, _, l, s, rfl, ?_, z⟩
    simp only [Memory.stored_eq]
theorem lefts_keys (G : Scene E L) (x : Both E L) (a) : ∀ r ∈ (fixed G.left (lefts G.F x a)).support, r.2.1 = a.1 := by
  rcases x with x | y <;> exact fixed_leaves (leaves_map _ fun _ => rfl)
theorem lefts_dead (G : Scene E L) (x : Both E L) {ρ m w} (d : Dead m w) :
    ∀ r ∈ (fixed G.left (lefts G.F x (G.keys, ρ, m, w))).support, Dead r.2.2.2.1 r.2.2.2.2 := fun r u => by
  rcases x with x | y
  · obtain ⟨a, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (fixed_map ..)).mp u)
    exact dead_stays (G := G.after ρ) x d a v
  · refine fixed_leaves (q := fun r => Dead r.2.2.2.1 r.2.2.2.2) (leaves_map _ fun _ => ?_) r u
    rw [Memory.stored_eq]; exact d
variable (S : Source) (rel : Bool)
/-- The order on the last stages, from states that meet the invariant. -/
theorem late (G : Scene E L) (p) {a b t} (r : Late G a b t) :
    After.rest (beside (seen G.g G.junk) bottom.host) bottom.fin (lefts G.F) (verdict rel) p a () ≤
      After.rest (beside (ownT G.g) (lows S rel G).host) (lows S rel G).fin (fun x s => (rights G.F x s).via After.widen)
        (fun o _ => pure (id o)) p b (.inr (true, G.keys, t)) := by
  let M := lows S rel G
  have fin (o ρ) (m : Memory E L) (w) : ∃ d : Bool, (d → ¬ Dead m w) ∧ val (beside (seen G.g G.junk) bottom.host) bottom.fin
      (verdict rel o (G.keys, ρ, m, w)) () = indB (forgesV G.top G.keys.table o (if rel then m.freed else m.mus) && d) :=
    ⟨_, fun c d => let c := @of_decide_eq_true _ (_) c
        d.elim c.1 fun d => d.elim (fun d => d.elim c.2.1) c.2.2.1,
      (congrArg (avg · _) ((law_left G _).trans ((congrArg _ (G.U.map _ (run_forges G.left_top ..))).trans (PMF.pure_map ..)))).trans
        (avg_pure ..)⟩
  have := worth_le (I := Unit)
    ⟨Floor E L (Bare E L) × Unit, .pure ((), a, ()), fun x s => (lawWith (beside (seen G.g G.junk) bottom.host) (lefts G.F x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2), fun o s => val (beside (seen G.g G.junk) bottom.host) bottom.fin (verdict rel o s.1) s.2⟩
    ⟨(Table × Memory E L × Store E L) × M.σ, .pure ((), b, .inr (true, G.keys, t)),
      fun x s => (lawWith (beside (ownT G.g) M.host) ((rights G.F x s.1).via After.widen) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun o s => val (beside (ownT G.g) M.host) M.fin (pure (id o)) s.2⟩
    (fun a b => ∃ t, b.2 = .inr (true, G.keys, t) ∧ Late G a.1 b.1 t) (fun a => a.1.1 = G.keys ∧ Dead a.1.2.2.1 a.1.2.2.2)
    ?_ ?_ (.pure (.inr ⟨rfl, t, rfl, r⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this; exact this
  · rintro x ⟨⟨_, ρ, m, w⟩, ⟨⟩⟩ ⟨rfl, d⟩ r u
    dsimp only at u
    rw [law_left] at u
    obtain ⟨_, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨a, v', rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    exact ⟨lefts_keys G x _ a v', lefts_dead G x d a v'⟩
  · rintro o ⟨⟨_, ρ, m, w⟩, ⟨⟩⟩ ⟨rfl, d⟩
    obtain ⟨b, c, e⟩ := fin o ρ m w
    exact e.trans (by rw [Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]; rfl)
  · rintro x ⟨a, ⟨⟩⟩ ⟨b, _⟩ ⟨t, rfl, r⟩ d
    have k : a.1 = G.keys := by obtain ⟨_, _, _, _, _, rfl, -⟩ := r; rfl
    refine Sim.congr (Sim.map (f := fun r => (r.1, r.2, ())) (f' := fun r => (r.1.1, r.1.2, (.inr (true, G.keys, r.2) : M.σ)))
      (Sim.mono (Sim.supp (late_step G x r fun u => d ⟨k, u⟩)) ?_)) ((congrArg _ (law_left G _)).trans (PMF.map_comp ..))
      ((congrArg _ (lawWith_widen (μ := M.σ) (fun t => .inr (true, G.keys, t)) (late_host S rel G true) ..)).trans (PMF.map_comp ..))
    rintro a' b' ⟨v, u | u⟩
    exacts [.inl ⟨(lefts_keys G x a a' v).trans k, u⟩, .inr ⟨u.1, _, rfl, u.2⟩]
  · rintro o ⟨_, ⟨⟩⟩ ⟨_, _⟩ ⟨t, rfl, ρ, m, w, l, s, rfl, rfl, z⟩ -
    obtain ⟨b, -, e⟩ := fin o ρ m w
    refine e.trans_le (le_of_le_of_eq (indB_le fun c => ?_) ((val_ret ..).trans (late_fin S rel G o t)).symm)
    exact forgesV_mono (by cases rel; exacts [z.flags.mus, z.flags.freed]) (Bool.and_eq_true_iff.1 c).1

/-! ## Before the change -/
/-- The left state before the change. -/
def bareAt (b : L.Place → Book (Input E L)) : Bare E L := .start (b, fun _ => none, 0) ()
/-- The results of a request before the change. -/
def Soon (G : Scene E L) (T : Table) {α : Type} (a : α × Floor E L (Bare E L)) (b : α × Table × Memory E L × Store E L)
    (w : Unit × Scene.Low L) : Prop := a.1 = b.1 ∧ ∃ ρ m f, Early m ∧ Wide.Tied ρ.1 m ∧ a.2 = (G.keys, ρ, m, bareAt m.book) ∧
  b.2 = (T, m, storeAt f) ∧ w.2 = lowAt ρ
attribute [local irreducible] each in
theorem early_step (G : Scene E L) (T : Table) (x : Both E L) (e : x.isEarly) {m f} (h : Early m) (tie : Wide.Tied G.ρ.1 m) :
    (simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))).J ((), lowAt G.ρ)
      (lefts G.F x (G.keys, G.ρ, m, bareAt m.book)) (rights G.F x (T, m, storeAt f)) (Soon G T) := by
  let j := simJudge (beside (seen G.g G.junk) bottom.host) (beside (ownT G.g) (earlySums G))
  rcases x with x | y; swap; · exact nomatch e
  cases x
  case ora z =>
    let T₀ (w : Unit × Scene.Low L) : Prop := w.2 = lowAt G.ρ
    have less : ∀ (k k' : ℕ) w, k ≤ k' → T₀ w → T₀ w := fun _ _ _ _ => id
    have up (z) (h : Plain z) : j.Still (fun _ => T₀) 0 (table (.top z)) (Wide.top z) := by
      refine still_pure (G.top z) (fun _ => (lawWith_call ..).trans ?_) fun _ => lawWith_call ..
      rcases z with (_ | _ | _ | _) | _ <;> first | exact h.elim | rfl
    have own (z) : j.Still (fun _ => T₀) 0 (table (.own z)) (cell (.seal z)) :=
      still_pure (G.g (.own z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
    have sealing (st o) : j.Still (fun _ => T₀) 0 ((code G.P G.κ).commit st o (bareAt m.book))
        ((imitating ⟨G.F, T⟩).commit st o (storeAt f)) :=
      .read (S := Wide.seals caps engine) less (.start _) (cell' := Wide.sealed) (fun _ => .via less own _) st o
    have twice {α β σ σ' : Type} {p : Above L α} {p'} (e : α → β) (s : σ) (s' : σ') (u : j.Still (fun _ => T₀) 0 p p') :
        j.Still (fun _ => T₀) 0 ((·.1) <$> (fun y => (e y, s)) <$> p) ((·.1) <$> (fun y => (e y, s')) <$> p') := by
      rw [Functor.map_map, Functor.map_map]; exact u.map _
    have all : j.Still (fun _ => T₀) 0 (oracle (code G.P G.κ) m ((extra G.P).coin m (bareAt m.book)) (bareAt m.book) z)
        (oracle (imitating ⟨G.F, T⟩) m ((eager ⟨G.F, T⟩).coin m (storeAt f)) (storeAt f) z) := by
      rcases z with _ | _ | _ | _ | _ | ⟨tid, l, p⟩ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
      iterate 4 exact twice id _ _ (up _ trivial)
      · exact twice (fun y : _ × _ × _ => (y.1, y.2.1)) _ _ (sealing _ _)
      · obtain ⟨C, u, -, -, rfl⟩ := h
        exact still_pure (G.g (.coin (tid, l, p))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
      iterate 2 exact twice id _ _ (up _ trivial)
      · exact twice (fun y : _ × _ × _ => (y.1, y.2.2)) _ _ (sealing _ _)
      · have c (z) : j.Still (fun _ => T₀) 0 (table (.gate z)) (cell (.gate z)) :=
          still_pure (G.g (.gate z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
        exact twice id _ _ fun k w u => j.mapL (j.mapL (Judge.Still.ask less c .start d i κ a k w u)
          (post := fun a b w => a.1 = b ∧ T₀ w) fun _ _ _ u => u) fun _ _ _ u => u
      iterate 2 exact twice id _ _ (up _ trivial)
    exact j.map (j.map (all 0 _ rfl) (post := fun a b w => a.1 = b.1 ∧ a.2 = (m, bareAt m.book) ∧ b.2 = (m, storeAt f) ∧ T₀ w)
      fun _ _ _ u => ⟨u.1, rfl, rfl, u.2⟩) fun _ _ _ ⟨a, b, c, d⟩ => ⟨a, G.ρ, m, f, h, tie, by rw [b]; rfl, by rw [c], d⟩
  case mark i =>
    have k := serve_early G.P (code G.P G.κ) (x := .mark i) rfl h (bareAt m.book)
    simp only [lefts, answering, rights, serve, extra, waitingExtra, eager, pure_bind, map_pure, bind_pure, Code.serve] at k ⊢
    by_cases u : m.Free i.1 i.2 ∧ #(m.book i.1).marked + 1 < L.t i.1
    swap; · rw [if_neg u, if_neg u]; exact j.ret ⟨rfl, G.ρ, m, f, h, tie, rfl, rfl, rfl⟩
    rw [if_pos u] at k; rw [if_pos u, if_pos u]
    let m' : Memory E L := { m with book := m.booked i.1 (·.mark i.2), falling := some i }
    have e₀ : (code G.P G.κ).mark i (bareAt m.book) = pure (G.κ.2 i, bareAt m'.book) := by
      simp only [code, waiting]
      erw [padding_mark]
      rfl
    rw [e₀] at k
    refine sim_of (.pure ()) (fun _ => ((some (G.κ.2 i), G.keys, (G.ρ.1.fall i, G.ρ.2), m', bareAt m'.book), ()))
      (fun _ => ((some (G.κ.2 i), T, m', storeAt (update f i (G.κ.2 i))), lowAt (G.ρ.1.fall i, G.ρ.2))) ?_ ?_
      fun _ => ⟨rfl, _, m', _, k, tie.mark i, rfl, rfl, rfl⟩
    · erw [e₀]; exact Eq.symm (PMF.pure_map ..)
    · have e : lawWith (beside (ownT G.g) (earlySums G)) (below (.fall i)) (lowAt G.ρ) =
          .pure (some (G.κ.2 i), lowAt (G.ρ.1.fall i, G.ρ.2)) :=
        (lawWith_call ..).trans (law_fall (G := G) (t := lowAt G.ρ) rfl (tie.falls.2 ⟨u.1.2, u.2⟩))
      simp only [imitating, Prod.mk.eta, bind_pure, Functor.map_map]
      rw [lawWith_map, e]
      exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  case finish =>
    have k : Early _ := serve_early G.P (code G.P G.κ) (x := .finish) rfl h (bareAt m.book)
    have t : Wide.Tied _ _ := tie.serve G.P (code G.P G.κ) .finish (bareAt m.book)
    refine j.ret ⟨rfl, G.ρ, _, f, k, t, ?_, rfl, rfl⟩
    dsimp only; split_ifs <;> rfl
  all_goals exact nomatch e

/-! ## The whole games on one table -/
variable (F : Primitives E)
attribute [local irreducible] Tamper.Change.passes each After.rest in
theorem worth (n : ∀ c : L.Place, 0 < L.t c) (g junk) (B) : (Game.fix (idealPads L S F rel) (seen g junk)).worth B ≤
    (((Sums.sums L E S rel).fix (lowT g)).under (imitate L S F) (ownT g)).worth B := by
  let G (κ ρ) : Scene E L := ⟨F, κ, ρ, g, junk⟩
  let M := (Sums.sums L E S rel).fix (lowT g)
  have early (b κ ρ x t) : M.host (.inl (.inl x)) (.inl (b, κ, t)) = (earlySums (G κ ρ) x t).map fun r => (r.1, .inl (b, κ, r.2)) := by
    refine (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans ?_)
    unfold earlySums; dsimp only; split_ifs
    · exact (congrArg _ ((congrArg _ ((raise_map ..).trans (congrArg _ (real_via ..)))).trans (fixed_map ..))).trans (PMF.map_comp ..)
    · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  let Pre (b : Bool) (t : Floor E L (Bare E L)) (t' : Table × Memory E L × Store E L) (w : Unit × M.σ) : Prop :=
    ∃ κ ρ m f T, Early m ∧ Wide.Tied ρ.1 m ∧ t = (κ, ρ, m, bareAt m.book) ∧ t' = (T, m, storeAt f) ∧
      w.2 = .inl (b, κ, lowAt ρ) ∧ (∀ y, fill y T = fill y (.above κ.table)) ∧ (b → T = .above κ.table)
  have run (p b t t' u) (q : Pre b t t' ((), u)) : val (bottom.under (idealPads L S F rel) (seen g junk)).host
      (bottom.under (idealPads L S F rel) (seen g junk)).fin p (.inl (b, t), ()) ≤
      val (M.under (imitate L S F) (ownT g)).host (M.under (imitate L S F) (ownT g)).fin p (.inl (b, t'), u) := by
    let j := simJudge (beside (seen g junk) bottom.host) (beside (ownT g) M.host)
    refine staged_val bottom (seen g junk) M (ownT g) Pre (fun _ => rfl) ?_ ?_ ?_ p b t t' () u q
    · rintro b x _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, f, T, a1, a2, rfl, rfl, ⟨⟩, e1, e2⟩
      beta_reduce
      by_cases c : x.isEarly
      swap
      · rw [if_neg c, if_neg c]; exact j.ret ⟨rfl, κ, ρ, m, f, T, a1, a2, rfl, rfl, rfl, e1, e2⟩
      rw [if_pos c, if_pos c]
      refine j.mono (sim_widen (μ := M.σ) (fun t => .inl (b, κ, t)) (early b κ ρ) (ownT g) (early_step (G κ ρ) T x c a1 a2)) ?_
      rintro a a' w ⟨_, e, u, ρ, m, f, a1, a2, a3, a4, rfl⟩
      exact ⟨u, κ, ρ, m, f, T, a1, a2, a3, a4, e, e1, e2⟩
    · rintro c _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, f, T, a1, a2, rfl, rfl, ⟨⟩, e1, -⟩
      refine sim_of (S.draw c (above κ)) (fun y => ((y.1, After.put κ y, ρ, m, bareAt m.book), ()))
        (fun y => ((y.1, fill y.1 T, m, storeAt f), .inl (true, After.put κ y, lowAt ρ))) rfl ?_
        fun y => ⟨rfl, _, ρ, m, f, _, a1, a2, rfl, rfl, rfl, fun y' => e1 y', fun _ => e1 y.1⟩
      have e : M.host (.inr c) (.inl (false, κ, lowAt ρ)) =
        (S.draw c (above κ)).map fun y => (some y.1, .inl (true, After.put κ y, lowAt ρ)) := rfl
      exact (lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans e)).trans (PMF.map_comp ..))
    · rintro d _ _ ⟨⟨⟩, _⟩ ⟨κ, ρ, m, f, _, a1, a2, rfl, rfl, ⟨⟩, -, e2⟩
      obtain rfl := e2 rfl
      let G' := G (d.1.low κ) (ρ.1.dealt, ρ.2.changed d.1.shares)
      refine sim_of (.pure ()) (fun _ => ((d.1.passes κ, G'.keys, G'.ρ, m.dealt d.2, bareAt m.book), ()))
        (fun _ => ((true, G'.P.T, m.dealt d.2, storeAt f), .inr (d.1.passes κ, G'.keys, lowAt G'.ρ))) (Eq.symm (PMF.pure_map ..)) ?_
        fun _ u => ⟨rfl, fun p => ?_⟩
      · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
      have u : d.1.passes κ = true := u
      dsimp only; rw [u]
      exact late S rel G' p ⟨_, _, _, (m.dealt d.2).freed, _, rfl, rfl, inv_dealt G' a1 a2 rfl d.2 (.start _) f⟩
  let top (z : Top) := g (.top z)
  obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
  let ρ (κ : Up.Keys engine) (a) : Deal.Record L × Deal.Stock L := (.start, .start (ringElement κ.x') a)
  have e : (Game.fix (idealPads L S F rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, κ, ρ κ a, .start, bareAt fun _ => .start)) :=
    (fixed_raise (G κ₀ (ρ κ₀ 0)) _).trans ((congrArg _ (_root_.map_bind ..)).trans ((fixed_bind ..).trans rfl))
  have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
      .pure (blank κ.table.toPublic, .inl (false, κ, lowAt (ρ κ a))) :=
    (congrArg _ ((raise_map ..).trans ((congrArg _ (Common.via_bind ..)).trans (_root_.map_bind ..)))).trans ((fixed_bind ..).trans rfl)
  refine le_of_le_of_eq ?_ (Up.first_under M (imitate L S F) (ownT g) _).symm
  rw [Up.Fix.worth, e, e']
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun k u => ?_) (avg_bind ..).symm)
  refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_bind ..).symm)
  refine (avg_pure ..).trans_le (le_of_le_of_eq ((val_bottom ..).trans_le ?_) (avg_pure ..).symm)
  have up {α : Type} (z t) (k : _ → Prog _ _ α) (φ) : val (beside (ownT g) M.host) φ (.ask (.inl (.inl (.inl (.ora z)))) k) (.inl (false, t)) =
      val (beside (ownT g) M.host) φ (k (top z)) (.inl (false, t)) := (val_ask ..).trans (avg_pure ..)
  refine le_of_le_of_eq (run _ false _ (.above ⟨blank k.table.toPublic, k.table.A, k.table.a, k.table.a'⟩, .start, storeAt 0) _
    ⟨_, _, .start, _, _, early_start n, tied_start, rfl, rfl, rfl, fun _ => rfl, nofun⟩) (Eq.symm ?_)
  rw [← Falls.Wide.start_table u]
  exact (up ..).trans ((up ..).trans ((up ..).trans (val_ret ..)))
end Join
theorem joins : Joins := fun L S E F rel B n => by
  beta_reduce
  rw [← chance_comp]
  let a := leftTables (L := L) S F rel; let b := rightTables (L := L) S F rel
  refine Up.compare' (Γ := idealPads L S F rel) (Γ' := (imitate L S F).comp (Sums.sums L E S rel)) ⟨a.e, a.m, a.inj, a.law⟩
    ⟨b.e, b.m, b.inj, b.law⟩ B B fun g => ?_
  convert Join.worth S rel F (fun c => (n c).1) (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((Sums.sums L E S rel).fix a).under (imitate L S F) b) (funext fun z => ?_)
      (funext fun z => ?_))
    · rcases z with _ | _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Reshare.Moves.Wide.Steady
