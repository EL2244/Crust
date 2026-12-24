import Graupel.Proof.IdealKeygen.Seeds
import Graupel.Proof.Top.OutHash
import Graupel.Statement.IdealKeygen.Written
open Common.Hop
/-! # Graupel after the ideal key generation: the exchange of two seeds, in the game with random functions -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common Common.Threshold Graupel.Out Graupel.IdealKeygen.Seeding
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Opens Test entries)
open Graupel.Release (Entry)
open Graupel.Proof.Text (serve_kept)
variable {E : Evaluator} (blind : Blind E) (s t : Key) (F : Primitives E) (T N : ℕ) (C : Finset Party) (count : Count)
  (g : (c : Cell) → c.Ans)
attribute [local irreducible] Short

/-! ## Two tables of the oracles -/
theorem fixed_ora {α : Type} (p : Prog Oracle Oracle.Ans α) : fixed g (p.via ora) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- The table with the halves at s and at t exchanged. -/
def swapped : (c : Cell) → c.Ans | .inl z => turned s t (fun z => g (.inl z)) z | .inr c => g (.inr c)
def swap : (c : Cell) → Prog Cell Cell.Ans c.Ans | .inl z => (turn s t z).via ora | .inr c => call (Sum.inr c)
theorem fixed_swap {α : Type} (p : Prog Cell Cell.Ans α) : fixed g (p.via (swap s t)) = fixed (swapped s t g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with z | z <;> (try cases z) <;> exact ih _
theorem lazy_swap {α : Type} (p : Prog Cell Cell.Ans α) : lazy Cell.dist (p.via (swap s t)) (fun _ => none) = lazy Cell.dist p fun _ => none := by
  let e : Cell → Cell := fun
    | .inl (.halvesSk y) => .inl (.halvesSk (Equiv.swap s t y)) | .inl (.halvesOk y) => .inl (.halvesOk (Equiv.swap s t y)) | z => z
  let m : (z : Cell) → (e z).Ans → z.Ans := fun z => by rcases z with z | z; (cases z <;> exact id); exact id
  have inv (z) : e (e z) = z := by rcases z with z | z; (cases z <;> simp [e]); rfl
  refine Eq.trans (congrArg (lazy _ · _) ?_) (lazy_renamed (e := e) (m := m) (LeftInverse.injective inv)
    (fun z => by rcases z with z | z; (cases z <;> exact PMF.map_id _); exact PMF.map_id _) p _ _ fun _ => rfl)
  unfold renamed
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => rcases z with z | z; (cases z <;> exact congrArg _ (funext fun v => ih v)); exact congrArg _ (funext fun v => ih v)

/-! ## The steps and the goals -/
theorem primitives_eq (p x u) : primitives F C p x u = (·, u) <$> route F C ora Out.tabled p x := by cases x <;> rfl
variable {F T N}
include blind in
theorem moved_lift (u : State E) (r x) : ((Out.moved (liftState s none u) r x).via (route F C ora Out.tabled u.secrets)).via (swap s t) =
    (fun y => (y.1, liftState s none y.2)) <$> (Out.moved u r x).via (route F C ora Out.tabled u.secrets) := by
  obtain ⟨p, run, batch⟩ := u
  show Prog.via _ (Prog.via _ ((input p x).elim _ (step ⟨{ p with table := seeded s p.table }, run, batch⟩ r))) =
    _ <$> Prog.via _ ((input p x).elim _ _)
  cases input p x
  · rfl
  simp only [Option.elim]
  rw [via_via, step_seed blind, Common.via_map, step_secrets p, Common.via_map, Common.via_map, mm, mm,
    (plain_step _ _ _).via_eq (f' := route F C ora Out.tabled p) (by
      rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) h
      any_goals first | rfl | cases h
      exact keyed_via ..)]
  rfl
include blind in
theorem hosting_lift (x : Move (scheme F T N)) (hx : ¬ x.isOracle) (c : Config (scheme F T N)) :
    fixed (swapped s t g) (hosting F T N ora (primitives F C) x (liftConfig s none c, ())) =
      (fixed g (hosting F T N ora (primitives F C) x (c, ()))).map fun r => (r.1, liftConfig s none r.2.1, ()) := by
  rw [← fixed_swap, ← fixed_map]
  refine congrArg (fixed g) ?_
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact (hx rfl).elim
  · rw [hosting_step, hosting_step]
    by_cases ok : Allowed F T N c i r x
    swap; · rw [if_neg ok, if_neg (show ¬ Allowed F T N (liftConfig s none c) i r x from ok)]; rfl
    rw [if_pos ok, if_pos (show Allowed F T N (liftConfig s none c) i r x from ok), serve_kept (primitives_eq F C _ · ()),
      serve_kept (primitives_eq F C _ · ()), mm, mm]
    have up (y : State E) : update (liftConfig s none c).state i (liftState s none y) = fun j => liftState s none (update c.state i y j) :=
      funext fun j => (apply_update (fun _ => liftState s none) c.state i y j).symm
    have same : route F C ora Out.tabled ((liftConfig s none c).state i : State E).secrets = route F C ora Out.tabled (c.state i : State E).secrets :=
      funext fun y => by cases y <;> rfl
    refine (Common.via_map ..).trans ((congrArg (fun u => _ <$> Prog.via _ (Prog.via u _)) same).trans
      ((congrArg (_ <$> ·) (moved_lift blind s t C (c.state i) r x)).trans ((mm ..).trans (Eq.trans ?_ (mm ..).symm))))
    exact congrArg (· <$> _) (funext fun y => congrArg (fun u => (_, (⟨_, u, _⟩ : Config (scheme F T N)), ())) (up y.2))
  · rfl
  · exact x.elim
theorem goal_swap (h l f) (c : Config (scheme F T N)) : fixed (swapped s t g) ((count.goal F T N l f (liftConfig s h c)).via ora) =
    fixed g ((count.goal F T N l f c).via ora) := by
  rw [fixed_ora, fixed_ora]
  cases count
  rotate_left
  · exact goal_lift s t (fun z => g (.inl z)) h l f c
  · exact goal_lift s t (fun z => g (.inl z)) h l f c
  refine (fixed_turn s t (fun z => g (.inl z)) _).symm.trans (congrArg (fixed _) ?_)
  have reach (b k k') : (model F T N).Reach (liftConfig s h c).log b k k' ↔ (model F T N).Reach c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
  have line (b k k') : (model F T N).Line (liftConfig s h c).log b k k' ↔ (model F T N).Line c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
      fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
  simp only [Count.goal, Graupel.goal, Unsigned, Model.forged, Model.valid, Model.Protects, Model.New, reach, line, Common.via_bind]
  refine congrArg (· >>= _) (congrArg (· >>= _) (via_accepts' ..))
include blind in
theorem test_fits (s κ p) : count.test (E := E) { κ with table := seeded s κ.table } { p with table := seeded s p.table } = count.test κ p := by
  cases count
  any_goals rfl
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, -⟩ := rest p.id
  funext a k v
  simp only [Count.test, Tamper.Release.Opens, va, re]

/-! ## The run -/
/-- The rest of the game, from the state u. -/
def rest (p : Prog (Call F T N) (Reply F T N) (Forgery types)) (u : Now F T N) : Prog Cell Cell.Ans Prop :=
  p.serve (answer F T N C count) u >>= fun r =>
    (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (count.goal F T N r.2.2.2 r.1 r.2.2.1.2.2).via ora
variable (w : Table) (h : Digest)
include blind in
theorem rest_lift (p) : ∀ u b, Tracks w u b → fixed (swapped s w.seed g) (rest C count p (lift s h u)) =
    fixed g (rest C count (Prod.fst <$> p.serve (exchange F T N s w) b) u) := by
  induction p with
  | ret a =>
    intro u b _
    refine (fixed_map ..).trans (Eq.trans ?_ (fixed_map ..).symm)
    rw [show count.goal F T N (lift s h u).2.2 a (lift s h u).2.1.2.2 = count.goal F T N u.2.2 a (liftConfig s _ u.2.1.2.2) from rfl, goal_swap]
    congr 1
    funext v
    exact congrArg (fun z => u.2.1.1 ∧ z ∧ v) (by unfold Short; rfl)
  | draw q k ih => exact fun u b tr => congrArg q.bind (funext fun c => ih c u b tr)
  | ask x k ih =>
    rintro ⟨b₀, ⟨b₁, κ, c⟩, l⟩ b tr
    have next {x' : Call F T N} {f : Reply F T N x' → Reply F T N x × Bodies} (e : exchange F T N s w x b = f <$> call (R := Reply F T N) x')
        (step : fixed (swapped s w.seed g) (answer F T N C count x (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C count x' (b₀, (b₁, κ, c), l))).map fun r => ((f r.1).1, lift s h r.2))
        (keep : ∀ r ∈ (fixed g (answer F T N C count x' (b₀, (b₁, κ, c), l))).support, Tracks w r.2 (f r.1).2) :
        fixed (swapped s w.seed g) (rest C count (.ask x k) (lift s h (b₀, (b₁, κ, c), l))) =
          fixed g (rest C count (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l)) := by
      have r₁ : rest C count (.ask x k) (lift s h (b₀, (b₁, κ, c), l)) = answer F T N C count x (lift s h (b₀, (b₁, κ, c), l)) >>= fun r =>
        rest C count (k r.1) r.2 := Law.bind_assoc ..
      have r₂ : rest C count (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l) =
          answer F T N C count x' (b₀, (b₁, κ, c), l) >>= fun r =>
            rest C count (Prod.fst <$> (k (f r.1).1).serve (exchange F T N s w) (f r.1).2) r.2 := by
        show rest C count (Prod.fst <$> (exchange F T N s w x b >>= _)) _ = _
        rw [e]; exact Law.bind_assoc ..
      rw [r₁, r₂, fixed_bind, fixed_bind, step, PMF.bind_map]
      refine PMF.ext fun v => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun r => ?_
      by_cases m : r ∈ (fixed g (answer F T N C count x' (b₀, (b₁, κ, c), l))).support
      · exact congrArg (fun q : PMF Prop => _ * q v) (ih _ _ _ (keep r m))
      · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
    have ora (z z' : Oracle) (f : z'.Ans → z.Ans) (e : f (g (.inl z')) = swapped s w.seed g (.inl z)) :
        fixed (swapped s w.seed g) (answer F T N C count (.inl (.inl (.oracle z))) (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C count (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).map (fun r => (f r.1, lift s h r.2)) ∧
        ∀ r ∈ (fixed g (answer F T N C count (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).support, Tracks w r.2 b := by
      have one (g z u) : fixed g (answer F T N C count (.inl (.inl (.oracle z))) u) = .pure (g (.inl z), u) := by
        obtain ⟨_ | _, ⟨_ | _, _⟩, _⟩ := u <;> rfl
      rw [one, one, PMF.pure_map, e]
      exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    have still {x' : Call F T N} {f : Reply F T N x' → Reply F T N x} (e : exchange F T N s w x b = (fun r => (f r, b)) <$> call (R := Reply F T N) x')
        (r r') (a : answer F T N C count x (lift s h (b₀, (b₁, κ, c), l)) = pure (r, lift s h (b₀, (b₁, κ, c), l)))
        (a' : answer F T N C count x' (b₀, (b₁, κ, c), l) = pure (r', b₀, (b₁, κ, c), l)) (same : f r' = r) :=
      next e (by rw [a, a', ← same]; exact (PMF.pure_map (fun r => (f r.1, lift s h r.2)) (r', b₀, (b₁, κ, c), l)).symm) fun y m => by rw [a'] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact tr
    rcases x with (x | d) | ch
    · by_cases hx : x.isOracle
      · rcases x with z | _ | _ | _ <;> try cases hx
        cases z
        case halvesSk y => exact next rfl (ora (.halvesSk y) (.halvesSk (Equiv.swap s w.seed y)) id rfl).1 (ora (.halvesSk y) (.halvesSk (Equiv.swap s w.seed y)) id rfl).2
        case halvesOk y => exact next rfl (ora (.halvesOk y) (.halvesOk (Equiv.swap s w.seed y)) id rfl).1 (ora (.halvesOk y) (.halvesOk (Equiv.swap s w.seed y)) id rfl).2
        all_goals exact next rfl (ora _ _ id rfl).1 (ora _ _ id rfl).2
      have e : exchange F T N s w (.inl (.inl x)) b = (fun r => (id r, b)) <$> call (R := Reply F T N) (.inl (.inl x)) := by
        rcases x with z | _ | _ | _ <;> first | rfl | exact (hx rfl).elim
      cases b₀
      · exact still e _ _ (if_neg fun u => u.elim (nomatch ·.1) hx) (if_neg fun u => u.elim (nomatch ·.1) hx) rfl
      cases b₁
      · exact still e _ _ (if_neg fun u => u.elim (nomatch ·.2) hx) (if_neg fun u => u.elim (nomatch ·.2) hx) rfl
      refine next e ?_ fun _ m => ?_
      · refine (fixed_map ..).trans ((congrArg _ (hosting_lift blind s w.seed C g x hx c)).trans (Eq.symm ((congrArg _ (fixed_map ..)).trans ?_)))
        simp only [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r => congrArg (fun y => (r.1, true, (true, _, _), y ++ l))
          (entries_lift blind s (test_fits blind count) κ c x r.1).symm)
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m)
        exact ⟨fun _ => rfl, fun u => (u rfl).elim⟩
    · have e : exchange F T N s w (.inl (.inr d)) b = (fun r => (id r, b)) <$> call (R := Reply F T N) (.inl (.inr { d with
        handle := some (d.handle.getD (F.hash (.sharing (d.table (fill b (seeded s w))).toPublished T N))) })) := rfl
      cases b₀
      · exact still e () () rfl rfl rfl
      cases b₁
      swap; · exact still e () () rfl rfl rfl
      refine next e (Eq.trans ?_ (PMF.pure_map ..).symm) fun _ m => ?_
      · refine congrArg (fun y => PMF.pure ((), true, (true, _, (⟨_, y, _⟩ : Config (scheme F T N))), l)) (funext fun i => ?_)
        have := (tr.2 nofun i).2 rfl
        dsimp only at this
        show d.state F T N C (ringElement κ.ok) i (liftState s (some h) (c.state i)) = liftState s none (({ d with
          handle := some (d.handle.getD (F.hash (.sharing (d.table (fill b (seeded s w))).toPublished T N))) } : Change).state F T N C
            (ringElement κ.ok) i (c.state i))
        generalize c.state i = u at this
        obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := u
        cases this
        rfl
      · cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨fun _ => rfl, fun u => (u rfl).elim⟩
    · cases b₀
      swap
      · exact next rfl (PMF.pure_map (fun r : Option Bodies × Now F T N => (r.1, lift s h r.2)) (none, true, (b₁, κ, c), l)).symm
          fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr
      cases b₁
      swap; · exact absurd (tr.1 rfl) nofun
      have law : ch.draw (liftKeys s κ) = (ch.draw κ).map (liftKeys s) := by
        simp only [Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]; rfl
      refine next rfl ?_ fun r m => ?_
      · refine (fixed_ora ..).trans ((fixed_map ..).trans ((congrArg _ ((Proof.Text.fixed_sample ..).trans law)).trans ((PMF.map_comp ..).trans (Eq.symm
          ((congrArg _ ((fixed_ora ..).trans ((fixed_map ..).trans (congrArg _ (Proof.Text.fixed_sample ..))))).trans (PMF.map_comp ..))))))
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) ((fixed_ora ..).trans (fixed_map ..))).mp m)
        exact ⟨fun _ => rfl, fun _ i => ⟨fun b' => (tr.2 nofun i).1 b', fun _ => (tr.2 nofun i).1 _⟩⟩
/-- The game from the keys, the polynomial and the keys of pairs on. -/
def onKeys (A : IdealKeygen.Adversary F T N) (κ : Keys) (x : Fin (T - 1) → RQ) (K : Party × Party → Key) : Prog Cell Cell.Ans Prop :=
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  rest C count (A (hide (κ.table, fun i => if i ∈ C then some (u i) else none))) (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), [])
/-- The game after ρ and the seed are drawn. -/
def onSeeds (ρ seed : Key) (A : IdealKeygen.Adversary F T N) : Prog Cell Cell.Ans Prop := do
  let κ ← (keysAt ρ seed).via ora; let x ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  onKeys C count A κ x K
include blind in
theorem keys_eq (A : IdealKeygen.Adversary F T N) (κ x K) : fixed (swapped s κ.table.seed g) (onKeys C count A (liftKeys s κ) x K) =
    fixed g (onKeys C count (shown s A) κ x K) := by
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let y := hide (κ.table, fun i => if i ∈ C then some (u i) else none)
  have := rest_lift (F := F) (T := T) (N := N) blind s C count g (fill 0 κ.table) (F.hash (.sharing (seeded s κ.table).toPublished T N))
    (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table }))
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), []) 0 ⟨nofun, fun _ _ => ⟨fun _ => rfl, nofun⟩⟩
  refine Eq.trans ?_ this
  refine congrArg (fun p => fixed _ (rest C count (A p) _)) (Prod.ext rfl (funext fun i => ?_))
  by_cases m : i ∈ C <;> simp only [y, hide, m, if_true, if_false] <;> rfl
omit g in
include blind in
theorem seeds_eq (ρ) (A : IdealKeygen.Adversary F T N) : lazy Cell.dist (onSeeds C count ρ s A) (fun _ => none) True =
    lazy Cell.dist (onSeeds C count ρ t (shown s A)) (fun _ => none) True := by
  rw [← lazy_swap s t]
  suffices e : ∀ g, fixed g ((onSeeds C count ρ s A).via (swap s t)) = fixed g (onSeeds C count ρ t (shown s A)) from
    le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
  intro g
  have ask {β : Type} (g : (z : Oracle) → z.Ans) (z : Oracle) (f : z.Ans → Prog Oracle Oracle.Ans β) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  have keys : fixed (swapped s t g) ((keysAt ρ s).via ora) = (fixed g ((keysAt ρ t).via ora)).map (liftKeys s) := by
    rw [fixed_ora, fixed_ora, ← fixed_map, keysAt, keysAt, Proof.Text.then_map, ask, ask, ask, ask, Proof.Text.then_map, ask, Proof.Text.then_map, ask,
      show swapped s t g (.inl (.halvesSk s)) = g (.inl (.halvesSk t)) from congrArg (fun y => g (.inl (.halvesSk y))) (Equiv.swap_apply_left ..),
      show swapped s t g (.inl (.halvesOk s)) = g (.inl (.halvesOk t)) from congrArg (fun y => g (.inl (.halvesOk y))) (Equiv.swap_apply_left ..)]
    rfl
  rw [fixed_swap, onSeeds, onSeeds, fixed_bind, fixed_bind, keys, PMF.bind_map]
  refine PMF.ext fun v => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun κ => ?_
  by_cases m : κ ∈ (fixed g ((keysAt ρ t).via ora)).support
  swap; · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
  have seed : κ.table.seed = t := by
    rw [fixed_ora] at m
    iterate 7 obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m; rfl
  subst seed
  refine congrArg (fun q : PMF Prop => _ * q v) ?_
  iterate 2 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact keys_eq blind s C count g A κ _ _
end Graupel.IdealKeygen.Written
