import Graupel.Proof.IdealKeygen.Seeds
import Graupel.Proof.Strong.Release.Split
import Graupel.Statement.IdealKeygen.Strong.Seeds
open Common.Hop
/-! # Graupel after the ideal key generation: the seed of the table may depend on ρ, for lists of signatures -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Tied
open Classical Finset Function Common Common.Threshold Graupel.Out
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Opens Test entries)
open Graupel.IdealKeygen.Seeding (turned turn fixed_turn lazy_turn liftState liftConfig liftKeys lift Tracks Now answer_lift entries_lift)
open Graupel.Release (Entry)
open Graupel.Release.Marks (pointGoal)
open Graupel.Release.Marks.Up (Off fixed_point)
open Graupel.Proof.Text (map_twice then_map map_then serve_kept)
variable {E : Evaluator} (blind : Blind E) (s : Key)
attribute [local irreducible] Short Proof.Signer.least offsetPoint firstGood
def rest (F : Primitives E) (T N : ℕ) (C : Finset Party) (test : Test E) (p : Prog (Call F T N) (Reply F T N) Many)
    (s : Bool × (Bool × Keys × Config (scheme F T N)) × List Entry) : Prog Oracle Oracle.Ans Prop :=
  p.serve (answer F T N C test) s >>= fun r =>
    (fun won => (r.2.2.1.1 ∧ Short r.2.2.1.2.1) ∧ won) <$> pointGoal F T N (Tamper.Strong.blank r.2.2.2) r.1 r.2.2.1.2.2
variable {F : Primitives E} {T N : ℕ} (C : Finset Party) (t : Key) (g : (z : Oracle) → z.Ans)
variable {test : Test E} (fit : ∀ s κ p, test { κ with table := seeded s κ.table } { p with table := seeded s p.table } = test κ p)
theorem goal_lift (h l a) (c : Config (scheme F T N)) : fixed (turned s t g) (pointGoal F T N l a (liftConfig s h c)) =
    fixed g (pointGoal F T N l a c) := by
  have reach (b k k') : (model F T N).Reach (liftConfig s h c).log b k k' ↔ (model F T N).Reach c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
  rw [fixed_point, fixed_point]
  refine congrArg PMF.pure (propext (and_congr ?_ Iff.rfl))
  simp only [Model.Protects, reach]
  exact Iff.rfl
variable (w : Table) (h : Digest)
include blind fit in
theorem rest_lift (p) : ∀ u b, Tracks w u b → fixed (turned s w.seed g) (rest F T N C test p (lift s h u)) =
    fixed g (rest F T N C test (Prod.fst <$> p.serve (exchange F T N s w) b) u) := by
  induction p with
  | ret a =>
    intro u b _
    refine (fixed_map ..).trans (Eq.trans ?_ (fixed_map ..).symm)
    rw [show pointGoal F T N (Tamper.Strong.blank (lift s h u).2.2) a (lift s h u).2.1.2.2 = pointGoal F T N (Tamper.Strong.blank u.2.2) a (liftConfig s _ u.2.1.2.2) from rfl, goal_lift]
    congr 1
    funext v
    exact congrArg (fun z => (u.2.1.1 ∧ z) ∧ v) (by unfold Short; rfl)
  | draw q k ih => exact fun u b tr => congrArg q.bind (funext fun c => ih c u b tr)
  | ask x k ih =>
    rintro ⟨b₀, ⟨b₁, κ, c⟩, l⟩ b tr
    have next {x' : Call F T N} {f : Reply F T N x' → Reply F T N x × Bodies} (e : exchange F T N s w x b = f <$> call (R := Reply F T N) x')
        (step : fixed (turned s w.seed g) (answer F T N C test x (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).map fun r => ((f r.1).1, lift s h r.2))
        (keep : ∀ r ∈ (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).support, Tracks w r.2 (f r.1).2) :
        fixed (turned s w.seed g) (rest F T N C test (.ask x k) (lift s h (b₀, (b₁, κ, c), l))) =
          fixed g (rest F T N C test (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l)) := by
      have r₁ : rest F T N C test (.ask x k) (lift s h (b₀, (b₁, κ, c), l)) = answer F T N C test x (lift s h (b₀, (b₁, κ, c), l)) >>= fun r =>
        rest F T N C test (k r.1) r.2 := Law.bind_assoc ..
      have r₂ : rest F T N C test (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l) =
          answer F T N C test x' (b₀, (b₁, κ, c), l) >>= fun r =>
            rest F T N C test (Prod.fst <$> (k (f r.1).1).serve (exchange F T N s w) (f r.1).2) r.2 := by
        show rest F T N C test (Prod.fst <$> (exchange F T N s w x b >>= _)) _ = _
        rw [e]; exact Law.bind_assoc ..
      rw [r₁, r₂, fixed_bind, fixed_bind, step, PMF.bind_map]
      refine PMF.ext fun v => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun r => ?_
      by_cases m : r ∈ (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).support
      · exact congrArg (fun q : PMF Prop => _ * q v) (ih _ _ _ (keep r m))
      · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
    have ora (z z' : Oracle) (f : z'.Ans → z.Ans) (e : f (g z') = turned s w.seed g z) :
        fixed (turned s w.seed g) (answer F T N C test (.inl (.inl (.oracle z))) (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C test (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).map (fun r => (f r.1, lift s h r.2)) ∧
        ∀ r ∈ (fixed g (answer F T N C test (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).support, Tracks w r.2 b := by
      have one (g z u) : fixed g (answer F T N C test (.inl (.inl (.oracle z))) u) = .pure (g z, u) := by
        obtain ⟨_ | _, ⟨_ | _, _⟩, _⟩ := u <;> rfl
      rw [one, one, PMF.pure_map, e]
      exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    have still {x' : Call F T N} {f : Reply F T N x' → Reply F T N x} (e : exchange F T N s w x b = (fun r => (f r, b)) <$> call (R := Reply F T N) x')
        (r r') (a : answer F T N C test x (lift s h (b₀, (b₁, κ, c), l)) = pure (r, lift s h (b₀, (b₁, κ, c), l)))
        (a' : answer F T N C test x' (b₀, (b₁, κ, c), l) = pure (r', b₀, (b₁, κ, c), l)) (same : f r' = r) :=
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
      · exact still e _ _ (if_neg fun u => u.elim nofun hx) (if_neg fun u => u.elim nofun hx) rfl
      cases b₁
      · have no (u : Now F T N) (h₀ : u.1 = true) (h₁ : u.2.1.1 = false) : answer F T N C test (.inl (.inl x)) u = pure (Tamper.refusal F T N x, u) := by
          obtain ⟨_, ⟨_, κ, c⟩, l⟩ := u
          cases h₀; cases h₁
          rcases x with z | ⟨i, run, _ | (_ | _ | _ | _ | _ | _ | _)⟩ | i | ⟨_, y⟩ <;> first | rfl | exact (hx rfl).elim | exact y.elim
        exact still e _ _ (no _ rfl rfl) (no _ rfl rfl) rfl
      refine next e ?_ fun _ m => ?_
      · refine (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans
          (congrArg _ (answer_lift blind s w.seed g x hx c)))))).trans (Eq.symm ((congrArg _ ((fixed_map ..).trans (congrArg _
            ((fixed_map ..).trans (congrArg _ (fixed_map ..)))))).trans ?_)))
        simp only [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r => congrArg (fun y => (r.1, true, (true, _, _), y ++ l)) (entries_lift blind s fit κ c x r.1).symm)
      · obtain ⟨y, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m)
        obtain ⟨y, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m₁)
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m₂)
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
      · refine (fixed_map ..).trans ((congrArg _ ((Proof.Text.fixed_sample ..).trans law)).trans ((PMF.map_comp ..).trans (Eq.symm
          ((congrArg _ ((fixed_map ..).trans (congrArg _ (Proof.Text.fixed_sample ..)))).trans (PMF.map_comp ..)))))
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m)
        exact ⟨fun _ => rfl, fun _ i => ⟨fun b' => (tr.2 nofun i).1 b', fun _ => (tr.2 nofun i).1 _⟩⟩
/-- The game from the keys, the polynomial and the keys of pairs on. -/
def onKeys (test : Test E) (A : Lister F T N) (κ : Keys) (x : Fin (T - 1) → RQ) (K : Party × Party → Key) : Prog Oracle Oracle.Ans Prop :=
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  rest F T N C test (A (hide (κ.table, fun i => if i ∈ C then some (u i) else none))) (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), [])
/-- The game after ρ and the seed are drawn. -/
def onSeeds (test : Test E) (ρ seed : Key) (A : Lister F T N) : Prog Oracle Oracle.Ans Prop := do
  let M ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let x ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  onKeys C test A ⟨⟨⟨ρ, image M s, seed, b, b'⟩, M, a, a'⟩, s, Γ, g, sk, ok⟩ x K
/-- The adversary reseeded, once it has drawn s. -/
def shown (A : Lister F T N) : Lister F T N := fun y => Prod.fst <$>
  (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })).serve (exchange F T N s y.1) 0
include blind fit in
theorem keys_eq (A : Lister F T N) (κ x K) : fixed (turned s κ.table.seed g) (onKeys C test A (liftKeys s κ) x K) =
    fixed g (onKeys C test (shown s A) κ x K) := by
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let y := hide (κ.table, fun i => if i ∈ C then some (u i) else none)
  have := rest_lift (F := F) (T := T) (N := N) blind s C g fit (fill 0 κ.table) (F.hash (.sharing (seeded s κ.table).toPublished T N))
    (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table }))
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), []) 0 ⟨nofun, fun _ _ => ⟨fun _ => rfl, nofun⟩⟩
  refine Eq.trans ?_ this
  refine congrArg (fun p => fixed _ (rest F T N C test (A p) _)) (Prod.ext rfl (funext fun i => ?_))
  by_cases m : i ∈ C <;> simp only [y, hide, m, if_true, if_false] <;> rfl
omit g in
include blind fit in
theorem seeds_eq (ρ) (A : Lister F T N) : lazy Oracle.dist (onSeeds C test ρ s A) (fun _ => none) True =
    lazy Oracle.dist (onSeeds C test ρ t (shown s A)) (fun _ => none) True := by
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [← lazy_turn s t]
  suffices e : ∀ g, fixed g ((onSeeds C test ρ s A).via (turn s t)) = fixed g (onSeeds C test ρ t (shown s A)) from
    le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
  intro g
  have ask {β : Type} (g : (z : Oracle) → z.Ans) (z : Oracle) (f : z.Ans → Prog Oracle Oracle.Ans β) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  rw [fixed_turn, onSeeds, onSeeds, ask, ask, ask, ask, ask, ask, show turned s t g (.halvesSk s) = g (.halvesSk t) from congrArg (fun y => g (.halvesSk y)) (Equiv.swap_apply_left ..),
    show turned s t g (.halvesOk s) = g (.halvesOk t) from congrArg (fun y => g (.halvesOk y)) (Equiv.swap_apply_left ..)]
  iterate 9 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact keys_eq blind s C g fit A ⟨⟨⟨ρ, _, t, _, _⟩, _, _, _⟩, _, _, _, _, _⟩ _ _
theorem uniform (test : Test E) (A : Lister F T N) : forgeTied (fun _ => unif Key) F T N C test A = forge F T N C test A :=
  congrArg (Env.random Oracle.dist).Pr (Eq.symm ((bm ..).trans rfl))
omit g s t in
include blind fit in
theorem tied_eq (seeds) (A : Lister F T N) :
    forgeTied seeds F T N C test A = forge F T N C test (reseeded seeds F T N A) := by
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> infer_instance
  have tied (seeds test) (A : Lister F T N) : forgeTied seeds F T N C test A = (lazy Oracle.dist (sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= fun s =>
      onSeeds C test ρ s A) (fun _ => none) True).toReal := congrArg (fun p : PMF Prop => (p True).toReal) (Out.law_random ..)
  rw [← uniform, tied, tied]
  refine congrArg ENNReal.toReal ?_
  have later (ρ t) : lazy Oracle.dist (onSeeds C test ρ t (reseeded seeds F T N A)) (fun _ => none) True =
      lazy Oracle.dist (sample (seeds ρ) >>= fun s => onSeeds C test ρ t (shown s A)) (fun _ => none) True := by
    suffices e : ∀ g, fixed g (onSeeds C test ρ t (reseeded seeds F T N A)) = fixed g (sample (seeds ρ) >>= fun s => onSeeds C test ρ t (shown s A)) from
      le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
    intro g
    refine Eq.trans ?_ (show (seeds ρ).bind (fun s => fixed g (onSeeds C test ρ t (shown s A))) = _ from rfl)
    iterate 9 refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => ?_)) (PMF.bind_comm ..)
    rfl
  have draw {β : Type} (μ : PMF β) (f : β → Prog Oracle Oracle.Ans Prop) : lazy Oracle.dist (sample μ >>= f) (fun _ => none) True =
    ∑' b, μ b * lazy Oracle.dist (f b) (fun _ => none) True := PMF.bind_apply ..
  simp only [draw, later]
  refine tsum_congr fun ρ => congrArg _ ?_
  simp only [fun s t => (seeds_eq blind s C t fit ρ A).symm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Graupel.IdealKeygen.Strong.Tied
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold
theorem reseeds : Reseeds := fun E F T N C seeds A blind => by
  have fit := (IdealKeygen.reseeds E F T N C seeds (fun y => (fun a => ⟨a.1, a.2.1, ⟨[], 0, fun _ => false⟩⟩) <$> A y) blind).2.1
  have keep (c : Call F T N → Bool) (n) (same : ∀ s t x b, Law.Calls c (exchange F T N s t x b) (1 * (c x).toNat))
      (h : ∀ x, Law.Calls c (A x) n) (x) : Law.Calls c (reseeded seeds F T N A x) n := fun s _ => Law.calls_map.2 (by
    have serve {α : Type} (p : Prog (Call F T N) (Reply F T N) α) :
        ∀ n b, Law.Calls c p n → Law.Calls c (p.serve (exchange F T N s x.1) b) n := by
      induction p with
      | ret a => exact fun _ _ _ => trivial
      | draw q k ih => exact fun n b u y m => ih y n b (u y m)
      | ask y k ih =>
        intro n b u
        have := calls_add (same s x.1 y b) fun r => ih r.1 _ r.2 (u.2 r.1)
        rwa [one_mul, Nat.add_sub_cancel' u.1] at this
    exact serve _ _ _ (h _))
  have leaves (s t) {P : Many → Prop} (p : Prog (Call F T N) (Reply F T N) Many) :
      ∀ b, Leaves P p → Leaves P (Prod.fst <$> p.serve (exchange F T N s t) b) := by
    induction p with
    | ret a => exact fun _ => id
    | draw q k ih => exact fun b u y => ih y b (u y)
    | ask y k ih => exact fun b u => (Tamper.mb ..).symm ▸ leaves_bind (leaves_true (exchange F T N s t y b)) fun r _ => ih r.1 r.2 (u r.1)
  refine ⟨fun test m => ?_, fun test => Tied.uniform C test A, fun n => ⟨keep _ n fun s t x b => ?_, keep _ n fun s t x b => ?_,
    fun h x s => leaves s x.1 _ _ (h _)⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [Tied.tied_eq blind C fit seeds A, Tied.tied_eq blind C (fun _ _ _ => rfl) seeds A]
  all_goals rcases x with ((z | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.IdealKeygen.Strong
