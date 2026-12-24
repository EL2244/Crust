import Graupel.Moves.Witness.Base
/-! # The game across resharing, for a program that makes its choice and its change in a row -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all sure_skip sure_pure)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Reshare.AfterKeygen (dealing machines title)
open Graupel.Reshare.Control (Rings shares)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type} {g : (z : Query kem.CT) → z.Ans}
attribute [local irreducible] rings Tamper.Short

theorem serve_moves {σ : Type} {ans : (x : Call F S) → Play F → Prog (Query kem.CT) Query.Ans (Replies F S x × Play F)}
    {h : (x : Move (scheme F)) → σ → Prog (Query kem.CT) Query.Ans (x.Reply × σ)} (φ : σ → Play F)
    (e : ∀ x s, ans (.inl (.inl x)) (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Player F α) :
    ∀ s, (moves F S p).serve ans (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    intro s
    refine (congrArg (· >>= _) (e x s)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    exact bind_congr fun r => ih _ _
/-- The state after the falls of the list. -/
def fell : List (Seat L) → Conf F → Conf F
  | [], w => w
  | s :: l, w => fell l (if w.log.Corrupt s then w else { w with log := w.log.add (.corrupt s) })
theorem takes_early (l : List (Seat L)) (z) (w : Conf F) : ∃ z', (takes F l z).serve (early F) w = pure (z', fell l w) := by
  induction l generalizing z w with
  | nil => exact ⟨z, rfl⟩
  | cons s l ih =>
    show ∃ z', (_ <$> (model F).answer (.corrupt s) w >>= _) = _
    rw [answer_fall, fell]
    split_ifs <;> exact ih ..
theorem fell_facts (l : List (Seat L)) (w : Conf F) : (fell l w).state = w.state ∧ (fell l w).shared = w.shared ∧
    (fell l w).log.pub = w.log.pub ∧ count (fell l w).log = count w.log ∧ (∀ s, (fell l w).log.Corrupt s ↔ w.log.Corrupt s ∨ s ∈ l) ∧
    ∀ i run c, (fell l w).log.Started i run c → w.log.Started i run c := by
  induction l generalizing w with
  | nil => simp [fell]
  | cons s l ih =>
    rw [fell]
    split_ifs with c
    · obtain ⟨a, b, d, e, f, u⟩ := ih w
      exact ⟨a, b, d, e, fun i => (f i).trans ⟨.imp_right (.tail _), fun m => m.elim .inl fun m =>
        (List.mem_cons.1 m).elim (fun e => .inl (e ▸ c)) .inr⟩, u⟩
    · obtain ⟨a, b, d, e, f, u⟩ := ih { w with log := w.log.add (.corrupt s) }
      exact ⟨a, b, d, e, fun i => by rw [f, corrupt_fall, List.mem_cons, or_assoc, or_left_comm], fun i r c m => started_fall.1 (u i r c m)⟩
variable (F) in
abbrev Books := Conf F × List (Release.Entry L) × List Digest
variable (test : Test E)
/-- The answers after the change, with both records. -/
def noting (κ : Keys) (x : Move (scheme F)) (w : Books F) : Prog (Query kem.CT) Query.Ans (x.Reply × Books F) :=
  let core (i : Seat L) : Core E L := (w.1.state i).1.1
  (fun r => (r.1, r.2, entries F test κ core x r.1 ++ w.2.1, handles F core x r.1 ++ w.2.2)) <$> (model F).answer x w.1
variable (F) in
/-- The record of handles holds values of the hash on handles alone. -/
def Formed (f : List Digest) : Prop := ∀ y ∈ f, ∃ v l, y = F.hash (.inr (.handle v l))
theorem sure_noting {κ P} {q : Player F α} : ∀ {w l f}, Plays g q w P → Formed F f →
    Sure g (q.serve (noting test κ) (w, l, f)) fun r => P (r.1, r.2.1) ∧ Formed F r.2.2.2 := by
  induction q with
  | ret a => exact .intro
  | draw q k ih => exact fun h u b m => ih b (h b m) u
  | ask x k ih =>
    refine fun h u => sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun r v => ih _ v fun y m => (List.mem_append.1 m).elim (fun m => ?_) (u y)))
    unfold handles at m
    split at m
    swap; · cases m
    split at m
    exacts [⟨_, _, List.mem_singleton.1 m⟩, nomatch m]
variable (F) in
/-- The first state of the game. -/
def opening (k : Rings L kem) (κ : Keys) (x : Party → RQ) : Conf F := ⟨⟨(κ.table, k.1), []⟩, first F k κ.table 0 x, k.1, ∅⟩
variable (C : Finset (Seat L)) (c : S.Choice) (d : Change) (p : Given L kem → Player F α)
theorem serve_around (y : Given L kem) (κ x w) : (around F S C c d p y).serve (answer F S test x) ⟨false, false, κ, none, w, [], []⟩ =
    sample (S.draw c κ) >>= fun z => (fun r => (r.1, ⟨true, true, d.moved (withParts κ z), d.handle, r.2.1, r.2.2.1, r.2.2.2⟩)) <$>
      (p (d.table (fill z.1 y.1), y.2)).serve (noting test (d.moved (withParts κ z)))
        (changed F d (withParts κ z).table x (fell C.toList w), [], []) := by
  refine (serve_seq ..).trans ?_
  obtain ⟨_, e⟩ := takes_early C.toList (fun _ => none) w
  rw [serve_moves (fun w => ⟨false, false, κ, none, w, [], []⟩) (h := early F) (fun _ _ => rfl), e]
  exact congrArg (Prog.draw _) (funext fun z => serve_moves (fun s => ⟨true, true, d.moved (withParts κ z), d.handle, s.1, s.2.1, s.2.2⟩)
    (h := noting test _) (fun _ _ => Eq.symm (mm ..)) _ (_, [], []))
/-- The state at the change, where κ holds the keys after the choice. -/
structure Changed (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) (w : Conf F) : Prop where
  stand : Stand ((d.moved κ).table, k.1) C C 0 (fun _ _ _ => False) w fun _ => none
  state : w.state = first F (k.1, fun s => picked (· ∈ C) d.keys s (k.2 s)) (d.moved κ).table
    (F.hash (title d.handle (d.moved κ).table)) (shares κ a + d.shares)
  open' : w.shared.2 = ∅
theorem changed_fell (k : Rings L kem) (κ : Keys) (z a) :
    Changed C d k (withParts κ z) a (changed F d (withParts κ z).table (shares κ a) (fell C.toList (opening F k κ (shares κ a)))) := by
  obtain ⟨a, b, u, n, f, st⟩ := fell_facts C.toList (opening F k κ (shares κ a))
  have f (s) := (f s).trans ((or_iff_right List.not_mem_nil).trans mem_toList)
  refine ⟨⟨congrArg (_, ·.2) u, n.le, f, fun i r c m => ?_, congrArg (·.1) b, fun s m => iff_of_false nofun m⟩, ?_, congrArg (·.2) b⟩
  · obtain ⟨_, _, m⟩ := st i r c m; cases m
  · unfold changed
    rw [a, u, show (fell C.toList _).log.Corrupt = (· ∈ C) from funext fun s => propext (f s)]; rfl
variable (F S) in
/-- The run of A, and then win on the dealer's public key, the output and the last state. -/
def game (A : Given L kem → Prog (Call F S) (Replies F S) α) (win : PK → α → Play F → Prog (Query kem.CT) Query.Ans β) :
    Prog (Query kem.CT) Query.Ans β := do
  let k ← closed (rings L kem); let (κ, x) ← (dealing L).via fun z => call (R := Query.Ans) (.inl (.inl z))
  let r ← (A (fill 0 κ.table, k.1)).serve (answer F S test x) ⟨false, false, κ, none, opening F k κ x, [], []⟩
  win κ.table.pk r.1 r.2
theorem played_game (A : Given L kem → Prog (Call F S) (Replies F S) α) (f : α × Play F → Prog (Query kem.CT) Query.Ans β) :
    played F S test A >>= f = game F S test A fun _ a s => f (a, s) :=
  (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => LawfulMonad.bind_assoc ..)
/-- If the keys decide the result, the chance is that of the keys. -/
theorem around_books (win : PK → α → Play F → Prog (Query kem.CT) Query.Ans Prop) (Q : Prop) {M : Rings L kem → Prop}
    (rings' : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (lose : ∀ g pk a s, ¬ Short s.κ → Sure g (win pk a s) Not)
    (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w →
      Sure g ((p ((d.moved κ).table, k.1)).serve (noting test (d.moved κ)) (w, [], [])) fun u =>
        Sure g (win κ.table.pk u.1 ⟨true, true, d.moved κ, d.handle, u.2.1, u.2.2.1, u.2.2.2⟩) (· ↔ Q)) :
    (Env.random Query.law).Pr (game F S test (around F S C c d p) win) = if Q then passes S c d else 0 := by
  let deal : Prog (Query kem.CT) Query.Ans Keys := keyGen.via fun z => call (R := Query.Ans) (.inl (.inl z))
  let prep : Prog (Query kem.CT) Query.Ans ((Rings L kem × (Fin (L.t 0 - 1) → RQ) × Keys) × Keys) := closed (rings L kem) >>= fun k =>
    deal >>= fun κ => sample (unif _) >>= fun a => (fun z => ((k, a, κ), withParts κ z)) <$> sample (S.draw c κ)
  have skip {γ δ : Type} (p : Closed γ) (q : Prog (Query kem.CT) Query.Ans δ) (t) :
      lazy Query.law (closed p >>= fun _ => q) t = lazy Query.law q t := by
    induction p with
    | ret => rfl
    | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
    | ask e => exact e.elim
  have e : lazy Query.law deal (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
    (fun z => .inl (.inl z)) (fun _ v => v) keyGen (fun _ _ e => Sum.inl.inj (Sum.inl.inj e)) fun _ => PMF.map_id _
  have law : ((Env.random Query.law).law prep).map (·.2) = keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Graupel.Out.law_random, ← lazy_map]
    simp only [prep, mb, mm]
    rw [skip, lazy_bind, ← e, lazy_eq_map deal, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.bind_const, comp_def]
    exact congrArg _ (PMF.bind_pure _)
  refine Eq.trans (congrArg _ ?_) ((Tamper.Control.pr_first Query.law prep (fun ((k, a, κ₀), κ) => (p ((d.moved κ).table, k.1)).serve
      (noting test (d.moved κ)) (changed F d κ.table (shares κ₀ a) (fell C.toList (opening F k κ₀ (shares κ₀ a))), [], []) >>= fun u =>
        win κ.table.pk u.1 ⟨true, true, d.moved κ, d.handle, u.2.1, u.2.2.1, u.2.2.2⟩) (fun y => Short (d.moved y.2) ∧ Q) fun g => ?_).trans ?_)
  · have e : (dealing L).via (fun z => call (R := Query.Ans) (.inl (.inl z))) = deal >>= fun κ => sample (unif _) >>= fun a =>
        (pure (κ, shares κ a) : Prog (Query kem.CT) Query.Ans _) := via_bind ..
    simp only [game, e, prep, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm]
    rfl
  · have rings'' : Sure g (closed (rings L kem)) M := by
      have := Sure.via (g' := g) (r := fun z => call (R := Query.Ans) (.inl z)) (fun _ => rfl) (rings' (oraOf g))
      rwa [closed, via_via, show (fun x : Empty => _) = _ from funext (·.elim)] at this
    have key : Sure g deal Keyed := Sure.via (g := fun z => g (.inl (.inl z))) (fun _ => rfl)
      fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨hs, rfl⟩
    refine rings''.bind fun k m => key.bind fun κ key a _ z _ => ?_
    show Sure g (_ >>= _) (· ↔ Short (d.moved (withParts κ z)) ∧ Q)
    by_cases ok : Short (d.moved (withParts κ z))
    · exact sure_bind.2 ((h g k (withParts κ z) a _ m key ok (changed_fell C d k κ z a)).mono fun u v =>
        v.mono fun _ e => e.trans (and_iff_right ok).symm)
    · exact sure_skip fun _ => (lose g _ _ _ ok).mono fun _ n => iff_of_false n (ok ·.1)
  · rw [passes, ← law, PMF.toOuterMeasure_map_apply]
    split_ifs with u <;> simp [u, Set.preimage]
theorem around_chance (win : PK → α → Play F → Prog (Query kem.CT) Query.Ans Prop) (Q : Prop) {M : Rings L kem → Prop}
    (rings' : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (lose : ∀ g pk a s, ¬ Short s.κ → Sure g (win pk a s) Not)
    (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w → Plays g (p ((d.moved κ).table, k.1)) w fun u =>
      ∀ l f, Formed F f → Sure g (win κ.table.pk u.1 ⟨true, true, d.moved κ, d.handle, u.2, l, f⟩) (· ↔ Q)) :
    (Env.random Query.law).Pr (game F S test (around F S C c d p) win) = if Q then passes S c d else 0 :=
  around_books test C c d p win Q rings' lose fun g k κ a w m key ok at' =>
    (sure_noting test (h g k κ a w m key ok at') fun _ m => absurd m List.not_mem_nil).mono fun _ v => v.1 _ _ v.2
/-- The verdict on the signature, on fixed answers. -/
def Verdict (g : (z : Query kem.CT) → z.Ans) (pk : PK) (f : Bytes × Sig) (P : Prop → Prop) : Prop :=
  Sure g (accepts (fun x => call (R := Query.Ans) (.inl (.inl (Oracle.H x)))) 55 pk f.1 f.2) P
theorem Verdict.mono {pk f P P'} (h : Verdict g pk f P) (l : ∀ v, P v → P' v) : Verdict g pk f P' := Sure.mono h l
theorem verdict_all {pk f} {P : Prop → Prop} (l : ∀ v, P v) : Verdict g pk f P := sure_all _ l
variable {M : Rings L kem → Prop} (rings' : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M)
include rings'
theorem ends_sure (P : α → Play F → Prop) (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w →
      Plays g (p ((d.moved κ).table, k.1)) w fun u => ∀ l f, P u.1 ⟨true, true, d.moved κ, d.handle, u.2, l, f⟩) :
    passes S c d = ends F S (around F S C c d p) P :=
  Eq.symm ((congrArg _ (played_game ..)).trans ((around_chance _ C c d p (fun _ a s => pure (s.changed ∧ Short s.κ ∧ P a s)) True rings'
    (fun _ _ _ _ n u => n u.2.1) fun g k κ a w m key ok at' => (h g k κ a w m key ok at').mono fun _ u l f _ =>
      iff_true_intro ⟨rfl, ok, u l f⟩).trans (if_pos trivial)))
variable (p : Given L kem → Player F (Bytes × Sig)) (miss : Misses F d) (Q : Prop)
include miss
theorem chance_sure (new) (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w → Plays g (p ((d.moved κ).table, k.1)) w
      fun u => ∀ l, Verdict g κ.table.pk u.1 fun v => Fit u.2.log ∧ v ∧ new l u.2.log u.1.1 ↔ Q) :
    chance F S test new (around F S C c d p) = if Q then passes S c d else 0 :=
  around_chance test C c d p (fun pk a s => (fun valid => s.changed ∧ Short s.κ ∧ (∀ h ∈ s.handle, h ∉ s.formed) ∧ Fit s.g.log ∧ valid ∧
    new s.record s.g.log a.1) <$> (scheme F).verify s.g.log.pub pk a.1 a.2) Q rings'
    (fun _ _ _ _ n => sure_map.2 (sure_all _ fun _ u => n u.2.1)) fun g k κ a w m key ok at' => (h g k κ a w m key ok at').mono fun _ u l _ v =>
      sure_map.2 ((u l).mono fun _ e => (and_iff_right rfl).trans ((and_iff_right ok).trans
      ((and_iff_right fun y n i => let ⟨_, _, e⟩ := v y i; miss y n _ _ e.symm).trans e)))
theorem varied_sure (fit new) (h : ∀ g k κ a w, M k → Keyed κ → Short (d.moved κ) → Changed C d k κ a w → Plays g (p ((d.moved κ).table, k.1)) w
      fun u => Verdict g κ.table.pk u.1 fun v => fit u.2.log ∧ v ∧ new u.2.log u.1.1 ↔ Q) :
    varied F S fit new (around F S C c d p) = if Q then passes S c d else 0 :=
  (congrArg _ (played_game ..)).trans (around_chance _ C c d p _ Q rings' (fun _ _ _ _ n => sure_map.2 (sure_all _ fun _ u => n u.2.1))
    fun g k κ a w m key ok at' => (h g k κ a w m key ok at').mono fun _ u _ _ v => sure_map.2 (u.mono fun _ e => (and_iff_right rfl).trans
      ((and_iff_right ok).trans ((and_iff_right fun y n i => let ⟨_, _, e⟩ := v y i; miss y n _ _ e.symm).trans e))))
end Graupel.Reshare.Moves.Control
