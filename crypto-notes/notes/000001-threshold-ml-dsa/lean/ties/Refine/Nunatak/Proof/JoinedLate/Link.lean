import Refine.Nunatak.Statement.JoinedLateLink
import Refine.Nunatak.Proof.JoinedLate.Merge
import Refine.Nunatak.Proof.JoinedBound.Late
/-! # The forged MAC of signing, by instances -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound.Instances
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 Field₂)
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open _root_.Nunatak.Whole (BothProg BatchCall BatchReply corrupt played playedWith keyLaw beside serve_played shut_serve shut_self
  aside_map false_below calls_shut)
open _root_.Nunatak.Whole.Bound (Kept pairs)
open _root_.Nunatak.Whole.Late (onPair_rest onPair_generates firsts opening)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (Books)
open Refine.Nunatak.Code (Output macWins macGame)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {B : Keygen.Hashes} (D : Whole.Outside) (c : Party) (keys : Identity) (F : Prf B) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (k : ℕ) {α : Type}
/-- A call on the runs through the relay, the model's guards and the front for pair k. -/
abbrev layered (j j' : ℕ) (m : Run B) (N : List Keygen.Game.Note) (t : Kept field (kem B) padLen padLength) :=
  (((relay c (named c j) m N).via ((Pairs B c).guard (· = j'))).serve (lateFront c keys F g k) t).via ((Runs B).guard (· = 0))
abbrev movesAt (key : Key) (j j' : ℕ) : (m : Run B ⊕ Whole.Move) → Held3 B →
    Prog Whole.Move Whole.Move.Reply (Two Run.Reply Whole.Move.Reply m × Held3 B)
  | .inl m, u => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> (layered c keys F g k j j' m u.1 u.2.1).serve
      (played c F expandA (X := Runs B) (frontAt F c g 0) key) u.2.2
  | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m
/-- The three layers below the second stage. -/
def lowered (key : Key) (j' : ℕ) (p : Batches B c α) (t : Kept field (kem B) padLen padLength) (s : Played B) :
    Asks ((α × Kept field (kem B) padLen padLength) × Played B) :=
  (shut 0 ((closed j' p).serve (beside (lateFront c keys F g k)) t)).serve (asAsks F c g 0 key) s
theorem lowered_bind {β : Type} (key j') (p : Batches B c α) (f : α → Batches B c β) (t s) : lowered c keys F g k key j' (p >>= f) t s =
    lowered c keys F g k key j' p t s >>= fun r => lowered c keys F g k key j' (f r.1.1) r.1.2 r.2 := by
  unfold lowered closed
  rw [via_bind, serve_seq, shut_bind, serve_seq]
theorem lowered_map {β : Type} (key j') (f : α → β) (p : Batches B c α) (t s) : lowered c keys F g k key j' (f <$> p) t s =
    (fun r => ((f r.1.1, r.1.2), r.2)) <$> lowered c keys F g k key j' p t s := by
  unfold lowered closed
  rw [via_map, serve_map, shut_map, serve_map]
theorem lowered_left (key j') (q : Above B α) (t st u) :
    lowered c keys F g k key j' (q.via fun y => call (R := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))) (.inl y))
      t (st, u) = (fun r => (r.1.1, r.1.2, r.2)) <$> _root_.Nunatak.Whole.shut (((((q.via ((Pairs B c).guard (· = j'))).serve
        (lateFront c keys F g k) t).via ((Runs B).guard (· = 0))).serve (frontAt F c g 0) st).serve (playedWith c F expandA key 0) u) := by
  unfold lowered
  rw [closed_inl (X := Pairs B c), Nunatak.Whole.beside_inl]
  erw [shut_left]
  rw [serve_via]
  simp only [serve_call]
  exact (serve_played c F expandA (X := Runs B) (frontAt F c g 0) key _ st u).trans (Nunatak.Whole.shut_map ..)
theorem lowered_right (key j') (q : Asks α) (t s) :
    lowered c keys F g k key j' (q.via fun y => call (R := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))) (.inr y))
      t s = (fun a => ((a, t), s)) <$> q := by
  unfold lowered
  rw [closed_inr (X := Pairs B c), beside_inr, shut_map]
  erw [shut_right]
  rw [serve_map]
  erw [asks_right]
  exact Functor.map_map ..
/-- Key generation may be played above the relay of batches or below it. -/
theorem swap_lowered (mac key j j') (p : Second B α) (N t s Bk) :
    (fun r => (r.1.1, r.2)) <$> (p.serve (movesAt c keys F g k key j j') (N, t, s)).serve (relayAt c mac key) Bk =
      (fun r => (r.1.1.1, r.1.1.2.2)) <$> lowered c keys F g k key j' (p.serve (relaysAt c mac j key true) (N, Bk)) t s := by
  induction p generalizing N t s Bk with
  | ret => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun x => ih x N t s Bk)
  | ask m f ih =>
    show _ <$> (movesAt c keys F g k key j j' m (N, t, s) >>= _).serve _ _ =
      _ <$> lowered c keys F g k key j' (relaysAt c mac j key true m (N, Bk) >>= _) t s
    rw [lowered_bind, serve_seq, _root_.map_bind, _root_.map_bind]
    rcases m with m | m
    · obtain ⟨st, u⟩ := s
      have a : (movesAt c keys F g k key j j' (.inl m) (N, t, st, u)).serve (relayAt c mac key) Bk =
          (fun r => ((r.1.1.1.1, r.1.1.1.2, r.1.1.2, r.1.2, r.2), Bk)) <$> _root_.Nunatak.Whole.shut
            (((layered c keys F g k j j' m N t).serve (frontAt F c g 0) st).serve (playedWith c F expandA key 0) u) := by
        rw [serve_map, serve_played, shut_serve, Nunatak.Whole.shut_map, Functor.map_map, Functor.map_map]
      rw [a, lowered_map, lowered_left, Functor.map_map, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _ _ _)
    · have a : (movesAt c keys F g k key j j' (.inr m) (N, t, s)).serve (relayAt c mac key) Bk =
          (fun r => ((r.1, N, t, s), r.2)) <$> relayAt c mac key m Bk := by rw [serve_map, serve_call]
      have b : lowered c keys F g k key j' (relaysAt c mac j key true (.inr m) (N, Bk)) t s =
          (fun r => (((r.1, N, r.2), t), s)) <$> relayAt c mac key m Bk :=
        (lowered_right c keys F g k key j' ((fun r : m.Reply × Books => (r.1, N, r.2)) <$> relayAt c mac key m Bk) t s).trans
          (Functor.map_map ..)
      rw [a, b, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _ _ _)
theorem movesAt_calls {o : Whole.Move → Bool} {p : Second B α} {n key j j' u} (hp : p.Calls (Sum.elim (fun _ => false) o) n) :
    (p.serve (movesAt c keys F g k key j j') u).Calls o n := by
  rw [← one_mul n]
  refine hp.serve (fun x ⟨N, t, st, u⟩ => ?_) _
  rcases x with m | m
  · refine Prog.Calls.map ?_
    rw [serve_played]
    exact calls_shut ..
  · rw [one_mul]; exact (Prog.Calls.call (o := o) m).map
theorem movesAt_deliver {p : Second B α} {T key j j' u} (hp : Carries p T) :
    Whole.Delivers (p.serve (movesAt c keys F g k key j j') u) T := by
  induction p generalizing T u with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (hp b)
  | ask m f ih =>
    rcases m with m | m
    · obtain ⟨N, t, st, u⟩ := u
      show Whole.Delivers (movesAt c keys F g k key j j' (.inl m) (N, t, st, u) >>= _) T
      rw [bind_map_left, serve_played]
      exact delivers_shut _ fun r => ih _ (hp _)
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
variable (A : Adversary B) (j : ℕ)
abbrev lower := Late.under c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys)) k H
  (toBound c D.O.mac A) (both D c A)
theorem rest_some (key i k' x t o s) (z : ∀ i ≠ c, (Nunatak.Engine.Keygen.idealShare c (s.2.1.2 0) i).isSome) :
    (onInstance D c keys F g j A).rest (some ⟨k, key, ((i, (k', x), t), o), s⟩) =
      (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.2.1 key true).serve (movesAt c keys F g k key x.1 k') (x.2.2, t, s) := if_pos z
theorem ending_below (v : (Rho × Mat) × Pair) (x u T) : letI := EarlyRule.specified
    (Late.ending c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys)) k H
      (toBound c D.O.mac A) v e e' D.Fw (crateCode h) (·.2.2.notes.forged = true) (both D c A) (k, x) u T).Below
    (Whole.secondRaw D h (onInstance D c keys F g j A) e e' c v.1 v.2 (((u.2.2.2 0).named.map Prod.fst).getD 0) (_root_.Nunatak.Whole.keysAt c (u.2.2, T))
      (some ⟨k, (v.1, image v.1.2 v.2), ((0, (k, x), u.1), []), u.2.1, u.2.2, T⟩)) := by
  letI := EarlyRule.specified
  obtain ⟨a, s⟩ := v
  obtain ⟨t, st, ks⟩ := u
  unfold Late.ending
  split
  swap
  · exact false_below _
  rename_i z
  have r := rest_some D c keys F g k A j (a, image a.2 s) 0 k x t [] (st, ks, T) z
  have w := swap_lowered c keys F g k D.O.mac (a, image a.2 s) x.1 k (A.rest x.2.1 (a, image a.2 s) true) x.2.2 t (st, ks, T) Whole.noBooks
  refine Prog.Below.trans (.of_same (.of_eq (p' := secondAt c e e' D.Fw H expandA (crateCode h)
    (fun r : Output × Books => r.2.notes.forged = true) a s
    (Nunatak.Engine.Keygen.idealPieces c s (((ks.2 0).named.map Prod.fst).getD 0)) (_root_.Nunatak.Whole.keysAt c (ks, T))
      (((onInstance D c keys F g j A).rest (some ⟨k, (a, image a.2 s), ((0, (k, x), t), []), st, ks, T⟩)).serve
        (relayAt c D.O.mac (a, image a.2 s)) Whole.noBooks)) ?_)) ?_
  · rw [r, serve_map]
    erw [playedTwo_eq]
    refine second_swap D c e e' h (w.trans ?_) _ _ _ _ _
    unfold Late.under lowered both
    rw [shut_map, serve_map, Functor.map_map, second_relaysAt]
  · unfold secondAt Whole.secondRaw
    rw [aside_map, aside_map]
    exact Prog.Below.map _ fun r y => .inl (.inr y.1)
theorem guessed_le (P : Finset ℕ) (hP : ∀ k ∈ P, k.unpair.1 = j) : letI := EarlyRule.specified
    ∑ k ∈ P, Env.closed.Pr (sample (keyLaw expandA) >>= guessed (X := Runs B) c e e' D.Fw H expandA (crateCode h)
      (·.2.2.notes.forged = true) (latePair D c keys F g k A) (lower D c keys F g k A) F (frontAt F c g 0) 0 ([], [])) ≤
    world.Pr (Whole.rawRun D (corrupt c) h (onInstance D c keys F g j A) e e') := by
  letI := EarlyRule.specified
  refine (Late.merged c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys)) H
    (toBound c D.O.mac A) e e' D.Fw (crateCode h) (·.2.2.notes.forged = true) (both D c A) (fun _ _ => .pure _ 1) j P hP
    (fun v y => match y.1.2 with
      | .inl _ => Whole.secondRaw D h (onInstance D c keys F g j A) e e' c v.1 v.2 0 0 none
      | .inr (k, u) => Whole.secondRaw D h (onInstance D c keys F g j A) e e' c v.1 v.2 ((((u.2.2.2 0).named).map Prod.fst).getD 0)
          (_root_.Nunatak.Whole.keysAt c (u.2.2, y.2)) (if y.1.1.1.1 = k then
            some ⟨k, (v.1, image v.1.2 v.2), ((0, y.1.1.1, u.1), []), u.2.1, u.2.2, y.2⟩ else none)) fun v x o k u T => ?_).trans ?_
  · exact (ending_below D c keys F e e' h g k A j v x u T).trans (.of_same (.of_eq (congrArg _ (if_pos rfl).symm)))
  rw [Whole.rawRun_eq]
  refine Prog.Below.pr ((Prog.Below.of_same (Prog.Same.sample_bind _ _ _)).trans ?_) Env.closed
  refine Prog.Below.right (sample (unif Rho)) fun ρ => (Prog.Below.of_same (Prog.Same.sample_map _ _ _)).trans ?_
  refine Prog.Below.right _ fun s => .of_same (.of_eq ?_)
  refine Eq.symm ((congrArg (· >>= _) (Late.atRun_first c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
    (byFunction (Keygen.Bound.digest B keys)) H (toBound c D.O.mac A) ((ρ, expandA ρ), s) j)).trans
    ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext ?_))))
  rintro ⟨⟨r, _ | ⟨k, t, st, ks⟩⟩, T⟩ <;> rfl
theorem makes_at {n₀ n d r m b o} (M : A.Makes n₀ n d r m b o) : (onInstance D c keys F g j A).Makes m b o := by
  rintro (_ | ⟨k, key, ⟨⟨i, ⟨k', x⟩, t⟩, opened⟩, s⟩)
  · exact ⟨trivial, trivial, trivial⟩
  have u := M.batches x.2.1 key true
  simp only [onInstance]
  split
  · exact ⟨(movesAt_calls c keys F g k (j' := k') u.1).map, (movesAt_calls c keys F g k (j' := k') u.2.1).map,
      (movesAt_calls c keys F g k (j' := k') u.2.2).map⟩
  · exact ⟨trivial, trivial, trivial⟩
theorem quiet_at (y) : Leaves (fun o : Output => (Code.sigOf (bytes o.sig.val)).ct = []) ((onInstance D c keys F g j A).rest y) := by
  have e : (Code.sigOf (bytes (Slice.new U8).val)).ct = [] := by
    have ct (σ) : (Code.sigOf σ).ct = Fips204.part σ 0 (Fips204.ml65.lambda / 4) := congrArg Prod.fst (Fips204.sigDecode_form _ σ)
    exact ct _
  rcases y with _ | ⟨k, key, ⟨⟨i, ⟨k', x⟩, t⟩, opened⟩, s⟩
  · exact e
  simp only [onInstance]
  split
  · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => e)
  · exact e
theorem delivers_at {T} (t : ∀ x key, Carries (A.rest x key true) T) (y) : Whole.Delivers ((onInstance D c keys F g j A).rest y) T := by
  rcases y with _ | ⟨k, key, ⟨⟨i, ⟨k', x⟩, u⟩, opened⟩, s⟩
  · trivial
  simp only [onInstance]
  split
  · exact delivers_map (movesAt_deliver c keys F g k (j' := k') (t x.2.1 key))
  · trivial
omit j in
theorem forgedLate_eq : letI := EarlyRule.specified
    forgedLate D c keys F e e' h g k A = spotRun c (Keygen.Game.code g) (padName B) (linkMac B) F expandA e e' D.Fw H (crateCode h)
      (·.2.2.notes.forged = true) (latePair D c keys F g k A) (lower D c keys F g k A) 0 := by
  unfold forgedLate spotRun lower Late.under
  dsimp only
  congr 4
  funext y key
  congr 2
  funext x s
  rcases x <;> rfl
omit j in
/-- The stages of the forger for a pair make the calls that it makes. -/
theorem stages_at {o t} (a : (latePair D c keys F g k A).KeyCalls o t) :
    Stages expandA H (latePair D c keys F g k A) (lower D c keys F g k A) o t := fun key => by
  refine Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) ?_
  rw [_root_.map_bind]
  refine Eq.mp (congrArg (fun p => Prog.Calls _ (_ >>= p) t) (funext fun b => ?_)) (a key true)
  refine (onPair_rest c _ _ _ F expandA _ k (toBound c D.O.mac A) b.2 key true).trans ?_
  have two : (toBound c D.O.mac A).two b.2.1.1 b.2.1.2 key true = (fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) <$>
      closed b.2.1.1 (both D c A b.2.1.2 key) := by
    unfold Nunatak.Whole.Forger.two closed
    rw [← via_map]
    exact congrArg₂ Prog.via (funext fun y => by cases y <;> rfl) rfl
  rw [two, serve_map, Functor.map_map]
  unfold lower Late.under
  erw [Functor.map_map]
theorem linkedLate : LinkedLate := by
  intro h g B D F e e' c keys J A n₀ n d r m b o ks M loss
  letI := EarlyRule.specified
  obtain ⟨n₁, n₂, -⟩ := counted B c D.O.mac A n₀ n d r m b o M
  have starts : (Pairs.marked c expandA e e' D.Fw H (crateCode h) (·.2.2.notes.forged = true) (toBound c D.O.mac A) (both D c A)).Calls
      Nunatak.Engine.Keygen.Bind.isStart n :=
    (Pairs.marked_calls c expandA e e' D.Fw H (crateCode h) _ _ _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun key =>
      Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val)))
        (by rw [_root_.map_bind]; exact n₁.2 key true)).of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)
  have first : model c keys F g (Counts c J) (forged D c e e' h A) ≤ ∑ k ∈ pairs J n₀, loss (forgedLate D c keys F e e' h g k A) +
      ∑ j ∈ firsts J n₀, (Nunatak.Whole.engineLoss gfField (Whole.budget m b o) (2 * b) o +
        macWins D.O.mac (Whole.forger D (corrupt c) h (onInstance D c keys F g j A))) + binding c keys F g n (forged D c e e' h A) := by
    let I (k : ℕ) := Env.closed.Pr (sample (keyLaw expandA) >>= guessed (X := Runs B) c e e' D.Fw H expandA (crateCode h)
      (·.2.2.notes.forged = true) (latePair D c keys F g k A) (lower D c keys F g k A) F (frontAt F c g 0) 0 ([], []))
    refine (Late.marked_late c (Keygen.Game.code g) (padName B) (linkMac B) F expandA _ e e' D.Fw H (crateCode h) _ _ _ J
      (n₁.1.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)) starts).trans
      (add_le_add ((Finset.sum_le_sum (g := fun k => loss (forgedLate D c keys F e e' h g k A) + I k) fun k _ => ?_).trans ?_)
        (add_le_add_left (collides_le c F g ks _) _))
    · obtain ⟨a₁, a₂⟩ := onPair_generates c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
        (byFunction (Keygen.Bound.digest B keys)) k (toBound c D.O.mac A) (fun _ _ => .pure _ 1) n₂
      have one := Pairs.spot_single c (Keygen.Game.code g) (padName B) (linkMac B) F expandA e e' D.Fw H (crateCode h)
        (·.2.2.notes.forged = true) (Nunatak.Engine.Keygen.Wire.realizes_of Nunatak.Engine.Keygen.simulation)
        Keygen.Game.field_large (latePair D c keys F g k A) (lower D c keys F g k A) 0
        (stages_at D c keys F g k A (Nunatak.Whole.Bytes.recount a₁ (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
        (stages_at D c keys F g k A (Nunatak.Whole.Bytes.recount a₂ (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
      rw [← forgedLate_eq D c keys F e e' h g k A] at one
      exact one
    · rw [Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to (f := I) (t := firsts J n₀) (g := fun k => k.unpair.1)
        fun k hk => Finset.mem_image_of_mem _ hk]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => (guessed_le D c keys F e e' h g A j _
        fun k hk => (Finset.mem_filter.1 hk).2).trans
        (Whole.raw_le D (corrupt c) h _ e e' (quiet_at D c keys F g A j) (makes_at D c keys F g A j M)))
  refine ⟨first, fun T t => ⟨first.trans (add_le_add_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)) _), fun j =>
    (Whole.forged h D (corrupt c) _ (onInstance D c keys F g j A)).2.2 b T fun x =>
      ⟨(makes_at D c keys F g A j M x).2.1, delivers_at D c keys F g A j t x⟩⟩⟩
  have z := Code.guessed D.O.mac (Whole.forger D (corrupt c) h (onInstance D c keys F g j A)) T
  have w : world.Pr ((T < ·.tests) <$> macGame D.O.mac (Whole.forger D (corrupt c) h (onInstance D c keys F g j A))) ≤ 0 := by
    rw [← (Whole.forged h D (corrupt c) _ (onInstance D c keys F g j A)).2.2 b T fun x =>
      ⟨(makes_at D c keys F g A j M x).2.1, delivers_at D c keys F g A j t x⟩]
    exact Env.pr_mono_map _ _ fun _ _ x => .inr x
  linarith
theorem secureInstances : SecureInstances := by
  intro W h g B C D e e' c keys J A n₀ n d r m b o P T K ks short makes t hP
  letI := EarlyRule.specified
  have x := secureLate W h g B C D e e' c keys J A n₀ n d r m b o P K ks short makes hP
  have y := ((linkedLate h g B D (kmacJoint B) e e' c keys J A n₀ n d r m b o ks makes).2 T t).1
  have one (k) : terms (kmacJoint B) c g (d + 2) (r + 301 * d) (forgedLate D c keys (kmacJoint B) e e' h g k A) ≤
      oneKey c g d r (forgedLate D c keys (kmacJoint B) e e' h g k A) :=
    Nunatak.Whole.Bytes.Kmac.loss_le coefficients (Keygen.Game.code g) (padName B) (linkMac B) c expandA kmac _ _
      (Prog.Calls.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
        ((Nunatak.Whole.Bytes.others_starts c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) expandA 0 _ []).mono
          (by simp)).map)
  replace y := y.trans (add_le_add (add_le_add (Finset.sum_le_sum fun k _ => one k) le_rfl) le_rfl)
  exact ⟨x.1.trans (add_le_add le_rfl y), x.2.trans (add_le_add le_rfl y)⟩

end Refine.Nunatak.Joined.Bound.Instances
