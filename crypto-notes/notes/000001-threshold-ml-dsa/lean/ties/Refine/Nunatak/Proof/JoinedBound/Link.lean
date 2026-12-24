import Refine.Nunatak.Statement.JoinedBound
import Refine.Nunatak.Proof.JoinedBound.Clash
import Refine.Nunatak.Proof.JoinedBound.LinkPair
import Refine.Nunatak.Proof.JoinedLink.Top
/-! # The forged MAC of signing after key generation over the design's links -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 Field₂)
open _root_.Nunatak.Engine.Keygen.Bind (byFunction)
open _root_.Nunatak.Whole (BothProg BatchCall BatchReply corrupt played playedWith keyLaw keysAt beside serve_played shut_serve shut_self
  aside_map pairKeys pairKeys_played false_below calls_shut)
open _root_.Nunatak.Whole.Bytes (front_is isDeliver isHash)
open _root_.Nunatak.Whole.Bound (Kept Wins onPair_rest)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (Books)
open Refine.Nunatak.Code (Output macWins macGame)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Layers
variable {F : Field₂} {M : EtaMac} {L : ℕ} {X : _root_.Nunatak.Whole.Runs L} {W : Common.World} {α : Type}
theorem closed_inl (k) (q : Prog X.O X.RO α) : closed (W := W) k (q.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)) =
    (q.via (X.guard (· = k))).via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y) := by
  unfold closed; rw [via_via, via_via]; congr 1; funext x; exact via_call ..
theorem closed_inr (k) (q : Prog (BatchCall F M W) (BatchReply F M W) α) :
    closed (X := X) k (q.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inr y)) =
      q.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inr y) := by
  induction q with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inr x)) (funext ih)
theorem beside_inr {O O' Z σ : Type} {RO : O → Type} {RO' : O' → Type} {RZ : Z → Type} (K : (x : O) → σ → Prog O' RO' (RO x × σ))
    (q : Prog Z RZ α) (s : σ) : (q.via fun y => call (R := Two RO RZ) (.inr y)).serve (beside K) s =
      (·, s) <$> q.via fun y => call (R := Two RO' RZ) (.inr y) := by
  induction q with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inr x)) (funext ih)
end Layers

variable {B : Keygen.Hashes} (D : Whole.Outside) (c : Party) (keys : Identity) (F : Prf B) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (k : ℕ) {α : Type}
abbrev Held3 (B : Keygen.Hashes) := List Keygen.Game.Note × Kept field (kem B) padLen padLength × Played B
/-- A call on the runs through the relay, the model's guards and the front for pair k. -/
abbrev layered (j j' : ℕ) (m : Run B) (N : List Keygen.Game.Note) (t : Kept field (kem B) padLen padLength) :=
  (((relay c (named c j) m N).via ((Pairs B c).guard (· = j'))).serve (front c keys F g k) t).via ((Runs B).guard (· = 0))
abbrev movesAt (key : Key) (j j' : ℕ) : (m : Run B ⊕ Whole.Move) → Held3 B →
    Prog Whole.Move Whole.Move.Reply (Two Run.Reply Whole.Move.Reply m × Held3 B)
  | .inl m, u => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> (layered c keys F g k j j' m u.1 u.2.1).serve
      (played c F expandA (X := Runs B) (frontAt F c g 0) key) u.2.2
  | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m
abbrev relaysAt (mac : Mac) (j : ℕ) (key : Key) (both : Bool) : (m : Run B ⊕ Whole.Move) → List Keygen.Game.Note × Books →
    Batches B c (Two Run.Reply Whole.Move.Reply m × List Keygen.Game.Note × Books)
  | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c (named c j) m s.1).via fun y =>
      call (R := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))) (.inl y)
  | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
      else (·, s) <$> relayAlone c m).via fun y => call (R := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))) (.inr y)
theorem second_relaysAt (mac j) (p : Second B Output) (N key b) :
    second c mac j p N key b = p.serve (relaysAt c mac j key b) (N, Whole.noBooks) := by
  unfold second; dsimp only; congr 1
/-- The three layers below the second stage. -/
def lowered (key : Key) (j' : ℕ) (p : Batches B c α) (t : Kept field (kem B) padLen padLength) (s : Played B) :
    Asks ((α × Kept field (kem B) padLen padLength) × Played B) :=
  (shut 0 ((closed j' p).serve (beside (front c keys F g k)) t)).serve (asAsks F c g 0 key) s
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
        (front c keys F g k) t).via ((Runs B).guard (· = 0))).serve (frontAt F c g 0) st).serve (playedWith c F expandA key 0) u) := by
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
variable (A : Adversary B)
/-- The second stage through the relays, after both instances kept a share. -/
abbrev both (x : (toBound c D.O.mac A).σ) (key : Key) := second c D.O.mac x.1 (A.rest x.2.1 key true) x.2.2 key true
abbrev lower := Pairs.under c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (byFunction (Keygen.Bound.digest B keys)) k H
  (toBound c D.O.mac A) (both D c A)
theorem guessed_le : letI := EarlyRule.specified
    Env.closed.Pr (sample (keyLaw expandA) >>= guessed (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true)
      (atPair D c keys F g k A) (lower D c keys F g k A) F (frontAt F c g 0) 0 ([], [])) ≤
    world.Pr (Whole.rawRun D (corrupt c) h (onWhole D c keys F g k A) e e') := by
  letI := EarlyRule.specified
  rw [Whole.rawRun_eq]
  refine Prog.Below.pr ((Prog.Below.of_same (Prog.Same.sample_bind _ _ _)).trans ?_) Env.closed
  refine Prog.Below.right (sample (unif Rho)) fun ρ => (Prog.Below.of_same (Prog.Same.sample_map _ _ _)).trans ?_
  refine Prog.Below.right _ fun s => ?_
  have e1 : ∀ {β : Type} (f : _ → β) (t : β → Prog Empty (fun _ => Unit) Prop),
      ((do let r ← (atPair D c keys F g k A).one; pure (r, ← pairKeys c 0)).serve
        (played (X := Runs B) c F expandA (frontAt F c g 0) ((ρ, expandA ρ), image (expandA ρ) s))
        (([], []), ([], fun _ => .init), fun _ => none) >>= fun r => pure (f r)) >>= t =
      ((atPair D c keys F g k A).one.serve (frontAt F c g 0) ([], [])).serve
        (playedWith c F expandA ((ρ, expandA ρ), image (expandA ρ) s) 0)
        (([], fun _ => .init), fun _ => none) >>= fun r => t (f ((r.1.1, keysAt c r.2), r.1.2, r.2)) := fun f t => by
    rw [serve_played, shut_self]
    simp only [serve_seq, (front_is c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0).passes.pairKeys, bind_map_left, serve_map,
      pairKeys_played, LawfulMonad.bind_assoc, pure_bind, serve_pure, _root_.map_bind, map_pure]
  refine Prog.Below.trans ?_ (.of_same (.of_eq (e1 _ _).symm))
  refine Prog.Below.right _ fun ⟨⟨⟨⟨j, ⟨k', x⟩, t⟩, opened⟩, st⟩, u⟩ => ?_
  dsimp only
  split
  swap
  · exact false_below _
  rename_i z
  have r : (onWhole D c keys F g k A).rest (((ρ, expandA ρ), image (expandA ρ) s), ((j, (k', x), t), opened), st, u) =
      (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.2.1 ((ρ, expandA ρ), image (expandA ρ) s) true).serve
        (movesAt c keys F g k ((ρ, expandA ρ), image (expandA ρ) s) x.1 k') (x.2.2, t, st, u) := if_pos z
  obtain rfl := z.1
  have w := swap_lowered c keys F g k D.O.mac ((ρ, expandA ρ), image (expandA ρ) s) x.1 k'
    (A.rest x.2.1 ((ρ, expandA ρ), image (expandA ρ) s) true) x.2.2 t (st, u) Whole.noBooks
  refine Prog.Below.trans (.of_same (.of_eq (p' := secondAt c e e' D.Fw H expandA (crateCode h)
    (fun r : Output × Books => r.2.notes.forged = true) (ρ, expandA ρ) s
    (Nunatak.Engine.Keygen.idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u) (((onWhole D c keys F g k A).rest
      (((ρ, expandA ρ), image (expandA ρ) s), ((0, (k', x), t), opened), st, u)).serve
        (relayAt c D.O.mac ((ρ, expandA ρ), image (expandA ρ) s)) Whole.noBooks)) ?_)) ?_
  · rw [r, serve_map]
    erw [playedTwo_eq]
    refine second_swap D c e e' h (w.trans ?_) _ _ _ _ _
    unfold lower Pairs.under lowered both
    rw [shut_map, serve_map, Functor.map_map, second_relaysAt]
  · unfold secondAt Whole.secondRaw
    rw [aside_map, aside_map]
    exact Prog.Below.map _ fun r y => .inl (.inr y.1)
theorem movesAt_calls {o : Whole.Move → Bool} {p : Second B α} {n key j j' u} (hp : p.Calls (Sum.elim (fun _ => false) o) n) :
    (p.serve (movesAt c keys F g k key j j') u).Calls o n := by
  rw [← one_mul n]
  refine hp.serve (fun x ⟨N, t, st, u⟩ => ?_) _
  rcases x with m | m
  · refine Prog.Calls.map ?_
    rw [serve_played]
    exact calls_shut ..
  · rw [one_mul]; exact (Prog.Calls.call (o := o) m).map
theorem makes_at {n₀ n d r m b o} (M : A.Makes n₀ n d r m b o) : (onWhole D c keys F g k A).Makes m b o := by
  rintro ⟨key, ⟨⟨j, ⟨k', x⟩, t⟩, opened⟩, s⟩
  have u := M.batches x.2.1 key true
  simp only [onWhole]
  split
  · exact ⟨(movesAt_calls c keys F g k (j' := k') u.1).map, (movesAt_calls c keys F g k (j' := k') u.2.1).map,
      (movesAt_calls c keys F g k (j' := k') u.2.2).map⟩
  · exact ⟨trivial, trivial, trivial⟩
theorem quiet_at (y) : Leaves (fun o : Output => (Code.sigOf (bytes o.sig.val)).ct = []) ((onWhole D c keys F g k A).rest y) := by
  have e : (Code.sigOf (bytes (Slice.new U8).val)).ct = [] := by
    have ct (σ) : (Code.sigOf σ).ct = Fips204.part σ 0 (Fips204.ml65.lambda / 4) := congrArg Prod.fst (Fips204.sigDecode_form _ σ)
    exact ct _
  obtain ⟨key, ⟨⟨j, ⟨k', x⟩, t⟩, opened⟩, s⟩ := y
  simp only [onWhole]
  split
  · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => e)
  · exact e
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
theorem delivers_at {T} (t : ∀ x key, Carries (A.rest x key true) T) (y) : Whole.Delivers ((onWhole D c keys F g k A).rest y) T := by
  obtain ⟨key, ⟨⟨j, ⟨k', x⟩, u⟩, opened⟩, s⟩ := y
  simp only [onWhole]
  split
  · exact delivers_map (movesAt_deliver c keys F g k (j' := k') (t x.2.1 key))
  · trivial
theorem forgedPair_eq : letI := EarlyRule.specified
    forgedPair D c keys F e e' h g k A = spotRun c (Keygen.Game.code g) (padName B) (linkMac B) F expandA e e' D.Fw H (crateCode h)
      (·.2.2.notes.forged = true) (atPair D c keys F g k A) (lower D c keys F g k A) 0 := by
  unfold forgedPair spotRun lower Pairs.under
  dsimp only
  congr 4
  funext y key
  congr 2
  funext x s
  rcases x <;> rfl
/-- The stages of the forger for a pair make the calls that it makes. -/
theorem stages_at {o t} (a : (atPair D c keys F g k A).KeyCalls o t) :
    Stages expandA H (atPair D c keys F g k A) (lower D c keys F g k A) o t := fun key => by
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
  unfold lower Pairs.under
  erw [Functor.map_map]
theorem linked_of (counted : Counted) : Linked := by
  intro h g B D F e e' c keys J A n₀ n d r m b o ks M loss
  letI := EarlyRule.specified
  obtain ⟨n₁, n₂, -⟩ := counted B c D.O.mac A n₀ n d r m b o M
  have starts : (Pairs.marked c expandA e e' D.Fw H (crateCode h) (·.2.2.notes.forged = true) (toBound c D.O.mac A) (both D c A)).Calls
      Nunatak.Engine.Keygen.Bind.isStart n :=
    (Pairs.marked_calls c expandA e e' D.Fw H (crateCode h) _ _ _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun key =>
      Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val)))
        (by rw [_root_.map_bind]; exact n₁.2 key true)).of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)
  have first : model c keys F g (Counts c J) (forged D c e e' h A) ≤ ∑ k ∈ Nunatak.Whole.Bound.pairs J n₀, (loss (forgedPair D c keys F e e' h g k A) +
      Nunatak.Whole.engineLoss gfField (Whole.budget m b o) (2 * b) o +
      macWins D.O.mac (Whole.forger D (corrupt c) h (onWhole D c keys F g k A))) + binding c keys F g n (forged D c e e' h A) := by
    refine (Pairs.marked_pairs c (Keygen.Game.code g) (padName B) (linkMac B) F expandA _ e e' D.Fw H (crateCode h) _ _ _ J
      (n₁.1.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)) starts).trans
      (add_le_add (Finset.sum_le_sum fun k _ => ?_) (add_le_add_left (collides_le c F g ks _) _))
    obtain ⟨-, a₁, a₂⟩ := (Nunatak.Whole.Bound.counts _ expandA field (kem B) gfField etaMac padLen padLength (Keygen.Game.code g)
      (padName B) (linkMac B) F c (byFunction (Keygen.Bound.digest B keys)) (toBound c D.O.mac A) k fun _ _ => .pure _ 1).1 d r n₂
    have one := Pairs.spot_single c (Keygen.Game.code g) (padName B) (linkMac B) F expandA e e' D.Fw H (crateCode h)
      (·.2.2.notes.forged = true) (Nunatak.Engine.Keygen.Wire.realizes_of Nunatak.Engine.Keygen.simulation)
      Keygen.Game.field_large _ _ 0
      (stages_at D c keys F g k A (Nunatak.Whole.Bytes.recount a₁ (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
      (stages_at D c keys F g k A (Nunatak.Whole.Bytes.recount a₂ (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
    have x := (guessed_le D c keys F e e' h g k A).trans
      (Whole.raw_le D (corrupt c) h _ e e' (quiet_at D c keys F g k A) (makes_at D c keys F g k A M))
    rw [forgedPair_eq]
    exact one.trans ((add_le_add le_rfl x).trans_eq (add_assoc ..).symm)
  refine ⟨first, fun T t => ⟨first.trans (add_le_add_left (Finset.sum_le_sum fun k _ => ?_) _), fun k =>
    (Whole.forged h D (corrupt c) _ (onWhole D c keys F g k A)).2.2 b T fun x =>
      ⟨(makes_at D c keys F g k A M x).2.1, delivers_at D c keys F g k A t x⟩⟩⟩
  have z := Code.guessed D.O.mac (Whole.forger D (corrupt c) h (onWhole D c keys F g k A)) T
  have w : world.Pr ((T < ·.tests) <$> macGame D.O.mac (Whole.forger D (corrupt c) h (onWhole D c keys F g k A))) ≤ 0 := by
    rw [← (Whole.forged h D (corrupt c) _ (onWhole D c keys F g k A)).2.2 b T fun x =>
      ⟨(makes_at D c keys F g k A M x).2.1, delivers_at D c keys F g k A t x⟩]
    exact Env.pr_mono_map _ _ fun _ _ x => .inr x
  linarith

end Refine.Nunatak.Joined.Bound
