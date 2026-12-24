import Refine.Nunatak.Proof.JoinedLink.Wired
import Refine.Nunatak.Proof.JoinedLink.Open
import Refine.Nunatak.Proof.Joined.Tabled
import Refine.Nunatak.Proof.Joined.Count
import Refine.Nunatak.Proof.Keygen.Game.Mean
/-! # The forged MAC of signing after real key generation -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (B32 PairKey Field₂)
open _root_.Nunatak.Whole (Raw BatchCall BatchReply KeyState KeyTable corrupt played playedWith keyLaw keysAt batches batches_eq
  serve_played shut_serve shut_self aside_map pairKeys pairKeys_played false_below calls_shut)
open _root_.Nunatak.Whole.Bytes (front realRuns front_is isDeliver isHash)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (Books)
open Refine.Nunatak.Code (Output macWins macGame)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem secondAt_map {F : Field₂} {M : EtaMac} {L : ℕ} {α β : Type} [EarlyRule] (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw H expand)
    (C : Nunatak.Engine.Wire.Code F M L) (φ : β → Prop) (f : α → β) (a s piece keys q) :
    secondAt c e e' Fw H expand C φ a s piece keys (f <$> q) = secondAt c e e' Fw H expand C (fun x => φ (f x)) a s piece keys q := by
  simp only [secondAt, batches_eq, via_map, serve_map, aside_map, Functor.map_map]
  rfl

variable {B : Keygen.Hashes} (D : Whole.Outside) (F : Prf B) (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (j : ℕ) {α : Type}
abbrev Played (B : Keygen.Hashes) := (Held B × List (Nunatak.Engine.Keygen.Wire.Note field (kem B))) ×
  KeyState field (kem B) (Nunatak.Whole.Bytes.Both padLen padLength) × KeyTable field (kem B)
abbrev frontAt := front (G := field) (κ := kem B) c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j
abbrev asMoves (key : Key) (k : ℕ) : (m : Run B ⊕ Whole.Move) → List Keygen.Game.Note × Played B →
    Prog Whole.Move Whole.Move.Reply (Two Run.Reply Whole.Move.Reply m × List Keygen.Game.Note × Played B)
  | .inl m, u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((relay c m u.1).via ((Runs B).guard (· = k))).serve
      (played c F expandA (X := Runs B) (frontAt F c g j) key) u.2
  | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m
abbrev asAsks (key : Key) : (y : (Runs B).O ⊕ BatchCall gfField etaMac (.plain H expandA)) → Played B →
    Prog (BatchCall gfField etaMac (.plain H expandA)) (BatchReply gfField etaMac (.plain H expandA)) (Reply2 B y × Played B)
  | .inl y, s => played c F expandA (X := Runs B) (frontAt F c g j) key y s
  | .inr y, s => (·, s) <$> call (R := BatchReply gfField etaMac (.plain H expandA)) y
abbrev Asks := Prog (BatchCall gfField etaMac (.plain H expandA)) (BatchReply gfField etaMac (.plain H expandA))
def relayAt (mac : Mac) (key : Key) : (m : Whole.Move) → Books → Asks (m.Reply × Books) := Whole.relay (corrupt c) mac key
theorem asks_right (key) (q : Asks α) (s) :
    (q.via fun y => call (R := Reply2 B) (.inr y) : Batches B α).serve (asAsks F c g j key) s = (·, s) <$> q := by
  induction q with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- Key generation may be played above the relay of batches or below it. -/
theorem swap_played (mac key k) (p : Second B α) (N s Bk) :
    (fun r => (r.1.1, r.2)) <$> (p.serve (asMoves F c g j key k) (N, s)).serve (relayAt c mac key) Bk =
      (fun r => (r.1.1, r.1.2.2)) <$> (shut k (p.serve (relays c mac key true) (N, Bk))).serve (asAsks F c g j key) s := by
  induction p generalizing N s Bk with
  | ret => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun x => ih x N s Bk)
  | ask m f ih =>
    show _ <$> (asMoves F c g j key k m (N, s) >>= _).serve _ _ = _ <$> (shut k (relays c mac key true m (N, Bk) >>= _)).serve _ _
    rw [shut_bind, serve_seq, serve_seq, _root_.map_bind, _root_.map_bind]
    rcases m with m | m
    · obtain ⟨st, u⟩ := s
      have a : (asMoves F c g j key k (.inl m) (N, st, u)).serve (relayAt c mac key) Bk =
          (fun r => ((r.1.1.1, r.1.1.2, r.1.2, r.2), Bk)) <$> _root_.Nunatak.Whole.shut ((((relay c m N).via ((Runs B).guard (· = k))).serve
            (frontAt F c g j) st).serve (playedWith c F expandA key 0) u) := by
        rw [serve_map, serve_played, shut_serve, Nunatak.Whole.shut_map, Functor.map_map, Functor.map_map]
      have b : (shut k (relays c mac key true (.inl m) (N, Bk))).serve (asAsks F c g j key) (st, u) =
          (fun r => ((r.1.1.1, r.1.1.2, Bk), r.1.2, r.2)) <$> _root_.Nunatak.Whole.shut ((((relay c m N).via ((Runs B).guard (· = k))).serve
            (frontAt F c g j) st).serve (playedWith c F expandA key 0) u) := by
        rw [shut_map, shut_left, serve_map, serve_via]
        simp only [serve_call]
        refine (congrArg _ (serve_played c F expandA (X := Runs B) (frontAt F c g j) key _ st u)).trans ?_
        rw [Nunatak.Whole.shut_map, Functor.map_map]
      rw [a, b, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _ _)
    · have a : (asMoves F c g j key k (.inr m) (N, s)).serve (relayAt c mac key) Bk =
          (fun r => ((r.1, N, s), r.2)) <$> relayAt c mac key m Bk := by rw [serve_map, serve_call]
      have b : (shut k (relays c mac key true (.inr m) (N, Bk))).serve (asAsks F c g j key) s =
          (fun r => ((r.1, N, r.2), s)) <$> relayAt c mac key m Bk :=
        (congrArg (Prog.serve _ · _) (shut_right k _)).trans
          ((asks_right F c g j key ((fun r : m.Reply × Books => (r.1, N, r.2)) <$> relayAt c mac key m Bk) s).trans (Functor.map_map ..))
      rw [a, b, bind_map_left, bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _ _)
theorem closed_eq (k) (p : Batches B α) : closed (X := Runs B) k p = shut k p := by
  unfold closed shut; congr 1; funext y; rcases y <;> rfl
theorem second_relays (mac) (p : Second B Output) (N key b) : second c mac p N key b = p.serve (relays c mac key b) (N, Whole.noBooks) := by
  unfold second; dsimp only; congr 1
theorem playedTwo_eq (J : Nunatak.Whole.Forger (Runs B) gfField etaMac (.plain H expandA)) (p : J.σ → Key → Batches B α) (key x s) :
    playedTwo c H expandA J p F (frontAt F c g j) j key x s = Prod.fst <$> (shut j (p x key)).serve (asAsks F c g j key) s := by
  unfold playedTwo; rw [closed_eq]; congr 2; funext y s; rcases y <;> rfl
theorem second_swap {σ τ ι : Type} [EarlyRule] {X : Asks ((Output × ι × Books) × σ)} {Z : Asks ((Output × τ) × Books)}
    (w : (fun r => (r.1.1, r.2)) <$> Z = (fun r => (r.1.1, r.1.2.2)) <$> X) (o : Output) (a s piece keys) :
    secondAt c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) a s piece keys (Prod.fst <$> X) =
      secondAt c e e' D.Fw H expandA (crateCode h) (·.2.notes.forged = true) a s piece keys ((fun r => (o, r.2)) <$> Z) := by
  have x := congrArg (secondAt c e e' D.Fw H expandA (crateCode h) (fun r : Output × Books => r.2.notes.forged = true) a s piece keys) w
  rw [secondAt_map, secondAt_map] at x ⊢
  exact x.symm
variable (A : Adversary B)
/-- The second stage through the relays, after both honest parties kept a share. -/
abbrev both (x : (toJoined c D.O.mac A).σ) (key : Key) := second c D.O.mac (A.rest x.1 key true) x.2 key true
theorem guessed_le : letI := EarlyRule.specified
    Env.closed.Pr (sample (keyLaw expandA) >>= guessed (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true)
      (toJoined c D.O.mac A) (both D c A) F (frontAt F c g j) j ([], [])) ≤
    world.Pr (Whole.rawRun D (corrupt c) h (atRun D F c g j A) e e') := by
  letI := EarlyRule.specified
  rw [Whole.rawRun_eq]
  refine Prog.Below.pr ((Prog.Below.of_same (Prog.Same.sample_bind _ _ _)).trans ?_) Env.closed
  refine Prog.Below.right (sample (unif Rho)) fun ρ => (Prog.Below.of_same (Prog.Same.sample_map _ _ _)).trans ?_
  refine Prog.Below.right _ fun s => ?_
  have e1 : ∀ {β : Type} (f : _ → β) (t : β → Prog Empty (fun _ => Unit) Prop),
      ((do let r ← (toJoined c D.O.mac A).one; pure (r, ← pairKeys c j)).serve
        (played (X := Runs B) c F expandA (frontAt F c g j) ((ρ, expandA ρ), image (expandA ρ) s))
        (([], []), ([], fun _ => .init), fun _ => none) >>= fun r => pure (f r)) >>= t =
      ((toJoined c D.O.mac A).one.serve (frontAt F c g j) ([], [])).serve (playedWith c F expandA ((ρ, expandA ρ), image (expandA ρ) s) 0)
        (([], fun _ => .init), fun _ => none) >>= fun r => t (f ((r.1.1, keysAt c r.2), r.1.2, r.2)) := fun f t => by
    rw [serve_played, shut_self]
    simp only [serve_seq, (front_is c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j).passes.pairKeys, bind_map_left, serve_map,
      pairKeys_played, LawfulMonad.bind_assoc, pure_bind, serve_pure, _root_.map_bind, map_pure]
  refine Prog.Below.trans ?_ (.of_same (.of_eq (e1 _ _).symm))
  refine Prog.Below.right _ fun ⟨⟨⟨⟨k, x⟩, opened⟩, st⟩, u⟩ => ?_
  dsimp only
  split
  swap
  · exact false_below _
  rename_i z
  have r : (atRun D F c g j A).rest (((ρ, expandA ρ), image (expandA ρ) s), ((k, x), opened), st, u) =
      (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.1 ((ρ, expandA ρ), image (expandA ρ) s) true).serve
        (asMoves F c g j ((ρ, expandA ρ), image (expandA ρ) s) k) (x.2, st, u) := if_pos z
  obtain rfl := z.1
  have w := swap_played F c g k D.O.mac ((ρ, expandA ρ), image (expandA ρ) s) k
    (A.rest x.1 ((ρ, expandA ρ), image (expandA ρ) s) true) x.2 (st, u) Whole.noBooks
  refine Prog.Below.trans (.of_same (.of_eq (p' := secondAt c e e' D.Fw H expandA (crateCode h)
    (fun r : Output × Books => r.2.notes.forged = true) (ρ, expandA ρ) s
    (Nunatak.Engine.Keygen.idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u) (((atRun D F c g k A).rest
      (((ρ, expandA ρ), image (expandA ρ) s), ((k, x), opened), st, u)).serve
        (relayAt c D.O.mac ((ρ, expandA ρ), image (expandA ρ) s)) Whole.noBooks)) ?_)) ?_
  · rw [r, serve_map]
    rw [playedTwo_eq, both, second_relays]
    exact second_swap D c e e' h w _ _ _ _ _
  · unfold secondAt Whole.secondRaw
    rw [aside_map, aside_map]
    exact Prog.Below.map _ fun r y => .inl (.inr y.1)
theorem moves_calls {o : Whole.Move → Bool} {p : Second B α} {n key k u} (hp : p.Calls (Sum.elim (fun _ => false) o) n) :
    (p.serve (asMoves F c g j key k) u).Calls o n := by
  rw [← one_mul n]
  refine hp.serve (fun x ⟨N, st, u⟩ => ?_) _
  rcases x with m | m
  · refine Prog.Calls.map ?_
    rw [serve_played]
    exact calls_shut ..
  · rw [one_mul]; exact (Prog.Calls.call (o := o) m).map
theorem makes_at {n d r m b o} (M : A.Makes n d r m b o) : (atRun D F c g j A).Makes m b o := by
  rintro ⟨key, ⟨⟨k, x⟩, opened⟩, s⟩
  have t := M.batches x.1 key true
  simp only [atRun]
  split
  · exact ⟨(moves_calls F c g j t.1).map, (moves_calls F c g j t.2.1).map, (moves_calls F c g j t.2.2).map⟩
  · exact ⟨trivial, trivial, trivial⟩
theorem quiet_at (y) : Leaves (fun o : Output => (Code.sigOf (bytes o.sig.val)).ct = []) ((atRun D F c g j A).rest y) := by
  have e : (Code.sigOf (bytes (Slice.new U8).val)).ct = [] := by
    have ct (σ) : (Code.sigOf σ).ct = Fips204.part σ 0 (Fips204.ml65.lambda / 4) := congrArg Prod.fst (Fips204.sigDecode_form _ σ)
    exact ct _
  obtain ⟨key, ⟨⟨k, x⟩, opened⟩, s⟩ := y
  simp only [atRun]
  split
  · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => e)
  · exact e
theorem delivers_map {β : Type} {p : Prog Whole.Move Whole.Move.Reply α} {f : α → β} {T} (d : Whole.Delivers p T) :
    Whole.Delivers (f <$> p) T := by
  induction p generalizing T with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (d b)
  | ask m k ih => exact ⟨d.1, fun r => ih r (d.2 r)⟩
theorem delivers_shut {β : Type} {U : Empty → Type} (q : Prog Empty U α) {f : α → Prog Whole.Move Whole.Move.Reply β} {T}
    (d : ∀ a, Whole.Delivers (f a) T) : Whole.Delivers (_root_.Nunatak.Whole.shut q >>= f) T := by
  induction q with
  | ret a => exact d a
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem moves_deliver {p : Second B α} {T key k u} (hp : Carries p T) : Whole.Delivers (p.serve (asMoves F c g j key k) u) T := by
  induction p generalizing T u with
  | ret => trivial
  | draw l f ih => exact fun b => ih b (hp b)
  | ask m f ih =>
    rcases m with m | m
    · obtain ⟨N, st, u⟩ := u
      show Whole.Delivers (asMoves F c g j key k (.inl m) (N, st, u) >>= _) T
      rw [bind_map_left, serve_played]
      exact delivers_shut _ fun r => ih _ (hp _)
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem delivers_at {T} (t : ∀ x key, Carries (A.rest x key true) T) (y) : Whole.Delivers ((atRun D F c g j A).rest y) T := by
  obtain ⟨key, ⟨⟨k, x⟩, opened⟩, s⟩ := y
  simp only [atRun]
  split
  · exact delivers_map (moves_deliver F c g j (t x.1 key))
  · trivial
theorem forgery_eq : letI := EarlyRule.specified
    forgery D F c e e' h g A = Nunatak.Whole.Bytes.realPr c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
      (spotted (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) Set.univ (toJoined c D.O.mac A) (both D c A)) := by
  letI := EarlyRule.specified
  unfold forgery Nunatak.Whole.Bytes.realPr forged
  refine congrArg _ (Eq.trans ?_ (spotted_serve (X := Runs B) c e e' D.Fw H expandA (crateCode h) _ (toJoined c D.O.mac A) (both D c A)
    Set.univ _ _).symm)
  refine (congrArg _ (serve_seq ..)).trans ((_root_.map_bind ..).trans (congrArg _ (funext fun ⟨⟨⟨k, x⟩, opened⟩, s⟩ => ?_)))
  have sh (i) : ∃ u, ((Runs B).share k i).serve (realRuns c (Keygen.Game.code g) (padName B) (linkMac B) F expandA) s = pure (u, s) :=
    ⟨_, serve_call ..⟩
  obtain ⟨u, hu⟩ := sh (c + 1)
  obtain ⟨v, hv⟩ := sh (c + 2)
  unfold restAt spot
  by_cases o : k ∈ opened
  · simp only [o, not_true, and_false, false_and, if_false, serve_seq, hu, hv, pure_bind]
    rcases u with _ | u <;> rcases v with _ | v <;> rfl
  · simp only [o, Set.mem_univ, not_false_iff, true_and, and_self, if_true, serve_seq, hu, hv, pure_bind, ← bind_pure_comp]
    rcases u with _ | u <;> rcases v with _ | v
    iterate 3 rfl
    dsimp only
    split
    · unfold closed
      congr 6
      funext y; rcases y <;> rfl
    · rfl
theorem linked_of (kg : Nunatak.Engine.Keygen.Wire.Realizes) : Linked := by
  intro h g B D F e e' c A n d r m b o M
  letI := EarlyRule.specified
  obtain ⟨n₁, n₂, -⟩ := counted B c D.O.mac A n d r m b o M
  have st {o' t} (k : (toJoined c D.O.mac A).KeyCalls o' t) : Stages expandA H (toJoined c D.O.mac A) (both D c A) o' t := fun key =>
    Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) (by rw [_root_.map_bind]; exact k key true)
  have one := (forgery_eq D F c e e' h g A).trans_le (spot_total c (Keygen.Game.code g) (padName B) (linkMac B) F expandA e e' D.Fw H
    (crateCode h) _ _ _ kg Keygen.Game.field_large n₁
    (st (Nunatak.Whole.Bytes.recount n₂.1 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
    (st (Nunatak.Whole.Bytes.recount n₂.2 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl))))
  have first : forgery D F c e e' h g A ≤ ∑ j ∈ Finset.range n, (runLoss D F c e e' h g A (terms F c g d r) m b o j +
      macWins D.O.mac (Whole.forger D (corrupt c) h (atRun D F c g j A))) := by
    refine one.trans (Finset.sum_le_sum fun j _ => ?_)
    have x := (guessed_le D F c e e' h g j A).trans
      (Whole.raw_le D (corrupt c) h _ e e' (quiet_at D F c g j A) (makes_at D F c g j A M))
    exact (add_le_add le_rfl x).trans_eq (add_assoc ..).symm
  refine ⟨first, fun T t => ⟨first.trans (Finset.sum_le_sum fun j _ => ?_), fun j =>
    (Whole.forged h D (corrupt c) _ (atRun D F c g j A)).2.2 b T fun x =>
      ⟨(makes_at D F c g j A M x).2.1, delivers_at D F c g j A t x⟩⟩⟩
  have z := Code.guessed D.O.mac (Whole.forger D (corrupt c) h (atRun D F c g j A)) T
  have w : world.Pr ((T < ·.tests) <$> macGame D.O.mac (Whole.forger D (corrupt c) h (atRun D F c g j A))) ≤ 0 := by
    rw [← (Whole.forged h D (corrupt c) _ (atRun D F c g j A)).2.2 b T fun x =>
      ⟨(makes_at D F c g j A M x).2.1, delivers_at D F c g j A t x⟩]
    exact Env.pr_mono_map _ _ fun _ _ x => .inr x
  linarith
theorem securePrf_of (s : Secure) (l : Linked) : SecurePrf := by
  intro W h g B C D e e' K kg c A n d r m b o P T R short makes t hP
  have x := s W h g B C D e e' K kg c A n d r m b o P R short makes hP
  have y := ((l h g B D (Nunatak.Whole.Bytes.joint padLen K kg) e e' c A n d r m b o makes).2 T t).1
  exact ⟨x.1.trans (add_le_add le_rfl y), x.2.trans (add_le_add le_rfl y)⟩

end Refine.Nunatak.Joined
