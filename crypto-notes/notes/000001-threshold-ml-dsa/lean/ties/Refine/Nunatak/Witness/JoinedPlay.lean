import Refine.Nunatak.Witness.Joined
import Refine.Nunatak.Witness.KeygenCourier
import Refine.Nunatak.Witness.Dealing
import Refine.Nunatak.Proof.Joined.All
/-!
# The game from key generation on can be played

The adversary follows key generation in the place of the corrupt party, by calls of the oracles, and names its run. If ML-KEM
never fails, both honest parties then hold shares of one key, of which the adversary holds the other parts. As the dealer of
a first batch, it makes the dealer's message from its own share and pair keys, and carries the signers' messages. Both signers
then keep the batch, unless ExpandA runs past its bound or the model's game counts a win for this adversary, which outputs no
signature. With no bound on its work, it wins if some pair passes the verifier under the key.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine (B32 PairKey Plan)
open _root_.Nunatak.Engine.Keygen (Str32 Call)
open _root_.Nunatak.Whole (Raw corrupt)
open Refine.Nunatak.Keygen (kem field expandA str32)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac Takes)
open Refine.Nunatak.Keygen.Witness (Correct follow Stage Phased)
open Refine.Nunatak.Engine (IsPlan b32Bytes)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output Alive)
open Refine.Nunatak.Batch (the Books)
open Refine.Nunatak.Whole (Scene Net noBooks firstU Lost)

variable {B : Keygen.Hashes} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- The adversary that follows key generation in roles ρ, on the fresh string n and the coins cs, and then plays rest. -/
def follower (rest : Keygen.State B → Key → Net Output) : Adversary B where
  σ := Keygen.State B
  first := (0, ·) <$> (follow (Yb := Raw padLen) cs c ρ n).via asRun
  rest st key _ := (rest st key).via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m)
/-- The same as the dealer of a batch, with no signature as its output. -/
def dealer (D : Whole.Outside) (plan : nunatak.engine.Plan) (roles : Roles) : Adversary B := follower c ρ n cs fun st key =>
  (fun _ => ⟨.new U8, .new U8⟩) <$> Whole.dealing D.Fw key st.keys ((st.kept.map (·.pieces)).getD 0) plan roles
/-- Some pair passes the crate mldsa's verifier under the key. -/
def Passes (key : Key) (o : Output) : Prop :=
  ∀ pk : Slice U8, bytes pk.val = (PK.of key.1 key.2).encode → mldsa.verify.verify_internal .MlDsa65 pk o.msg o.sig ≠ .ok false
/-- The same with such a pair as its output, if there is one, and no further call. -/
def finder : Adversary B := follower c ρ n cs fun _ key => pure ((the (Passes key)).getD ⟨.new U8, .new U8⟩)
variable (C : Keygen.Game.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables)
/-- A run of the game on the code in which both honest parties kept shares of one key, with that key and the last state. -/
def ending (A : Adversary B) : world.Prog (Option (Keys × Code.State)) := do
  let ((k, x), w, _) ← A.first.serve (fun m s => (fun r => (r.1, r.2, m.opened ++ s.2)) <$>
    runs C T c (fun _ => False) m s.1) (⟨[], false⟩, [])
  match kept w k (c + 1), kept w k (c + 2) with
  | some u, some v => match the (OneKey c u v) with
    | none => pure none
    | some K => (fun r => some (K, r.2.2)) <$> (A.rest x (K.a, image K.a.2 K.s) true).serve (fun
        | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c (· = k) m s.1
        | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host D T.2 (corrupt c) K m s.2) (w, handOver c u v)
  | _, _ => pure none
/-- Each signer holds one batch with the plan's nonces and attempts and has none in work, if ExpandA ends within its bound. -/
def Holding (plan : nunatak.engine.Plan) (roles : Roles) (r : Option (Keys × Code.State)) : Prop := ∃ y ∈ r, Alive y.1 →
  y.2.broke = false ∧ ∀ i, ∃ x ∈ y.2.party (roles (roleOf i)), x.batches.val.length = 1 ∧
    x.nonces.val.length = plan.fresh.val ∧ x.attempts.val.length = plan.attempts.val.length ∧ x.preparing = none
/-- The mean from above over uniform tables, as in chance. -/
def above (f : Keygen.Game.Tables B × Whole.Tables → ℝ) : ℝ :=
  (⨅ (u : Keygen.Game.Tables B × Whole.Tables → ENNReal) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T),
    ∫⁻ T, u T ∂(Measure.infinitePi fun z => (Call.law z).toMeasure).prod Whole.uniform).toReal
/-- **The follower reaches the hand-over**, on every draw and all tables with no node as a point. -/
def Follows : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Game.Outside B) (D : Whole.Outside) T (c : Party) (ρ : Roles) n cs,
  Keygen.Game.Points B T.1 → Takes B → Correct B →
  Leaves (·.isSome) (ending c C D T (follower c ρ n cs fun _ _ => pure ⟨.new U8, .new U8⟩))
/-- **A batch after the hand-over is kept**, unless the model's game counts a win or a forged MAC. -/
def Deals : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Game.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) K kg (ρ : Roles) n cs (plan : nunatak.engine.Plan) (m : Plan),
  Reads (B := B) D e e' K kg → Correct B → IsPlan plan m → m.Ok → m.old = [] →
  let (c, F) := (m.roles 0, Nunatak.Whole.Bytes.joint padLen K kg)
  let A := dealer c ρ n cs D plan m.roles
  above (fun T => world.Pr ((¬ Holding plan m.roles ·) <$> ending c C D T A)) ≤
    @Nunatak.Whole.Bytes.chance _ _ _ _ _ _ c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F expandA
      EarlyRule.specified H (crateCode h) false Set.univ (toJoined c D.O.mac A) + forgery D F c e e' h g A
/-- The key that the records of B give for these pair keys, name and roles. -/
def keyAt (B : Keygen.Hashes) (S : Keygen.Honest.Session) : Keys :=
  ⟨(S.rho B, expandA (S.rho B)), Keygen.Honest.keyOf ((S.R B 0).digit + (S.R B 1).digit + (S.R B 2).digit), S.piece B,
    fun p => str32 (S.key p)⟩
/-- **The game can be won**, in both forms, if some pair passes under each key that the records give. -/
def Wins : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Game.Outside B) (D : Whole.Outside) (c : Party) (ρ : Roles) n cs
  (strong : Bool), Takes B → Correct B → (∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) →
  chance C D c strong (finder c ρ n cs) = 1

/-! ## The first stage -/

variable {c ρ n cs C D T}
theorem asked_reads {α : Type} (p : Keygen.Program B α) : (Keygen.Witness.asked (Yb := Raw padLen) cs p).Calls reading 0 := by
  unfold Keygen.Witness.asked
  generalize p.run = q
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => cases x <;> first | exact ih _ | exact ⟨le_rfl, ih⟩
theorem carries_reads (k r st ins last) : (Keygen.Witness.carries (Yb := Raw padLen) cs c ρ k r st ins last).Calls reading 0 := by
  induction k generalizing r st ins last with
  | zero => trivial
  | succ k ih =>
    refine ⟨le_rfl, fun a => ⟨le_rfl, fun b => Prog.Calls.bind_le (p := Keygen.Witness.stepBy cs st _) (a := 0) (b := 0) ?_
      (fun o => ?_) le_rfl⟩⟩
    · exact .bind_le (b := 0) (asked_reads _) (fun _ => .bind_le (b := 0) (asked_reads _)
        (fun _ => .bind_le (b := 0) (asked_reads _) (fun _ => asked_reads _) le_rfl) le_rfl) le_rfl
    · cases o
      exacts [trivial, ih ..]
theorem unopened {α : Type} (p : Prog (Keygen.Game.Move B (Raw padLen)) Keygen.Game.Move.Reply α) (w o) :
    (p.via asRun).serve (firstCode (C := C) (T := T) (c := c)) (w, o) =
      (fun r => (r.1, r.2, o)) <$> (p.via asRun).serve (runs C T c fun _ => False) w := by
  rw [← serve_fst, serve_via, serve_via]
  congr 1
  funext m s
  cases m <;> first | rfl | (unfold asRun; rw [serve_call, serve_call]; rfl)
variable (C T) in
def Made (K : Keys) (p : Party) (y : nunatak.keygen.Share) : Prop := ∃ n cs st sh, Keygen.IsShare (Keygen.Game.hashes T.1 cs C n) y st sh ∧
  Keygen.OfKey (Keygen.Game.hashes T.1 cs C n) K st sh ∧ st.me = p
variable (C T) in
/-- What the three parties hold at the end of the honest run. -/
def Ended (c : Party) (S : Keygen.Honest.Session) (st : Keygen.State B) (w : Keygen.Game.World B) : Prop := w.broke = false ∧
  ∃ u ∈ kept w 0 (c + 1), ∃ v ∈ kept w 0 (c + 2), OneKey c u v (keyAt B S) ∧
    (∀ p ≠ c, st.keys p = S.key p ∧ (st.kept.map (·.pieces)).getD 0 p = S.piece B p) ∧
    Made C T (keyAt B S) (c + 1) u ∧ Made C T (keyAt B S) (c + 2) v
variable (c ρ n cs C T) in
/-- The name and the pair keys of the run on these draws. -/
abbrev session (fresh : Party → Str32) (coins : Party → Party → (kem B).Coins) : Keygen.Honest.Session :=
  Keygen.Honest.sessionOf (Keygen.Witness.all C T.1 c coins n cs) Keygen.Witness.seeds ρ (update fresh c n)
theorem record_all (coins) : Keygen.record (Keygen.Witness.all C T.1 c coins n cs) = Keygen.record B :=
  (Keygen.Witness.alike C T.1 (update coins c cs) n cs n c).record.symm.trans (C.records ..)
theorem keyAt_congr {H H' : Keygen.Hashes} (e : Keygen.record H = Keygen.record H') (S : Keygen.Honest.Session) :
    keyAt H S = keyAt H' S := by
  have same : S.recAt H = S.recAt H' := funext fun _ => congrFun (congrFun e _) _
  have piece : S.piece H = S.piece H' := by
    funext p
    simp only [Keygen.Honest.Session.piece, Keygen.Honest.Session.pieceAt, Keygen.Honest.Session.d₁, Keygen.Honest.Session.d₂,
      Keygen.Honest.Session.o₂, Keygen.Honest.Session.R, same]
  simp only [keyAt, Keygen.Honest.Session.rho, Keygen.Honest.Session.R, same, piece]
theorem ended_at {fresh coins st} {z : Keygen.Game.Table B} (own : Stage C T.1 c ρ fresh coins n cs 10 c st)
    (d : ∀ i ≠ c, Phased C T.1 c ρ fresh coins n cs 10 i (z.phase i)) :
    Ended C T c (session c ρ n cs C T fresh coins) st ⟨[z], false⟩ := by
  obtain ⟨c₁, c₂, -⟩ := near c
  let H := Keygen.Witness.all C T.1 c coins n cs
  let S := Keygen.Honest.sessionOf H Keygen.Witness.seeds ρ (update fresh c n)
  have at' : keyAt B S = keyAt H S := keyAt_congr (record_all coins).symm S
  have sum := @Keygen.Honest.pieces_total (C.X T.1 n cs) H S
  have piece (p j : Party) (d : j ≠ p) : (S.share H (ρ.symm p)).pieces j = S.piece H j := by
    have back : S.ρ (ρ.symm p) = p := ρ.apply_symm_apply p
    obtain ⟨n₁, n₂, n₃⟩ := near p
    have : j = p + 1 ∨ j = p + 2 := (by decide : ∀ p j : Party, j ≠ p → j = p + 1 ∨ j = p + 2) p j d
    simp only [Keygen.Honest.Session.share, back]
    rcases this with rfl | rfl
    · rw [update_of_ne n₃.symm, update_self]
    · rw [update_self]
  have part (p) (hp : p ≠ c) : ∃ y ∈ kept ⟨[z], false⟩ 0 p, PartOf (keyAt H S) p y ∧ Made C T (keyAt H S) p y := by
    obtain ⟨st, h, -, y, sh, e, m, share⟩ := d p hp
    have me : st.me = p := h.facts.1
    obtain ⟨k, -, fin⟩ := h
    obtain rfl : S.share H (ρ.symm p) = sh := Option.some.inj ((fin rfl).symm.trans m)
    have image : image (keyAt H S).a.2 (keyAt H S).s = (S.share H (ρ.symm p)).key.2 := by
      show _ = Nunatak.Engine.Keygen.tOf _ _ + Nunatak.Engine.Keygen.tOf _ _ + Nunatak.Engine.Keygen.tOf _ _
      rw [Keygen.Honest.tOf_sum, sum]; rfl
    refine ⟨y, by simp only [kept, List.getElem?_cons_zero, Option.bind_some, e, Option.mem_def], ⟨?_, fun j d => ⟨?_, ?_⟩⟩, _, _, st, _, share,
      ⟨rfl, image, fun j d => ⟨(piece p j (me ▸ d)).symm, congrArg str32 (k.keys j d).symm⟩⟩, me⟩
    · rw [image]; exact share.key
    · have x := (share.pieces j (me ▸ d)).1
      rwa [piece p j d] at x
    · rw [share.keys j, k.keys j (me ▸ d)]; rfl
  obtain ⟨u, hu, a, a'⟩ := part _ c₁
  obtain ⟨v, hv, b, b'⟩ := part _ c₂
  have short := Keygen.Honest.keyOf_short ((S.R H 0).digit + (S.R H 1).digit + (S.R H 2).digit)
  have me : st.me = c := own.facts.1
  refine ⟨rfl, u, hu, v, hv, at' ▸ ⟨a, b, ?_, short.1, short.2⟩, fun p hp => ⟨own.1.keys p (me ▸ hp), ?_⟩, at' ▸ a', at' ▸ b'⟩
  · unfold Nunatak.Whole.keyOf
    rw [Fin.sum_univ_three, show (keyAt H S).piece 0 + (keyAt H S).piece 1 + (keyAt H S).piece 2 = _ from sum,
      centred_short short.1, centred_short short.2]; rfl
  · rw [own.2.2 rfl]
    exact (piece c p hp).trans (congrFun (congrArg Keys.piece at') p).symm
theorem first_eq (W : Words64) (P : Keygen.Game.Points B T.1) (t : Takes B) (k : Correct B) (rest) :
    ∃ (st : _ → _ → Keygen.State B) (w : _ → _ → Keygen.Game.World B),
      (follower c ρ n cs rest).first.serve (firstCode (C := C) (T := T) (c := c)) (⟨[], false⟩, []) =
        (sample (unif (Party → Str32)) >>= fun fresh => sample (unif (Party → Party → (kem B).Coins)) >>= fun coins =>
          pure ((0, st fresh coins), w fresh coins, [])) ∧
      ∀ fresh coins, Ended C T c (session c ρ n cs C T fresh coins) (st fresh coins) (w fresh coins) := by
  obtain ⟨st, z, e, d⟩ := Keygen.Witness.follow_eq cs W C T.1 (Classical.arbitrary (Prf B)) c ρ n P t k
  refine ⟨st, fun fresh coins => ⟨[z fresh coins], false⟩, ?_, fun fresh coins => ended_at (d fresh coins).1 (d fresh coins).2⟩
  unfold follower
  rw [serve_map, unopened, as_run C T (Classical.arbitrary _) c _ (p := follow cs c ρ n) ⟨le_rfl, fun _ => carries_reads ..⟩, e]
  rfl
theorem ended (W : Words64) (P : Keygen.Game.Points B T.1) (t : Takes B) (k : Correct B) (rest) :
    Leaves (fun r => r.1.1 = 0 ∧ r.2.2 = [] ∧ ∃ S, Ended C T c S r.1.2 r.2.1)
      ((follower c ρ n cs rest).first.serve (firstCode (C := C) (T := T) (c := c)) (⟨[], false⟩, [])) := by
  obtain ⟨st, w, e, d⟩ := first_eq (c := c) (ρ := ρ) (n := n) (cs := cs) (C := C) W P t k rest
  rw [e]
  exact fun fresh coins => ⟨rfl, rfl, _, d fresh coins⟩
theorem the_key {u v K} (h : OneKey c u v K) : the (OneKey c u v) = some K := Whole.the_eq h fun _ b => common_one h b
theorem follows : Follows := fun W B C D T c ρ n cs P t k => by
  refine Code.leaves_bind (ended W P t k _) ?_
  rintro ⟨⟨_, st⟩, w, _⟩ ⟨rfl, rfl, S, -, u, hu, v, hv, one, -⟩
  dsimp only
  rw [Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  exact rfl

/-! ## A win -/

instance : IsProbabilityMeasure (tables B) := inferInstance
theorem chance_one {strong} {A : Adversary B} (h : ∀ T, Keygen.Game.Points B T.1 → Leaves id (game C D T c strong A)) :
    chance C D c strong A = 1 := by
  have le (T) : ENNReal.ofReal (world.Pr (game C D T c strong A)) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  refine (ENNReal.toReal_eq_one_iff _).2 (le_antisymm (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
    (iInf_le_of_le le (by simp)))) (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_))
  refine le_trans (by simp) (lintegral_mono_ae (μ := tables B) (f := fun _ => 1) ?_)
  refine (Measure.quasiMeasurePreserving_fst.ae (Keygen.Game.points (B := B))).mono fun T p => le_trans ?_ (hu T)
  rw [← id_map (game C D T c strong A)]
  exact (Code.odds_of_leaves (h T p)).ge.trans (Env.ofReal_pr _ _).ge
theorem wins : Wins := fun W B C D c ρ n cs strong t k s => chance_one fun T P => by
  refine Code.leaves_bind (ended W P t k _) ?_
  rintro ⟨⟨_, st⟩, w, _⟩ ⟨rfl, rfl, S, -, u, hu, v, hv, one, -⟩
  dsimp only
  rw [if_neg List.not_mem_nil, Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  obtain ⟨o, e, a⟩ := Whole.the_holds (s S)
  refine .inr (.inr fun pk x => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [handOver, State.find] at f⟩)
  show mldsa.verify.verify_internal _ _ ((the _).getD _ : Output).msg ((the _).getD _ : Output).sig ≠ _
  rw [e]; exact a pk x

/-! ## A batch -/

theorem _root_.Refine.Nunatak.Joined.Near.right' {α β : Type} {R : α → β → Prop} {Bad p q} {Q : β → Prop} (h : Near R Bad p q)
    (l : Leaves Q q) : Near (fun a b => R a b ∧ Q b) Bad p q := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw l' _ ih => exact .draw l' fun x => ih x (l x)
  | right l' _ ih => exact .right l' fun x => ih x (l x)
  | bad b => exact .bad b
theorem on_parties {F g} {Y : Scene} (e : Y.c = corrupt c) (k) {α : Type} (q : Net α) (N Bk rs u) :
    (shut k ((q.via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B α).serve
      (relays c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s) true) (N, Bk))).serve (withParties T F c g Y) (rs, u) =
    (fun r => ((r.1.1, N, r.1.2), rs, r.2)) <$>
      (q.serve (Whole.relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) Bk).serve Y.host u := by
  induction q generalizing Bk u with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun x => ih x Bk u)
  | ask m f ih =>
    show (shut k (relays c _ _ true (.inr m) (N, Bk) >>= _)).serve _ _ = _ <$> (Whole.relay Y.c _ _ m Bk >>= _).serve _ _
    rw [shut_bind, serve_seq, right_parties Y e, bind_map_left, serve_seq, _root_.map_bind]
    exact congrArg _ (funext fun r => ih _ _ _)
theorem holding {Y : Scene} {plan} {m : Plan} {k s Bk u} (J : Whole.Joint Y k s Bk u) (e : Y.c = ⟨m.roles 0, true⟩)
    (h : Alive Y.K → ∀ i, Whole.Full' plan (Bk.notes.party (m.roles (roleOf i)))) : Holding plan m.roles (some (Y.K, s)) := by
  refine ⟨_, rfl, fun alive => ⟨J.signing.whole, fun i => ?_⟩⟩
  have P := (J.signing.holds (m.roles (roleOf i)) fun x => by
    rw [e] at x; exact (by decide : ∀ j : Signer, 0 ≠ roleOf j) i (m.roles.injective x.2)).party
  obtain ⟨b, c, d, e, -⟩ := h alive i
  split at P
  · rw [P.2.1] at b; cases b
  · rename_i x hx
    obtain ⟨k, -, w⟩ := P.2.1.marks
    simp only [marks, Prod.mk.injEq] at k
    rw [← k.1, List.length_map] at b
    rw [← k.2.1, List.length_map] at c
    rw [← k.2.2, List.length_map] at d
    exact ⟨x, hx, b, c, d, Option.map_eq_none_iff.1 (w.trans e)⟩
theorem joint_made (W : Words64) (P : Keygen.Game.Points B T.1) {Y : Scene} (e : Y.c = corrupt c) {u v} (one : OneKey c u v Y.K)
    (a : Made C T Y.K (c + 1) u) (b : Made C T Y.K (c + 2) v) : Whole.Joint Y 0 (handOver c u v) noBooks firstU := by
  have made {p y} (t : PartOf Y.K p y) (h : Made C T Y.K p y) : ∃ r, nunatak.party.Party.from_share y = .ok r ∧ (r.isSome ↔ Alive Y.K) ∧
      ∀ x ∈ r, (Tracks Y.C.O Y.K p x Code.noNotes ⟨[], [], [], []⟩ ∧ x.preparing = none ∧ x.seen.val = []) ∧ Reached Y.calling x := by
    obtain ⟨n, cs, st, sh, S, O, me⟩ := h
    obtain ⟨r, run, a, b⟩ := WP.spec_imp_exists ((@Keygen.generates W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.2.1 Y.C.O _ y st sh
      Code.noNotes S O rfl rfl)
    refine ⟨r, run, a, fun x hx => ⟨⟨me ▸ (b x hx).1, (b x hx).2.2.2.2⟩, ?_⟩⟩
    obtain rfl : r = some x := hx
    exact .share ⟨_, p, S.party.trans (congrArg _ me), t.2, t.1.2.1, t.1.2.2, t.1.1⟩ run
  obtain ⟨r, x, a⟩ := made one.1 a
  obtain ⟨r', x', a'⟩ := made one.2.1 b
  have pick (p : Party) : Code.value (nunatak.party.Party.from_share (if p = c + 1 then u else v)) = some (if p = c + 1 then r else r') := by
    split
    · rw [x, Code.value_ok]
    · rw [x', Code.value_ok]
  have three : ∀ c p : Party, p ≠ c → p ≠ c + 1 → p = c + 2 := by decide
  unfold handOver
  simp only [pick, reduceCtorEq, exists_false, decide_false, Option.join_some]
  refine joint_of _ (fun p hp => ?_) fun p x hx => ?_
  · have z : p ≠ c := fun y => hp (by rw [e]; exact ⟨rfl, y.symm⟩)
    rw [if_neg z]
    by_cases o : p = c + 1
    · rw [if_pos o, o]; exact ⟨a.1, fun x hx => (a.2 x hx).1⟩
    · rw [if_neg o, three c p z o]; exact ⟨a'.1, fun x hx => (a'.2 x hx).1⟩
  · split at hx
    · cases hx
    split at hx
    exacts [(a.2 x hx).2, (a'.2 x hx).2]
theorem kept_table (W : Words64) (h g) {F : Prf B} {plan} {m : Plan} (hc : m.roles 0 = c) (K : Takes B) (E : Keygen.Game.Expands B F)
    (P : Keygen.Game.Points B T.1) (A : Adversary B) (net : A.σ → Key → Net Output) {Ψ : A.σ → Keys → Prop}
    (first : Leaves (fun r => r.1.1 = 0 ∧ r.2.2 = [] ∧ ∃ u ∈ kept r.2.1 0 (c + 1), ∃ v ∈ kept r.2.1 0 (c + 2), ∃ K, OneKey c u v K ∧
      Ψ r.1.2 K) (A.first.serve (firstCode (C := C) (T := T) (c := c)) (⟨[], false⟩, [])))
    (rest : ∀ x key, A.rest x key true = (net x key).via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m))
    (calls : ∀ x key, (net x key).Calls Whole.Move.calls 47)
    (goes : ∀ (Y : Scene) x, Y.C = D → Y.c = ⟨m.roles 0, true⟩ → Y.Fair → Ψ x Y.K → Alive Y.K →
      Whole.Goes Y (net x (Y.K.a, image Y.K.a.2 Y.K.s)) noBooks firstU fun _ Bk _ => ∀ i, Whole.Full' plan (Bk.notes.party (m.roles (roleOf i)))) :
    Code.odds ((¬ Holding plan m.roles ·) <$> ending c C D T A) ≤ Code.odds ((fun r => r.1 ∨ r.2) <$> clean D T F c h g false A) := by
  have G := Keygen.generates
  refine Near.odds_le (R := fun a _ => Holding plan m.roles a) (Bad := fun b => b.1 ∨ b.2) ?_ (fun _ _ r x => absurd r x) fun _ x => x
  unfold ending clean Nunatak.Whole.Forger.one
  simp only [toJoined, serve_map, bind_map_left]
  refine ((first_near (g := g) G W P K E A.first (N := []) (rs := []) (o := [])
    ⟨⟨rfl, rfl, fun _ _ _ _ a => by cases a⟩, rfl, by simp⟩ (Bad := fun _ => False)).left first).bind (fun a b r => ?_) fun _ x => x.elim
  obtain ⟨⟨_, st⟩, w, o⟩ := a
  obtain ⟨⟨⟨_, N⟩, _⟩, rs⟩ := b
  obtain ⟨⟨rfl, rfl, I⟩, rfl, rfl, y₀, hy, y₁, hy', K₀, one, own⟩ := r
  dsimp only at I own hy hy' ⊢
  rw [if_neg List.not_mem_nil]
  have ne : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c := by decide
  obtain ⟨a, -⟩ | ⟨y, u, R, d, n₁, cs₁, a, b, me, S₁⟩ := kept_cases I 0 (ne c).1
  · exact nomatch a.symm.trans hy
  obtain ⟨a', -⟩ | ⟨y', v, R', d', n₂, cs₂, a', b', me', S₂⟩ := kept_cases I 0 (ne c).2
  · exact nomatch a'.symm.trans hy'
  obtain rfl : y = y₀ := Option.some.inj (a.symm.trans hy)
  obtain rfl : y' = y₁ := Option.some.inj (a'.symm.trans hy')
  obtain rfl : R' = R := Option.some.inj (d'.symm.trans d)
  rw [a, b, a', b']
  dsimp only
  by_cases z : _root_.Nunatak.Whole.Agree c expandA u v ∧ copyAt rs 0 (c + 1) c = copyAt rs 0 (c + 2) c
  swap
  · rw [if_neg z]; exact .bad (.inl trivial)
  have Fa := fair_of (D := D) (h := h) d me me' S₁ S₂ z.1 z.2
  have key : u.key = ((scene D T c h rs 0 u v).K.a, image (scene D T c h rs 0 u v).K.a.2 (scene D T c h rs 0 u v).K.s) :=
    Prod.ext rfl z.1.2.2.2.2.2
  obtain rfl : K₀ = (scene D T c h rs 0 u v).K :=
    Option.some.inj ((the_key one).symm.trans (common_of (D := D) (h := h) d me me' S₁ S₂ z.1 z.2))
  rw [if_pos z, the_key one]
  dsimp only
  generalize hY : scene D T c h rs 0 u v = Y at *
  have e : Y.c = corrupt c ∧ Y.C = D ∧ Y.T = T.2 := hY ▸ ⟨rfl, rfl, rfl⟩
  have J : Whole.Joint Y 0 (handOver c y y') noBooks firstU := hY ▸ joint_hand d me me' S₁ S₂ z.1 z.2 G W P
  have cor : Y.c = ⟨m.roles 0, true⟩ := e.1.trans (by rw [hc]; rfl)
  have go := goes Y st e.2.1 cor Fa own
  rw [key, ← e.1, ← e.2.1, ← e.2.2, ← bind_pure_comp, rest]
  have few (key) : ((net st key).via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B Output).Calls
      (Sum.elim (fun _ => false) Whole.Move.calls) (1 * 47) :=
    (calls st key).via fun m => (Prog.Calls.call (R := Two Run.Reply Whole.Move.Reply) (.inr m)).mono (one_mul _).ge
  refine ((near_two (g := g) G W P K E e.1 (Whole.moves W Y Fa).1 0 _ (few _) (by norm_num) I J).right'
    (Q := fun b => Alive Y.K → ∀ i, Whole.Full' plan (b.1.2.2.notes.party (m.roles (roleOf i)))) ?_).bind
    (fun a b r => .ret ?_) fun b l => l.elim (fun f => (Classical.em _).elim (fun y => .inl (.inr y)) fun n => .inr ⟨f, n⟩)
      fun y => .inl (.inr y)
  · rw [on_parties e.1]
    refine Code.leaves_map ?_
    by_cases alive : Alive Y.K
    · exact Code.leaves_mono (go alive) fun _ x _ => x
    · exact Code.leaves_mono (Code.leaves_true _) fun _ _ x => absurd x alive
  · obtain ⟨⟨-, -, _, i⟩, f⟩ := r
    exact holding i cor f
theorem dealt_table (W : Words64) (h g) {F : Prf B} {plan} {m : Plan} (K : Takes B) (E : Keygen.Game.Expands B F) (k : Correct B)
    (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = []) (P : Keygen.Game.Points B T.1) :
    Code.odds ((¬ Holding plan m.roles ·) <$> ending (m.roles 0) C D T (dealer (m.roles 0) ρ n cs D plan m.roles)) ≤
      Code.odds ((fun r => r.1 ∨ r.2) <$> clean D T F (m.roles 0) h g false (dealer (m.roles 0) ρ n cs D plan m.roles)) := by
  refine kept_table W h g rfl K E P _ (fun st key => (fun _ => ⟨.new U8, .new U8⟩) <$>
      Whole.dealing D.Fw key st.keys ((st.kept.map (·.pieces)).getD 0) plan m.roles)
    (Ψ := fun (st : Keygen.State B) K => ∀ p ≠ m.roles 0, str32 (st.keys p) = K.pair p ∧ (st.kept.map (·.pieces)).getD 0 p = K.piece p)
    (Code.leaves_mono (ended W P K k _) fun _ ⟨a, b, S, _, u, hu, v, hv, one, own, _⟩ => ⟨a, b, u, hu, v, hv, _, one, fun p hp =>
      ⟨congrArg str32 (own p hp).1, (own p hp).2⟩⟩) (fun _ _ => rfl) (fun _ _ => (Whole.dealing_calls ..).map) ?_
  rintro Y st rfl cor Fa own alive
  unfold Whole.Goes
  rw [serve_map, serve_map]
  exact Code.leaves_map (Code.leaves_mono (Whole.goes_dealing alive hp ok old cor fun p hp =>
    ⟨Engine.b32Bytes_inj ((own p hp).1.trans (Fa.1 p)), (own p hp).2⟩) fun _ x => x.1.2)
theorem above_clean (h g) {e : B32 ≃ gfField.E} {e' : B32 ≃ etaMac.F} {K kg} (R : Reads (B := B) D e e' K kg) (A : Adversary B)
    (p : Keygen.Game.Tables B × Whole.Tables → world.Prog Prop) (t : ∀ T, Keygen.Game.Points B T.1 → Code.odds (p T) ≤
      Code.odds ((fun r => r.1 ∨ r.2) <$> clean D T (Nunatak.Whole.Bytes.joint padLen K kg) c h g false A)) :
    above (fun T => world.Pr (p T)) ≤ @Nunatak.Whole.Bytes.chance _ _ _ _ _ _ c e e' D.Fw (Keygen.Game.code g) (padName B)
      (linkMac B) (Nunatak.Whole.Bytes.joint padLen K kg) expandA EarlyRule.specified H (crateCode h) false Set.univ
      (toJoined c D.O.mac A) + forgery D (Nunatak.Whole.Bytes.joint padLen K kg) c e e' h g A := by
  unfold above forgery Nunatak.Whole.Bytes.chance Nunatak.Whole.Bytes.realPr
  erw [outer_eq, forged_eq, pr_twice, pr_twice]
  refine above_le _ _ _ (fun T => (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)) fun T x => ?_
  refine (Env.ofReal_pr _ _).le.trans ((t T x).trans
    (((clean_near T kg c h g R.2.2.1 R.2.2.2 false A).odds_le (F := fun b => b.1 ∨ b.2) (fun _ _ x => x) fun _ => .inl).trans ?_))
  refine le_trans ?_ (add_le_add_right (snd_le D _ c e e' h g false A T) _)
  rw [← odds_onT, ← odds_onT, via_map, via_map]
  generalize (flat D _ c e e' h g false A).via (onT T) = q
  refine (Env.ofReal_pr world.env _).ge.trans ((ENNReal.ofReal_le_ofReal
    (Env.pr_le_add_of_imp world.env q (B := Prod.fst) (C := Prod.snd) fun _ _ x => x)).trans (ENNReal.ofReal_add_le.trans (le_of_eq ?_)))
  exact congrArg₂ (· + ·) (Env.ofReal_pr _ _) (Env.ofReal_pr _ _)
theorem deals : Deals := fun W h g _ _ _ _ _ _ _ _ _ _ _ _ R k hp ok old =>
  above_clean h g R _ _ fun _ P => dealt_table W h g R.1 R.2.1 k hp ok old P

end Refine.Nunatak.Joined.Witness
