import Refine.Nunatak.Witness.JoinedPlay
import Refine.Nunatak.Witness.Wins
import Refine.Nunatak.Witness.Served
import Refine.Nunatak.Witness.BatchReady
/-!
# Points at which the game from key generation on is won, and a batch is kept

For outside calls under which a shared secret is the coins of its encapsulation, the pair key is that secret, and one marked
key gives the digit 1 in each place, the corrupt party marks one pair key. If the honest pair's key is not marked, the run's
key is ρ = 0 and s = 0, under which one fixed pair verifies. So the follower that names this pair wins with a chance above 0,
at a point that meets the premises of Carried, and a follower that names a pair which the verifier refuses under the run's key wins on no draw. Under the same calls,
and streams of the engine that tell two pair keys apart and meet Reads, both signers keep the batch that the corrupt party deals
after the hand-over, with a chance above 0. ML-KEM is a stand-in that never fails, which is not expected of stock ML-KEM. No
figure is given for these chances. Witness/JoinedRoom adds the bound of Deals, and Witness/JoinedSure meets the premises of Wins.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine.Keygen (Str32)
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output)

/-- **The game is won**, in both forms, by the follower that names one fixed pair, at some outside calls under which ML-KEM
never fails and the premises of Carried can be met. -/
def Won : Prop := Words64 → ∃ (B : Keygen.Hashes) (C : Game.Outside B) (n : Str32) (cs : Party → (kem B).Coins) (o : Output),
  let A := follower 2 (.refl _) n cs fun _ _ => pure o
  Correct B ∧ (∃ D e K kg, Reads (B := B) D e e K kg) ∧ A.Short ∧ ∀ D strong, 0 < chance C D 2 strong A
/-- The pair o, or the empty pair if FIPS 204's verifier accepts o under the key. -/
def refused (key : Key) (o : Output) : Output :=
  if Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of key.1 key.2).encode (bytes o.msg.val) (bytes o.sig.val) = some true
  then ⟨.new U8, .new U8⟩ else o
/-- **Following key generation is no win.** The follower picks any pair for the key that it is shown, and gives the empty pair
in its place if FIPS 204's verifier accepts the pick under that key. It wins on no draw. -/
def Loses : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Game.Outside B) (D : Whole.Outside) T (c : Party) (ρ : Roles) n cs
  (strong : Bool) (out : Key → Output), Game.Points B T.1 → Takes B → Correct B →
  Leaves (¬ ·) (game C D T c strong (follower c ρ n cs fun _ key => pure (refused key (out key))))
/-- **A batch after the hand-over is kept**, on all tables with no node as a point, at some outside calls that meet the premises
of Deals. -/
def Dealt : Prop := Words64 → ∃ (B : Keygen.Hashes) (C : Game.Outside B) (D : Whole.Outside) (n : Str32) (cs : Party → (kem B).Coins)
  (plan : nunatak.engine.Plan) (m : Nunatak.Engine.Plan), (∃ e K kg, Reads (B := B) D e e K kg) ∧ Correct B ∧
  Engine.IsPlan plan m ∧ m.Ok ∧ m.old = [] ∧
  ∀ ρ T, Game.Points B T.1 → 0 < world.Pr ((fun r => Holding plan m.roles r ∧ ∃ y ∈ r, Code.Alive y.1) <$>
    ending (m.roles 0) C D T (dealer (m.roles 0) ρ n cs D plan m.roles))

/-- The bytes that a stream repeats. -/
def echoed (k l : Bytes) : Bytes :=
  if l = label "pair" then k else if l = label "digit" ∧ k = List.replicate 32 1 then List.replicate 64 1 else []
def padding : Bytes := List.replicate 1536 0
theorem padding_length : padding.length = 1536 := List.length_replicate
attribute [irreducible] padding
def marked : Keygen.Hashes := { HH with
  str k _ l _ := again (echoed k l)
  coins own _ := own
  encaps _ m := some (m ++ padding, m)
  decaps _ ct := .ofFn (fix 32 ct) }
def markedExt (K : nunatak.Ext) : nunatak.Ext := { XX K with
  hash_stream := fun k _ l _ => ok (streamOf (echoed (bytes k.val) (bytes l.val)))
  hash_coins := fun own _ => ok own
  ext_encapsulate := fun _ m => ok (some (.from (m.val ++ unbytes padding) (by
    rw [List.length_append, unbytes_length, padding_length]; scalar_tac), ⟨m⟩))
  ext_decapsulate := fun _ ct => ok (some ⟨arr 32#usize (fix 32 (bytes ct.val))⟩) }
theorem again_nil : again [] = fun _ => 0 := rfl
theorem again_one : again (List.replicate 64 1) = fun _ => 1 := funext fun j => by
  have : j % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Keygen.Witness.again, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos this]; rfl
theorem other {l : String} (h : label l ≠ label "pair" ∧ label l ≠ label "digit") (k) : echoed k (label l) = [] := by
  simp [echoed, h.1, h.2]
theorem digits (k : Bytes) : again (echoed k (label "digit")) = fun _ => if k = List.replicate 32 1 then 1 else 0 := by
  rw [echoed, if_neg (by decide +kernel)]
  by_cases e : k = List.replicate 32 1
  · rw [if_pos ⟨rfl, e⟩, again_one, if_pos e]
  · rw [if_neg fun x => e x.2, again_nil, if_neg e]
theorem marked_runs (K : nunatak.Ext) : @Keygen.Runs (markedExt K) marked := by
  obtain ⟨-, r₂, r₃, r₄, r₅, r₆, r₇, r₈, -, r₁₀, r₁₁, -, -, r₁₄, r₁₅, -⟩ := Keygen.Witness.runs K
  refine @Keygen.Runs.mk (markedExt K) marked (fun _ _ _ _ => (spec_ok _).2 (gives_again _)) r₂ r₃ r₄ r₅ r₆ r₇ r₈
    (fun _ _ => (spec_ok _).2 rfl) r₁₀ r₁₁ (fun _ m => (spec_ok _).2 ⟨?_, ?_⟩)
    (fun _ _ _ => (spec_ok _).2 ⟨_, rfl, bytes_arr ..⟩) r₁₄ r₁₅ fun k s n m => ⟨fun j _ => ⟨0, ?_⟩, fun l hl j _ => ⟨0, ?_⟩⟩
  · simp [marked, bytes_append]
  · intro y hy; cases hy; simp [padding_length]
  · show (Rule.masked 3 3).value (again (echoed k (label "digit"))) _ < 3
    rw [digits]; split <;> simp [Rule.masked]
  · show Rule.modq.value (again (echoed k (label l))) _ < q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> rw [other (by decide +kernel), again_nil] <;> simp [Rule.modq, q]
theorem marked_correct : Correct marked := fun a b => by
  show read32 (.ofFn (fix 32 (.ofFn (fix 1568 (.ofFn b.2 ++ padding))))) = read32 (.ofFn b.2)
  rw [ofFn_fix_take (x := .ofFn b.2 ++ padding) (by simp [padding_length]), List.take_of_length_le (by simp [padding_length]),
    ofFn_fix_take (by simp), List.take_left' List.length_ofFn]
theorem marked_takes : Takes marked := ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => by cases e⟩
theorem marked_reads {D e K} (f : D.Fw = Nunatak.Engine.Labels.wireDesign e e Engine.Exchange.padLen K)
    (one : Injective fun k => (Nunatak.Whole.rawOf Engine.Exchange.padLen K k 0).1) :
    Reads (B := marked) D e e K (records marked) := ⟨marked_takes, expands _ fun _ _ => by simp [marked, HH], f, one⟩
theorem marked_pair (k s) : (record marked k s).pair = k := by
  show read32 (Mldsa.read (again (echoed (str32 k) (label "pair"))) 0 32) = k
  have l : (str32 k).length = 32 := by simp [str32]
  have e : str32 k = .ofFn (fix 32 (str32 k)) := ((ofFn_fix_take l.ge).trans (List.take_of_length_le l.le)).symm
  have m : (Mldsa.read (again (str32 k)) 0 32).length = 32 := List.length_ofFn
  rw [echoed, if_pos rfl, ← List.take_of_length_le m.le, ← ofFn_fix_take m.ge, e, fix_again (by omega), ← e, read32_str32']
theorem marked_rho (k s) : (record marked k s).rho = 0 := by
  show fix 32 (Mldsa.read (again (echoed (str32 k) (label "rho"))) 0 32) = 0
  rw [other (by decide +kernel), again_nil]; decide
theorem marked_digit (k s) : (record marked k s).digit = fun _ => if str32 k = List.replicate 32 1 then 1 else 0 := by
  funext e
  show ((digitRule.kept (again (echoed (str32 k) (label "digit"))) 0 e.val : ℕ) : ZMod 3) = _
  rw [digits, Rule.kept]
  split <;> simp [Rule.masked]
/-- The coins of the corrupt party 2: the mark toward party 1. -/
def marking : Party → (kem marked).Coins := fun j => (0, fun _ => if j = 1 then 1 else 0)
theorem key_zero (C : Game.Outside marked) (T n fresh) :
    let K := keyAt marked (session 2 (.refl _) n marking C T fresh fun _ _ => (0, 0))
    K.a = (0, expandA 0) ∧ K.s = 0 := by
  intro K
  let S := session 2 (.refl _) n marking C T fresh fun _ _ => (0, 0)
  have coins (p) := joint_coins (B := marked) (update (fun _ _ => (0, 0)) 2 marking) (C.H T.1 n marking) p
  have key (p) : S.key p = Honest.secretOf (all C T.1 2 (fun _ _ => (0, 0)) n marking) seeds p :=
    (congrArg (·.pair) (congrFun (congrFun (record_all _) _) _)).trans (marked_pair ..)
  have k₀ : str32 (S.key 0) = List.replicate 32 1 := by
    rw [key]; show str32 (read32 (.ofFn (coinsOf _ (seeds 2) 1).2)) = _
    rw [coins, str32_read32' List.length_ofFn]; rfl
  have k₁ : str32 (S.key 1) ≠ List.replicate 32 1 := by
    rw [key]; show str32 (read32 (.ofFn (coinsOf _ (seeds 2) 0).2)) ≠ _
    rw [coins, str32_read32' List.length_ofFn]; decide
  have k₂ : str32 (S.key 2) ≠ List.replicate 32 1 := by
    rw [key]; show str32 (read32 (.ofFn (coinsOf _ (seeds 1) 0).2)) ≠ _
    rw [coins, str32_read32' List.length_ofFn]; decide
  have r : S.rho marked = 0 := by simp only [Honest.Session.rho, Honest.Session.recAt, marked_rho]; rfl
  refine ⟨congrArg (fun x => (x, expandA x)) r, ?_⟩
  have d : (S.R marked 0).digit + (S.R marked 1).digit + (S.R marked 2).digit = fun _ => 1 := by
    show (record marked (S.key 2) _).digit + (record marked (S.key 1) _).digit + (record marked (S.key 0) _).digit = _
    rw [marked_digit, marked_digit, marked_digit, if_pos k₀, if_neg k₁, if_neg k₂]; rfl
  show Honest.keyOf ((S.R marked 0).digit + (S.R marked 1).digit + (S.R marked 2).digit) = 0
  rw [d]
  have one (j : ℕ) (h : j < 2816) : Honest.keyAt (fun _ => 1) j = 0 := by
    simp only [Honest.keyAt, Nunatak.Engine.Keygen.digitAt, dif_pos (show 2 * j < 5632 by omega),
      dif_pos (show 2 * j + 1 < 5632 by omega)]; rfl
  exact Prod.ext (funext fun i => one _ (by omega)) (funext fun i => one _ (by omega))
theorem le_chance {B : Keygen.Hashes} {C : Game.Outside B} {D c strong} {A : Adversary B} {x : ENNReal}
    (h : ∀ T, Game.Points B T.1 → x ≤ Code.odds (game C D T c strong A)) : x.toReal ≤ chance C D c strong A := by
  have le (T) : ENNReal.ofReal (world.Pr (game C D T c strong A)) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
    (iInf_le_of_le le (by simp))))) (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_)
  refine le_trans (by simp) (lintegral_mono_ae (μ := tables B) (f := fun _ => x) ?_)
  exact (Measure.quasiMeasurePreserving_fst.ae (Game.points (B := B))).mono fun T p =>
    ((h T p).trans (Env.ofReal_pr _ _).ge).trans (hu T)
theorem two_draws {α β : Type} (l : PMF α) (l' : PMF β) (k : α → β → world.Prog Prop) (a b) (h : Leaves id (k a b)) :
    l a * l' b ≤ Code.odds (sample l >>= fun x => sample l' >>= fun y => k x y) := by
  rw [← id_map (sample l >>= _)]
  refine le_trans ?_ ((ENNReal.le_tsum a).trans (Code.odds_draw id l _).ge)
  refine mul_le_mul_right (le_trans ?_ ((ENNReal.le_tsum b).trans (Code.odds_draw id l' _).ge)) _
  exact (mul_one _).ge.trans (mul_le_mul_right (Code.odds_of_leaves h).ge _)
theorem won : Won := fun W => by
  obtain ⟨σ, l, e⟩ := Refine.Nunatak.Witness.zero_verifies
  obtain ⟨D₀⟩ := Refine.Nunatak.Witness.wholeOutside
  let o : Output := ⟨.from (unbytes [0, 0]) (by rw [unbytes_length]; scalar_tac), .from (unbytes σ) (by rw [unbytes_length]; scalar_tac)⟩
  have t := marked_takes
  obtain ⟨_, _, D₁, e₀, K, _, R, -⟩ := met
  refine ⟨marked, outside _ (marked_runs D₀.sign), 0, marking, o, marked_correct, ⟨D₁, e₀, K, _, marked_reads R.2.2.1 R.2.2.2⟩,
    fun _ _ _ => by show Prog.Calls _ (Prog.ret o) _; trivial, fun D strong => ?_⟩
  generalize outside _ (marked_runs D₀.sign) = C
  refine lt_of_lt_of_le (ENNReal.toReal_pos (a := unif (Party → Str32) 0 * unif (Party → Party → (kem marked).Coins) fun _ _ => (0, 0))
    (mul_ne_zero (PMF.mem_support_uniformOfFintype _) (PMF.mem_support_uniformOfFintype _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))) (le_chance fun T P => ?_)
  obtain ⟨st, w, e₁, d⟩ := first_eq (c := 2) (ρ := .refl _) (n := 0) (cs := marking) (C := C) W P t marked_correct fun _ _ => pure o
  unfold game
  erw [e₁]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine two_draws _ _ _ _ _ ?_
  obtain ⟨-, u, hu, v, hv, one, -⟩ := d 0 fun _ _ => (0, 0)
  obtain ⟨a, s⟩ := key_zero C T 0 0
  rw [if_neg List.not_mem_nil, Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  refine .inr (.inr fun pk x => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [handOver, State.find] at f⟩)
  rw [a, s, image_zero] at x
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk o.msg o.sig default).2.2
  show mldsa.verify.verify_internal _ _ o.msg o.sig ≠ _
  rw [eb, hb.2 (by simpa [o, x, Mldsa.par, expandA] using e)]
  simp
theorem refused_fails (key : Key) (o : Output) : Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of key.1 key.2).encode
    (bytes (refused key o).msg.val) (bytes (refused key o).sig.val) ≠ some true := fun x => by
  unfold refused at x
  split at x
  · have l : (bytes (Slice.new U8).val).length ≠ Fips204.ml65.sigLen := by decide +kernel
    rw [Fips204.verifyInternal, Fips204.verifyMu, if_pos (.inr l)] at x
    cases x
  · exact ‹¬ _› x
theorem loses : Loses := fun W B C D T c ρ n cs strong out P t k => by
  refine Code.leaves_bind (ended W P t k _) ?_
  rintro ⟨⟨_, st⟩, w, _⟩ ⟨rfl, rfl, S, wb, u, hu, v, hv, one, -, a, b⟩
  dsimp only
  rw [if_neg List.not_mem_nil, Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  let Y : Whole.Scene := ⟨D, T.2, Nunatak.Whole.corrupt c, keyAt B S, S.key, S.key, Engine.Exchange.coded⟩
  have J := (joint_made (Y := Y) W P rfl one a b).signing.whole
  have bad := refused_fails ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) (out ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s))
  show ¬ (w.broke = true ∨ Code.wins _ _ strong (refused _ (out ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s))) (handOver c u v))
  generalize refused _ _ = o at bad ⊢
  rintro (x | x | x)
  · rw [show w.broke = false from wb] at x; cases x
  · rw [show (handOver c u v).broke = false from J] at x; cases x
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 u.pk.deref u.pk.deref o.msg o.sig default).2.2
    have e : bytes u.pk.deref.val = (PK.of (keyAt B S).a (image (keyAt B S).a.2 (keyAt B S).s)).encode := by simpa using one.1.1.2.1
    refine (x u.pk.deref e).1 ?_
    rw [er]
    cases r
    · rfl
    · have := hr.1 rfl
      rw [e] at this
      exact (bad this).elim
theorem some_of_sim {α β : Type} {R : α → β → Prop} {Bad p q} (h : Code.Sim R Bad p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → F b → E a) (s : Whole.Some' (fun b => F b ∧ ¬ Bad b) q) : Whole.Some' E p := by
  induction h with
  | ret r => exact i _ _ r s.1
  | draw l _ ih => exact s.imp fun b x => ⟨x.1, ih b x.2⟩
  | @bad p q b =>
    exfalso
    induction q with
    | ret a => exact s.2 b
    | draw l k ih => obtain ⟨x, -, y⟩ := s; exact ih x (b x) y
    | ask x => exact x.elim
theorem on_code {B : Keygen.Hashes} {C : Game.Outside B} {D T c K k} {α : Type} (q : Whole.Net α) (w s) :
    (q.via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B α).serve (fun
      | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c (· = k) m s.1
      | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host D T.2 (Nunatak.Whole.corrupt c) K m s.2) (w, s) =
    (fun r => (r.1, w, r.2)) <$> q.serve (Whole.host D T.2 (Nunatak.Whole.corrupt c) K) s := by
  rw [← serve_snd]
  refine (serve_via ..).trans ?_
  congr 1
  funext x s
  exact serve_call ..
open _root_.Nunatak.Engine in
theorem flat_apart (e : B32 ≃ GF) (O : Oracles) (s : Sid) {a b : B32} (x : Engine.b32Bytes a = Engine.b32Bytes 0)
    (y : Engine.b32Bytes b ≠ Engine.b32Bytes 0) (c : B32) : let F := Engine.recordsFrom e (fun k _ l _ _ => Whole.byteOf k l) O
    (keysOf 0 (F a s).1 ++ keysOf 1 (F b s).1 ++ keysOf 2 (F c s).1).Nodup := by
  have link (k) : Whole.byteOf k (Labels.ascii Labels.Label.linkMac.text) = if k = Engine.b32Bytes 0 then 3 else 4 := rfl
  show List.Nodup [Labels.bitsAt (fun _ => Whole.byteOf (Engine.b32Bytes a) (Labels.ascii Labels.Label.linkMac.text)) 0 256,
    Labels.bitsAt (fun _ => Whole.byteOf (Engine.b32Bytes b) (Labels.ascii Labels.Label.linkMac.text)) 0 256,
    Labels.bitsAt (fun _ => 1) 0 256, Labels.bitsAt (fun _ => 255) 0 256]
  rw [link, link, if_pos x, if_neg y]
  exact List.Nodup.of_map (fun f => (f 0, f 1, f 2)) (by decide)
section Telling
open _root_.Nunatak.Engine _root_.Nunatak.Engine.Labels Refine.Nunatak.Engine
/-- The byte of each stream but that of the link's MAC key: 0 where signing reads it, and else the byte of the flat streams. -/
def byteAt (k : PairKey) (l : Bytes) : Fin 256 :=
  if l ∈ [Label.nonce, .attempt, .eta, .chi, .keyMasks, .etaKey, .tagMasks].map (Labels.ascii ·.text) then 0
  else Whole.byteOf (b32Bytes k) l
/-- A function in place of KMAC that shows the key in the stream of the link's MAC key. -/
def telling (k : PairKey) (x : Bytes × ℕ) : Fin 256 :=
  if x.1.getD 74 0 = 111 then (b32Bytes k).getD x.2 0 else byteAt k ((x.1.drop 66).take (x.1.length - 70))
theorem telling_at (k : PairKey) (s : Sid) (l : Label) (n i : ℕ) : telling k (input s l n, i) =
    if l = .onlineMac then (b32Bytes k).getD i 0 else byteAt k (Labels.ascii l.text) := by
  have two := (by decide +kernel : ∀ l : Label, (Fips204.Keccak.leftEncode (Labels.ascii l.text).length).length = 2) l
  have head : (bytesOf (n := 64) s ++ Fips204.Keccak.leftEncode (Labels.ascii l.text).length).length = 66 := by
    rw [List.length_append, two, bytesOf, List.length_ofFn]
  have cut : ((input s l n).drop 66).take ((input s l n).length - 70) = Labels.ascii l.text := by
    rw [input, List.append_assoc, List.drop_left' head, List.take_left']
    simp only [List.length_append, head, List.length_map, List.length_range]
    omega
  simp only [telling, input_mark, cut]
/-- The expansions that these streams give. -/
def told (e : B32 ≃ GF) : Oracles :=
  let f : Flow := fun _ => 0
  ⟨realOracles.mac, fun _ _ _ => nonceOf f, fun _ _ _ => attemptOf f, fun _ _ _ j => ((f j).val : ZMod 16),
    fun _ _ _ => (Labels.elemAt e f 0, Labels.elemAt e f 32), fun _ _ _ => (fun r => residue f r, fun r => residue f (9 + r.val)),
    fun _ _ r => (fun j => residue f (2816 * r.val + j.val), fun j => residue f (2816 * r.val + 1280 + j.val)),
    fun _ _ k r => residue f (9 * k.val + r.val), fun k _ => fix 32 k⟩
theorem byteAt_eq (k : PairKey) (l : Label) : byteAt k (Labels.ascii l.text) =
    if l ∈ [Label.nonce, .attempt, .eta, .chi, .keyMasks, .etaKey, .tagMasks] then 0 else Whole.byteOf (b32Bytes k) (Labels.ascii l.text) :=
  if_congr ((by decide +kernel : ∀ l : Label, Labels.ascii l.text ∈ [Label.nonce, .attempt, .eta, .chi, .keyMasks, .etaKey, .tagMasks].map
    (Labels.ascii ·.text) ↔ l ∈ [Label.nonce, .attempt, .eta, .chi, .keyMasks, .etaKey, .tagMasks]) l) rfl rfl
attribute [local irreducible] telling in
theorem told_seed (e : B32 ≃ GF) (k : PairKey) (s : Sid) : Labels.design (F := gfField) (M := etaMac) e e telling k s =
    seedOfFlows e (fun k _ l _ _ => Whole.byteOf k l) (told e) (b32Bytes k) s := by
  have plain := shown_seed e k s
  unfold Labels.design at plain ⊢
  rw [showing_eq] at plain
  rw [show (fun l n i => telling k (input s l n, i)) = _ from funext fun l => funext fun n => funext (telling_at k s l n)]
  simp only [seedOfFlows, Labels.seedOf, Seed.mk.injEq, reduceCtorEq, if_false, if_true, true_and, and_true, shown, told, byteAt_eq,
    List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, or_self] at plain ⊢
  exact ⟨plain.1, rfl⟩
attribute [local irreducible] telling input in
theorem told_eq (e : B32 ≃ GF) : wireDesign (F := gfField) (M := etaMac) e e Exchange.padLen telling =
    recordsFrom e (fun k _ l _ _ => Whole.byteOf k l) (told e) :=
  funext fun k => funext fun s => Prod.ext (told_seed e k s) (funext fun i => funext fun n => funext fun j =>
    (telling_at k s (.pad i) n j).trans ((if_neg nofun).trans ((byteAt_eq ..).trans (if_neg (by simp)))))
theorem telling_one : Injective fun k => (Nunatak.Whole.rawOf Exchange.padLen telling k 0).1 := fun k k' h => by
  refine b32Bytes_inj (List.ext_getElem (by simp only [b32Bytes_length]) fun i a b => ?_)
  have l : i < 32 := b32Bytes_length k ▸ a
  have := congrFun h ⟨.onlineMac, ⟨0, by decide⟩, ⟨i, l⟩⟩
  simp only [Nunatak.Whole.rawOf, Nunatak.Whole.address, telling_at, if_true] at this
  simpa [List.getD_eq_getElem?_getD, a, b] using this
end Telling
/-- Coins of the honest parties that give the signers' pair keys with the dealer 0 apart. -/
def parted : Party → Party → (kem marked).Coins := fun i _ => (0, fun _ => if i = 2 then 1 else 0)
theorem parted_keys (C : Game.Outside marked) (T ρ) : let S := session 0 ρ 0 (fun _ => (0, 0)) C T 0 parted
    Engine.b32Bytes (S.key 1) ≠ Engine.b32Bytes 0 ∧ Engine.b32Bytes (S.key 2) = Engine.b32Bytes 0 ∧ Code.Alive (keyAt marked S) := by
  intro S
  have cs (p) := joint_coins (B := marked) (update parted 0 fun _ => (0, 0)) (C.H T.1 0 fun _ => (0, 0)) p
  have key (p) : S.key p = Honest.secretOf (all C T.1 0 parted 0 fun _ => (0, 0)) seeds p :=
    (congrArg (·.pair) (congrFun (congrFun (record_all _) _) _)).trans (marked_pair ..)
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; show str32 (read32 (.ofFn (coinsOf _ (seeds 2) 0).2)) ≠ _
    rw [cs, str32_read32' List.length_ofFn]; decide +kernel
  · rw [key]; show str32 (read32 (.ofFn (coinsOf _ (seeds 1) 0).2)) = _
    rw [cs, str32_read32' List.length_ofFn]; decide +kernel
  · have r : S.rho marked = 0 := by simp only [Honest.Session.rho, Honest.Session.recAt, marked_rho]; rfl
    show (Fips204.expandA _ _ _ (.ofFn (S.rho marked))).isSome = true
    rw [r]; exact Refine.Nunatak.Witness.seed_zero
theorem dealt_at (W : Words64) {e} {D : Whole.Outside} (x : D.Fw = Engine.recordsFrom e (fun k _ l _ _ => Whole.byteOf k l) (told e))
    (C : Game.Outside marked) (ρ T) (P : Game.Points marked T.1) :
    0 < world.Pr ((fun r => Holding Refine.Nunatak.Witness.plan₁ Whole.once.roles r ∧ ∃ y ∈ r, Code.Alive y.1) <$> ending (Whole.once.roles 0)
      C D T (dealer (Whole.once.roles 0) ρ 0 (fun _ => (0, 0)) D Refine.Nunatak.Witness.plan₁ Whole.once.roles)) := by
  have t := marked_takes
  refine Whole.pr_pos ?_
  rw [show Whole.once.roles 0 = 0 from rfl]
  obtain ⟨st, w, e₁, d⟩ := first_eq (c := 0) (ρ := ρ) (n := 0) (cs := fun _ => (0, 0)) (C := C) W P t marked_correct _
  unfold ending
  erw [e₁]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, parted, PMF.mem_support_uniformOfFintype _, ?_⟩
  obtain ⟨-, u, hu, v, hv, one, own, a, b⟩ := d 0 parted
  obtain ⟨k₁, k₂, alive⟩ := parted_keys C T ρ
  generalize session 0 ρ 0 (fun _ => (0, 0)) C T 0 parted = S at one own a b k₁ k₂ alive
  let Y : Whole.Scene := ⟨D, T.2, Nunatak.Whole.corrupt 0, keyAt marked S, S.key, S.key, Engine.Exchange.coded⟩
  have same (p) : Y.key p = S.key p := ite_self _
  have Fa : Y.Fair := ⟨fun p => congrArg Engine.b32Bytes (same p).symm, rfl⟩
  show Whole.Some' _ (match kept _ 0 (0 + 1), kept _ 0 (0 + 2) with | some u, some v => _ | _, _ => _)
  rw [Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  dsimp only [dealer, follower]
  erw [on_code (C := C) (D := D) (T := T) (c := 0) (K := keyAt marked S) (k := 0)]
  rw [serve_map, Functor.map_map, Functor.map_map, ← bind_pure_comp]
  refine Whole.some_bind (some_of_sim (Whole.sim_serve (Whole.moves W Y Fa).1 _ (Whole.dealing_calls ..) (n := 0) (by norm_num)
    (joint_made W P rfl one a b)) (fun a b r f => ?_) (Whole.some_dealing (Y := Y) alive Whole.once_plan Whole.once_ok rfl rfl
      (fun p hp => ⟨(own p hp).1.trans (same p).symm, (own p hp).2⟩) fun n₁ n₂ => ?_))
  · obtain ⟨-, _, J⟩ := r
    exact ⟨holding J rfl fun _ => f.2, _, rfl, alive⟩
  · simp only [Whole.keysAt, Whole.Scene.seed, same]
    rw [show Y.C.Fw = _ from x]
    exact flat_apart e _ _ k₂ k₁ _
theorem dealt : Dealt := fun W => by
  obtain ⟨e, bits⟩ := Engine.isBits
  obtain ⟨D, x⟩ := Whole.flat_outside_at bits (told e)
  exact ⟨marked, outside _ (marked_runs D.sign), D, 0, fun _ => (0, 0), _, _,
    ⟨e, telling, _, marked_reads (x.trans (told_eq e).symm) telling_one⟩, marked_correct, Whole.once_plan, Whole.once_ok, rfl,
    fun ρ T P => dealt_at W x _ ρ T P⟩

end Refine.Nunatak.Joined.Witness
