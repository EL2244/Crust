import Refine.Nunatak.Witness.JoinedSigned
import Refine.Nunatak.Witness.Dealing
/-!
# After the hand-over the game with signed replies serves batches and signing

The follower of Witness/JoinedSigned now plays any network q on the named key. Each win or loss of the game is then one of the host of Statement.Whole
on the parties of the hand-over, so no move of a batch or of signing is barred, and the counts of the bound are those of q. One
network wins that outputs a passing pair only after an honest party has answered sign, where a refusal is an answer, and a follower loses
that outputs a pair which the verifier refuses. These three claims hold up to the chance that a decapsulation of the run fails or that a signer may fail on its reply of round 1, which is not valued for
ML-KEM or ML-DSA. No batch or signature is completed here.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Signed.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut_via)
open _root_.Nunatak.Whole (corrupt)
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Joined.Witness (Passes keyAt the_key marked markedExt)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output Alive)
open Refine.Nunatak.Whole (Net)

variable {B : Keygen.Hashes} {Γ : Scheme} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- The follower, with the network q as its second stage. -/
def player (a b : Fin 2) (q : Key → Net Output) : Stages B Γ :=
  { follower c ρ n cs a b fun _ => ⟨.new U8, .new U8⟩ with
    rest := fun _ key _ => (q key).via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) }
/-- Asks party p to sign, and takes a pair that passes only if p replies or refuses. -/
def gate (p : Party) (roles : nunatak.Roles) (key : Key) : Net Output := do
  let r ← Whole.play' (.step (.sign p roles (.new U8) (.new U8) 1#usize))
  pure (if r.isSome then (the (Passes key)).getD ⟨.new U8, .new U8⟩ else ⟨.new U8, .new U8⟩)
/-- The shares that the pair kept in the state s are parts of the key K. -/
def Named (a b : Fin 2) (s : State B Γ) (u v : nunatak.keygen.Share) (K : Keys) : Prop :=
  u ∈ kept s.w.plain a (c + 1) ∧ v ∈ kept s.w.plain b (c + 2) ∧ OneKey c u v K
/-- The chance, over the draws of the two runs, that one of the three decapsulations among the pair and c misses its secret, or that an
honest signer may give no valid signature on its reply of round 1. -/
def failing (C : Linked.Outside B) (T : Game.Tables B × Whole.Tables) (keys : Identity) (ks : Party → Γ.PK × Γ.SK) (a b : Fin 2) : ℝ :=
  world.Pr ((¬ Serves c ρ n cs C T keys ks (Nunatak.Whole.Bound.pairAt c (Nat.pair a b)) ·) <$> draws B)
/-- **The second stage is the host of batches and signing** on the parties of the hand-over, up to failing. -/
def Hosts : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) D T (c : Party) (keys : Identity)
  (ks : Party → Γ.PK × Γ.SK) ρ n cs (a b : Fin 2) q strong
  (E : nunatak.keygen.Share → nunatak.keygen.Share → Keys → Prop → Prop), Game.Points B T.1 → Takes B → Keyed keys →
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) →
  (∀ u v K, OneKey c u v K → Joined.Witness.Made C.toOutside T K (c + 1) u → Joined.Witness.Made C.toOutside T K (c + 2) v →
    Leaves (fun r => E u v K (Code.wins (corrupt c) K strong r.1 r.2))
      ((q (K.a, image K.a.2 K.s)).serve (Whole.host D T.2 (corrupt c) K) (handOver c u v))) →
  world.Pr ((fun r => ¬ ∃ u v K, Named c a b r.2 u v K ∧ E u v K r.1) <$>
    (play C D T c (fun i => (ks i).1) keys Set.univ strong (player c ρ n cs a b q)).via fun y => Γ.sign (ks y.1).2 y.2) ≤
    failing c ρ n cs C T keys ks a b
/-- **A win through a reply**, up to failing. If ExpandA ends within its bound on the named key and some pair passes under it, gate wins at
each honest party. The call is played, and may be refused, or it does not return, which is a win too. -/
def Answers : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) D T (c : Party) (keys : Identity)
  (ks : Party → Γ.PK × Γ.SK) ρ n cs (a b : Fin 2) strong p roles, p ≠ c → Game.Points B T.1 → Takes B → Keyed keys →
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) →
  world.Pr ((fun r => ¬ ∃ u v K, Named c a b r.2 u v K ∧ (Alive K → (∃ o, Passes (K.a, image K.a.2 K.s) o) → r.1)) <$>
    (play C D T c (fun i => (ks i).1) keys Set.univ strong (player c ρ n cs a b (gate p roles))).via fun y => Γ.sign (ks y.1).2 y.2) ≤
    failing c ρ n cs C T keys ks a b
/-- **An honest run is no win**, up to failing. The follower picks any pair for the key, and gives the empty pair in its place if
FIPS 204's verifier accepts the pick. -/
def LosesUpTo : Prop := Words64 → ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) D T (c : Party) (keys : Identity)
  (ks : Party → Γ.PK × Γ.SK) ρ n cs (a b : Fin 2) strong (out : Key → Output), Game.Points B T.1 → Takes B → Keyed keys →
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) →
  world.Pr ((fun r => r.1 ∨ r.2.forged.isSome) <$> (play C D T c (fun i => (ks i).1) keys Set.univ strong
    (follower c ρ n cs a b fun key => Joined.Witness.refused key (out key))).via fun y => Γ.sign (ks y.1).2 y.2) ≤
    failing c ρ n cs C T keys ks a b
/-- **The chance failing is 0** for a KEM that never fails and signers that always sign. **It is below 1**, for all keys, at a point
where the KEM fails on some coins, no signer signs every message, and the game's list of keys can be distinct and short. -/
def Spared : Prop := (∀ (B : Keygen.Hashes) (Γ : Scheme) c ρ n cs C T keys (ks : Party → Γ.PK × Γ.SK) a b,
    Correct B → (∀ i ≠ c, Signs (ks i)) → failing (B := B) c ρ n cs C T keys ks a b = 0) ∧
  ∃ (B : Keygen.Hashes) (Γ : Scheme) (C : Linked.Outside B) (cs : _),
    Takes B ∧ (∀ pk m σ, NoDraw (Γ.verify pk m σ)) ∧ ¬ Correct B ∧ (∀ k : Γ.PK × Γ.SK, ¬ Signs k) ∧
    ∀ c, (∃ enc own, 0 < listed (Γ := Γ) c enc own) ∧
      ∀ ρ n T keys (ks : Party → Γ.PK × Γ.SK) a b, failing c ρ n cs C T keys ks a b < 1
/-- **The counts are those of the network**, up to 2^20 - 1 calls of the parties. The dealer's network for one batch makes at most 47. -/
def Budgets : Prop := (∀ (B : Keygen.Hashes) (Γ : Scheme) c ρ n cs a b (q : Key → Net Output) m d o T,
    (∀ key, (q key).Calls Whole.Move.calls (2 ^ 20 - 1) ∧ (q key).Calls Whole.Move.starts m ∧ (q key).Calls Whole.Move.batch d ∧
      (q key).Calls (!·.calls) o ∧ Whole.Delivers (q key) T) →
    let A : Stages B Γ := player c ρ n cs a b q
    A.Short ∧ A.Makes 2 2 20 2240 m d o 20 ∧ ∀ x key, Carries (A.rest x key true) T) ∧
  ∀ Fw key keys pieces plan roles, (Whole.dealing Fw key keys pieces plan roles).Calls Whole.Move.calls 47

variable {c ρ n cs} {C : Linked.Outside B} {D : Whole.Outside} {T : Game.Tables B × Whole.Tables}
theorem on_host {α σ : Type} {K} {g : (m : Run B Γ ⊕ Whole.Move) → σ × Code.State → Signing Γ (Two Run.Reply Whole.Move.Reply m × σ × Code.State)}
    (hg : ∀ m s, g (.inr m) s = (fun r => (r.1, s.1, r.2)) <$> Nunatak.Engine.Keygen.Signed.shut (Whole.host D T.2 (corrupt c) K m s.2))
    (ks : Party → Γ.PK × Γ.SK) (q : Net α) (s : σ) (b) :
    ((q.via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B Γ α).serve g (s, b)).via (signer ks) =
      (fun r => (r.1, s, r.2)) <$> q.serve (Whole.host D T.2 (corrupt c) K) b := by
  induction q generalizing b with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun x => ih x b)
  | ask m f ih =>
    show ((g (.inr m) (s, b) >>= _ : Signing Γ _).via _) = _ <$> (Whole.host D T.2 (corrupt c) K m b >>= _)
    have e {β : Type} (p : world.Prog β) : (Nunatak.Engine.Keygen.Signed.shut p : world.Prog β) = p := by
      induction p with
      | ret => rfl
      | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
      | ask x => exact x.elim
    rw [hg, via_bind, via_map]
    erw [shut_via, e]
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
theorem hosts : Hosts := fun W B Γ C D T c keys ks ρ n cs a b q strong E P t Y V h => by
  refine After.chance ?_
  unfold play
  erw [via_bind]
  refine (ready_after W P t Y V a b fun _ => ⟨.new U8, .new U8⟩).bind ?_
  rintro ⟨⟨_, _⟩, s⟩ ⟨rfl, f, y, x, wb, win, u, hu, v, hv, one, m₁, m₂⟩
  dsimp only
  rw [if_neg (not_not.2 ⟨win, trivial⟩), Option.mem_def.1 hu, Option.mem_def.1 hv]
  dsimp only
  rw [the_key one]
  dsimp only [player]
  erw [via_bind]
  erw [on_host (D := D) (T := T) (c := c) (fun _ _ => rfl) ks]
  erw [bind_map_left]
  refine Code.leaves_bind (h u v _ one m₁ m₂) fun r e => ⟨u, v, _, ⟨(Bound.Witness.run_pair a b).1 ▸ hu, (Bound.Witness.run_pair a b).2.1 ▸ hv, one⟩, ?_⟩
  have : (s.w.broke = true) = False := eq_false (by rw [show s.w.broke = false from wb]; nofun)
  simpa only [this, false_or] using e
theorem answers : Answers := fun W B Γ C D T c keys ks ρ n cs a b strong p roles hp P t Y V => by
  refine hosts W B Γ C D T c keys ks ρ n cs a b _ strong (fun _ _ K w => Alive K → (∃ o, Passes (K.a, image K.a.2 K.s) o) → w) P t Y V
    fun u v K one m₁ m₂ => ?_
  have made {j y} (h : Joined.Witness.Made C.toOutside T K j y) (live : Alive K) : ∃ x, Code.value (nunatak.party.Party.from_share y) = some (some x) := by
    obtain ⟨n, cs, st, sh, I, O, -⟩ := h
    obtain ⟨r, run, a, -⟩ := spec_imp_exists ((@Keygen.generates W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.2.1 D.O _ y st sh
      Code.noNotes I O rfl rfl)
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (a.2 live)
    exact ⟨x, by rw [run, Code.value_ok]⟩
  unfold gate Whole.play'
  rw [serve_seq, serve_call]
  show Leaves _ (pure _)
  intro live pass
  obtain ⟨x, ex⟩ : ∃ x, (handOver c u v).party p = some x := by
    obtain ⟨x₁, e₁⟩ := made m₁ live
    obtain ⟨x₂, e₂⟩ := made m₂ live
    simp only [handOver, if_neg hp]
    split
    exacts [⟨x₁, by rw [e₁]; rfl⟩, ⟨x₂, by rw [e₂]; rfl⟩]
  obtain ⟨o, eo, po⟩ := Whole.the_holds pass
  have l : ¬ 2 ^ 30 ≤ (Slice.new U8).val.length := by decide +kernel
  have l' : ¬ 2 ^ 29 ≤ (Slice.new U8).val.length := by decide +kernel
  have nc : ¬ ((corrupt c).active = true ∧ (corrupt c).party = p) := fun z => hp z.2.symm
  simp only [Whole.long, l, l', if_false, Option.elim_none, Code.steps, Code.act, ex, nc]
  cases e : Code.value _ with
  | none => exact .inl rfl
  | some z =>
    obtain ⟨r, x', l⟩ := z
    rcases r with r | r <;> simp only [Option.isSome_some, if_true, Option.mem_def.1 eo, Option.getD_some] <;>
      exact .inr fun pk x => ⟨po pk x, fun ⟨j, r, f, _⟩ => by cases f⟩
theorem losesUpTo : LosesUpTo := fun W B Γ C D T c keys ks ρ n cs a b strong out P t Y V => by
  refine le_of_eq_of_le (congrArg (fun E => world.Pr (E <$> _)) (funext fun _ => propext not_not.symm)) (After.chance ?_)
  refine (follower_after W P t Y V a b _ (Set.mem_univ _)).mono ?_
  rintro r ⟨f, y, x, u, v, one, m₁, m₂, e⟩
  generalize Joined.Witness.session c ρ n cs C.toOutside T y x = S at one m₁ m₂ e
  let Z : Whole.Scene := ⟨D, T.2, corrupt c, keyAt B S, S.key, S.key, Engine.Exchange.coded⟩
  have J := (Joined.Witness.joint_made (Y := Z) W P rfl one m₁ m₂).signing.whole
  have bad := Joined.Witness.refused_fails ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s)
    (out ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s))
  generalize Joined.Witness.refused _ _ = o at bad e
  rintro (x | x)
  swap
  · rw [show r.2.forged = none from f] at x; cases x
  rcases e.1 x with x | x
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
/-- The stand-in marked, with a decapsulation that misses under the seed of ones. -/
def flawed : Keygen.Hashes := { marked with
  decaps dk ct := .ofFn (fix 32 (if dk = List.replicate 64 1 then [1] else ct)) }
def flawedExt (K : nunatak.Ext) : nunatak.Ext := { markedExt K with
  ext_decapsulate := fun dk ct =>
    ok (some ⟨arr 32#usize (fix 32 (if bytes dk.val = List.replicate 64 1 then [1] else bytes ct.val))⟩) }
theorem flawed_runs (K : nunatak.Ext) : @Keygen.Runs (flawedExt K) flawed := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, -, r₁₄, r₁₅, r₁₆⟩ := Joined.Witness.marked_runs K
  exact @Keygen.Runs.mk (flawedExt K) flawed r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂
    (fun _ _ _ => (spec_ok _).2 ⟨_, rfl, bytes_arr ..⟩) r₁₄ r₁₅ r₁₆
/-- A toy that signs every message but the empty one. -/
def shy : Scheme := { toy true with sign _ m := pure (if m = [] then none else some m) }
theorem misses_lt {α : Type} (l : PMF α) (k : α → world.Prog Prop) (a) (h : l a ≠ 0) (x : Code.odds (k a) < 1) :
    Code.odds (sample l >>= k) < 1 := by
  rw [← id_map (sample l >>= k)]
  refine (Code.odds_draw id l k).trans_lt (lt_of_lt_of_eq ?_ l.tsum_coe)
  simp only [id_map]
  have le (y) : l y * Code.odds (k y) ≤ l y := (mul_le_mul_right (PMF.coe_le_one _ _) _).trans_eq (mul_one _)
  exact ENNReal.tsum_lt_tsum (i := a) (ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum le).trans_eq l.tsum_coe)) le
    ((ENNReal.mul_lt_mul_right h (PMF.apply_ne_top _ _) x).trans_eq (mul_one _))
theorem spared : Spared := by
  refine ⟨fun B Γ c ρ n cs C T keys ks a b k S => congrArg ENNReal.toReal (Code.odds_of_never
    (Code.leaves_mono (Code.leaves_true _) fun d _ => not_not_intro (serves ks k S _ d))), ?_⟩
  obtain ⟨D⟩ := Refine.Nunatak.Witness.wholeOutside
  refine ⟨flawed, shy, publicOutside _ (flawed_runs D.sign), fun _ => (0, 0), Joined.Witness.marked_takes, fun _ _ _ => trivial,
    fun k => ?_, fun _ S => ?_, fun c => ⟨(met.2.1 true c).2, fun ρ n T keys ks a b => ?_⟩⟩
  · have e : read32 (.ofFn (fix 32 [1])) = read32 (.ofFn (0 : Fin 32 → Fin 256)) := by
      refine Eq.trans ?_ (k (fun _ => 1, 0) (0, 0))
      exact congrArg (fun x => read32 (.ofFn (fix 32 x))) (if_pos (by decide)).symm
    revert e
    decide +kernel
  · obtain ⟨_, e, -⟩ := S []
    cases e
  generalize publicOutside _ (flawed_runs D.sign) = C
  refine (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).2 ?_
  have pos {α : Type} [Fintype α] [Nonempty α] (x : α) : unif α x ≠ 0 := PMF.mem_support_uniformOfFintype _
  refine misses_lt _ _ 0 (pos _) (misses_lt _ _ (fun _ _ => (0, 0)) (pos _) (misses_lt _ _ 0 (pos _)
    (misses_lt _ _ (fun _ _ => (0, 0)) (pos _) ((Code.odds_of_never (p := .ret _) (not_not_intro ⟨fun i j _ => ?_, fun i _ => ?_⟩)).trans_lt one_pos))))
  · have same {α : Type} (K) (y : Party → α) : Bound.Witness.pick K y y = y := funext fun _ => ite_self _
    dsimp only
    erw [same, update_eq_self_iff.2 rfl]
    refine Eq.trans ?_ (Joined.Witness.marked_correct (0, 0) (0, 0))
    exact congrArg (fun x => read32 (.ofFn (fix 32 x))) (if_neg (by decide))
  · refine ⟨_, if_neg fun e => ?_, fun _ => rfl⟩
    replace e := congrArg List.length e
    unfold Keygen.Witness.shown at e
    rw [if_pos rfl, List.length_append, Keygen.Witness.headOf_length, List.length_nil] at e
    omega
theorem budgets : Budgets := by
  refine ⟨fun B Γ c ρ n cs a b q m d o T h => ?_, fun _ _ _ _ _ _ => Whole.dealing_calls ..⟩
  have M := (met.2.2.2.2.2 B Γ c ρ n cs a b fun _ => ⟨.new U8, .new U8⟩).2.1
  have up {k} {f : Whole.Move → Bool} {g : Run B Γ ⊕ Whole.Move → Bool} (e : ∀ m, g (.inr m) = f m) {p : Net Output} (h : p.Calls f k) :
      (p.via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B Γ Output).Calls g k := by
    induction p generalizing k with
    | ret => trivial
    | draw l _ ih => exact fun x => ih x (h x)
    | ask m _ ih => exact ⟨e m ▸ h.1, fun r => e m ▸ ih r (h.2 r)⟩
  have none (p : Net Output) : p.Calls (fun _ => false) 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  have more {k} {g : Run B Γ ⊕ Whole.Move → Bool} (e : ∀ m, g (.inr m) = false) (key) {α : Type} {p : Second B Γ α} {z}
      (x : (p >>= fun _ => pure z : Second B Γ Output).Calls g k) :
      (p >>= fun _ => (q key).via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B Γ Output).Calls g k := by
    induction p generalizing k with
    | ret => exact (up e (none _)).mono (Nat.zero_le _)
    | draw l _ ih => exact fun y => ih y (x y)
    | ask m _ ih => exact ⟨x.1, fun r => ih r (x.2 r)⟩
  have carry {p : Net Output} {T} (h : Whole.Delivers p T) :
      Carries (p.via fun m => call (R := Two Run.Reply Whole.Move.Reply) (.inr m) : Second B Γ Output) T := by
    induction p generalizing T with
    | ret => trivial
    | draw l _ ih => exact fun x => ih x (h x)
    | ask m _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  refine ⟨fun _ key _ => up (fun _ => rfl) (h key).1, ⟨M.starts, fun key both => ?_,
    fun _ key _ => ⟨up (fun _ => rfl) (h key).2.1, up (fun _ => rfl) (h key).2.2.1, up (fun _ => rfl) (h key).2.2.2.1⟩⟩,
    fun _ key => carry (h key).2.2.2.2⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := M.keys key both
  exact ⟨more (fun _ => rfl) key k₁, more (fun _ => rfl) key k₂, more (fun _ => rfl) key k₃, more (fun _ => rfl) key k₄⟩

end Refine.Nunatak.Joined.Signed.Witness
