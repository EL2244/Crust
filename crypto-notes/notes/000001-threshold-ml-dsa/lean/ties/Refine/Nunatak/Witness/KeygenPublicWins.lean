import Refine.Nunatak.Witness.KeygenPublicJoined
import Refine.Nunatak.Witness.JoinedSure
/-!
# The game of Statement.JoinedPublic can be won and lost

The follower plays key generation on the public calls in the corrupt party's place, and names its run. With no bound on its work
it wins if some pair passes the verifier under the key, which holds at constant hashes, and with no signature it wins on no draw.
A crate whose bind or checked refused every input would keep no share, and the first claim would fail.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine.Keygen (Str32 PState)
open Refine.Nunatak.Keygen (kem)
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes}
/-- The adversary that follows key generation on the public calls, and then outputs out of the key. -/
def publicFollower (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins) (out : Key → Output) : Adversary B where
  σ := Unit
  first := (fun _ => (0, ())) <$> publicRun c ρ n cs 10
  rest _ key _ := pure (out key)
/-- A pair that passes the verifier under the key, if there is one. -/
def found (key : Key) : Output := (the (Passes key)).getD ⟨.new U8, .new U8⟩
/-- **The game can be won**, in both forms, if some pair passes under each key that the records give, **and an honest run is no
win**. -/
def PublicWins : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Linked.Outside B) (D : Whole.Outside) (c : Party)
  (keys : Keygen.Linked.Identity) (ρ : Roles) n cs (strong : Bool), Takes B → Correct B → Keygen.Linked.Keyed keys →
  ((∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) →
    Public.chance C D c keys strong (publicFollower c ρ n cs found) = 1) ∧
  ∀ T, Keygen.Game.Points B T.1 →
    Leaves (¬ ·) (Public.game C D T c keys strong (publicFollower c ρ n cs fun _ => ⟨.new U8, .new U8⟩))
/-- **The game is won with chance 1 at one point**, which meets the premises of Statement.Joined's Carried too. -/
def PublicSure : Prop := Words64 → ∃ (B : Keygen.Hashes) (C : Keygen.Linked.Outside B) (keys : Keygen.Linked.Identity),
  Keygen.Linked.Keyed keys ∧ (∃ D e K kg, Reads (B := B) D e e K kg) ∧ ∀ D c ρ n cs strong,
    (publicFollower c ρ n cs found : Adversary B).Short ∧ Public.chance C D c keys strong (publicFollower c ρ n cs found) = 1

variable {C : Keygen.Linked.Outside B} {D : Whole.Outside} {T : Keygen.Game.Tables B × Whole.Tables} {c : Party}
  {keys : Keygen.Linked.Identity} {ρ : Roles} {n : Str32} {cs : Party → (kem B).Coins}
variable (C T c keys) in
abbrev firstPublic (m : Run B) (s : Keygen.Linked.World B × List ℕ) : world.Prog (m.Reply × Keygen.Linked.World B × List ℕ) :=
  (fun r => (r.1, r.2, m.opened ++ s.2)) <$> Public.runs C T c keys (fun _ => False) m s.1
theorem first_start (w o) : firstPublic C T c keys (.start ρ) (w, o) = (fun r => (r.1, r.2, o)) <$>
    Keygen.Linked.host c C T.1 (Classical.arbitrary (Prf B)) keys (.start ρ) w := rfl
theorem first_deliver (k i z h w o) : firstPublic C T c keys (.deliver k i z h) (w, o) = (fun r => (r.1, r.2, o)) <$>
    Keygen.Linked.host c C T.1 (Classical.arbitrary (Prf B)) keys (.deliver k i z h) w := rfl
theorem public_ends (b : Keygen.Bound) (W : Words64) (P : Keygen.Game.Points B T.1) (t : Takes B) (k : Correct B)
    (Y : Keygen.Linked.Keyed keys) (m : ℕ) (hm : m ≤ 10) : Leaves (fun r => ∃ fresh coins sg u, r.2 = (⟨[u], false⟩, []) ∧
      Keygen.Witness.Reached C T.1 c ρ keys fresh coins n cs sg u ∧ ∀ i ≠ c, sg i = m) ((publicRun c ρ n cs m).serve (firstPublic C T c keys) (⟨[], false⟩, [])) := by
  obtain ⟨u, e, h⟩ := Keygen.Witness.begins (keys := keys) (n := n) (cs := cs) (ρ := ρ) (c := c) (C := C) (Classical.arbitrary (Prf B)) W P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  unfold publicRun
  rw [serve_seq, serve_call, first_start, Keygen.Linked.host, e]
  intro fresh coins
  have A := Keygen.Witness.agrees (C := C) (T := T.1) (c := c) (coins := coins) (n := n) (cs := cs) k
  obtain ⟨sg, w, last, r, ⟨u', g⟩, s, -⟩ := bears_run A (unrefused cs C.toOutside T.1 c n P t fresh coins) (firstPublic C T c keys)
    (fun z => call (R := Run.Reply) (.oracle z)) (fun _ _ => (serve_call ..).trans rfl)
    (fun r i x last => call (R := Run.Reply) (.deliver 0 i (if r ≤ 2 then last else x) true))
    (fun sg w => ∃ u, w = (⟨[u], false⟩, []) ∧ Keygen.Witness.Reached C T.1 c ρ keys fresh coins n cs sg u) (fun sg w i hi h l m => by
      obtain ⟨u, rfl, h⟩ := h
      obtain ⟨o, w', e, ⟨u', rfl, h'⟩, x⟩ := linked_send (Classical.arbitrary (Prf B)) b W P t k Y sg _ i hi ⟨u, rfl, h⟩ l m
      refine ⟨o, _, ?_, ⟨u', rfl, h'⟩, x⟩
      rw [serve_call] at e
      rw [serve_call, first_deliver, e, map_pure]) m 0 (by omega)
    (fun _ => 0) (⟨[⟨u fresh coins, fun _ => none⟩], false⟩, []) (.init c ρ n) ⟨_, rfl, h fresh coins⟩ (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (Keygen.fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  rw [Nat.zero_add] at s
  exact (congrArg (Leaves _) r).mpr ⟨fresh, coins, sg, u', g.1, g.2, s⟩
theorem public_first (b : Keygen.Bound) (W : Words64) (P : Keygen.Game.Points B T.1) (t : Takes B) (k : Correct B)
    (Y : Keygen.Linked.Keyed keys) (out) : Leaves (fun r => r.1.1 = 0 ∧ r.2.2 = [] ∧ ∃ S st, Ended C.toOutside T c S st r.2.1.plain)
      ((publicFollower c ρ n cs out).first.serve (firstPublic C T c keys) (⟨[], false⟩, [])) := by
  unfold publicFollower
  rw [serve_map, ← bind_pure_comp]
  refine Code.leaves_bind (public_ends b W P t k Y 10 le_rfl) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, sg, u, rfl, g, s⟩
  have A := Keygen.Witness.agrees (C := C) (T := T.1) (c := c) (coins := coins) (n := n) (cs := cs) k
  obtain ⟨st, a⟩ := Keygen.Honest.reached (ρ := ρ) (fresh := update fresh c n) A le_rfl c
  obtain ⟨st', -, a'⟩ := a.step A le_rfl _ fun r e => by rw [show r = 8 by omega]
  exact ⟨rfl, rfl, _, st', ended_at (C := C.toOutside) (z := u.toTable) a' fun i hi => s i hi ▸ g.phase i hi⟩
theorem public_one {strong} {A : Adversary B} (h : ∀ T, Keygen.Game.Points B T.1 → Leaves id (Public.game C D T c keys strong A)) :
    Public.chance C D c keys strong A = 1 := by
  have le (T) : ENNReal.ofReal (world.Pr (Public.game C D T c keys strong A)) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  refine (ENNReal.toReal_eq_one_iff _).2 (le_antisymm (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
    (iInf_le_of_le le (by simp)))) (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_))
  refine le_trans (by simp) (lintegral_mono_ae (μ := tables B) (f := fun _ => 1) ?_)
  refine (Measure.quasiMeasurePreserving_fst.ae (Keygen.Game.points (B := B))).mono fun T p => le_trans ?_ (hu T)
  rw [← id_map (Public.game C D T c keys strong A)]
  exact (Code.odds_of_leaves (h T p)).ge.trans (Env.ofReal_pr _ _).ge
theorem publicWins_of (b : Keygen.Bound) : PublicWins := fun W B C D c keys ρ n cs strong t k Y => by
  refine ⟨fun s => public_one fun T P => ?_, fun T P => ?_⟩
  all_goals
    refine Code.leaves_bind (public_first b W P t k Y _) ?_
    rintro ⟨⟨_, _⟩, w, _⟩ ⟨rfl, rfl, S, st, wb, u, hu, v, hv, one, -, a₁, a₂⟩
    dsimp only
    rw [if_neg List.not_mem_nil, Option.mem_def.1 hu, Option.mem_def.1 hv]
    dsimp only
    rw [the_key one]
  · obtain ⟨o, e, a⟩ := Whole.the_holds (s S)
    refine .inr (.inr fun pk x => ⟨?_, fun ⟨j, r, f, _⟩ => by simp [handOver, State.find] at f⟩)
    show mldsa.verify.verify_internal _ _ ((the _).getD _ : Output).msg ((the _).getD _ : Output).sig ≠ _
    rw [e]; exact a pk x
  let Z : Whole.Scene := ⟨D, T.2, Nunatak.Whole.corrupt c, keyAt B S, S.key, S.key, Engine.Exchange.coded⟩
  have J := (joint_made (Y := Z) W P rfl one a₁ a₂).signing.whole
  show ¬ (w.broke = true ∨ Code.wins _ _ strong ⟨.new U8, .new U8⟩ (handOver c u v))
  rintro (x | x | x)
  · rw [show w.broke = false from wb] at x; cases x
  · rw [show (handOver c u v).broke = false from J] at x; cases x
  · obtain ⟨r, er, hr⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 u.pk.deref u.pk.deref (.new U8) (.new U8) default).2.2
    refine (x u.pk.deref (by simpa using one.1.1.2.1)).1 ?_
    show mldsa.verify.verify_internal _ _ (.new U8) (.new U8) = _
    rw [er]
    cases r
    · rfl
    · have := hr.1 rfl
      have l : (bytes (Slice.new U8).val).length ≠ (Mldsa.par .MlDsa65).sigLen := by decide +kernel
      rw [Fips204.verifyInternal, Fips204.verifyMu, if_pos (.inr l)] at this
      cases this
theorem publicSure_of (b : Keygen.Bound) : PublicSure := fun W => by
  obtain ⟨_, _, D, e, K, _, R, -⟩ := met
  have p (S) : ∃ o, Passes ((keyAt HH S).a, image (keyAt HH S).a.2 (keyAt HH S).s) o := by
    rw [(constant_key S).1, (constant_key S).2]; exact constant_passes
  exact ⟨HH, publicOutside _ (Keygen.Witness.runs D.sign), threeKeys, threeKeys_keyed,
    ⟨D, e, K, records HH, takes, expands _ fun _ _ => by simp [HH], R.2.2⟩, fun D c ρ n cs strong =>
    ⟨fun _ _ _ => by show Prog.Calls _ (Prog.ret _) _; trivial,
      (publicWins_of b W _ _ D c _ ρ n cs strong takes (fun _ _ => rfl) threeKeys_keyed).1 p⟩⟩

end Refine.Nunatak.Joined.Witness
