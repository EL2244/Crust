import Block.Witness.Sign
import Block.Statement.Claims
import Common.Threshold.Abort
/-! # The scheme signs, and its goal can be reached

Two parties hold the key at `T = 2`, and party 1 is corrupt. The relay of `Keygen` and `Sign` plays party 1 and the network as
the protocol asks. In `Delivers` it stops at the first refused move or missing sum, and the goal asks that the signature is built
from the four rounds of party 0. The chances below are shown to be positive along one path, on which the key, the matrix, the nonce
and all masks are 0, the hash is constant and the test rejects the attempt. `Witness/Vanish` gives a coin and secret signs on lines with the nonce 0. They show
that each step of the scheme can run in turn. The size of the chance is not
shown here. `Witness/Silent` shows that the goal fails if party 0 loads no block, misses round 4 or gets no coin. -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- Key generation, a coin, a block and its attempt `a`, which party 0 coordinates in its run 4. -/
def relay (a : Slot) (msg : Bytes) : Adversary (scheme caps) (Session τ × Request τ) := fun _ => do
  let (key, dq) ← keygen; sign a key dq msg; pure (⟨⟨key, com⟩, 0, 4⟩, request key msg a)
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (msg : Bytes) : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let (key, _) ← keygen; let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- The part of party 1 in the response to the challenge `c`. Its share of `s₁` is the public sum `dq`, which party 0 stored. -/
def Stops.own (m : Machine) (c : Poly) : Vec 5 Fp := embed (scale c (lagrange Fq {0, 1} {0, 1} 1 • modq ((m.stored 0).elim 0 (·.dq))))
/-- The relay did not stop, and the coordinator noted a valid signature. It is built from the sums that the board shows and from the
part of party 1 for the challenge of that signature. -/
def Stops.built : Goal (scheme caps) (Option (Session τ × Request τ))
  | none, _ => pure False
  | some (p, r), g => do
    let cs ← (g.log.notes p.i p.run).mapM fun | .signature s => (some ∘ sampleInBall) <$> call (Oracle.hash s.ct) | _ => pure none
    pure ((← (model caps).delivered (p, r) g) ∧ ∀ c, some c ∈ cs →
      Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) (own (g.state 0) c) p r)
/-- An honest run on any attempt of the block can end in a valid signature that the honest coordinator builds from the four rounds. -/
def Signs : Prop := ∀ a msg, 0 < (model caps).adv (.random Oracle.law) {1} Stops.built fun i => Stops.stopping (relay a msg i)
omit kit in
/-- **The scheme signs**, at both kits on lines. -/
def Delivers : Prop := @Signs lines18 ∧ @Signs wide18
omit kit in
/-- **The goal of the claims is no empty event**, at any kit. -/
def Forges : Prop := ∀ [Kit] msg, 0 < forgery caps {1} (forger msg)

theorem mem_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (h : ∀ z, g z ∈ (ν z).support)
    {p : Prog Z V α} {a : α} (m : a ∈ (fixed g p).support) (T) (hT : ∀ z v, T z = some v → v = g z) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret => exact m
  | draw q k ih => obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b m T hT⟩
  | ask z k ih =>
    unfold lazy
    split
    · rename_i v e; obtain rfl := hT z v e; exact ih _ m T hT
    · refine (PMF.mem_support_bind_iff ..).2 ⟨g z, h z, ih _ m _ fun z' v e => ?_⟩
      by_cases e' : z' = z
      · subst e'; rw [update_self] at e; exact (Option.some.inj e).symm
      · exact hT z' v ((update_of_ne e' ..).symm.trans e)
theorem adv_pos {α : Type} {cmd} {A : Adversary (scheme caps) α} {win : Goal (scheme caps) α}
    (h : ∀ i c, At cmd c 0 [] .init .empty (.init _) → Can table (A i) c fun a c' => True ∈ (fixed table (win a c')).support) :
    0 < (model caps).adv (.random Oracle.law) {1} win A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  obtain ⟨r, hr, w⟩ := h _ ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩
    ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩
  exact mem_bind 0 zero_key ((fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, w⟩)
/-- The first command is the key generation, and none is a resharing. -/
def Still (cmd : ℕ → Command τ) : Prop := cmd 0 = .keygen com (.keygen 0) ∧ ∀ n h new aux, .reshare h new aux ≠ cmd n
theorem still [Path] (msg) : Still (cmd msg) := ⟨rfl, fun n _ _ _ e => by rcases n with _ | _ | _ | _ | n <;> cases e⟩
variable {msg : Bytes} {w : Log (scheme caps)} {k notes} {cmd : ℕ → Command τ}
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem unmoved (C : Still cmd) (T : Told cmd w k notes) {s h new} : ¬ (model caps).Agreed w s h new ∨ h.com.T ≤ #{c ∈ h.com.parties | bad c} := by
  have no (c n aux) : ¬ w.Started c n (.reshare h new aux) := fun e => C.2 _ _ _ _ ((T.started ..).1 e).2.2
  cases s
  · exact .inl fun ⟨aux, c, _, p⟩ => let ⟨n, e⟩ := party.1 p; no c n aux e
  · by_cases a : (model caps).Agreed w true h new
    · obtain ⟨aux, a⟩ := a
      refine .inr (le_trans a (card_le_card fun c hc => ?_))
      rw [@mem_filter _ _ (_)] at hc ⊢
      refine ⟨hc.1, hc.2.elim (fun p => let ⟨n, e⟩ := party.1 p; (no c n aux e).elim) fun p => by_contra fun b => p ⟨party.2 trivial, fun q => ?_⟩⟩
      exact b (T.corrupt ▸ (party.1 q).1)
    · exact .inl a
theorem stays (C : Still cmd) (T : Told cmd w k notes) {s h new} (e : h = hold0) : ¬ (model caps).Agreed w s h new :=
  (unmoved C T).resolve_right (by subst e; exact not_le.2 (by convert fit.2.2.2))
theorem line (C : Still cmd) (T : Told cmd w k notes) {s h} (l : (model caps).Line w s hold0 h) : h = hold0 := by
  induction l with
  | first => rfl
  | next _ a _ _ ih => exact absurd a (stays C T ih)
theorem bears {P : ℕ → Prop} {i : DecidablePred P} (h : ∀ c, P c → bad c) : (model caps).tolerates com (@filter _ P i com.parties) := by
  have : #(@filter _ P i com.parties) ≤ 1 := (card_le_card fun c hc => mem_singleton.2 (h c (mem_filter.1 hc).2)).trans (card_singleton 1).le
  exact ⟨this.trans_lt Nat.one_lt_two, this⟩
theorem protects (C : Still cmd) (T : Told cmd w k notes) (hk : 0 < k) (hn : (0, .key key0) ∈ notes) (s) : (model caps).Protects w s hold0 := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (T.started ..).2 ⟨rfl, hk, C.1.symm⟩, (T.noted ..).2 ⟨rfl, hn⟩⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold0 := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd a (stays C T ih)
  exact bears fun c p => by_contra fun b => p ⟨party.2 trivial, fun q => b (T.corrupt ▸ (party.1 q).1)⟩
theorem fixed_verify (k) : fixed table ((scheme caps).verify () key0 msg (sig0 k)) = .pure True :=
  (Hop.fixed_eval table (p := (scheme caps).verify () key0 msg (sig0 k)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ k))))

theorem mem_then {α β : Type} {p : Prog Oracle Oracle.Answer α} {k : α → Prog Oracle Oracle.Answer β} {b} (a) (h : a ∈ (fixed table p).support)
    (h' : b ∈ (fixed table (k a)).support) : b ∈ (fixed table (p >>= k)).support :=
  (fixed_bind' table p k).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_mapM {α : Type} {f : α → Prog Oracle Oracle.Answer Prop} (l : List α) (h : ∀ y ∈ l, True ∈ (fixed table (f y)).support) :
    l.map (fun _ => True) ∈ (fixed table (l.mapM f)).support := by
  induction l with
  | nil => exact mem_pure _
  | cons y l ih =>
    rw [List.mapM_cons]
    exact mem_then True (h y List.mem_cons_self) (mem_then _ (ih fun y m => h y (List.mem_cons_of_mem _ m)) (mem_pure _))
theorem mem_true {P : Prop} (h : P) : True ∈ (fixed table (pure P : Prog Oracle Oracle.Answer Prop)).support :=
  (PMF.mem_support_pure_iff ..).2 (eq_true h).symm
omit kit in
theorem forges : Forges := fun msg => adv_pos (cmd := fun _ => .keygen com (.keygen 0)) fun _ c A => by
  have C : Still fun _ => .keygen com (.keygen 0) := ⟨rfl, nofun⟩
  refine .bind ((can_keygen (fun _ ⟨_, _, _, _, e⟩ => nomatch e) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, -, A⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  refine .pure ?_
  have new : (model caps).New c.log c.log.Answered true 4 ⟨hold0, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line C A.told l
    refine absurd e (not_le.2 (bears fun x p => p.elim (fun ⟨y, p⟩ => ?_) fun p => ?_).1)
    · obtain ⟨n, -, p⟩ := party.1 p; simpa using ((A.told.noted ..).1 p).2
    · exact by_contra fun b => p ⟨party.2 trivial, fun q => b (A.told.corrupt ▸ (party.1 q).1)⟩
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, protects C A.told one_pos (List.mem_singleton_self _) _⟩))
    (mem_true ⟨trivial, new⟩)
theorem signs_on [Path] (zero : Vanishes Path.k) (msg) :
    0 < (model caps).adv (.random Oracle.law) {1} Stops.built fun i => Stops.stopping (relay a₀ msg i) := adv_pos (cmd := Witness.cmd msg) fun i c A => by
  suffices Stops.Sure table (relay a₀ msg i) c fun a c' => True ∈ (fixed table (Stops.built (some a) c')).support from
    Can.mono this fun _ _ ⟨_, e, h⟩ => e ▸ h
  refine .bind ((Stops.sure_keygen (one msg) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((Stops.sure_sign zero F A).mono fun _ c ⟨⟨k, T⟩, st, tied⟩ => .pure ?_)
  have own (x) : Stops.own (c.state 0) x = 0 := by
    rw [Stops.own, st]; simp only [Option.elim, modq_zero, smul_zero, scale_zero]; exact funext fun _ => by simp [embed]
  have notes (y) : y ∈ c.log.notes 0 4 ↔ y = .signature (sig0 k) := by
    have := T.noted 0 4 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (4 = 3) = False from by decide,
      show (4 = 1) = False from by decide, show (4 = 0) = False from by decide, false_and] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, 4⟩ (req msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, Nat.lt_succ_self 4, rfl⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects (still msg) T (by decide) (by simp) _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, by decide, rfl⟩), (T.noted ..).2 ⟨rfl, by simp [request]⟩⟩), fun p => ?_,
      party.2 ⟨3, (T.started ..).2 ⟨rfl, by decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
  exact mem_then _ (PMF.support_nonempty _).some_mem (mem_then True (mem_then True (mem_then _ (mem_mapM _ fun y m => by
    obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify k)) (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩))
    (mem_true ⟨live, trivial⟩)) (mem_true ⟨trivial, fun x _ => (own x).symm ▸ tied⟩))
theorem signs {k : kit.Pub} (zero : Vanishes k) : Signs := fun a msg => @signs_on kit ⟨a, k⟩ zero msg
omit kit in
theorem delivers : Delivers := ⟨@signs lines18 _ vanishes18, @signs wide18 _ vanishesWide⟩
end Block.Witness
