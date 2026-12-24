import MoulinUnaided.Witness.WireForges
import MoulinUnaided.Witness.Released
import MoulinUnaided.Proof.Released.Twins
/-! # Late approval on real messages: the goal can be reached, a relay delivers, and the game differs from the early one

The relays are those of `WireRelay`, with the corrupt parties 1 and 3, and they run in this game through `fromEarly`. A forger bets that
`t₁ = 0`. Its chance is shown to be positive along one path, on which the key and all masks of key generation are 0. -/
noncomputable section
namespace MoulinUnaided.Controls.Wire.Late
open Classical Function Common Common.Channels Common.Threshold Suite Finset WireKeys
open Moulin Moulin.IdealSigner

/-- The scheme on real messages, with the release at round 1 and at round 4. -/
abbrev E (f : Functions) := Real (protocol caps) (suite f)
abbrev L (f : Functions) := Real (Released.protocol caps) (suite f)
variable {f : Functions} {msg : Bytes} {α β : Type}
/-- An adversary in the game of `Wire`, moved to the game with late approval. -/
def late (A : Adversary (E f) α) : Adversary (L f) α := fun w => (A w).via (Released.fromEarly f caps)
/-- The premises of `Released.WireSecure`, at the order 2. -/
def Meets (A : Adversary (L f) (Forgery τ)) (n M : ℕ) : Prop := caps.names = 1 ∧ Range caps.signer 2 ∧ Released.Bounded f caps A ∧
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) ∧
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) ∧ n + 2790 * M ≤ 2 ^ 256
/-- **The goal is no empty event.** The forger that bets after key generation meets the premises with four calls of the oracles and at
most 11 other moves, and it wins with a positive chance. -/
def Forges : Prop := ∀ f msg, Meets (late (forger f msg)) 4 11 ∧ 0 < Released.wireForgery f caps {1, 3} (late (forger f msg))
/-- **The relay delivers** a signature after a resharing, with the chance that it has in the game of `Wire`. -/
def Delivers : Prop := ∀ f msg,
  (wired (Released.board caps)).Reaches (.random Oracle.law) {1, 3} (late (relay (f := f) msg)) (1 - chance msg Trial.Passes)
/-- A batch of parties 0 and 1, and rounds 1 to 3 of an attempt. The relay stops if party 0 does not send one of them. -/
def three (key : Key) (msg : Bytes) : Net f Unit := do
  let t := Task.batch 0 ⟨key, com 0⟩ {0, 1} .small; let at' (V : List In) : Place := ⟨2, t, some (0, msg), V⟩
  name 2 t
  let (_, d) ← round 0 2 (.inl (.other (.batch 2 0 {0, 1} .small))) .none ⟨2, t, none, []⟩ []
  let y := In.loaded (d .load) (d .dw)
  let (e, h) ← vow 0 2 y ⟨2, t, none, [y]⟩ []; let _ ← go 0 2 (.inr .go) e
  let (_, w) ← round 0 3 (.inl (.sign (request 0 key msg))) .none (at' [y]) h
  let (_, v) ← round 0 3 (.inr (.W (w .W))) .none (at' [.W (w .W), y]) h
  let _ ← round 0 3 (.inr (.v (v .v))) .none (at' [.v (v .v), .W (w .W), y]) h
/-- It bets on the message of that attempt once round 3 is sent, and gives up if the relay stopped. -/
def waiter (f : Functions) (msg : Bytes) : Adversary (E f) (Forgery τ) := fun _ => do
  let o ← (keygen (f := f) >>= fun r => three r.1 msg >>= fun _ => pure r.1).run
  o.elim (pure ⟨⟨default, { com 0 with parties := ∅ }⟩, msg, Witness.sig0 0⟩) fun key =>
    (bet key msg).via fun z => call (R := Move.Reply) (Move.oracle (S := E f) z)
/-- **A message for which the honest signer sent rounds 1 to 3 can carry a forgery.** The forger meets the premises with four calls of the
oracles and at most 20 other moves. Control: it never wins in the game of `Wire`, where the message counts as signed from round 1. -/
def Separates : Prop := ∀ f msg, Meets (late (waiter f msg)) 4 20 ∧ 0 < Released.wireForgery f caps {1, 3} (late (waiter f msg)) ∧
  wireForgery f caps {1, 3} (waiter f msg) = 0

/-! ## Counts -/
/-- Marks the steps that read the sum of round 3. -/
def isSum : Move (E f) → Bool | .step _ _ (.inr (.sum _, _)) => true | _ => false
section
variable {c : Move (E f) → Bool} {a b : ℕ}
def Few (c : Move (E f) → Bool) (p : Net f α) (k : ℕ) : Prop := p.run.Calls c k
theorem Few.bind {p : Net f α} {k : α → Net f β} {u v w} (h : Few c p u) (h' : ∀ a, Few c (k a) v) (le : u + v ≤ w) : Few c (p >>= k) w :=
  Prog.Calls.bind_le (b := v) h (fun o => by cases o; exacts [trivial, h' _]) le
theorem calls_bet (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (key) :
    Prog.Calls c ((bet key msg).via fun z => call (R := Move.Reply) (Move.oracle (S := E f) z)) (4 * a) := by
  refine (Prog.Calls.via (o := fun _ => true) (k := a) (m := 4) (fun z => (Prog.Calls.call _).mono (by simpa using ha z)) ?_).mono (by omega)
  exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
variable (hb : ∀ y, y.isOracle = false → isSum y = false → (c y).toNat ≤ b)
include hb
theorem few_go (n x e) (h : isSum (.step 0 n (x.map id (·, e))) = false) : Few c (go 0 n x e) b :=
  .bind (p := OptionT.mk _) ((Prog.Calls.call _).mono (hb _ rfl h)) (fun _ => trivial) (v := 0) le_rfl
theorem few_round (n x e p h) (s : isSum (.step 0 n (x.map id (·, e))) = false) : Few c (round 0 n x e p h) b :=
  .bind (few_go hb n x e s) (fun _ => by dsimp only; split <;> trivial) (v := 0) le_rfl
theorem few_vow (n x p h) (s : isSum (f := f) (.step 0 n (.inr (x, .none))) = false) : Few c (vow 0 n x p h) (3 * b) := by
  rw [vow]
  refine .bind (few_go hb _ _ _ s) (v := 2 * b) (fun y => ?_) (by omega)
  split
  swap; · trivial
  refine .bind (p := OptionT.mk _) ((Prog.Calls.call _).mono (hb _ rfl rfl)) (v := b)
    (fun _ => .bind (few_go hb _ _ _ rfl) (v := 0) (fun y => ?_) le_rfl) (by omega)
  split <;> trivial
theorem few_name (sid t) : Few c (name sid t) b :=
  .bind (p := move _) (Prog.Calls.bind_le ((Prog.Calls.call _).mono (hb _ rfl rfl)) (fun _ => .pure _ 0) le_rfl) (v := 0) (fun _ => trivial) le_rfl
theorem few_keygen : Few c keygen (11 * b) := by
  refine .bind (few_name hb ..) (v := 10 * b) (fun _ => .bind (v := 0) ?_ (fun _ => trivial) le_rfl) (by omega)
  exact .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (few_vow hb _ _ _ _ rfl)
    (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (p := pure 0) (u := 0) trivial (fun _ => .bind (few_vow hb _ _ _ _ rfl)
      (fun _ => .bind (few_go hb _ _ _ rfl) (v := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (show b + (b + (3 * b + (b + (0 + (3 * b + (b + 0)))))) ≤ 10 * b by omega)
theorem few_three (key) : Few c (three key msg) (9 * b) :=
  .bind (few_name hb ..) (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (few_vow hb _ _ _ _ rfl) (fun _ => .bind (few_go hb _ _ _ rfl)
    (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (fun _ => .bind (few_round hb _ _ _ _ _ rfl) (v := 0)
      (fun _ => trivial) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    (show b + (b + (3 * b + (b + (b + (b + (b + 0)))))) ≤ 9 * b by omega)
theorem calls_waiter (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (w) : (waiter f msg w).Calls c (4 * a + 20 * b) :=
  Prog.Calls.bind_le (Few.bind (few_keygen hb) (fun _ => .bind (few_three hb _) (v := 0) (fun _ => trivial) le_rfl) le_rfl) (b := 4 * a)
    (fun o => by cases o; exacts [trivial, calls_bet ha _]) (by omega)
end
theorem meets {A : Adversary (E f) (Forgery τ)} {n M} (h : ∀ (c : Move (E f) → Bool) a b, (∀ z, (c (.oracle z)).toNat ≤ a) →
    (∀ y, y.isOracle = false → (c y).toNat ≤ b) → ∀ w, (A w).Calls c (n * a + M * b)) (hn : n ≤ 64) (hM : M ≤ 64) : Meets (late A) n M := by
  have up (c : Move (L f) → Bool) (a b) (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (w) :
      (late A w).Calls c (n * a + M * b) := by
    let c' : Move (E f) → Bool
      | .oracle z => c (.oracle z) | .step i n x => c (.step i n x) | .corrupt i => c (.corrupt i) | .ideal k y => c (.ideal k y)
    refine (Prog.Calls.via (o := c') (k := 1) (fun x => ?_) (h c' a b ha (fun y e => ?_) w)).mono (one_mul _).le
    · cases x <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · cases y <;> first | exact hb _ rfl | cases e
  refine ⟨rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩, ⟨fun w => (up _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) w).mono (by omega),
    fun w => (up _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) w).mono (by omega)⟩,
    fun w => (up _ 1 0 (fun _ => le_rfl) (fun y e => ?_) w).mono (by omega),
    fun w => (up _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) w).mono (by omega), by omega⟩
  rcases y with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact le_rfl | cases e
theorem forges : Forges := fun f msg => ⟨meets (fun _ _ _ ha hb _ => Prog.Calls.bind_le (few_keygen fun y e _ => hb y e) (fun _ => calls_bet ha _)
  (by omega)) (by decide) (by decide), wire_pos.trans_le (Released.wireStronger f caps _ _)⟩

/-! ## Delivery -/
theorem mapM_filter {Z γ δ : Type} {V : Z → Type} {F : γ → Prog Z V Prop} {p : γ → Bool} (h : ∀ y, p y = false → F y = pure False) (l : List γ)
    (k : Prop → Prog Z V δ) : (l.mapM F >>= fun ok => k (∃ v ∈ ok, v)) = (l.filter p).mapM F >>= fun ok => k (∃ v ∈ ok, v) := by
  induction l generalizing k with
  | nil => rfl
  | cons y l ih =>
    have e (b : Prop) (ok : List Prop) : (∃ v ∈ b :: ok, v) = (b ∨ ∃ v ∈ ok, v) := propext (List.exists_mem_cons_iff id b ok)
    cases hp : p y
    · simp only [List.filter_cons_of_neg (Bool.not_eq_true _ ▸ hp), List.mapM_cons, h y hp, LawfulMonad.bind_assoc, pure_bind, e, false_or, ih]
    · simp only [List.filter_cons_of_pos hp, List.mapM_cons, LawfulMonad.bind_assoc, pure_bind, e]
      exact congrArg _ (funext fun b => ih fun P => k (b ∨ P))
theorem delivers : Delivers := fun f msg => (Wire.delivers f msg).trans (Released.adv_le _ _ (Core.leaves_true _) fun ⟨p, r⟩ c c' I _ => by
  have s : c.log.signed p r = c'.log.signed p r := by
    refine (mapM_filter (p := Released.plainNote) (fun y h => ?_) _ pure).trans (Eq.trans ?_ (mapM_filter (p := Released.plainNote) (fun y h => ?_) _ pure).symm)
    · cases y <;> first | rfl | cases h
    · rw [I.near.notes]
    · cases y <;> first | rfl | cases h
  show Many.Half _ (c.log.signed p r >>= _) (c'.log.signed p r >>= _)
  rw [s]
  exact (Many.Half.refl _).bind fun _ _ e => .ret fun u => ⟨I.near.live ⟨rfl, rfl⟩ u.1, e ▸ u.2⟩)

/-! ## The path through round 3 -/
section
variable {g : Middle.Table} {c : Cfg f} {cmds notes} {l : (suite f).Local} {w : Machine × (suite f).Local} {z : Prep × Pair} {T : Tabs f} {s : Pair}
  {x : MoulinUnaided.Keying} {m : Machine}
theorem mix_three {k χ} (A : At c cmds notes 0 (m, l) w (z, T)) (N : Plain T) (U : Unused l 32 1) (R : Before s 0 z) (I : Idle m 0)
    (H : Holder m 0 0 k x 0) (hK : x.M = authOf s χ) (new : ∀ n t, 1 < n → (0, n, t) ∉ cmds) :
    Mix g (Batch.law .small) (three k msg) c fun b o c' => (pickOf g k b msg).isSome → o = some () ∧ ∃ m z,
      At c' ((0, 3, .sign (request 0 k msg)) :: (0, 2, cmd₂ 0 0) :: cmds) ((0, 3, .release []) :: notes) 0 m w z := by
  obtain ⟨r, s'⟩ := z
  obtain rfl : s' = s := R.key
  refine (yields_name A 2 _).mix fun _ A => Mix.must ((mix_round (n := 2) (j := 32) (x := .inl (cmd₂ 0 0)) (p := ⟨2, bat 0 0 k, none, []⟩) A
    (.inl (fun t => new 2 t one_lt_two) nofun) (owns₂ good0 _ _) N (U.mono le_rfl one_le_two) rfl (U.2 2 one_lt_two) (start₂ _ good0 two_pos R H)).mono ?_)
  rintro b - _ _ ⟨_, l, z, rfl, U, hh, -, A⟩
  have e₁ : (Field.load.of (x.M + 0 + 0 - b.M) + Field.dw.of (dwOf g k b)) .load = loadOf (authOf s' χ) 0 b := by
    rw [Pi.add_apply, Field.of_self, show Field.dw.of (dwOf g k b) .load = 0 from Pi.single_eq_of_ne (by decide) _, loadOf, ← hK, lie_zero]; abel
  have e₂ : (Field.load.of (x.M + 0 + 0 - b.M) + Field.dw.of (dwOf g k b)) .dw = dwOf g k b := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of _ .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [Option.elim_some, e₁, e₂]
  refine must_vow A (owns₂ good0 _ _) N U rfl rfl hh ((b₁ ..).trans (by rw [loadCheck_true]; rfl)) (b₂ _) fun _ l T e h N R A => ?_
  refine must_pass (Q := fun _ _ T' => Plain T') A R (fun _ p e => e ▸ b₃ z [] p) (fun _ a ha => ?_) fun _ l _ T U hh N A => ?_
  · obtain ⟨gr, e, -⟩ := mem_passes (owns₂ good0 _ _) (.inl rfl) N ha
    exact ⟨e, N.grow gr⟩
  cases hp : pickOf g k b msg with
  | none => exact fun _ _ => nofun
  | some p =>
    refine must_round₂ (Q := fun _ _ => True) (j := 41) A (.inl (fun t => by simpa [begun] using new 3 t (by decide)) fun _ _ _ _ _ e => by cases e; rfl)
      (fun _ => rfl) (owns₂ good0 _ _) N rfl hear_none (o₀ z [] I) (fun a ha => ?_) fun _ l _ T N U hh _ A => ?_
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      exact ⟨.refl _, ⟨fun a ha => U.1 a (by omega), fun n hn => (update_of_ne hn.ne' ..).trans (U.2 n (by omega))⟩, by simpa [Local.after] using hh, fun _ => trivial⟩
    simp only [Field.of_self]
    refine must_round A .inr (owns₂ good0 _ _) N U rfl hh ((o₁ z []).trans (by rw [hp]; rfl)) fun _ l _ U hh A => ?_
    simp only [Field.of_self]
    exact must_round A .inr (owns₂ good0 _ _) N U rfl hh (o₂ z [] p) fun _ l _ U hh A => Must.pure fun _ => ⟨rfl, _, _, A⟩
end
attribute [local irreducible] pick in
theorem valid_pos : 0 < (wired (model caps)).adv (.random Oracle.law) {1, 3} ((wired (model caps)).forged 4 fun _ _ => True) (waiter f msg) := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine Witness.mem_lazy (g := Witness.table) (fun z => by cases z <;> exact Witness.mem_unif _) ?_ _ nofun
  obtain ⟨κ, e, h⟩ := mix_keygen (g := Witness.table) (at_start (f := f) 0) rfl
  obtain ⟨⟨o, c⟩, m⟩ := (κ Witness.keying0).support_nonempty
  obtain ⟨rfl, l, T, z, N, U, R, A⟩ := h _ Witness.zero_keying _ m
  have ok : Stores true true Witness.table 0 Witness.keying0 := stores (msg := []) (x' := default) (b := default) Witness.zero_key Witness.zero_keying
    ⟨by show Kept (testBits 0) (maskedImage 0 0 0); rw [Witness.bits_zero, Witness.image_zero]; exact ⟨rfl, fun _ => by simp [q]⟩,
      by simp [Short, tr, Witness.keying0]⟩
  rw [if_pos ok] at A
  obtain ⟨χ, hM⟩ := mem_law₀ Witness.zero_keying
  obtain ⟨κ', e', h'⟩ := mix_three (g := Witness.table) (msg := msg) A N (U.mono (by decide) zero_le_one) R keyed_idle (keyed_holder ok) hM
    fun n t hn => by simp; omega
  generalize key Witness.table 0 Witness.keying0 = k at A m e' h'
  obtain ⟨⟨o, c'⟩, m'⟩ := (κ' Witness.batch0).support_nonempty
  obtain ⟨rfl, _, _, A⟩ := h' _ (Witness.zero_batch _) _ m' (by
    simp only [pickOf, Middle.pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]
    exact Option.isSome_of_eq_some (Witness.pick_table ..))
  have mem : (some k, c') ∈ (law Witness.table (keygen (f := f) >>= fun r => three r.1 msg >>= fun _ => pure r.1) (start f 0)).support := by
    rw [law_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, e ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, Witness.zero_keying, m⟩, ?_⟩
    show _ ∈ (law _ (_ >>= _) _).support
    rw [law_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, e' ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, Witness.zero_batch _, m'⟩, Witness.mem_pure _⟩
  have few {P : ℕ → Prop} {d} (h : ∀ j, P j → bad j) : ¬ 2 ≤ #(@filter _ P d (com 0).parties) := not_le.2 (bears (e := id) good0 h).1
  have dishonest {x j} (p : ¬ (wired (model caps)).Honest c'.log x j) : bad j := by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  have stay {new} : ¬ (wired (model caps)).Agreed c'.log true ⟨k, com 0⟩ new := fun ⟨_, a⟩ => few (fun j p => p.elim (fun p => by
    obtain ⟨n, p⟩ := party.1 p; simpa using (A.started ..).1 p) dishonest) a
  have prot : (wired (model caps)).Protects c'.log true ⟨k, com 0⟩ := by
    refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 (.tail _ (.tail _ (.head _))), (A.noted ..).2 (.tail _ (.head _))⟩⟩, fun x r => ?_⟩
    obtain rfl : x = ⟨k, com 0⟩ := by induction r with
      | first => rfl
      | next _ a ih => exact absurd a (ih ▸ stay)
    exact bears (e := id) good0 fun _ => dishonest
  have ver : fixed Witness.table ((E f).verify () k msg (Witness.sig0 0)) = .pure True :=
    (Hop.fixed_eval Witness.table (p := (E f).verify () k msg (Witness.sig0 0)) fun _ _ _ _ _ => trivial).trans
      (congrArg _ (eq_true ((Hop.eval_bind Witness.table (call (Oracle.expandA _)) _).mpr (Witness.accepts_table msg Witness.table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))))
  refine Witness.mem_bind 0 Witness.zero_key (Witness.mem_then (⟨⟨k, com 0⟩, msg, Witness.sig0 0⟩, c') ?_
    (Witness.mem_then True (Witness.mem_then True (ver ▸ Witness.mem_pure _) (Witness.mem_true ⟨trivial, prot⟩)) (Witness.mem_true ⟨trivial, trivial⟩)))
  show _ ∈ (fixed _ (Prog.serve _ (_ >>= _) (start f 0))).support
  rw [serve_seq]
  exact Witness.mem_then _ mem (Witness.mem_pure _)

/-! ## All paths -/
theorem one_log (x : Move (E f)) (c : Cfg f) : Leaves (fun r => r.2.log = c.log ∨ ∃ i n y o l, x = .step i n y ∧ r.2.log = c.log.add (.step i n y o l))
    ((wired (model caps)).answer x c) := by
  cases x with
  | oracle z => exact fun _ => .inl rfl
  | step i n y => exact (Witness.Late.step_log _ i n y c).mono fun ⟨o, _⟩ e => by cases o; exacts [.inl e, .inr ⟨_, _, _, _, _, rfl, e⟩]
  | corrupt i => rw [show (wired (model caps)).answer _ c = _ from Released.corrupt_early i]; exact .inl rfl
  | ideal k y => simp only [Model.answer]; split_ifs; exacts [Core.leaves_map _ fun _ => .inl rfl, .inl rfl]
/-- No step read the sum of round 3. -/
def Unsummed (c : Cfg f) : Prop := ∀ i n σ e o l, .step i n (.inr (.sum σ, e)) o l ∉ c.log.events
theorem unsummed {p : Prog (Move (E f)) Move.Reply α} (h : p.Calls isSum 0) {c} (u : Unsummed c) :
    Leaves (fun r => Unsummed r.2) (p.serve (wired (model caps)).answer c) := by
  induction p generalizing c with
  | ret a => exact u
  | draw d k ih => exact fun b => ih b (h b) u
  | ask x k ih =>
    refine Hop.leaves_bind (one_log x c) fun r e => ih r.1 (by simpa using h.2 r.1) fun i n σ y o l q => ?_
    rcases e with e | ⟨_, _, _, _, _, rfl, e⟩ <;> rw [e] at q
    · exact u _ _ _ _ _ _ q
    rcases List.mem_cons.1 q with q | q
    · cases q; exact absurd h.1 (Nat.not_succ_le_zero 0)
    · exact u _ _ _ _ _ _ q
theorem late_pos : 0 < Released.wireForgery f caps {1, 3} (late (waiter f msg)) := by
  refine valid_pos.trans_le (Released.adv_le (P := fun r => Unsummed r.2) _ _ (fun s => unsummed
    ((calls_waiter (a := 0) (b := 0) (fun y _ e => by rw [e]; rfl) (fun _ => le_rfl) ((), fun _ => none)).mono le_rfl) fun _ _ _ _ _ _ => by simp)
    fun a c c' I u => Released.forged_half I a fun prot _ y h l ⟨r, _, en, _⟩ => ?_)
  refine not_le.2 (prot.2 h (Released.line_reach l)).1 (en.trans (card_le_card fun j m => mem_filter.2 ⟨(mem_filter.1 m).1, ?_⟩))
  exact (mem_filter.1 m).2.resolve_left fun ⟨_, _, _, _, q⟩ => let ⟨_, _, _, _, q⟩ := (I.late _ _ _ q).2; u _ _ _ _ _ _ q
/-- The state is reachable, and its log holds the events of `v`. -/
def Past (v : Log (E f)) (c : Cfg f) : Prop := (∃ w, Released.Inv c w) ∧ ∀ e ∈ v.events, e ∈ c.log.events
theorem Past.serve {v c} (h : Past v c) (p : Prog (Move (E f)) Move.Reply α) : Leaves (fun r => Past v r.2) (p.serve (wired (model caps)).answer c) := by
  refine Leaves.serve (B := Past v) _ (fun x c ⟨⟨w, I⟩, g⟩ => Leaves.and (P := fun r => ∃ w, Released.Inv r.2 w) ?_ ((one_log x c).mono fun r e y q => ?_)) p c h
  · cases x with
    | oracle z => exact fun _ => ⟨w, I⟩
    | step i n x => exact (I.step i n x).mono fun _ q => ⟨_, q.1⟩
    | corrupt i => rw [show (wired (model caps)).answer _ c = _ from Released.corrupt_early i]; exact ⟨w, I⟩
    | ideal k y => exact (I.ideal k y).mono fun _ q => ⟨_, q⟩
  · rcases e with e | ⟨_, _, _, _, _, -, e⟩ <;> rw [e]
    exacts [g y q, List.mem_cons_of_mem _ (g y q)]
/-- If the relay goes on to a result, the result and the state meet `P`. -/
def Ends (p : Net f α) (c : Cfg f) (P : α → Cfg f → Prop) : Prop := Leaves (fun r => ∀ a ∈ r.1, P a r.2) (p.run.serve (wired (model caps)).answer c)
theorem Ends.bind {p : Net f α} {k : α → Net f β} {c P} (h : Ends p c fun a c' => Ends (k a) c' P) : Ends (p >>= k) c P := by
  refine (congrArg _ (serve_seq ..)).mpr (Hop.leaves_bind h fun ⟨o, _⟩ q => ?_)
  cases o; exacts [nofun, q _ rfl]
theorem Ends.skip {p : Net f α} {k : α → Net f β} {v c P} (h : Past v c) (u : ∀ a c', Past v c' → Ends (k a) c' P) : Ends (p >>= k) c P :=
  .bind ((h.serve _).mono fun _ q _ _ => u _ _ q)
/-- Party 0 took the request and noted its release. -/
def Took (r : Request τ) (c : Cfg f) : Prop := ∃ o l, .step 0 3 (.inl (.sign r)) o l ∈ c.log.events ∧ .release [] ∈ l
theorem ends_three {v k} {c : Cfg f} (h : Past v c) : Ends (three k msg) c fun _ c' => Past v c' ∧ Took (request 0 k msg) c' := by
  refine .skip h fun _ _ h => .skip h fun _ _ h => .skip h fun _ _ h => .skip h fun _ c h => .bind (.bind (.bind ?_))
  obtain ⟨w, I⟩ := h.1
  refine (congrArg _ (serve_call ..)).mpr (((I.step 0 3 _).and (Witness.Late.step_log _ 0 3 _ c)).mono ?_)
  rintro ⟨_, c'⟩ ⟨⟨I', q⟩, lg⟩ y ⟨⟩ _ ⟨⟩
  dsimp only
  split
  swap; · exact nofun
  rename_i sent
  rintro _ ⟨⟩
  have rel : .release [] ∈ y.2 := by
    rw [← q y rfl]
    exact List.mem_append_right _ (by rw [if_pos ⟨rfl, fun e => by rw [e] at sent; cases sent⟩]; exact .head _)
  have now : Past c'.log c' := ⟨⟨_, I'⟩, fun _ => id⟩
  refine .skip now fun _ _ p => .skip p fun _ _ p _ _ => ⟨⟨p.1, fun e u => p.2 e ?_⟩, y.1, y.2, p.2 _ ?_, rel⟩
  · exact lg ▸ List.mem_cons_of_mem _ (h.2 e u)
  · exact lg ▸ List.mem_cons_self
theorem never : wireForgery f caps {1, 3} (waiter f msg) = 0 := by
  rw [wireForgery, Model.adv, Env.Pr, Env.law_random, Witness.Late.lazy_never, ENNReal.toReal_zero]
  intro s
  have h : Past (start f s).log (start f s) := ⟨⟨_, Released.inv_start _ s⟩, fun _ => id⟩
  have e : Ends (keygen >>= fun r => three r.1 msg >>= fun _ => pure r.1) (start f s)
      fun k c => Past (start f s).log c ∧ Took (request 0 k msg) c :=
    .skip h fun _ _ h => .bind ((ends_three h).mono fun _ q a u _ v => by cases v; exact q a u)
  show Leaves _ (Prog.serve _ (_ >>= _) (start f s) >>= fun r => (wired (model caps)).unanswered 4 r.1 r.2)
  rw [serve_seq, LawfulMonad.bind_assoc]
  have goal (a) (c : Cfg f) (h : c.log.Born a.origin → ¬ (wired (model caps)).New c.log c.log.Answered true 4 a) :
      Leaves (¬ ·) ((wired (model caps)).unanswered 4 a c) := by
    simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Core.leaves_seq _ fun _ u => h u.1.2.1 u.2
  refine Hop.leaves_bind e fun ⟨o, c⟩ q => ?_
  cases o with
  | none => exact goal _ c fun born => by obtain ⟨_, h, _⟩ := born.resolve_left id; cases h
  | some k =>
    obtain ⟨⟨⟨w, I⟩, g⟩, o, l, ev, rel⟩ := q k rfl
    refine fun _ _ _ _ => goal ⟨⟨k, com 0⟩, msg, _⟩ c fun _ new => ?_
    have an : c.log.Answered 0 (request 0 k msg) := ⟨[], 0, rfl, 3, ⟨o, l, ev⟩, _, o, l, ev, rel⟩
    have dis : ¬ (wired (model caps)).Honest c.log ⟨k, com 0⟩ 1 := fun q => q.2 ⟨1, rfl, g _ (by simp [start]), fun z => z.1⟩
    refine new _ .first ⟨request 0 k msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_),
      fun j hj hon => ?_, fun _ j _ ⟨_, i, e, n, st, q⟩ => ⟨?_, nofun⟩⟩
    · refine mem_filter.2 ⟨hj, ?_⟩
      rcases mem_insert.1 hj with rfl | e
      exacts [.inl an, .inr (mem_singleton.1 e ▸ dis)]
    · rcases mem_insert.1 hj with rfl | e
      exacts [an, (dis ((mem_singleton.1 e : j = 1) ▸ hon)).elim]
    · obtain ⟨r', st', m⟩ := I.signer _ _ _ q
      cases I.one _ _ _ _ st st'
      exact e ▸ m
theorem separates : Separates := fun _ _ =>
  ⟨meets (fun _ _ _ ha hb => calls_waiter (fun y e _ => hb y e) ha) (by decide) (by decide), late_pos, never⟩
end MoulinUnaided.Controls.Wire.Late
