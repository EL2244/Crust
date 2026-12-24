import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Math.Cost.LayerMain
/-! The cost of one call of the forger layer, on all paths, from the cost of its steps. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Comp forger.ForgerPhase

/-- Steps are bounded kind by kind. -/
def kind (op : U8) : forger.ForgerPhase → ℕ
  | .Fresh | .Making .. => 0
  | .Ready _ => op.val
  | .Relay _ => 11 | .Checked .. => 12 | .Patch .. => 13 | .Evaluated .. => 14 | .Valued .. => 15
  | .Tested .. => 16 | .Trying .. => 17 | .Made .. => 18 | .Picking .. => 19 | .Closing .. => 20
  | .Outs .. => 21 | .Opening .. => 22 | .Finishing .. => 23 | .Last .. => 24 | .Rest .. => 25

def isRouted : forger.ForgerPhase → Bool
  | .Trying .. | .Picking .. | .Opening .. => true
  | _ => false

def left (u : U128) (op : U8) : forger.ForgerPhase → ℕ
  | .Ready _ => if op = 8#u8 ∨ op = 9#u8 then 1200 else 4
  | s => rank u s

def slack (u : U128) (op : U8) : forger.ForgerPhase → ℕ
  | .Fresh | .Making .. => 0
  | s => 256 * left u op s

def room (op : U8) : forger.ForgerPhase → ℕ
  | .Ready _ => if op = 8#u8 ∨ op = 9#u8 then 64 else if op = 2#u8 ∨ op = 5#u8 then 2 else 0
  | .Trying _ _ _ _ _ a => 33 - a.val
  | .Made .. | .Evaluated .. => 1
  | _ => 0

/-- What follows the first step of a call. -/
def rest (e : ℕ → ℕ) : ℕ → ℕ
  | 1 => e 12 + e 13
  | 3 | 4 => e 11
  | 5 => e 14
  | 6 => e 15
  | 7 => e 16
  | 8 | 9 => 32 * e 17 + e 18 + e 19 + e 20 + 1030 * e 21
  | 10 => e 22 + e 23
  | _ => 0

/-- The sum of `e` over the steps that remain. -/
def pot (u : U128) (e : ℕ → ℕ) (op : U8) : forger.ForgerPhase → ℕ
  | .Fresh => (u.val + 2) * e 0
  | .Making _ n => (u.val - n.val + 1) * e 0
  | .Ready _ => e op.val + rest e op.val
  | .Checked .. => e 12 + e 13
  | .Trying _ _ _ _ _ a => (32 - a.val) * e 17 + e 18 + e 19 + e 20 + 1030 * e 21
  | .Made .. => e 18 + e 19 + e 20 + 1030 * e 21
  | .Picking .. => e 19 + e 20 + 1030 * e 21
  | .Closing .. => e 20 + 1030 * e 21
  | .Outs _ _ _ _ j => (1030 - j.val) * e 21
  | .Opening .. => e 22 + e 23
  | s => e (kind op s)

/-- The bytes of the answer. -/
def ret (op : U8) : forger.ForgerPhase → ℕ
  | .Ready _ => if op = 1#u8 then 137 else 2 ^ 27
  | .Checked .. | .Patch .. => 137
  | _ => 2 ^ 27

/-- The bytes of one call below beyond the load, with its answer. -/
def below (op : U8) : forger.ForgerPhase → ℕ
  | .Ready _ => if op = 1#u8 then 2 ^ 24 + num(digestBytes + 32) else 2 ^ 26 + 2
  | _ => 2 ^ 26 + 2

/-- The calls below that remain. -/
def asks (u : U128) : forger.ForgerPhase → ℕ
  | .Fresh => u.val
  | .Making _ n => u.val - n.val - 1
  | .Ready _ => 1
  | _ => 0

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128} {op : U8} {c c' : ℕ}
  {s s' : forger.ForgerPhase} {e : ℕ → ℕ}

theorem step_mul {k k' x : ℕ} (h : k' < k) : x + k' * x ≤ k * x := by
  have := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

theorem edge_facts (h : Edge op s s') (hr : rank u s' < rank u s) (w : Wf K u c s) (w' : Wf K u c' s') :
    left u 0#u8 s' < left u op s ∧ bump op s + room 0#u8 s' ≤ room op s ∧
      e (kind op s) + pot u e 0#u8 s' ≤ pot u e op s ∧ ret 0#u8 s' ≤ ret op s ∧
      (slack u 0#u8 s' + 256 ≤ slack u op s ∨ ∃ k n, s' = .Making k n) ∧
      (∀ t, s' ≠ .Ready t) ∧ (∀ t m, s' ≠ .Last t m) ∧ ∀ t p n, s' ≠ .Rest t p n := by
  cases s <;> cases s' <;> simp only [Edge] at h <;>
    (try rcases h with rfl | rfl) <;> (try subst h) <;>
    simp only [rank, Wf] at hr w w' <;>
    simp [left, rank, bump, room, kind, pot, rest, ret, slack]
  all_goals (repeat' apply And.intro)
  all_goals (try simp only [← Nat.add_assoc, Nat.add_le_add_iff_right])
  all_goals first
    | omega
    | exact step_mul (by omega)
    | exact Nat.mul_le_mul_right _ (by omega)
    | exact Nat.le_mul_of_pos_left _ (by omega)

theorem pot_ge (w : Wf K u c s) : e (kind op s) ≤ pot u e op s ∧ 1 ≤ left u op s ∧ bump op s ≤ room op s := by
  cases s <;> simp only [Wf] at w <;> simp only [left, rank, bump, room, kind, pot]
  all_goals (repeat' apply And.intro)
  all_goals first
    | omega
    | (split_ifs <;> first | omega | tauto)
    | exact Nat.le_mul_of_pos_left _ (by omega)
    | (simp only [Nat.add_assoc]; exact le_add_right (Nat.le_mul_of_pos_left _ (by omega)))

theorem KeysWf.le {k} (h : KeysWf c k) (e : c ≤ c') : KeysWf c' k :=
  { h with given := h.given.trans e }

theorem StWf.le {t} (h : StWf K c t) (e : c ≤ c') : StWf K c' t :=
  { h with
    keys := h.keys.le e
    cnt := fun b n x => (h.cnt b n x).trans e
    paid := fun b n x => (h.paid b n x).trans (Nat.mul_le_mul_left _ e)
    started := h.started.trans e }

theorem dec_srvMsg {q : Srv} {op m} {s : forger.ForgerPhase} (h : Down op m q s) :
    srvBelow.dec ([(srvMsg q).1.bv] :: (srvMsg q).2) = some q := by
  have k : ∀ {q : Srv}, (q = .key none ∨ (∃ i, i < 2 ^ 128 ∧ (q = .corrupt i ∨ q = .upkeep i ∨
      (∃ t r, q = .eval i t r) ∨ ∃ t x y, q = .check i t x y))) →
      srvBelow.dec ([(srvMsg q).1.bv] :: (srvMsg q).2) = some q := by
    rintro _ (rfl | ⟨i, hi, rfl | rfl | ⟨t, r, rfl⟩ | ⟨t, x, y, rfl⟩⟩)
    · rfl
    all_goals exact congrArg some (by rw [unnum_num hi])
  cases s <;> simp only [Down] at h
  · exact k (.inl h)
  · exact k (.inl h)
  rcases h with ⟨e, ho, -, -, hs⟩ | ⟨-, i, t, x, y, rfl, hi, -⟩
  · have e1 : (srvMsg q).1 = op := congrArg Prod.fst e
    rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [srvMsg] at e1 <;> subst e1 <;>
      first | exact absurd ho (by decide) | exact k (.inr ⟨_, hs, by simp⟩)
  · exact k (.inr ⟨i, hi, by simp⟩)

theorem size_clip4 (a b c d : Bytes) (hb : b.length = 4) :
    ReplyOk (clip [a, b, c, d]) ∧ size (clip [a, b, c, d]) ≤
      2 ^ 24 + 8 + min (2 ^ 24) c.length + min (2 ^ 24) d.length := by
  have e : clip [a, b, c, d] = [a.take (2 ^ 24), b.take (2 ^ 24), c.take (2 ^ 24), d.take (2 ^ 24)] := rfl
  simp only [e, ReplyOk, Cost.Short, size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_take, List.length_cons, List.length_nil, List.forall_mem_cons, List.getD_cons_succ,
    List.getD_cons_zero, hb, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  (repeat' apply And.intro) <;> omega

/-- The sizes of a call that goes below and of its answer. -/
theorem down_size {q : Srv} {m} (h : Down op m q s) (r : q.Ans ℕ) :
    ReplyOk (clip (srvBelow.enc q r)) ∧ size ([(srvMsg q).1.bv] :: (srvMsg q).2) +
      size (clip (srvBelow.enc q r)) ≤ load m s true + below op s := by
  have k : ∀ (r : (Srv.key none).Ans ℕ), ReplyOk (clip (srvBelow.enc _ r)) ∧
      size ([(srvMsg (.key none)).1.bv] :: (srvMsg (.key none)).2) +
        size (clip (srvBelow.enc _ r)) ≤ 0 + (2 ^ 26 + 2) := fun r => by
    have h1 : ReplyOk (clip (srvBelow.enc _ r)) := (size_clip4 _ _ _ _ rfl).1
    exact ⟨h1, by have := h1.2.2.2; change 2 + size _ ≤ _; erw [Nat.zero_add]; exact
      (Nat.add_comm ..).trans_le (Nat.add_le_add_right this 2)⟩
  cases s <;> simp only [Down] at h
  · subst h; exact k r
  · subst h; exact k r
  rcases h with ⟨e, ho, -⟩ | ⟨rfl, i, t, x, y, rfl, -, h1, h2⟩
  · have e1 : (srvMsg q).1 = op := congrArg Prod.fst e
    have e2 : (srvMsg q).2 = ofMsg m := congrArg Prod.snd e
    have h1 : ReplyOk (clip (srvBelow.enc q r)) := by
      rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [srvMsg] at e1 <;> subst e1 <;>
        first | exact absurd ho (by decide) | exact (size_clip4 _ _ _ _ rfl).1
    have := h1.2.2.2
    have n : op ≠ 1#u8 := by rcases ho with rfl | rfl | rfl <;> decide
    refine ⟨h1, ?_⟩
    simp only [e2, load, below, if_neg n, if_true, size, List.map_cons, List.sum_cons,
      List.length_singleton] at this ⊢
    omega
  · obtain ⟨h3, h4⟩ := size_clip4 (r.1.map (BitVec.ofNat 8)) [flag false, flag false, flag false, flag r.2]
      [] [] rfl
    refine ⟨h3, ?_⟩
    have : ((ofMsg m).getD 0 []).length ≤ size (ofMsg m) := by
      cases ofMsg m <;> simp [size]; omega
    change size [[_], num i, t, x, y] + size (clip [r.1.map (BitVec.ofNat 8),
      [flag false, flag false, flag false, flag r.2], [], []]) ≤ size (ofMsg m) + (2 ^ 24 + num(digestBytes + 32))
    simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton,
      length_num, List.length_nil, h2] at h4 this ⊢
    omega

theorem next_draw {m k b} (h : Next u op m s (s', .Draw k b)) (z) : k.val ≤ num(digestWords) ∧ b = isRouted s' ∧
    asks u s' = 0 ∧ (∀ q, ¬ Down 0#u8 z q s') ∧ ∀ y : alloc.vec.Vec U64, y.length = k.val → In 0#u8 z y s' := by
  have := h.2.2.2
  cases s' <;> simp_all [isRouted, asks, Down, In]

theorem next_echo {m x} (h : Next u op m s (s', .Echo x)) (z z') :
    false = isRouted s' ∧ asks u s' = 0 ∧ (∀ q, ¬ Down 0#u8 z q s') ∧ In 0#u8 z z' s' := by
  have := h.2.2.2.2
  cases s' <;> simp_all [isRouted, asks, Down, In]

theorem next_ask {m x} (h : Next u op m s (s', .Ask x)) (wf' : Wf K u c s') (z') :
    false = isRouted s' ∧ asks u s' + 1 ≤ asks u s ∧ (asks u s' = 0 ∨ below 0#u8 s' = below op s) ∧
      (∀ y q', Down 0#u8 y q' s' → Down op m q' s) ∧ ∀ y, ReplyOk (ofMsg y) → In 0#u8 y z' s' := by
  obtain ⟨r1, r2, -, ⟨q, -, dq⟩, r5⟩ := h
  cases s <;> simp only [Down] at dq <;> clear dq <;> cases s' <;> simp only [Edge] at r2 r5 <;>
    simp [isRouted, asks, Down, In, below] <;> simp only [rank, Wf] at r1 wf' <;> omega

theorem next_ret {m x} (h : Next u op m s (s', .Return x))
    (h1 : (∀ t, s = .Ready t → op ≠ 255#u8) ∧ (∀ t x, s ≠ .Last t x) ∧ ∀ t p k, s ≠ .Rest t p k) :
    (∃ t, s' = .Ready t) ∧ size (ofMsg x) ≤ ret op s := by
  cases s <;> cases s' <;> simp only [Next] at h <;> simp only [ret]
  all_goals first
    | exact absurd h.1 (h1.1 _ rfl)
    | exact absurd rfl (h1.2.1 _ _)
    | exact absurd rfl (h1.2.2 _ _ _)
    | exact ⟨⟨_, rfl⟩, h.2⟩
    | exact ⟨⟨_, rfl⟩, h.1⟩
    | exact ⟨⟨_, rfl⟩, by split; exacts [h.2.2 ‹_›, h.1]⟩

variable (K u) {w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} {a ℓ : ℕ} {ρ : ℕ → ℕ}

/-- A run of a step weighs at most `ρ` of its kind plus `ℓ` for each byte of the call. -/
def Runs (w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ) (ρ : ℕ → ℕ) (ℓ : ℕ) : Prop :=
  ∀ c s op m ws, c < 2 ^ 111 → Wf K u c s → In op m ws s →
    ((layerEnv (forgerProgram cx u) srvBelow).run (isRouted s)
      ((forgerProgram cx u).code s op m ws)).Bound w (ρ (kind op s) + ℓ * load m s true)
      fun r => ∃ o, r = some o ∧ Wf K u (c + bump op s) o.1 ∧ Next u op m s o

variable {K u}

/-- **One call.** `T` bounds the load, `d` the weight of a call below, and `C` the counters. -/
theorem go_call (hr : Runs K u w ρ ℓ) (ha : ∀ n : ℕ, w (.inl (.inl n)) ≤ a * n) {T d C : ℕ}
    (hC : C < 2 ^ 111) {n s b m ws Φ m' v c} (hm : toMsg m.2 = some m') (hv : toVec (u64s ws) = some v)
    (wf : Wf K u c s) (hin : In m.1 m' v s) (hb : b = isRouted s) (hc : c + room m.1 s ≤ C)
    (hn : left u m.1 s ≤ n) (hT : load m' s true + slack u m.1 s ≤ T)
    (hd : ∀ q, Down m.1 m' q s → w (.inr q) ≤ d)
    (h1 : (∀ t, s = .Ready t → m.1 ≠ 255#u8) ∧ (∀ t x, s ≠ .Last t x) ∧ ∀ t p k, s ≠ .Rest t p k)
    (hΦ : a * (size m.2 + ws.length) + pot u (fun k => ρ k + (ℓ + a) * T + num(2 * digestWords) * a) m.1 s +
      a * ret m.1 s + asks u s * (a * below m.1 s + d) ≤ Φ) :
    ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) n s b m ws).Bound w Φ
      fun o => ∃ t r, o = some (.Ready t, r) ∧ StWf K C t := by
  induction n generalizing s b m ws Φ m' v c with
  | zero => have := (pot_ge (e := ρ) (op := m.1) wf).2.1; omega
  | succ n ih =>
    set e := fun k => ρ k + (ℓ + a) * T + num(2 * digestWords) * a with he
    obtain ⟨g1, -, g3⟩ := pot_ge (e := e) (op := m.1) wf
    have tick : ∀ k, ((layerEnv (forgerProgram cx u) srvBelow).tick k).Bound w (a * k) fun _ => True :=
      fun k => (Bound.ask _).mono (ha k) fun _ h => h
    have l1 : ℓ * load m' s true ≤ ℓ * T := Nat.mul_le_mul_left _ (by omega)
    have l2 : a * load m' s true ≤ a * T := Nat.mul_le_mul_left _ (by omega)
    have ek : e (kind m.1 s) = ρ (kind m.1 s) + ℓ * T + a * T + num(2 * digestWords) * a := by simp only [he]; ring
    subst hb
    erw [Env.go_succ _ (forgerProgram cx u) hm hv]
    refine (tick _).bind (m := Φ - a * (size m.2 + ws.length)) (fun _ _ => ?_) (by omega)
    refine (hr c s m.1 m' v (by omega) wf hin).bind
      (m := Φ - a * (size m.2 + ws.length) - (ρ (kind m.1 s) + ℓ * T)) ?_ (by omega)
    rintro _ ⟨⟨s', x⟩, rfl, wf', nx⟩
    have ld : ∀ {y}, (∀ t, s' ≠ .Ready t) → load y s' true = load m' s' false := fun h => by
      cases s' <;> first | rfl | exact absurd rfl (h _)
    have sl : ∀ {y}, (∀ t, s' ≠ .Ready t) → load m' s' false ≤ load m' s true + 256 →
        (slack u 0#u8 s' + 256 ≤ slack u m.1 s ∨ ∃ k n, s' = .Making k n) →
        load y s' true + slack u 0#u8 s' ≤ T := fun h h2 h3 => by
      rcases h3 with h3 | ⟨k, n, rfl⟩
      · rw [ld h]; omega
      · exact Nat.zero_le _
    obtain ⟨z, hz, ez⟩ := toMsg_some (m := []) (by simp [Cost.Short])
    obtain ⟨z', hz', -⟩ := toVec_some (l := u64s []) (by simp)
    cases x with
    | Draw k b' =>
      have k6 := next_draw nx z
      obtain ⟨r1, r2, r3, -⟩ := nx
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := edge_facts (e := e) r2 r1 wf wf'
      refine (words_bound _ _ ha k.val).bind (m := Φ - a * (size m.2 + ws.length) -
        (ρ (kind m.1 s) + ℓ * T) - a * k.val) (fun l hl => ?_) ?_
      · obtain ⟨y, hy, ey⟩ := toVec_some (l := u64s l) (by simp; omega)
        have := Nat.mul_le_mul_left a f4
        have := Nat.mul_le_mul_left a k6.1
        refine ih (m := (0#u8, [])) hz hy wf' (k6.2.2.2.2 y (by simp [ey, hl])) k6.2.1 (by dsimp only; omega)
          (by dsimp only; omega) (sl f6 r3 f5) (fun q h => absurd h (k6.2.2.2.1 q)) ⟨fun t h => absurd h (f6 t), f7⟩ ?_
        simp only [k6.2.2.1, show size [] = 0 from rfl, hl, Nat.zero_add, Nat.zero_mul]
        omega
      · have := Nat.mul_le_mul_left a k6.1; omega
    | Echo x =>
      have k6 := next_echo nx z z'
      obtain ⟨r1, r2, r3, r4, -⟩ := nx
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := edge_facts (e := e) r2 r1 wf wf'
      have := Nat.mul_le_mul_left a f4
      simp only [Option.elim, Env.next, r4]
      refine ih (m := (0#u8, [])) hz hz' wf' k6.2.2.2 k6.1 (by dsimp only; omega)
        (by dsimp only; omega) (sl f6 r3 f5) (fun q h => absurd h (k6.2.2.1 q)) ⟨fun t h => absurd h (f6 t), f7⟩ ?_
      simp only [k6.2.1, show size [] = 0 from rfl, List.length_nil, Nat.zero_mul]
      omega
    | Ask x =>
      have k6 := next_ask nx wf' z'
      obtain ⟨r1, r2, r3, ⟨q, eq, dq⟩, -⟩ := nx
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := edge_facts (e := e) r2 r1 wf wf'
      have p1 : asks u s' * (a * below 0#u8 s' + d) + (a * below m.1 s + d) ≤
          asks u s * (a * below m.1 s + d) := by
        refine le_trans ?_ (Nat.mul_le_mul_right _ k6.2.1)
        rcases k6.2.2.1 with h | h <;> rw [h] <;> simp [Nat.succ_mul]
      have := Nat.mul_le_mul_left a f4
      have := hd q dq
      have big : ∀ r, a * size (ofMsg x) + a * size (clip (srvBelow.enc q r)) ≤
          a * load m' s true + a * below m.1 s := fun r => by
        rw [← Nat.mul_add, ← Nat.mul_add, eq]; exact Nat.mul_le_mul_left _ (down_size dq r).2
      have b0 := big q.idle
      simp only [Option.elim, Env.next]
      refine (tick _).bind (m := Φ - a * (size m.2 + ws.length) - (ρ (kind m.1 s) + ℓ * T) -
        a * size (ofMsg x)) (fun _ _ => ?_) (by omega)
      have : (layerEnv (forgerProgram cx u) srvBelow).ask (ofMsg x) =
          (fun r => some (clip (srvBelow.enc q r))) <$> Model.call q := by
        simp only [layerEnv, eq, dec_srvMsg dq]; rfl
      rw [Env.andThen, this]
      refine ⟨by change w (.inr q) ≤ _; omega, fun r => ?_⟩
      obtain ⟨y, hy, ey⟩ := toMsg_some (down_size dq r).1.1
      have := big r
      refine ih (m := (0#u8, clip (srvBelow.enc q r))) hy hz' wf' (k6.2.2.2.2 y (ey ▸ (down_size dq r).1))
        k6.1 (by dsimp only; omega) (by dsimp only; omega) (sl f6 r3 f5) (fun q' h => hd q' (k6.2.2.2.1 _ _ h))
        ⟨fun t h => absurd h (f6 t), f7⟩ ?_
      simp only [List.length_nil, Nat.add_zero]
      change _ ≤ _ - w (.inr q)
      omega
    | Return x =>
      obtain ⟨⟨t, rfl⟩, h2⟩ := next_ret nx h1
      have := Nat.mul_le_mul_left a h2
      exact ((tick _).map _ fun _ _ => ⟨t, _, rfl, StWf.le wf' (by omega)⟩).mono (by omega) fun _ h => h
    | _ => exact nx.elim

end Sylvanite.Impl.Forger
