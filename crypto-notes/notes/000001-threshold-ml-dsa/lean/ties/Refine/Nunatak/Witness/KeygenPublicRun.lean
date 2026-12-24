import Refine.Nunatak.Witness.KeygenCourier
import Refine.Nunatak.Proof.Keygen.Linked.Listed
/-! # The honest run on the public calls: one call on a table, and a courier for any game on these calls -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game
open Wire (world)
open Honest (replyOf)

variable {B : Hashes}
section Courier
variable {Q : Type} {R : Q → Type} (send : ℕ → Party → Bytes → Bytes → Prog Q R (Option Bytes))
  (think : State B → Bytes → Prog Q R (Option (Outbox field (kem B) × State B))) (c : Party) (ρ : Roles)
/-- n more rounds from round r, with the corrupt party's state, the three inputs of relay and its last reply. It takes the heads
off the honest replies of round 1, and puts the digest that it reads there at the head of its own. It gives its last reply. -/
def bears : ℕ → ℕ → State B → List Bytes → Bytes → Prog Q R Bytes
  | 0, _, _, _, last => pure last
  | n + 1, r, st, ins, last => do
    let a ← send r (c + 1) ins[(c + 1).val]! last
    let b ← send r (c + 2) ins[(c + 2).val]! last
    (← think st ins[c.val]!).elim (pure last) fun o =>
      let cut (x : Option Bytes) := (x.getD []).drop (if r = 1 then 85 else 0)
      let reply (j : Party) := if j = c then sealed B o.2 r o.1 else if j = c + 1 then cut a else cut b
      bears n (r + 1) o.2 ((relayed ρ r (.ofFn reply)).toOption.getD [])
        ((if r = 1 then headOf c (((a.getD []).drop 21).take 64) else []) ++ reply c)
end Courier

variable {C : Linked.Outside B} {T : Game.Tables B} {c : Party} {ρ : Roles} {keys : Linked.Identity}
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {n : Str32} {cs : Party → (kem B).Coins}
variable (C T c fresh coins n cs) in
/-- The broadcasts of round 0 in the honest run. -/
abbrev hellos : Party → Hello (kem B) := Honest.helloOf (all C.toOutside T c coins n cs) seeds (update fresh c n)
variable (C T c ρ keys fresh coins n cs) in
/-- The digest of the honest run. -/
def runDigest : Bytes := B.sha (runInput (roleByte ρ) (identityKeys keys) (helloBytes B <| hellos C T c fresh coins n cs ·))
variable (C T c ρ keys fresh coins n cs) in
/-- The replies of the honest run on the public calls. -/
def shown (r : ℕ) (p : Party) : Bytes :=
  (if r = 1 then headOf p (runDigest C T c ρ keys fresh coins n cs) else []) ++ replyOf (wires C.toOutside T c ρ fresh coins n cs) r p
variable (C T c ρ keys fresh coins n cs) in
/-- The corrupt party's last reply before round r. -/
def before : ℕ → Bytes
  | 0 => []
  | r + 1 => shown C T c ρ keys fresh coins n cs r c
variable (C T c ρ keys fresh coins n cs) in
/-- The table of the honest run, with each honest party i at the stage sg i. -/
structure Reached (sg : Party → ℕ) (t : Linked.Table B) : Prop where
  run : t.roles = ρ ∧ t.fresh = fresh ∧ t.coins = coins
  phase : ∀ i ≠ c, Phased C.toOutside T c ρ fresh coins n cs (sg i) i (t.phase i)
  sent : ∀ i ≠ c, ∀ s < 2, s < sg i → t.sent s i = some (shown C T c ρ keys fresh coins n cs s i)
  bound : ∀ i ≠ c, sg i = 2 → ∃ D ∈ t.bound i, bytes D.val = runDigest C T c ρ keys fresh coins n cs
theorem headOf_length (p : Party) (d : Bytes) : (headOf p d).length = 21 + d.length := by
  have : (ascii "nunatak/keygen-bound").length = 20 := by decide +kernel
  simp [headOf, this]; omega
theorem ok_of {α} {g : Except nunatak.Abort α} {v} (u : g.toOption = some v) : g = .ok v := by
  cases g with
  | error => exact nomatch u
  | ok => exact congrArg _ (Option.some.inj u)
variable (A : Honest.Agree (all C.toOutside T c coins n cs) seeds)
include A in
theorem reply_length {r : ℕ} (two : r < 2) (p : Party) :
    (replyOf (wires C.toOutside T c ρ fresh coins n cs) r p).length = if r = 0 then 32 + (2 - p.val) * 1568 else p.val * 1568 := by
  letI : nunatak.Ext := C.X T n cs
  rw [replyOf, if_pos two, Honest.wire_length A (reads _) (by omega)]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  all_goals rcases Honest.three_cases p with rfl | rfl | rfl <;> simp [messageLength, bodyLength]
theorem wire_early {r : ℕ} (two : r < 2) {i j : Party} (d : i ≠ j) :
    replyOf (wires C.toOutside T c ρ fresh coins n cs) r j = wires C.toOutside T c ρ fresh coins n cs r j i := by
  rw [replyOf, if_pos two]; unfold wires Honest.wire; rw [(Honest.sent_early two d).1]; simp only [two, if_true]
theorem wire_self (r : ℕ) (i : Party) : wires C.toOutside T c ρ fresh coins n cs r i i = [] := by
  unfold wires Honest.wire; rw [Honest.sent_self]; rfl
theorem reply_hello (p : Party) : replyOf (wires C.toOutside T c ρ fresh coins n cs) 0 p = helloBytes B (hellos C T c fresh coins n cs p) := by
  rcases Honest.three_cases p with rfl | rfl | rfl <;> rfl
include A in
/-- Two replies of the honest run pass the test of round 2. -/
theorem unbound_shown (i : Party) (l : (runDigest C T c ρ keys fresh coins n cs).length = 64) :
    unbound i (runDigest C T c ρ keys fresh coins n cs) (shown C T c ρ keys fresh coins n cs 1 (lower i))
      (shown C T c ρ keys fresh coins n cs 1 (higher i)) = .ok (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) 2 i) := by
  have h (p) : (headOf p (runDigest C T c ρ keys fresh coins n cs)).length = 85 := by rw [headOf_length, l]
  have one (p : Party) : Keygen.named p (p.val * 1568) (runDigest C T c ρ keys fresh coins n cs) (shown C T c ρ keys fresh coins n cs 1 p) = .ok () := by
    rw [Keygen.named, shown, if_pos rfl, if_neg (by rw [List.length_append, h, reply_length A (by omega)]; simp), if_pos (List.take_left' (h p))]
  have cut (p : Party) : (shown C T c ρ keys fresh coins n cs 1 p).drop 85 = replyOf (wires C.toOutside T c ρ fresh coins n cs) 1 p := by
    rw [shown, if_pos rfl, List.drop_left' (h p)]
  rw [unbound, one, one, cut, cut]
  refine congrArg (fun x => Except.ok (2 :: x)) ?_
  have w {j : Party} (d : i ≠ j) := wire_early (C := C) (T := T) (ρ := ρ) (fresh := fresh) (coins := coins) (n := n) (cs := cs) (c := c)
    Nat.one_lt_two d
  rw [Honest.flat3]
  rcases Honest.three_cases i with rfl | rfl | rfl
  · rw [wire_self, ← w (j := 1) (by decide), ← w (j := 2) (by decide), List.nil_append]; rfl
  · rw [wire_self, ← w (j := 0) (by decide), ← w (j := 2) (by decide), List.append_nil]; rfl
  · rw [wire_self, ← w (j := 0) (by decide), ← w (j := 1) (by decide), List.append_nil]; rfl
variable (K : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs))
  (G : ∀ n cs own, @BindCalls (onto B (C.H T n cs)) (C.X T n cs) (Holds _ own) (fun x st => next _ own st (early _ x st)) 9
    fun st => roleByte st.roles) (Y : Linked.Keyed keys)
  (U : ∀ p i, ¬ KeyRefused (all C.toOutside T c coins n cs) (seeds p) i p (helloBytes _ (hellos C T c fresh coins n cs i)))
theorem Reached.moved {sg : Party → ℕ} {t : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg t) {i : Party} {ph}
    (p : Phased C.toOutside T c ρ fresh coins n cs (sg i + 1) i ph) {d}
    (b : sg i = 1 → ∃ D ∈ d, bytes D.val = runDigest C T c ρ keys fresh coins n cs) :
    Reached C T c ρ keys fresh coins n cs (update sg i (sg i + 1)) { t with
      phase := update t.phase i ph, bound := update t.bound i d
      sent := update t.sent (sg i) (update (t.sent (sg i)) i (some (shown C T c ρ keys fresh coins n cs (sg i) i))) } := by
  refine ⟨h.run, fun j hj => ?_, fun j hj s two l => ?_, fun j hj e => ?_⟩ <;> by_cases x : j = i
  · subst x; simpa only [update_self] using p
  · simpa only [update_of_ne x] using h.phase j hj
  · subst x
    rw [update_self] at l
    by_cases y : s = sg j
    · subst y; simp only [update_self]
    · simpa only [update_of_ne y] using h.sent j hj s two (by omega)
  · rw [update_of_ne x] at l
    by_cases y : s = sg i
    · subst y; simpa only [update_self, update_of_ne x] using h.sent j hj _ two l
    · simpa only [update_of_ne y] using h.sent j hj s two l
  · subst x; rw [update_self] at e; simpa only [update_self] using b (by omega)
  · rw [update_of_ne x] at e; simpa only [update_of_ne x] using h.bound j hj e
include A K G Y U in
/-- **One public call of the honest run.** -/
theorem call_one {sg : Party → ℕ} {t : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg t) {i : Party} (hi : i ≠ c)
    (l : sg i ≤ 9) : ∃ x, t.phase i = .live x ∧ x.step.val = sg i ∧ ∀ z y,
      (sg i ≠ 0 → z = if sg i = 2 then shown C T c ρ keys fresh coins n cs 1 c
        else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) →
      (sg i = 2 → y = shown C T c ρ keys fresh coins n cs 1 (third i c)) →
      ∃ o t', Linked.called c C T keys t i x z y = some (some o, t') ∧ Reached C T c ρ keys fresh coins n cs (update sg i (sg i + 1)) t' ∧
        (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) := by
  obtain ⟨-, rfl, rfl⟩ := h.run
  obtain ⟨st, a, f, p⟩ := h.phase i hi
  rw [if_pos l] at p
  obtain ⟨x, ph, p⟩ := p
  have e : x.step.val = sg i := p.place.2.1.trans a.facts.2.2
  refine ⟨x, ph, e, fun z y hz hy => ?_⟩
  obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f (t.fresh i) (early (onto B (C.H T (t.fresh i) (t.coins i))) x st)
  rw [update_of_ne hi] at n₁ n₄
  obtain ⟨me, ro, stage⟩ := a.facts
  letI := C.X T (t.fresh i) (t.coins i)
  by_cases two : sg i = 2
  · obtain ⟨D, eD, bD⟩ := h.bound i hi two
    have l64 : (runDigest C T c ρ keys t.fresh t.coins n cs).length = 64 := by rw [← bD]; simp
    have short (p) : (shown C T c ρ keys t.fresh t.coins n cs 1 p).length < 2 ^ 32 - 1 := by
      have := p.2
      rw [shown, if_pos rfl, List.length_append, headOf_length, l64, reply_length A (by omega)]; simp; omega
    obtain ⟨z', ez, bz⟩ := slice_of_length (short c)
    obtain ⟨y', ey, by'⟩ := slice_of_length (short (third i c))
    obtain ⟨v, ev, g⟩ := value_of_spec ((G _ _ _).checked ⟨x, D⟩ st (if lower i = c then z' else y') (if lower i = c then y' else z') p
      (stage.trans two))
    have s₁ : bytes (if lower i = c then z' else y').val = shown C T c ρ keys t.fresh t.coins n cs 1 (lower i) := by
      split <;> rename_i w
      · rw [bz, w]
      · rw [by', (by decide : ∀ i c : Party, i ≠ c → lower i ≠ c → third i c = lower i) i c hi w]
    have s₂ : bytes (if lower i = c then y' else z').val = shown C T c ρ keys t.fresh t.coins n cs 1 (higher i) := by
      split <;> rename_i w
      · rw [by', (by decide : ∀ i c : Party, i ≠ c → lower i = c → third i c = higher i) i c hi w]
      · rw [bz, (by decide : ∀ i c : Party, i ≠ c → lower i ≠ c → higher i = c) i c hi w]
    rw [two] at n₁
    dsimp only at g
    rw [s₁, s₂, bD, me, unbound_shown A i l64] at g
    rw [show ∀ {α β : Type} (a : α) (k : α → Except nunatak.Abort β), Except.ok a >>= k = k a from fun _ _ => rfl, ok_of n₁] at g
    obtain ⟨u, rfl, g₁, g₂⟩ := Honest.Gives.ok g
    have b : bytes u.2.val = shown C T c ρ keys t.fresh t.coins n cs (sg i) i := by
      rw [shown, if_neg (by omega), List.nil_append, ← n₄ (by omega), two]; exact g₂
    refine ⟨_, _, ?_, h.moved (ph := .live u.1) (d := none) ⟨o.2, n₂, n₃, by rw [if_pos (by omega)]; exact ⟨_, rfl, g₁⟩⟩ (by omega),
      fun _ => rfl⟩
    rw [hz (by omega), hy two, if_pos two]
    simp only [Linked.called, e, two, ez, ey, Option.mem_def.1 eD, Option.bind_some, ev, Option.map_some, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, if_false, if_true, b]
  obtain ⟨z', ez, bz⟩ := slice_of_length ((input_short (C := C.toOutside) A (sg i) l i).trans (by norm_num))
  have ez : slice (if sg i = 0 then [] else z) = some z' := by
    split <;> rename_i w
    · rw [w] at ez; exact ez
    · rw [hz w, if_neg two]; exact ez
  by_cases one : sg i = 1
  · obtain ⟨v, ev, g⟩ := value_of_spec ((G _ _ _).bind x st keys z' p Y.2)
    rw [if_neg (not_not.2 (stage.trans one)), if_neg (not_not.2 Y.1), bz, ok_of n₁] at g
    obtain ⟨u, rfl, g₁, -, g₂, g₃⟩ := Honest.Gives.ok g
    have d : bytes u.1.digest.val = runDigest C T c ρ keys t.fresh t.coins n cs := by
      rw [one] at n₂
      rw [g₂, ro, show o.2 = _ from n₂]
      simp only [digestOf, runDigest, runInput, List.append_assoc]
      exact C.digest ..
    have b : bytes u.2.val = shown C T c ρ keys t.fresh t.coins n cs (sg i) i := by
      rw [shown, if_pos one, ← n₄ (by omega), g₃, d, me, one]
    refine ⟨_, _, ?_, h.moved (ph := .live u.1.state) (d := some u.1.digest)
      ⟨o.2, n₂, n₃, by rw [if_pos (by omega)]; exact ⟨_, rfl, g₁⟩⟩ fun _ => ⟨_, rfl, d⟩, fun _ => rfl⟩
    simp only [Linked.called, listed_bind, e, ez, Option.bind_some, if_pos one, ev, Option.map_some, b]
  by_cases nine : sg i = 9
  · obtain ⟨v, ev, g⟩ := value_of_spec ((K _ _).finish _ x st z' p)
    rw [if_pos (stage.trans nine), bz, ok_of n₁] at g
    obtain ⟨u, rfl, sh, g₁, g₂⟩ := Honest.Gives.ok g
    refine ⟨[], { t with phase := update t.phase i (.kept u) }, ?_, ⟨h.run, fun j hj => ?_, fun j hj s w l => ?_, fun j hj e => ?_⟩, by omega⟩
    · simp only [Linked.called, e, ez, Option.bind_some, if_neg one, if_neg two, if_pos nine, ev, Option.map_some]
    all_goals by_cases w' : j = i
    · subst w'
      simp only [update_self]
      exact ⟨o.2, n₂, n₃, by rw [if_neg (by omega)]; exact ⟨u, sh, rfl, g₁, g₂⟩⟩
    · simpa only [update_of_ne w'] using h.phase j hj
    · subst w'; exact h.sent j hj s w (by omega)
    · rw [update_of_ne w'] at l; exact h.sent j hj s w l
    · subst w'; rw [update_self] at e; omega
    · rw [update_of_ne w'] at e; exact h.bound j hj e
  · obtain ⟨v, ev, g⟩ := value_of_spec ((G _ _ _).round x st z' p)
    rw [if_neg (by rw [stage]; omega), bz, ok_of n₁] at g
    obtain ⟨u, rfl, g₁, g₂⟩ := Honest.Gives.ok g
    have b : bytes u.2.val = shown C T c ρ keys t.fresh t.coins n cs (sg i) i := by
      rw [shown, if_neg one, List.nil_append, ← n₄ (by omega), g₂, stage]
    refine ⟨_, _, ?_, h.moved (ph := .live u.1) (d := none) ⟨o.2, n₂, n₃, by rw [if_pos (by omega)]; exact ⟨_, rfl, g₁⟩⟩ (by omega),
      fun _ => rfl⟩
    simp only [Linked.called, Linked.rounded_eq, e, ez, Option.bind_some, if_neg one, if_neg two, if_neg nine, ev, Option.map_some, b]
include G in
/-- checked refuses a reply of the other honest party whose head holds another digest. -/
theorem call_refused {sg : Party → ℕ} {t : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg t) {i : Party} (hi : i ≠ c)
    (two : sg i = 2) {z y : Bytes} (lz : z.length < 2 ^ 32 - 1) (ly : y.length < 2 ^ 32 - 1)
    (other : y.take 85 ≠ headOf (third i c) (runDigest C T c ρ keys fresh coins n cs)) : ∃ x, t.phase i = .live x ∧ x.step.val = 2 ∧
      Linked.called c C T keys t i x z y = some (none, { t with phase := update t.phase i .stopped }) := by
  obtain ⟨-, rfl, rfl⟩ := h.run
  obtain ⟨st, a, f, p⟩ := h.phase i hi
  rw [if_pos (by omega)] at p
  obtain ⟨x, ph, p⟩ := p
  obtain ⟨me, -, stage⟩ := a.facts
  have e : x.step.val = 2 := p.place.2.1.trans (stage.trans two)
  refine ⟨x, ph, e, ?_⟩
  letI := C.X T (t.fresh i) (t.coins i)
  obtain ⟨D, eD, bD⟩ := h.bound i hi two
  obtain ⟨z', ez, bz⟩ := slice_of_length lz
  obtain ⟨y', ey, by'⟩ := slice_of_length ly
  obtain ⟨v, ev, g⟩ := value_of_spec ((G _ _ _).checked ⟨x, D⟩ st (if lower i = c then z' else y') (if lower i = c then y' else z') p
    (stage.trans two))
  have bad (m) : ∃ a, Keygen.named (third i c) m (bytes D.val) y = .error a := by
    unfold Keygen.named
    split
    exacts [⟨_, rfl⟩, ⟨_, if_neg (bD ▸ other)⟩]
  obtain ⟨a, ea⟩ : ∃ a, unbound i (bytes D.val) (bytes (if lower i = c then z' else y').val)
      (bytes (if lower i = c then y' else z').val) = .error a := by
    unfold unbound
    split <;> rename_i w
    · obtain ⟨a, ea⟩ := bad ((higher i).val * 1568)
      rw [by', ← (by decide : ∀ i c : Party, i ≠ c → lower i = c → third i c = higher i) i c hi w] at *
      rw [ea]
      cases Keygen.named (lower i) ((lower i).val * 1568) (bytes D.val) (bytes z'.val) <;> exact ⟨_, rfl⟩
    · obtain ⟨a, ea⟩ := bad ((lower i).val * 1568)
      rw [by', ← (by decide : ∀ i c : Party, i ≠ c → lower i ≠ c → third i c = lower i) i c hi w] at *
      rw [ea]
      exact ⟨_, rfl⟩
  dsimp only at g
  rw [me, ea] at g
  cases v with
  | Ok _ => exact g.elim
  | Err _ => simp only [Linked.called, e, ez, ey, Option.mem_def.1 eD, Option.bind_some, ev, Option.map_some, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, if_false, if_true]

/-! ## The courier against any host -/

section Host
variable {Q σ : Type} {R : Q → Type} (g : (q : Q) → σ → world.Prog (R q × σ)) (ask : (z : Call field (kem B)) → Prog Q R z.Reply)
/-- The calls of the oracles, through ask. No other move is made. -/
def oracled : (m : Move B Unit) → Prog Q R m.Reply
  | .oracle z => ask z
  | .start _ => pure ()
  | .deliver .. | .share .. | .batch .. => pure none
variable (cs) in
/-- The corrupt party's step, by calls of the oracles alone. -/
def thinks (st : State B) (x : Bytes) : Prog Q R (Option (Outbox field (kem B) × State B)) := (stepBy cs st x).via (oracled ask)
def other : Move B Unit → Bool | .oracle _ => false | _ => true
variable (O : ∀ z s, (ask z).serve g s = pure (T z, s))
include O in
theorem oracled_eq (F) {α : Type} {p : Prog (Move B Unit) Move.Reply α} (h : p.Calls other 0) (s w) :
    (p.via (oracled ask)).serve g s = (fun r => (r.1, s)) <$> p.serve (Game.host C.toOutside T F c) w := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask m k ih =>
    cases m
    case oracle z =>
      refine (serve_seq ..).trans ?_
      rw [show oracled ask (.oracle z) = ask z from rfl, O]
      exact ih _ ((h.2 _).mono (Nat.sub_le ..))
    all_goals exact absurd h.1 (Nat.not_succ_le_zero 0)
theorem asked_calls {α : Type} (p : Program B α) : (asked (Yb := Unit) cs p).Calls other 0 := by
  unfold asked
  generalize p.run = q
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => cases x <;> first | exact ih _ | exact ⟨le_rfl, fun _ => ih _⟩
include O in
theorem thinks_eq {st : State B} (f : Fit st) {x e o} (h : Shaped' st x)
    (a : (next (onto B (C.H T n cs)) (ownOf (onto B (C.H T n cs))) st e x).toOption = some o) (s) :
    (thinks cs ask st x).serve g s = pure (some o, s) := by
  have F : Str32 → Name → Rec Unit × KRec field := streams B
  rw [thinks, oracled_eq (C := C) (c := 0) g ask O F (p := stepBy cs st x)
    ((asked_calls _).bind (a := 0) (b := 0) fun _ => (asked_calls _).bind (a := 0) (b := 0) fun _ =>
      (asked_calls _).bind (a := 0) (b := 0) fun _ => asked_calls _) s ⟨[], false⟩,
    step_eq cs C.toOutside T F 0 n f h a]
  rfl
variable (send : ℕ → Party → Bytes → Bytes → Prog Q R (Option Bytes)) (Good : (Party → ℕ) → σ → Prop)
  (S : ∀ sg s i, i ≠ c → Good sg s → sg i ≤ 9 → sg i ≤ sg (third i c) → ∃ o s',
    (send (sg i) i (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i)
      (before C T c ρ keys fresh coins n cs (sg i))).serve g s = pure (some o, s') ∧ Good (update sg i (sg i + 1)) s' ∧
      (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) ∧ (sg i = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64))
include A U O S in
theorem bears_run (k : ℕ) : ∀ r, r + k ≤ 10 → ∀ sg s (st : State B), Good sg s → (∀ i ≠ c, sg i = r) →
    Stage C.toOutside T c ρ fresh coins n cs r c st → Fit st → ∀ ins last,
    (r ≤ 9 → ins = .ofFn (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r) ∧ last = before C T c ρ keys fresh coins n cs r) →
    ∃ sg' s' last', (bears send (thinks cs ask) c ρ k r st ins last).serve g s = pure (last', s') ∧ Good sg' s' ∧
      (∀ i ≠ c, sg' i = r + k) ∧ (r + k ≤ 9 → last' = before C T c ρ keys fresh coins n cs (r + k)) := by
  induction k with
  | zero => exact fun r _ sg s _ h e _ _ _ last i => ⟨sg, s, last, rfl, h, e, fun l => (i l).2⟩
  | succ k ih =>
    intro r e sg s st h at' a f ins last hi
    have l : r ≤ 9 := by omega
    obtain ⟨rfl, rfl⟩ := hi l
    have get (j : Party) : (List.ofFn (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r))[j.val]! =
        Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) r j := by rcases Honest.three_cases j with rfl | rfl | rfl <;> rfl
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 := by
      clear * -; revert c; decide
    obtain ⟨o₁, s₁, e₁, p₁, q₁, d₁⟩ := S sg s _ c₁ h (by rw [at' _ c₁]; exact l) (by rw [c₄, at' _ c₁, at' _ c₂])
    rw [at' _ c₁] at e₁ p₁ q₁ d₁
    have x : update sg (c + 1) (r + 1) (c + 2) = r := by rw [update_of_ne c₃, at' _ c₂]
    obtain ⟨o₂, s₂, e₂, p₂, q₂, -⟩ := S _ s₁ _ c₂ p₁ (by rw [x]; exact l) (by rw [x, c₅, update_self]; omega)
    rw [x] at e₂ p₂ q₂
    obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f n []
    rw [update_self] at n₁ n₄
    rw [sealed_own cs C.toOutside T n o.2 r o.1] at n₄
    have two (i : Party) (hi : i ≠ c) : i = c + 1 ∨ i = c + 2 := by clear * - hi; revert i c; decide
    rw [bears, serve_seq, get, e₁, pure_bind, serve_seq, get, e₂, pure_bind, get, serve_seq,
      thinks_eq g ask O f (shaped A l a) n₁]
    erw [pure_bind]
    have cut (j) : (shown C T c ρ keys fresh coins n cs r j).drop (if r = 1 then 85 else 0) =
        replyOf (wires C.toOutside T c ρ fresh coins n cs) r j := by
      unfold shown
      split
      · exact List.drop_left' (by rw [headOf_length, d₁ ‹_›])
      · rfl
    have reply (z : r < 9) : (fun j : Party => if j = c then sealed B o.2 r o.1 else
        if j = c + 1 then ((some o₁).getD []).drop (if r = 1 then 85 else 0) else ((some o₂).getD []).drop (if r = 1 then 85 else 0)) =
        replyOf (wires C.toOutside T c ρ fresh coins n cs) r := by
      funext j
      split <;> rename_i x
      · rw [x]; exact n₄ z
      · rcases two j x with rfl | rfl
        · rw [if_pos rfl, Option.getD_some, q₁ z, cut]
        · rw [if_neg c₃, Option.getD_some, q₂ z, cut]
    dsimp only [Option.elim_some]
    rw [show r + (k + 1) = r + 1 + k by omega]
    refine ih (r + 1) (by omega) _ s₂ o.2 p₂ (fun i hi => ?_) n₂ n₃ _ _ fun z => ⟨?_, ?_⟩
    · rcases two i hi with rfl | rfl
      · rw [update_of_ne c₃.symm, update_self]
      · rw [update_self]
    · rw [reply (by omega), (Honest.course (ρ := ρ) A (reads _) U).relay r (by omega)]; rfl
    · rw [if_pos rfl, n₄ (by omega), before, shown]
      congr 1
      split <;> rename_i one
      · have := headOf_length (c + 1) []
        rw [Option.getD_some, q₁ (by omega), shown, if_pos one, headOf, headOf, headOf, List.append_assoc _ (runDigest ..),
          List.drop_left' (by simpa [headOf] using this), List.take_left' (d₁ one)]
      · rfl
end Host

end Refine.Nunatak.Keygen.Witness
