import Refine.Nunatak.Witness.KeygenPublicRun
import Refine.Nunatak.Witness.KeygenPublic
import Refine.Nunatak.Proof.Keygen.Game.Sent
/-!
# The games on the public calls run to their end, and checked refuses a reply of another run

The courier plays the corrupt party by the protocol, reaches the oracles by calls alone, and carries each message. It copies the
digest of its own head from an honest reply of round 1. If ML-KEM never fails, it sees both honest shares, with one public key and
one t₀, on every draw. The control runs rounds 0 and 1 in two runs, and then gives one party the other's reply of either run.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game
open _root_.Nunatak.Engine.Keygen.Bind (Note Clean Paired)
open Wire (world)
open Honest (replyOf)

variable {B : Hashes} {Yb : Type} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- Both shares are shown, with one public key and one t₀. -/
def OneKey (x y : Option Seen) : Prop := ∃ a ∈ x, ∃ b ∈ y, a.1 = b.1 ∧ a.2.1 = b.2.1
/-- A first run, and its first m rounds over links that are bound to their run. -/
def linkedRun (m : ℕ) : Prog (Move B Yb) Move.Reply Bytes := do
  call (R := Move.Reply) (.start ρ)
  bears (fun r i x last => call (R := Move.Reply) (.deliver 0 i (if r ≤ 2 then last else x) true))
    (thinks cs fun z => call (R := Move.Reply) (.oracle z)) c ρ m 0 (.init c ρ n) [[], [], []] []
def linkedCourier : Game.Adversary B Yb := (do
  let _ ← linkedRun c ρ n cs 10
  let x ← call (R := Move.Reply) (.share 0 (c + 1))
  let y ← call (R := Move.Reply) (.share 0 (c + 2))
  pure (OneKey x y) : Prog (Move B Yb) Move.Reply Prop)
/-- A new run k, and its first m rounds in the game of Statement.KeygenBound. It gives the corrupt party's last reply. -/
def boundRun (k m : ℕ) : Bound.Adversary B Yb Bytes := do
  call (R := Bound.Move.Reply) (.start ρ)
  bears (fun r i x last => call (R := Bound.Move.Reply) (.deliver k i (if r = 2 then last else x) (some k)))
    (thinks cs fun z => call (R := Bound.Move.Reply) (.oracle z)) c ρ m 0 (.init c ρ n) [[], [], []] []
def boundCourier : Bound.Adversary B Yb Prop := do
  let _ ← boundRun c ρ n cs 0 10
  let x ← call (R := Bound.Move.Reply) (.share 0 (c + 1))
  let y ← call (R := Bound.Move.Reply) (.share 0 (c + 2))
  pure (OneKey x y)
/-- Rounds 0 and 1 of two runs. Then party c + 1 of run 1 takes the corrupt party's reply of that run, and the other honest
party's reply of run a. -/
def crossed (a : ℕ) : Bound.Adversary B Yb (Option Bytes) := do
  let _ ← boundRun c ρ n cs 0 2
  let last ← boundRun c ρ n cs 1 2
  call (R := Bound.Move.Reply) (.deliver 1 (c + 1) last (some a))
/-- **The courier sees both shares** in the game of Statement.KeygenLinked. -/
def LinkedLives : Prop := Words64 → ∀ (B : Hashes) (C : Linked.Outside B) (T : Game.Tables B) (Yb : Type)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Game.Points B T → Takes B → Correct B → Linked.Keyed keys →
  Leaves (fun r => r.1 ∧ r.2.broke = false) (Linked.play c C T F keys (linkedCourier c ρ n cs))
/-- **The courier sees both shares** in the game of Statement.KeygenBound, where both parties pass the check, and their pair is
paired and clean. -/
def BoundLives : Prop := Words64 → ∀ (B : Hashes) (C : Linked.Outside B) (T : Game.Tables B) (Yb : Type)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Game.Points B T → Takes B → Correct B → Linked.Keyed keys →
  Leaves (fun r => let N := r.2.runs.map (·.note); r.1 ∧ r.2.broke = false ∧ Clean c N (fun _ => 0) ∧
    ∀ i ≠ c, Paired c N 0 i 0 ∧ ∃ m, N[0]? = some m ∧ m.passed i = some 0) (Bound.play c C T F keys (boundCourier c ρ n cs))
/-- **The reply of the same run passes, and that of the other run is refused** unless the two digests are equal. -/
def Crossed : Prop := Words64 → ∀ (B : Hashes) (C : Linked.Outside B) (T : Game.Tables B) (Yb : Type)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Game.Points B T → Takes B → Correct B → Linked.Keyed keys →
  Leaves (·.1.isSome) (Bound.play c C T F keys (crossed c ρ n cs 1)) ∧
  Leaves (fun r => ∃ t₀ t₁ d₀ d₁, r.2.runs = [t₀, t₁] ∧ t₀.note.digest (c + 2) = some d₀ ∧ t₁.note.digest (c + 1) = some d₁ ∧
    (d₀ ≠ d₁ → r.1 = none ∧ t₁.note.passed (c + 1) = none)) (Bound.play c C T F keys (crossed c ρ n cs 0))
/-- **At some hashes the reply of the other run is refused** on each draw on which party 0 has two fresh strings. The hashes are
constant, but for a digest that shows its input. -/
def Refused : Prop := Words64 → ∃ (B : Hashes) (C : Linked.Outside B) (keys : Linked.Identity), Takes B ∧ Correct B ∧
  Linked.Keyed keys ∧ ∀ (T : Game.Tables B) (Yb : Type) (F : Str32 → Name → Rec Yb × KRec field) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Game.Points B T → Leaves (·.1.isSome) (Bound.play 2 C T F keys (crossed 2 ρ n cs 1)) ∧
  Leaves (fun r => ∃ t₀ t₁, r.2.runs = [t₀, t₁] ∧ (t₀.fresh 0 ≠ t₁.fresh 0 → r.1 = none)) (Bound.play 2 C T F keys (crossed 2 ρ n cs 0))

variable {c ρ n cs} {C : Linked.Outside B} {T : Game.Tables B} (F : Str32 → Name → Rec Yb × KRec field) {keys : Linked.Identity}
  (b : Keygen.Bound) (W : Words64) (P : Game.Points B T) (t : Takes B) (k : Correct B) (Y : Linked.Keyed keys)
section Parts
variable {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins}
include k in
theorem agrees : Honest.Agree (all C.toOutside T c coins n cs) seeds := fun _ _ _ => k _ _
/-- Each of the three decapsulations of a run on the coins x gives the encapsulated secret. -/
def Decodes (x : Party → Party → (kem B).Coins) : Prop := ∀ i j : Party, i < j →
  (kem B).decaps ((kem B).keygen (x i j)).2 ((kem B).encaps ((kem B).keygen (x i j)).1 (x j i)).1 =
    ((kem B).encaps ((kem B).keygen (x i j)).1 (x j i)).2
theorem Decodes.agrees (h : Decodes (update coins c cs)) : Honest.Agree (all C.toOutside T c coins n cs) seeds := fun i j l => by
  have := h i j l
  rw [← joint_coins (update coins c cs) (C.toOutside.H T n cs) i, ← joint_coins (update coins c cs) (C.toOutside.H T n cs) j] at this
  exact this
include b W P t in
theorem call_met (A : Honest.Agree (all C.toOutside T c coins n cs) seeds) (Y : Linked.Keyed keys) {sg : Party → ℕ} {u : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg u) {i : Party} (hi : i ≠ c)
    (l : sg i ≤ 9) : ∃ x, u.phase i = .live x ∧ x.step.val = sg i ∧ ∀ z y,
      (sg i ≠ 0 → z = if sg i = 2 then shown C T c ρ keys fresh coins n cs 1 c
        else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) →
      (sg i = 2 → y = shown C T c ρ keys fresh coins n cs 1 (third i c)) →
      ∃ o t', Linked.called c C T keys u i x z y = some (some o, t') ∧ Reached C T c ρ keys fresh coins n cs (update sg i (sg i + 1)) t' ∧
        (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) :=
  call_one A (fun n cs => (@generates W (C.X T n cs) _ (C.runs T n cs P)).2.1)
    (fun n cs => (@b W (C.X T n cs) _ (C.runs T n cs P)).1) Y (unrefused cs C.toOutside T c n P t fresh coins) h hi l
theorem Reached.long {sg : Party → ℕ} {u : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg u) {i : Party} (hi : i ≠ c)
    (e : sg i = 2) : (runDigest C T c ρ keys fresh coins n cs).length = 64 := by
  obtain ⟨D, -, d⟩ := h.bound i hi e
  rw [← d]; simp
theorem shown_short (A : Honest.Agree (all C.toOutside T c coins n cs) seeds) {r : ℕ} (two : r < 2) (l : r = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64) (p : Party) :
    (shown C T c ρ keys fresh coins n cs r p).length < 2 ^ 30 := by
  have := p.2
  rw [shown, List.length_append, reply_length A two]
  split <;> rename_i one
  · rw [headOf_length, l one, if_neg (by omega)]; omega
  · rw [if_pos (by omega), List.length_nil]; omega
include W P in
theorem begins : ∃ u : (Party → Str32) → (Party → Party → (kem B).Coins) → Game.Table B,
    Game.host C.toOutside T F c (.start ρ) ⟨[], false⟩ = (sample (unif (Party → Str32)) >>= fun fresh =>
      sample (unif (Party → Party → (kem B).Coins)) >>= fun coins => pure ((), ⟨[u fresh coins], false⟩)) ∧
    ∀ fresh coins, Reached C T c ρ keys fresh coins n cs (fun _ => 0) ⟨u fresh coins, fun _ => none⟩ := by
  obtain ⟨x, e, h⟩ := started W C.toOutside T F c ρ P
  exact ⟨_, e, fun fresh coins => ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨_, by
    show _ = PState.init i ρ (update fresh c n i); rw [update_of_ne hi], fit_init .., _, rfl, h fresh coins i⟩,
    fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩⟩
theorem one_key {sg : Party → ℕ} {u : Linked.Table B} (h : Reached C T c ρ keys fresh coins n cs sg u) (e : ∀ i ≠ c, sg i = 10) :
    ∃ x y, Game.host C.toOutside T F c (.share 0 (c + 1)) ⟨[u.toTable], false⟩ = pure (x, ⟨[u.toTable], false⟩) ∧
      Game.host C.toOutside T F c (.share 0 (c + 2)) ⟨[u.toTable], false⟩ = pure (y, ⟨[u.toTable], false⟩) ∧ OneKey x y := by
  obtain ⟨c₁, c₂⟩ : c + 1 ≠ c ∧ c + 2 ≠ c := by clear * -; revert c; decide
  obtain ⟨s₁, a₁, -, p₁⟩ := h.phase _ c₁
  obtain ⟨s₂, a₂, -, p₂⟩ := h.phase _ c₂
  rw [e _ c₁] at a₁ p₁
  rw [e _ c₂] at a₂ p₂
  obtain ⟨y₁, h₁, p₁, k₁, i₁⟩ := p₁
  obtain ⟨y₂, h₂, p₂, k₂, i₂⟩ := p₂
  obtain rfl := Option.some.inj ((a₁.2.2 rfl).symm.trans k₁)
  obtain rfl := Option.some.inj ((a₂.2.2 rfl).symm.trans k₂)
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [c₁, c₂, if_false, List.getElem?_cons_zero, Option.bind_some, p₁, p₂]
  exact ⟨_, rfl, _, rfl, i₁.key.2.1.trans i₂.key.2.1.symm, i₁.key.2.2.trans i₂.key.2.2.symm⟩
include b W P t k Y in
theorem linked_send (sg : Party → ℕ) (w : Linked.World B) (i : Party) (hi : i ≠ c)
    (h : ∃ u, w = ⟨[u], false⟩ ∧ Reached C T c ρ keys fresh coins n cs sg u) (l : sg i ≤ 9) (m : sg i ≤ sg (third i c)) : ∃ o w',
    (call (R := Move.Reply) (.deliver 0 i (if sg i ≤ 2 then before C T c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) true)).serve (Linked.host c C T F keys) w =
        pure (some o, w') ∧ (∃ u, w' = ⟨[u], false⟩ ∧ Reached C T c ρ keys fresh coins n cs (update sg i (sg i + 1)) u) ∧
      (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) ∧ (sg i = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨u, rfl, h⟩ := h
  obtain ⟨x, ph, e, go⟩ := call_met b W P t (agrees k) Y h hi l
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne hi
  generalize hz : (if sg i ≤ 2 then before C T c ρ keys fresh coins n cs (sg i)
    else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) = z
  have short : ¬ (i = c ∨ 2 ^ 30 ≤ z.length) := by
    refine not_or.2 ⟨hi, not_le.2 ?_⟩
    rw [← hz]
    split
    · rcases s : sg i with _ | r
      · simp [before]
      · exact shown_short (agrees k) (by omega) (fun one => h.long hi (by omega)) c
    · exact input_short (agrees k) _ l i
  obtain ⟨o, u', eo, h', ho⟩ := go (if sg i ≠ 1 then z else (u.sent (sg i - 1) (third i c)).elim [] fun y =>
      1 :: (List.finRange 3).flatMap fun j => if j = c then z else if j = third i c then y else [])
    ((u.sent (sg i - 1) (third i c)).getD []) (fun zero => by
      by_cases one : sg i = 1
      · rw [if_neg (not_not.2 one), if_neg (by omega), ← hz, if_pos (by omega), h.sent _ n₂ _ (by omega) (by omega), one]
        refine congrArg (_ :: ·) (congrArg (List.flatMap · _) (funext fun j => ?_))
        split <;> rename_i y
        · rw [y]; exact wire_early Nat.two_pos hi
        · split <;> rename_i y'
          · rw [y']; exact wire_early Nat.two_pos n₁.symm
          · rw [(honest_cases hi y).resolve_right y', wire_self]
      · rw [if_pos one, ← hz]
        by_cases two : sg i = 2
        · rw [if_pos two.le, if_pos two, two]; rfl
        · rw [if_neg (by omega), if_neg two])
    (fun two => by rw [h.sent _ n₂ _ (by omega) (by omega), two]; rfl)
  refine ⟨o, _, ?_, ⟨u', rfl, h'⟩, ho, fun one => h'.long hi (by rw [update_self, one])⟩
  rw [serve_call]
  simp only [Linked.host, List.getElem?_cons_zero, ph, short, if_false, e, if_true, eo]
  rfl
variable (C T c ρ keys fresh coins n cs) in
/-- The note of the honest run a. -/
structure Noted (a : ℕ) (sg : Party → ℕ) (m : Note (kem B)) : Prop where
  roles : m.roles = ρ
  opened : m.opened = fun _ => false
  own : ∀ i ≠ c, 1 ≤ sg i → m.own i = some (hellos C T c fresh coins n cs i)
  peer : ∀ i ≠ c, 2 ≤ sg i → m.peer i = some (hellos C T c fresh coins n cs (third i c)) ∧ m.heard i = hellos C T c fresh coins n cs ∧
    m.digest i = some (read64 (runDigest C T c ρ keys fresh coins n cs))
  passed : ∀ i ≠ c, m.passed i = if 3 ≤ sg i then some a else none
theorem read_shown (l : (runDigest C T c ρ keys fresh coins n cs).length = 64) (p : Party) :
    read64 ((shown C T c ρ keys fresh coins n cs 1 p).drop 21) = read64 (runDigest C T c ρ keys fresh coins n cs) := by
  have := headOf_length p []
  rw [shown, if_pos rfl, headOf, List.append_assoc _ (runDigest ..), List.drop_left' (by simpa [headOf] using this), ← read64_take,
    List.take_left' l]
include P t k in
theorem heard_eq {i j : Party} (d : i ≠ j) : broadcast B j ρ 0 i
    ((senders ρ 0 i (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) 1 i) j).getD []) = .hello (hellos C T c fresh coins n cs j) := by
  letI : nunatak.Ext := C.X T n cs
  have len (j) := Honest.wire_length (ρ := ρ) (fresh := update fresh c n) (agrees (C := C) (T := T) (c := c) (coins := coins) (n := n)
    (cs := cs) k) (reads _) (Nat.zero_le 8) j i
  have w : wires C.toOutside T c ρ fresh coins n cs 0 j i = helloBytes B (hellos C T c fresh coins n cs j) :=
    (wire_early Nat.two_pos d).symm.trans (reply_hello j)
  have l : (helloBytes B (hellos C T c fresh coins n cs j)).length = messageLength ρ 0 j i := w ▸ len j
  have part : senders ρ 0 i (Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) 1 i) j =
      some (helloBytes B (hellos C T c fresh coins n cs j)) := by
    unfold senders
    dsimp only
    rw [if_pos ⟨rfl, by rw [Honest.inputOf, List.length_cons, Honest.length_flat _ _ len, Nat.add_comm]⟩,
      if_neg (by rw [← l, helloBytes_length]; omega), Honest.inputOf, Nat.add_comm 1, List.drop_succ_cons, Honest.part_flat _ _ len]
    exact congrArg some w
  rw [part, Option.getD_some, broadcast, if_neg Nat.zero_ne_one, if_neg]
  · exact congrArg Msg.hello (read_hello _ (Honest.hello_length j))
  · exact not_or.2 ⟨not_not.2 l, fun x => unrefused cs C.toOutside T c n P t fresh coins i j
      ⟨x.1, t.2 _ _ _ List.length_replicate (coins_length C.toOutside P ..) x.2⟩⟩
include P t k in
theorem Noted.next {a sg m} (h : Noted c ρ n cs C T keys fresh coins a sg m) {i : Party} (hi : i ≠ c) (le : sg i ≤ sg (third i c))
    {N : List (Note (kem B))} (here : N[a]? = some m) {z o : Bytes}
    (l : sg i = 1 ∨ sg i = 2 → (runDigest C T c ρ keys fresh coins n cs).length = 64)
    (hz : z = if sg i = 2 then before C T c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i)
    (ho : sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) :
    Noted c ρ n cs C T keys fresh coins a (update sg i (sg i + 1)) (Bound.noted c N m i (sg i) z (some a) (some o)) := by
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne hi
  have at' (j : Party) : j = i ∧ update sg i (sg i + 1) j = sg i + 1 ∨ j ≠ i ∧ update sg i (sg i + 1) j = sg j := by
    by_cases x : j = i
    exacts [.inl ⟨x, by rw [x, update_self]⟩, .inr ⟨x, update_of_ne x ..⟩]
  unfold Bound.noted
  split <;> rename_i zero
  · refine ⟨h.roles, h.opened, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rcases at' j with ⟨rfl, e⟩ | ⟨x, e⟩ <;> rw [e]
    · intro _
      simp only [update_self, ho (by omega), zero, shown, if_neg Nat.zero_ne_one, List.nil_append, reply_hello, Option.map_some]
      exact congrArg some (read_hello _ (Honest.hello_length j))
    · simpa only [update_of_ne x] using h.own j hj
    · omega
    · exact h.peer j hj
    · rw [if_neg (by omega)]; exact (h.passed j hj).trans (if_neg (by omega))
    · exact h.passed j hj
  split <;> rename_i one
  · rw [if_neg (by omega), one] at hz
    simp only [Bound.heardIn, hz, h.roles, heard_eq P t k hi, heard_eq P t k n₁.symm, Engine.Keygen.Bind.helloOf]
    refine ⟨rfl, h.opened, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rcases at' j with ⟨rfl, e⟩ | ⟨x, e⟩ <;> rw [e]
    · exact fun _ => h.own j hj one.ge
    · exact h.own j hj
    · intro _
      simp only [update_self, ho (by omega), one, Option.map_some, read_shown (l (.inl one)), true_and, and_true]
      funext p
      split <;> rename_i y
      · rw [y, h.own j hj one.ge]; rfl
      · split <;> rename_i y'
        · rw [y']; rfl
        · rw [(honest_cases hj y').resolve_left y]; rfl
    · simpa only [update_of_ne x] using h.peer j hj
    · rw [if_neg (by omega)]; exact (h.passed j hj).trans (if_neg (by omega))
    · exact h.passed j hj
  by_cases two : sg i = 2
  · rw [if_pos two, two] at hz
    have r : read64 (z.drop 21) = read64 (runDigest C T c ρ keys fresh coins n cs) := by rw [hz]; exact read_shown (l (.inr two)) c
    rw [if_pos ⟨two, by rw [r]; exact (h.peer i hi two.ge).2.2, by
      rw [r, Option.bind_some, here]; exact (h.peer _ n₂ (by omega)).2.2⟩]
    refine ⟨h.roles, h.opened, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rcases at' j with ⟨rfl, e⟩ | ⟨x, e⟩ <;> rw [e]
    · exact fun _ => h.own j hj (by omega)
    · exact h.own j hj
    · exact fun _ => h.peer j hj two.ge
    · exact h.peer j hj
    · rw [if_pos (by omega)]; exact update_self ..
    · simpa only [update_of_ne x] using h.passed j hj
  · rw [if_neg fun x => two x.1]
    refine ⟨h.roles, h.opened, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> rcases at' j with ⟨rfl, e⟩ | ⟨x, e⟩ <;> rw [e]
    · exact fun _ => h.own j hj (by omega)
    · exact h.own j hj
    · exact fun _ => h.peer j hj (by omega)
    · exact h.peer j hj
    · rw [if_pos (by omega)]; exact (h.passed j hj).trans (if_pos (by omega))
    · exact h.passed j hj
variable (C T c ρ keys fresh coins n cs) in
/-- The last run of the world is the honest run, after the runs pre. -/
def Last (pre : List (Bound.Table B)) (sg : Party → ℕ) (w : Bound.World B) : Prop := ∃ u, w = ⟨pre ++ [u], false⟩ ∧
  Reached C T c ρ keys fresh coins n cs sg u.toLinked ∧ Noted c ρ n cs C T keys fresh coins pre.length sg u.note
include b W P t k Y in
theorem bound_send (pre) (sg : Party → ℕ) (w : Bound.World B) (i : Party) (hi : i ≠ c)
    (h : Last c ρ n cs C T keys fresh coins pre sg w) (l : sg i ≤ 9) (m : sg i ≤ sg (third i c)) : ∃ o w',
    (call (R := Bound.Move.Reply) (.deliver pre.length i (if sg i = 2 then before C T c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) (some pre.length))).serve (Bound.host c C T F keys) w =
        pure (some o, w') ∧ Last c ρ n cs C T keys fresh coins pre (update sg i (sg i + 1)) w' ∧
      (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) ∧ (sg i = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨u, rfl, h, a⟩ := h
  obtain ⟨x, ph, e, go⟩ := call_met b W P t (agrees k) Y h hi l
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne hi
  generalize hz : (if sg i = 2 then before C T c ρ keys fresh coins n cs (sg i)
    else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) = z
  have short : ¬ (i = c ∨ 2 ^ 30 ≤ z.length) := by
    refine not_or.2 ⟨hi, not_le.2 ?_⟩
    rw [← hz]
    split <;> rename_i two
    · rw [two]; exact shown_short (agrees k) Nat.one_lt_two (fun _ => h.long hi two) c
    · exact input_short (agrees k) _ l i
  obtain ⟨o, u', eo, h', ho⟩ := go z ((u.sent 1 (third i c)).getD []) (fun _ => by
      rw [← hz]
      split <;> rename_i two
      · rw [two]; rfl
      · rfl) fun two => by rw [h.sent _ n₂ _ Nat.one_lt_two (by omega)]; rfl
  have long (one : sg i = 1) := h'.long hi (by rw [update_self, one])
  refine ⟨o, _, ?_, ⟨⟨u', _⟩, rfl, h', a.next P t k hi m (N := (pre ++ [u]).map (·.note)) (by simp)
    (fun x => x.elim long (h.long hi)) hz.symm ho⟩, ho, long⟩
  rw [serve_call]
  simp only [Bound.host, List.getElem?_concat_length, ph, short, if_false, e, Option.bind_some, eo]
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self]
  rfl
end Parts
include b W P t k Y in
theorem bound_run (pre) (m : ℕ) (hm : m ≤ 10) : Leaves (fun r => ∃ fresh coins sg, Last c ρ n cs C T keys fresh coins pre sg r.2 ∧
    (∀ i ≠ c, sg i = m) ∧ (m ≤ 9 → r.1 = before C T c ρ keys fresh coins n cs m))
    ((boundRun c ρ n cs pre.length m).serve (Bound.host c C T F keys) ⟨pre, false⟩) := by
  obtain ⟨u, e, h⟩ := begins (keys := keys) (n := n) (cs := cs) (ρ := ρ) (c := c) (C := C) F W P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  unfold boundRun
  rw [serve_seq, serve_call, Bound.host, e]
  intro fresh coins
  obtain ⟨sg, w, last, r, g, s, z⟩ := bears_run (agrees k) (unrefused cs C.toOutside T c n P t fresh coins)
    (Bound.host c C T F keys) (fun z => call (R := Bound.Move.Reply) (.oracle z)) (fun _ _ => serve_call ..)
    (fun r i x last => call (R := Bound.Move.Reply) (.deliver pre.length i (if r = 2 then last else x) (some pre.length))) _
    (bound_send F b W P t k Y pre) m 0 (by omega) (fun _ => 0) _ (.init c ρ n)
    ⟨⟨⟨u fresh coins, fun _ => none⟩, ρ, fun _ => none, fun _ => none, fun _ _ => default, fun _ => none, fun _ => none,
      fun _ => false⟩, rfl, h fresh coins, rfl, rfl, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => rfl⟩ (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  rw [Nat.zero_add] at s z
  exact (congrArg (Leaves _) r).mpr ⟨fresh, coins, sg, g, s, z⟩
theorem boundLives_of (b : Keygen.Bound) : BoundLives := fun W B C T Yb F c keys ρ n cs P t k Y => by
  unfold Bound.play boundCourier
  rw [serve_seq]
  refine Game.leaves_bind (bound_run F b W P t k Y [] 10 le_rfl) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, sg, ⟨u, rfl, h, a⟩, s, -⟩
  obtain ⟨x, y, e₁, e₂, one⟩ := one_key F h s
  dsimp only
  rw [serve_seq, serve_call, Bound.host]
  erw [e₁, map_pure, pure_bind, serve_seq, serve_call, Bound.host, e₂]
  have p (i) (hi : i ≠ c) := a.peer i hi (by rw [s i hi]; omega)
  have pass (i) (hi : i ≠ c) : u.note.passed i = some 0 := (a.passed i hi).trans (if_pos (by rw [s i hi]; omega))
  refine ⟨one, rfl, fun i hi m e => ?_, fun i hi => ⟨⟨_, _, rfl, rfl, ?_, ?_, rfl, ?_⟩, _, rfl, pass i hi⟩⟩
  · obtain rfl : u.note = m := Option.some.inj e
    have n₂ := (Game.third_ne hi).2.1
    refine ⟨by simp [a.opened], fun x e => ⟨_, rfl, ?_⟩, fun x e => Option.some.inj (e.symm.trans (pass i hi)),
      fun m e => Option.some.inj e ▸ rfl⟩
    rw [a.own _ n₂ (by rw [s _ n₂]; omega), ← e, (p i hi).1]
  · rw [(p i hi).2.2]; rfl
  · rw [(p _ (Game.third_ne hi).2.1).2.2]; rfl
  · rw [(p _ (Game.third_ne hi).2.1).2.1, (p i hi).2.1]
theorem called_frame {u : Linked.Table B} {i x z y o u'} (h : Linked.called c C T keys u i x z y = some (o, u')) :
    u'.fresh = u.fresh ∧ u'.coins = u.coins := by
  obtain ⟨z', -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · obtain ⟨_ | _, -, e⟩ := Option.map_eq_some_iff.1 h <;> cases e <;> exact ⟨rfl, rfl⟩
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_ | _, -, e⟩ := Option.map_eq_some_iff.1 h <;> cases e <;> exact ⟨rfl, rfl⟩
  split at h <;> obtain ⟨_ | _, -, e⟩ := Option.map_eq_some_iff.1 h <;> cases e <;> exact ⟨rfl, rfl⟩
include b W P t k Y in
/-- The control, with both digests as bytes. -/
theorem crossing : Leaves (·.1.isSome) (Bound.play c C T F keys (crossed c ρ n cs 1)) ∧
    Leaves (fun r => ∃ t₀ t₁ : Bound.Table B, r.2.runs = [t₀, t₁] ∧
      let d (u : Bound.Table B) := runDigest C T c ρ keys u.fresh u.coins n cs
      t₀.note.digest (c + 2) = some (read64 (d t₀)) ∧ t₁.note.digest (c + 1) = some (read64 (d t₁)) ∧
      (read64 (d t₀) ≠ read64 (d t₁) → r.1 = none ∧ t₁.note.passed (c + 1) = none)) (Bound.play c C T F keys (crossed c ρ n cs 0)) := by
  obtain ⟨c₁, c₂, c₄⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ third (c + 1) c = c + 2 := by clear * -; revert c; decide
  unfold Bound.play crossed
  constructor
  all_goals
    rw [serve_seq]
    refine Game.leaves_bind (bound_run F b W P t k Y [] 2 (by omega)) ?_
    rintro ⟨_, _⟩ ⟨f₀, k₀, s₀, ⟨u₀, rfl, h₀, a₀⟩, e₀, -⟩
    dsimp only
    rw [serve_seq]
    refine Game.leaves_bind (bound_run F b W P t k Y [u₀] 2 (by omega)) ?_
    rintro ⟨_, _⟩ ⟨f₁, k₁, s₁, g, e₁, z⟩
    obtain rfl := z (by omega)
  · obtain ⟨o, w, e, -⟩ := bound_send F b W P t k Y [u₀] s₁ _ _ c₁ g (by rw [e₁ _ c₁]; omega) (by rw [c₄, e₁ _ c₁, e₁ _ c₂])
    rw [e₁ _ c₁, if_pos rfl] at e
    exact (congrArg (Leaves _) e).mpr rfl
  obtain ⟨u₁, rfl, h₁, a₁⟩ := g
  obtain ⟨-, rfl, rfl⟩ := h₀.run
  obtain ⟨-, rfl, rfl⟩ := h₁.run
  have d₀ := (a₀.peer _ c₂ (e₀ _ c₂).ge).2.2
  have d₁ := (a₁.peer _ c₁ (e₁ _ c₁).ge).2.2
  have l₀ := h₀.long c₂ (e₀ _ c₂)
  have l₁ := h₁.long c₁ (e₁ _ c₁)
  have lz := shown_short (agrees k) Nat.one_lt_two (fun _ => l₁) c
  have sent := h₀.sent _ c₂ 1 Nat.one_lt_two (by rw [e₀ _ c₂]; omega)
  have short : ¬ (c + 1 = c ∨ 2 ^ 30 ≤ (shown C T c ρ keys u₁.fresh u₁.coins n cs 1 c).length) := not_or.2 ⟨c₁, not_le.2 lz⟩
  have keep (s z src o) : (Bound.noted c [u₀.note, u₁.note] u₁.note (c + 1) 2 z src o).digest s = u₁.note.digest s := by
    unfold Bound.noted
    rw [if_neg (by omega), if_neg (by omega)]
    split <;> rfl
  dsimp only
  rw [serve_call]
  by_cases same : read64 (runDigest C T c ρ keys u₀.fresh u₀.coins n cs) = read64 (runDigest C T c ρ keys u₁.fresh u₁.coins n cs)
  · obtain ⟨x, ph, e, -⟩ := call_met b W P t (agrees k) Y h₁ c₁ (by rw [e₁ _ c₁]; omega)
    rw [e₁ _ c₁] at e
    simp only [Bound.host, before, List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, ph, short,
      if_false, e, List.map_cons, List.map_nil]
    split
    · exact ⟨u₀, u₁, rfl, d₀, d₁, fun x => absurd same x⟩
    · rename_i o _ y
      obtain ⟨f, g⟩ := called_frame y
      refine ⟨u₀, _, rfl, d₀, (keep _ _ _ o).trans (d₁.trans ?_), fun x => absurd ?_ x⟩
      all_goals simp only [f, g, same]
  obtain ⟨x, ph, e, no⟩ := call_refused (fun n cs => (@b W (C.X T n cs) _ (C.runs T n cs P)).1) h₁ c₁ (e₁ _ c₁)
    (lz.trans (by norm_num)) ((shown_short (agrees k) Nat.one_lt_two (fun _ => l₀) (c + 2)).trans (by norm_num)) (by
      rw [shown, if_pos rfl, List.take_left' (by rw [headOf_length, l₀]), c₄]
      exact fun x => same (congrArg read64 (List.append_cancel_left x)))
  simp only [Bound.host, before, List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, ph, short, if_false,
    Option.bind_some, c₄, sent, Option.getD_some, no, e, List.map_cons, List.map_nil]
  refine ⟨u₀, _, rfl, d₀, (keep _ _ _ none).trans d₁, fun _ => ⟨rfl, ?_⟩⟩
  unfold Bound.noted
  rw [if_neg (by omega), if_neg (by omega), if_neg fun x => same (Option.some.inj ((c₄ ▸ d₀).symm.trans (x.2.2.trans (x.2.1.symm.trans d₁))))]
  exact (a₁.passed _ c₁).trans (if_neg (by rw [e₁ _ c₁]; omega))
include b W P t k Y in
theorem linked_run (m : ℕ) (hm : m ≤ 10) : Leaves (fun r => ∃ fresh coins sg u, r.2 = ⟨[u], false⟩ ∧
    Reached C T c ρ keys fresh coins n cs sg u ∧ ∀ i ≠ c, sg i = m)
    ((linkedRun c ρ n cs m).serve (Linked.host c C T F keys) ⟨[], false⟩) := by
  obtain ⟨u, e, h⟩ := begins (keys := keys) (n := n) (cs := cs) (ρ := ρ) (c := c) (C := C) F W P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  unfold linkedRun
  rw [serve_seq, serve_call, Linked.host, e]
  intro fresh coins
  obtain ⟨sg, w, last, r, ⟨u', g⟩, s, -⟩ := bears_run (agrees k) (unrefused cs C.toOutside T c n P t fresh coins)
    (Linked.host c C T F keys) (fun z => call (R := Move.Reply) (.oracle z)) (fun _ _ => serve_call ..)
    (fun r i x last => call (R := Move.Reply) (.deliver 0 i (if r ≤ 2 then last else x) true))
    (fun sg w => ∃ u, w = ⟨[u], false⟩ ∧ Reached C T c ρ keys fresh coins n cs sg u) (linked_send F b W P t k Y) m 0 (by omega)
    (fun _ => 0) ⟨[⟨u fresh coins, fun _ => none⟩], false⟩ (.init c ρ n) ⟨_, rfl, h fresh coins⟩ (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  rw [Nat.zero_add] at s
  exact (congrArg (Leaves _) r).mpr ⟨fresh, coins, sg, u', g.1, g.2, s⟩
theorem linkedLives_of (b : Keygen.Bound) : LinkedLives := fun W B C T Yb F c keys ρ n cs P t k Y => by
  unfold Linked.play linkedCourier
  rw [serve_seq]
  refine Game.leaves_bind (linked_run F b W P t k Y 10 le_rfl) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, sg, u, rfl, h, s⟩
  obtain ⟨x, y, e₁, e₂, one⟩ := one_key F h s
  dsimp only
  rw [serve_seq, serve_call, Linked.host]
  erw [e₁, map_pure, pure_bind, serve_seq, serve_call, Linked.host, e₂]
  exact ⟨one, rfl⟩
theorem crossed_of (b : Keygen.Bound) : Crossed := fun W B C T Yb F c keys ρ n cs P t k Y =>
  (crossing F b W P t k Y).imp id fun h => Game.leaves_mono h fun _ ⟨t₀, t₁, e, x, y, z⟩ => ⟨t₀, t₁, _, _, e, x, y, z⟩
/-- Constant hashes, but for a digest that shows the 64 bytes after the keys. -/
def showsRun : Hashes := { HH with sha x := .ofFn (fix 64 (x.drop 46)) }
def showsRunCalls (K : nunatak.Ext) : nunatak.Ext :=
  { XX K with hash_sid := fun x => ok (arr 64#usize (fix 64 ((bytes x.val).drop 46))) }
theorem showsRun_runs (K : nunatak.Ext) : @Runs (showsRunCalls K) showsRun := by
  have r := runs K
  refine @Runs.mk (showsRunCalls K) showsRun (@Runs.stream (XX K) HH r) (fun x => ?_) (@Runs.digest (XX K) HH r)
    (@Runs.mac (XX K) HH r) (@Runs.weights (XX K) HH r) (@Runs.head (XX K) HH r) (@Runs.point (XX K) HH r) (@Runs.hedge (XX K) HH r)
    (@Runs.coins (XX K) HH r) (@Runs.sizes (XX K) HH r) (@Runs.publicKey (XX K) HH r) (@Runs.encaps (XX K) HH r)
    (@Runs.decaps (XX K) HH r) (@Runs.belowQ (XX K) HH r) (@Runs.below (XX K) HH r) (@Runs.plenty (XX K) HH r)
  exact (spec_ok _).2 (bytes_arr 64#usize (fix 64 ((bytes x.val).drop 46)))
theorem refused_of (b : Keygen.Bound) : Refused := fun W => by
  obtain ⟨-, -, -, D, -⟩ := publicMet
  let C' := publicOutside _ (showsRun_runs D.sign)
  refine ⟨showsRun, C', threeKeys, takes, fun _ _ => rfl, threeKeys_keyed, fun T Yb F ρ n cs P =>
    (crossing F b W P takes (fun _ _ => rfl) threeKeys_keyed).imp id fun h =>
    Game.leaves_mono h fun _ ⟨t₀, t₁, e, _, _, z⟩ => ⟨t₀, t₁, e, fun x => (z fun y => x ?_).1⟩⟩
  have fresh (f k) : read32 (str64 (read64 (runDigest C' T 2 ρ threeKeys f k n cs))) = f 0 := by
    have e : identityKeys threeKeys = fun p => [.ofNat 256 p.val] := funext fun p => by
      rcases Honest.three_cases p with rfl | rfl | rfl <;> rfl
    have l : (ascii "nunatak/keygen-run" ++ [Fin.ofNat 256 (roleByte ρ)] ++ (List.finRange 3).flatMap
        fun p => le 8 (identityKeys threeKeys p).length ++ identityKeys threeKeys p).length = 46 := by
      have : (ascii "nunatak/keygen-run").length = 18 := by decide +kernel
      simp [e, this, Honest.flat3, le]
    rw [str64_read64' (by simp [runDigest, showsRun])]
    show read32 (.ofFn (fix 64 ((runInput ..).drop 46))) = _
    rw [runInput, List.drop_left' l, Honest.flat3, read32, bitsOf_fix 256 64 _ (by omega), helloBytes, List.append_assoc,
      List.append_assoc]
    exact read32_str32 _ _
  rw [← fresh t₀.fresh t₀.coins, ← fresh t₁.fresh t₁.coins, y]

end Refine.Nunatak.Keygen.Witness
