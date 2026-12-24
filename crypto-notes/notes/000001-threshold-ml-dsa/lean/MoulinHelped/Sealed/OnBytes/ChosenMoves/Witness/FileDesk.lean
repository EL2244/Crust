import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FilePhase
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRead
/-! # The steps of a machine in the run that signs a key file -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel request)
set_option exponentiation.threshold 2100
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T : Table Tri}


def note : Bytes := 255 :: zeros 64
def reported (key : KeyInfo) : Bytes := reportOn (zeros 64) (zeros 64) key (text "moulin-h-1") []
def filing (key : KeyInfo) : Request (types Tri Unit) := { asked key with msg := note }
theorem encode_le {n : ℕ} (hn : n < 2 ^ 20) {parts : List Bytes} (v : ∀ p ∈ parts, p.length ≤ n) : (encode parts).length ≤ parts.length * (257 + n) := by
  induction parts with
  | nil => simp [MoulinHelped.Byte.encode_nil]
  | cons a p ih =>
    have a1 := v a List.mem_cons_self; have a2 := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
    have a3 := MoulinHelped.Byte.lenBytes_lt (L := a.length) ((a1.trans_lt hn).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    rw [MoulinHelped.Byte.encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, MoulinHelped.Byte.le_length, Nat.add_mul]; omega
theorem reported_short (key) : (reported key).length < 2 ^ 15 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
  simp only [List.forall_mem_cons]; exact ⟨by simp [zeros], by simp [zeros], by simp, by rw [MoulinHelped.Byte.pack_length]; decide, by decide, by simp, nofun⟩)) (by simp)
theorem decode_file (key) : decodeParts (encode [[0], note, reported key]) = some [[0], note, reported key] :=
  MoulinHelped.Byte.decode_encode _ (lt_of_le_of_lt (encode_le (n := 2 ^ 15) (by norm_num) (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp [note, zeros], (reported_short key).le, nofun⟩)) ((show 3 * (257 + 2 ^ 15) < 2 ^ 18 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
variable (key U) in
/-- The move for party j at level n: the batch, the approval, the bid for the file, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n = 0 then .inr batching else
  if n = 20 then .inl (.sign (filing key)) else if n = 21 then .inr (.file 1 0 (reported key) [0]) else .inr (.feed 1 (U.feed key (ageAt n) j))
/-- The order of a move, where Hash gives 0 on the report. -/
def orderFor (key : KeyInfo) : Command (types Tri Unit) ⊕ Bid → Command (types Tri Unit) ⊕ Order Tri
  | .inr (.file p k report numbers) => .inr (.feed p (.sign k (encode [numbers, note, report]))) | x => orderBy key x
variable (key U) in
/-- The input of the process at level n. -/
def feedAt (n : ℕ) (j : Sit) : Feed := if n = 21 then .sign 0 (encode [[0], note, reported key]) else U.feed key (ageAt n) j
theorem not_sign (h : n ≠ 19) (k y) : U.feed key n j ≠ .sign k y := by unfold Sequel.feed; split_ifs <;> nofun
theorem on_feed (x : Seat Tri) (h : x.proc.t = tb key) (y) :
    x.reads j W y = (.layer <| filed W x.proc y ·) <$> old x.ring (x.proc.reads j lower.form [(j, key, x.share)] y) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
  dsimp only at h; subst h; rfl
theorem on_take (x : Seat Tri) (h : x.proc.t = tb key) (ar z) : x.take j W ar (.layer z) =
    Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j lower.form [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
  dsimp only at h; subst h; rfl
variable (key v U) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = if n ≤ 20 then [] else [filing key]) (free : n = 0 → d.procs 1 = none) (named : ∃ ring, d.named = [(zeros 64, key, v j, ring)])
  batch : 1 ≤ n → ∃ x ∈ d.procs 1, (x.share = v j ∧ x.ring.new = ∅ ∧ x.proc.parts = partsB) ∧ Run.Filing.Ahead key v U note (ageAt n) j x.proc
set_option maxHeartbeats 800000 in
theorem moves (ok : U.Ok key v) (home : key.committee = 0) (V : Valued γ Chain.table T U.T) (q : Calm γ T j a) (hn : n < 25) {d : Desk Tri} (h : Placed key v U n j d) :
    let y := eval a (d.step j W (orderFor key (moveAt key U n j)))
    Placed key v U (n + 1) j y.2 ∧ (y.1.mark = markAt key n j ∧ y.1.trusts = none) ∧ (n = 19 → y.1.word = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else MoulinHelped.pack termForm Run.help)) ∧
      (n = 21 → j ∈ (tb key).signers → y.1.word = .octets (MoulinHelped.pack [(true, 1536)] (U.W 0 j).sum)) ∧
      (n = 24 → j ∈ (tb key).signers → y.1.word = .octets (MoulinHelped.pack [(false, 1280)] (U.W 3 j).sum)) := by
  obtain ⟨ar, h₁, ⟨ring, nm⟩, bt⟩ := h
  have tok : (tb key).Ok := ByteMove.Two.Script.Kind.ok (.inr ⟨key, home, rfl⟩)
  unfold moveAt markAt
  by_cases c₂ : n = 0
  · subst c₂
    have hold : d.holds j W (tb key) partsB = some (v j, ⟨ring, ∅⟩) := by
      rw [Desk.holds, show W.shape partsB (tb key).committee (target (tb key)) = shape partsB key.committee key.committee from rfl, home, shape_batch]
      simp [bare, keyIn, home, nm, Task.parties, Task.receivers]
    simp only [if_true, batching, orderFor, orderBy, Desk.step, hold]
    rw [if_pos ⟨h₁ rfl, tok, mem_union_left _ (mem_univ j)⟩, eval_bind, admitted q ⟨by decide +kernel, by decide⟩ (fun _ _ _ e => by cases e), if_neg (by simp), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.old _ _ rfl,
      show Run.asks γ j (.nonce (2 ^ 64 * 2, 0)) = (0 : Dig) from V.nonce _ _ _ (Nat.mod_lt _ (by norm_num)), eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, ?_⟩⟩, ⟨by simp, if_pos (mem_univ j)⟩, nofun, nofun, nofun⟩
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, st⟩ := bt (by omega)
  by_cases c₃ : n = 20
  · subst c₃
    exact ⟨⟨congrArg (filing key :: ·) ar, nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, st⟩⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  have share : MoulinHelped.Sessions.share [(j, key, v j)] (tb key) j = some (v j) := by simp [MoulinHelped.Sessions.share, State.share, Task.parties]
  obtain ⟨ht, nf, rest⟩ := st.step (N := lower) (l := [(j, key, v j)]) (ar := d.armed) ok home V (by unfold ageAt; split_ifs <;> omega) ⟨tok, rfl, mem_univ _, by rw [share]; rfl⟩ share
    fun u => by rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]; exact .head _
  have c21 : ageAt n = 19 ↔ n = 21 := by unfold ageAt; split_ifs <;> omega
  generalize hz : (if ageAt n = 19 then Input.fast 0 ⟨MoulinHelped.Sessions.holding Tri Unit lower.level ([(j, key, v j)].map (·.2.1)) key, (tb key).signers, note, .attempts [0]⟩ else
    eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j)) : Input Tri Unit) = z at nf rest
  have od : orderFor key (if n = 21 then .inr (.file 1 0 (reported key) [0]) else .inr (.feed 1 (U.feed key (ageAt n) j))) = .inr (.feed 1 (feedAt key U n j)) := by
    unfold feedAt; split_ifs <;> rfl
  have sl : (feedAt key U n j).slot = (U.feed key (ageAt n) j).slot := by
    unfold feedAt; split_ifs with c
    · subst c; exact show 1 = (U.feed key (ageAt 21) j).slot from rfl
    · rfl
  have rd : eval a (x.reads j W (feedAt key U n j)) = .layer z := by
    rw [on_feed x ht, eval_map, eval_olds q sh.2.1, sh.1, ← hz]
    unfold feedAt
    by_cases c : n = 21
    · rw [if_pos c, if_pos (c21.2 c)]
      simp only [filed, decode_file, ht, sh.2.2, show (tb key).afterCommit = tb key from rfl]
      exact congrArg Given.layer (if_pos ⟨[], rfl⟩)
    · rw [if_neg c, if_neg (mt c21.1 c)]
      have := not_sign (U := U) (key := key) (j := j) (mt c21.1 c)
      generalize U.feed key (ageAt n) j = y at this ⊢
      cases y <;> first | rfl | exact (this _ _ rfl).elim
  have tk : eval a (x.take j W d.armed (.layer z)) =
      (eval (Run.asks γ j) (x.proc.take j lower.form [(j, key, v j)] d.armed z)).map fun y => (y.1, { x with proc := y.2 }, none) := by
    rw [on_take x ht, eval_map, eval_olds q sh.2.1, sh.1]
  have pr (y) (e : eval (Run.asks γ j) (x.proc.take j lower.form [(j, key, v j)] d.armed z) = some y) : y.2.parts = partsB :=
    ((kept_eval _ (OnBytes.Core.take_keeps d.armed z) y e).2).trans sh.2.2
  have fl (w) : x.falls j W (.layer z) w = false := nf w
  have ar' : d.armed = if n + 1 ≤ 20 then [] else [filing key] := by rw [ar]; split_ifs <;> first | rfl | omega
  simp only [if_neg c₃, od, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, rd, tk, eval_pure, Option.any_some, fl, Bool.false_eq_true, if_false]
  by_cases c : 19 ≤ ageAt n ∧ j ∉ (tb key).signers
  · replace rest := (if_pos c).mp rest
    rw [rest.1]
    have big : 20 < n := by have := c.1; unfold ageAt at this; split_ifs at this <;> omega
    exact ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, ag ▸ rest.2⟩⟩, ⟨(if_pos (.inr (.inr ⟨big, c.2⟩))).symm, rfl⟩, by omega, fun _ m => (c.2 m).elim, fun _ m => (c.2 m).elim⟩
  obtain ⟨y, b, e, bt, br, dp, age, st', w₁, w₂, w₃⟩ := (if_neg c).mp rest
  have by' (d : Desk Tri) (c : Seat Tri) (u : d.procs 1 = some c) (w : c.proc.t = tb key) (z) : d.byPlace j 1 z = z := by
    cases z <;> first | rfl | (rw [Desk.byPlace, u]; exact if_neg (by rw [w]; exact Bool.false_ne_true))
  simp only [e, Option.map_some, eval_pure, if_neg dp, Option.map_none, Option.toList_none, List.append_nil, Desk.face, update_self, Option.elim]
  rw [by' _ _ (put_one d.procs _) bt, sl]
  refine ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, ⟨sh.1, sh.2.1, pr _ e⟩, ag ▸ st'⟩⟩, ⟨?_, trivial⟩, fun u => w₁ (by rw [u]; rfl), fun u _ => w₂ (by rw [u]; rfl), fun u _ => w₃ (by rw [u]; rfl)⟩
  rw [if_neg fun z => z.elim c₂ fun z => z.elim c₃ fun z => c ⟨by unfold ageAt; split_ifs <;> omega, z.2⟩, bt, br, age]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
