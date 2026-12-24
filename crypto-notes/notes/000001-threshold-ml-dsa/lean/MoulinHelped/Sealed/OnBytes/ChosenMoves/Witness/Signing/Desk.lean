import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Run
/-! # The steps of a machine in the batch and in the phase -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel Before request)
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T : Table Tri}

variable (key U) in
/-- The move for party j at level n: the batch, the approval, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n = 0 then .inr batching else
  if n = 20 then .inl (.sign (asked key)) else .inr (.feed 1 (U.feed key (ageAt n) j))
variable (key) in
def markAt (n : ℕ) (j : Sit) : Option (Task Tri × Dig × ℕ) := if n = 0 ∨ n = 20 ∨ 20 < n ∧ j ∉ (tb key).signers then none else some (tb key, one, ageAt n)
variable (key v U) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = if n ≤ 20 then [] else [asked key]) (free : n = 0 → d.procs 1 = none) (named : ∃ ring, d.named = [(zeros 64, key, v j, ring)])
  batch : 1 ≤ n → ∃ x ∈ d.procs 1, (x.share = v j ∧ x.ring.new = ∅) ∧ Before key v U (ageAt n) j x.proc
theorem on_batch (x : Seat Tri) (h : x.proc.t = tb key) :
    (∀ y, x.reads j W y = (.layer <| filed W x.proc y ·) <$> old x.ring (x.proc.reads j lower.form [(j, key, x.share)] y)) ∧ ∀ ar z, x.take j W ar (.layer z) =
      Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j lower.form [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
  dsimp only at h; subst h
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem request_four : decodeParts request = some [List.ofFn one, counted [0], [], [1]] :=
  Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
theorem feed_plain (k z) (e : U.feed key n j = .sign k z) : ((decodeParts z).getD []).length ≠ 3 := by
  unfold Sequel.feed at e; split_ifs at e <;> cases e
  rw [request_four]; decide
theorem filed_feed (p : Proc Tri) (x) : filed W p (U.feed key n j) x = x := by
  unfold Sequel.feed; split_ifs
  exacts [rfl, by simp only [filed, request_four], rfl]
theorem eval_olds (q : Calm γ T j a) {α : Type} {κ : Ring Tri} (n : κ.new = ∅) (p : Steps Tri α) : eval a (old κ p) = eval (Run.asks γ j) p :=
  (eval_via ..).trans (congrArg (eval · p) (funext fun x => q.old κ x n))
theorem moves (ok : U.Ok key v) (home : key.committee = 0) (V : Valued γ Chain.table T U.T) (q : Calm γ T j a) (hn : n < 25) {d : Desk Tri} (h : Placed key v U n j d) :
    let y := eval a (d.step j W (orderBy key (moveAt key U n j)))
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
    simp only [if_true, batching, orderBy, Desk.step, hold]
    rw [if_pos ⟨h₁ rfl, tok, mem_union_left _ (mem_univ j)⟩, eval_bind, admitted q ⟨by decide +kernel, by decide⟩ (fun _ _ _ e => by cases e), if_neg (by simp), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.old _ _ rfl,
      show Run.asks γ j (.nonce (2 ^ 64 * 2, 0)) = (0 : Dig) from V.nonce _ _ _ (Nat.mod_lt _ (by norm_num)), eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, ?_⟩⟩, ⟨by simp, if_pos (mem_univ j)⟩, nofun, nofun, nofun⟩
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, st⟩ := bt (by omega)
  by_cases c₃ : n = 20
  · subst c₃
    exact ⟨⟨congrArg (asked key :: ·) ar, nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, st⟩⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  have share : MoulinHelped.Sessions.share [(j, key, v j)] (tb key) j = some (v j) := by simp [MoulinHelped.Sessions.share, State.share, Task.parties]
  obtain ⟨ht, nf, rest⟩ := st.step (N := lower) (l := [(j, key, v j)]) (ar := d.armed) ok home V (by unfold ageAt; split_ifs <;> omega) ⟨tok, rfl, mem_univ _, by rw [share]; rfl⟩ share
    fun u => by rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]; exact .head _
  have rd : eval a (x.reads j W (U.feed key (ageAt n) j)) = .layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j))) := by
    rw [(on_batch x ht).1, eval_map, filed_feed, eval_olds q sh.2, sh.1]
  have tk : eval a (x.take j W d.armed (.layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j))))) =
      (Run.fed lower γ j [(j, key, v j)] d.armed x.proc (U.feed key (ageAt n) j)).map fun y => (y.1, { x with proc := y.2 }, none) := by
    rw [(on_batch x ht).2, eval_map, eval_olds q sh.2, sh.1]; rfl
  have fl (w) : x.falls j W (.layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j)))) w = false := nf w
  have ar' : d.armed = if n + 1 ≤ 20 then [] else [asked key] := by rw [ar]; split_ifs <;> first | rfl | omega
  simp only [if_neg c₃, orderBy, Sum.map_inr, orderOf, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, rd, tk, eval_pure, Option.any_some, fl, Bool.false_eq_true, if_false]
  by_cases c : 19 ≤ ageAt n ∧ j ∉ (tb key).signers
  · replace rest := (if_pos c).mp rest
    rw [rest.1]
    have big : 20 < n := by have := c.1; unfold ageAt at this; split_ifs at this <;> omega
    exact ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, ag ▸ rest.2⟩⟩, ⟨(if_pos (.inr (.inr ⟨big, c.2⟩))).symm, rfl⟩, by omega, fun _ m => (c.2 m).elim, fun _ m => (c.2 m).elim⟩
  obtain ⟨y, b, e, bt, br, dp, age, st', w₁, w₂, w₃⟩ := (if_neg c).mp rest
  have by' (d : Desk Tri) (c : Seat Tri) (u : d.procs 1 = some c) (w : c.proc.t = tb key) (z) : d.byPlace j 1 z = z := by
    cases z <;> first | rfl | (rw [Desk.byPlace, u]; exact if_neg (by rw [w]; exact Bool.false_ne_true))
  simp only [e, Option.map_some, eval_pure, if_neg dp, Option.map_none, Option.toList_none, List.append_nil, Desk.face, update_self, Option.elim]
  rw [by' _ _ (put_one d.procs _) bt]
  refine ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, sh, ag ▸ st'⟩⟩, ⟨?_, trivial⟩, fun u => w₁ (by rw [u]; rfl), fun u _ => w₂ (by rw [u]; rfl), fun u _ => w₃ (by rw [u]; rfl)⟩
  rw [if_neg fun z => z.elim c₂ fun z => z.elim c₃ fun z => c ⟨by unfold ageAt; split_ifs <;> omega, z.2⟩, bt, br, age]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
