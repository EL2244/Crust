import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsProc
/-! # The steps of a machine that holds its share, in the run that signs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel Before request)
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T : Table Tri}

/-- The labels, the formats and the thresholds of the batch. -/
def lower : Setting Tri Unit := { site.setting fun _ => [] with level := (formOf W).level }
theorem lower_form : lower.form = formOf W := rfl
def asked (key : KeyInfo) : Request (types Tri Unit) := ⟨MoulinHelped.Sessions.holding Tri Unit (formOf W).level [key] key, (tb key).signers, [], .attempts [0]⟩
/-- The number of the step under the identifier of the batch at level n. -/
def ageAt (n : ℕ) : ℕ := if n ≤ 20 then n - 1 else n - 2
variable (key U) in
/-- The move for party j at level n: the batch, the approval, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n = 0 then .inr (.open 1 (encode partsB) 0 0) else
  if n = 20 then .inl (.sign (asked key)) else .inr (.feed 1 (U.feed key (ageAt n) j))
variable (key) in
def markAt (n : ℕ) (j : Sit) : Option (Task Tri × Dig × ℕ) := if n = 0 ∨ n = 20 ∨ 20 < n ∧ j ∉ (tb key).signers then none else some (tb key, one, ageAt n)
variable (key v U) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = if n ≤ 20 then [] else [asked key]) (free : n = 0 → d.procs 1 = none) (named : ∃ ring, d.named = [(zeros 64, key, v j, ring)])
  batch : 1 ≤ n → ∃ x ∈ d.procs 1, x.share = v j ∧ Before key v U (ageAt n) j x.proc
theorem put_one {β : Type} {d : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ d f 1 (some v) 1 := @update_self _ _ d 1 (some v) f
theorem on_batch (x : Seat Tri) (h : x.proc.t = tb key) :
    (∀ y, x.reads j W y = .layer <$> old x.ring (x.proc.reads j lower.form [(j, key, x.share)] y)) ∧ ∀ ar z, x.take j W ar (.layer z) =
      Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j lower.form [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩ := x
  dsimp only at h; subst h
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem eval_olds (q : Calm γ T j a) {α : Type} (κ : Ring Tri) (p : Steps Tri α) : eval a (old κ p) = eval (Run.asks γ j) p :=
  (eval_via ..).trans (congrArg (eval · p) (funext fun x => q.old κ x))
theorem shape_of_batch : W.shape partsB = some (tb ⟨0, 0, 0, 0, 0⟩, zeros 64) := by
  have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by rw [trio_on0]; decide +kernel
  have z : (((counted [1, 2]).tail.map (·.val)).toFinset : Finset ℕ) = {1, 2} := by decide +kernel
  show site.shape (G := Tri) partsB = _
  simp only [Site.shape, partsB, s]
  rw [if_pos ⟨trivial, by rw [sorted]; decide +kernel⟩]
  refine (if_pos ⟨by rw [z, sort_insert (· ≤ ·) (by simp) (by simp), sort_singleton], rfl⟩).trans ?_
  rw [z]; rfl
theorem moves (ok : U.Ok key v) (home : key.committee = 0) (V : Valued γ Chain.table T U.T) (q : Calm γ T j a) (hn : n < 25) {d : Desk Tri} (h : Placed key v U n j d) :
    let y := eval a (d.step j W (orderBy key (moveAt key U n j)))
    Placed key v U (n + 1) j y.2 ∧ y.1.mark = markAt key n j ∧ (n = 19 → y.1.word = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm Run.help)) ∧
      (n = 21 → j ∈ (tb key).signers → y.1.word = .octets (pack [(true, 1536)] (U.W 0 j).sum)) ∧
      (n = 24 → j ∈ (tb key).signers → y.1.word = .octets (pack [(false, 1280)] (U.W 3 j).sum)) := by
  obtain ⟨ar, h₁, ⟨ring, nm⟩, bt⟩ := h
  have tok : (tb key).Ok := ByteMove.Two.Script.Kind.ok (.inr ⟨key, home, rfl⟩)
  unfold moveAt markAt
  by_cases c₂ : n = 0
  · subst c₂
    have hold : d.holds W (tb key) partsB = some (v j, ring) := by simp [Desk.holds, shape_of_batch, nm]
    simp only [if_true, orderBy, Desk.step, hold]
    rw [if_pos ⟨h₁ rfl, tok, mem_union_left _ (mem_univ j)⟩, eval_bind, show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.old,
      show Run.asks γ j (.nonce (2 ^ 64 * 2, 0)) = (0 : Dig) from V.nonce _ _ _ (Nat.mod_lt _ (by norm_num)), eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, ?_⟩⟩, by simp, nofun, nofun, nofun⟩
    exact ⟨rfl, rfl, rfl⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, st⟩ := bt (by omega)
  by_cases c₃ : n = 20
  · subst c₃
    exact ⟨⟨congrArg (asked key :: ·) ar, nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, st⟩⟩, rfl, nofun, nofun, nofun⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  have share : MoulinHelped.Sessions.share [(j, key, v j)] (tb key) j = some (v j) := by simp [MoulinHelped.Sessions.share, State.share, Task.parties]
  obtain ⟨ht, nf, rest⟩ := st.step (N := lower) (l := [(j, key, v j)]) (ar := d.armed) ok home V (by unfold ageAt; split_ifs <;> omega) ⟨tok, rfl, mem_univ _, by rw [share]; rfl⟩ share
    fun u => by rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]; exact .head _
  have rd : eval a (x.reads j W (U.feed key (ageAt n) j)) = .layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j))) := by
    rw [(on_batch x ht).1, eval_map, eval_olds q, sh]
  have tk : eval a (x.take j W d.armed (.layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j))))) =
      (Run.fed lower γ j [(j, key, v j)] d.armed x.proc (U.feed key (ageAt n) j)).map fun y => (y.1, { x with proc := y.2 }, none) := by
    rw [(on_batch x ht).2, eval_map, eval_olds q, sh]; rfl
  have fl (w) : x.falls j W (.layer (eval (Run.asks γ j) (x.proc.reads j lower.form [(j, key, v j)] (U.feed key (ageAt n) j)))) w = false := nf w
  have ar' : d.armed = if n + 1 ≤ 20 then [] else [asked key] := by rw [ar]; split_ifs <;> first | rfl | omega
  simp only [if_neg c₃, orderBy, Sum.map_inr, orderOf, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, rd, tk, eval_pure, Option.any_some, fl, Bool.false_eq_true, if_false]
  by_cases c : 19 ≤ ageAt n ∧ j ∉ (tb key).signers
  · replace rest := (if_pos c).mp rest
    rw [rest.1]
    have big : 20 < n := by have := c.1; unfold ageAt at this; split_ifs at this <;> omega
    exact ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, ag ▸ rest.2⟩⟩, (if_pos (.inr (.inr ⟨big, c.2⟩))).symm, by omega, fun _ m => (c.2 m).elim, fun _ m => (c.2 m).elim⟩
  obtain ⟨y, b, e, bt, br, dp, age, st', w₁, w₂, w₃⟩ := (if_neg c).mp rest
  simp only [e, Option.map_some, eval_pure, if_neg dp, Option.map_none, Option.toList_none, List.append_nil, Desk.face, update_self, Option.elim]
  refine ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_one d.procs _, sh, ag ▸ st'⟩⟩, ?_, fun u => w₁ (by rw [u]; rfl), fun u _ => w₂ (by rw [u]; rfl), fun u _ => w₃ (by rw [u]; rfl)⟩
  rw [if_neg fun z => z.elim c₂ fun z => z.elim c₃ fun z => c ⟨by unfold ageAt; split_ifs <;> omega, z.2⟩, bt, br, age]
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
