import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsSteps
/-! # The steps of a machine of the new committee in the batch and in the phase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (ownOf outOf)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans}

/-- The number of steps under the identifier of the batch at level n. -/
def ageAt (n : ℕ) : ℕ := if n ≤ 20 then n - 1 else n - 2
variable (U) in
/-- The move for party j at level n, and what it gives to the desk: the batch, the approval, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n = 0 then .inr (.open 2 (encode partsB) 0 0 none (roster 0) (roster 1)) else
  if n = 20 then .inl (.sign (asked U.key)) else .inr (.feed 2 (feedB U (ageAt n) j))
variable (U) in
def givenAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Order Tri := if n = 0 then .inr (.start 2 (tB U.key) (2 ^ 64 * 2, 0) partsB (roster 1, roster 1)) else
  if n = 20 then .inl (.sign (asked U.key)) else .inr (.feed 2 (feedB U (ageAt n) j))
variable (U) in
def markAt (n : ℕ) : Option (Task Tri × Dig × ℕ) := if n = 0 ∨ n = 20 then none else some (tB U.key, two, ageAt n)
variable (U) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = if n ≤ 20 then [] else [asked U.key]) (none₀ : n = 0 → d.procs 2 = none) (named : ∃ ring, d.named = [(zeros 64, U.key, U.v j, ring)])
  batch : 1 ≤ n → ∃ x ∈ d.procs 2, x.share = U.v j ∧ x.ring.new = ∅ ∧ Stand U (ageAt n) j x.proc
theorem on_batch {key : KeyInfo} (x : Seat Tri) (h : x.proc.t = tB key) :
    (∀ y, x.reads j W y = (.layer <| filed W x.proc y ·) <$> old x.ring (x.proc.reads j (formOf W) [(j, key, x.share)] y)) ∧ ∀ ar z, x.take j W ar (.layer z) =
      Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j (formOf W) [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩ := x
  dsimp only at h; subst h
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem filed_feed (p : Proc Tri) (n x) : filed W p (feedB U n j) x = x := by
  unfold feedB; split_ifs
  exacts [rfl, by simp only [filed, request_parts], rfl]
theorem moves (ok : U.Batch) (ok' : U.Phase) (hj : j ∈ new) (form : FormNext) {T} (q₀ : Quiet fineTable T j a) (q : Calm U.T j a) (hn : n < 27) {d : Desk Tri} (h : Placed U n j d) :
    let y := eval a (d.step j W (givenAt U n j))
    Placed U (n + 1) j y.2 ∧ y.1.mark = markAt U n ∧ y.1.trusts = none ∧
      (n = 22 → ∃ z, y.1.word = .octets (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z)) ∧
      (n = 26 → y.1.word = .octets (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator)) := by
  obtain ⟨ar, h₀, ⟨ring, nm⟩, bt⟩ := h
  unfold givenAt markAt
  by_cases c₂ : n = 0
  · subst c₂
    have hold : d.holds j W (tB U.key) partsB = some (U.v j, ⟨ring, ∅⟩) := by
      rw [Desk.holds, show (tB U.key).committee = 1 from ok.home, show target (tB U.key) = 1 from ok.home, form.shape]
      refine (if_pos (by rw [bare, ok.home])).trans ((if_pos hj).trans ?_)
      show (d.named.lookup (zeros 64)).bind _ = _
      rw [nm, List.lookup_cons_self]; exact if_pos rfl
    have ad : eval a (admits (tB U.key) (roster 1, roster 1) partsB) = true := by
      unfold admits
      rw [eval_bind, eval_bind, eval_pure, show ∀ y ρ, eval a (wish (.cohort y ρ)) = a (.cohort y ρ) from fun _ _ => rfl, show (tB U.key).committee = 1 from ok.home, q₀.cohort 1 le_rfl]
      exact decide_eq_true ⟨show (partsB.getD 3 []).drop 2 = _ by decide +kernel, show partsB.getD 1 [] ≠ [3] by decide⟩
    simp only [if_true, Desk.step, hold]
    rw [if_pos ⟨h₀ rfl, tB_ok ok.home, mem_union_left _ hj⟩, eval_bind, ad, if_neg (by simp), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q₀.nonce, eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_at (p := 2) d.procs _, ?_⟩⟩, by simp, if_pos hj, nofun, nofun⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun, nofun, nofun, nofun⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, nw, st⟩ := bt (by omega)
  by_cases c₃ : n = 20
  · subst c₃
    exact ⟨⟨congrArg (asked U.key :: ·) ar, nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, nw, st⟩⟩, rfl, rfl, nofun, nofun⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  obtain ⟨w, b, e, dp, st', wd⟩ := takesB (κ := x.ring) ok ok' hj form q₀ q nw (n := ageAt n) (by unfold ageAt; split_ifs <;> omega) st (armed := d.armed) fun u => by
    rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]
  have tk : eval a (x.take j W d.armed (eval a (x.reads j W (feedB U (ageAt n) j)))) = some (w, { x with proc := b }, none) := by
    rw [(on_batch x st.task).1, eval_map, filed_feed, eval_olds, (on_batch x st.task).2, eval_map, eval_olds, sh, e]; rfl
  simp only [if_neg c₃, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, tk, eval_pure, if_neg dp, Option.map_none, Option.toList_none, List.append_nil]
  have fc : ∀ y : Feed, y.slot = 1 → ∀ z : Seat Tri, z.proc.memory = b.memory → (Desk.mk d.armed d.named (update d.procs 2 (some z))).face 2 y = faceOf b.memory 1 := fun y u z v => by
    simp only [Desk.face, update_self, Option.elim, u, v]
  refine ⟨⟨by rw [ar]; split_ifs <;> first | rfl | omega, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_at (p := 2) d.procs _, sh, nw, ag ▸ st'⟩⟩, ?_, trivial, fun u => ?_, fun u => ?_⟩
  · rw [if_neg (by omega), show b.t = tB U.key from st'.task, show b.rid = two from (st'.named (by omega)).1, st.age]
  · subst u
    obtain ⟨tags, rfl⟩ := wd (by decide)
    obtain ⟨_, p, _, _, _, _, p1, _, _, _, _, _, ph, _⟩ := st'.wave (by decide)
    obtain ⟨z, v⟩ := form.second U.key (faceAt p) j (U.BW 1 j) tags hj ph
    refine ⟨z, ?_⟩
    rw [fc _ rfl _ rfl, show faceOf b.memory 1 = faceAt p by simp only [faceOf, show b.memory.phases 1 = some p from p1]]
    exact congrArg Word.octets v
  · subst u
    obtain ⟨tags, rfl⟩ := wd (by decide)
    obtain ⟨_, p, s, _, _, _, p1, _, _, _, _, hd, ph, ls⟩ := st'.wave (by decide)
    obtain ⟨y, y₁, y₂⟩ := ok'.taken
    rw [fc _ rfl _ rfl, show faceOf b.memory 1 = faceAt p by simp only [faceOf, show b.memory.phases 1 = some p from p1]]
    refine congrArg Word.octets (form.sixth U.key (faceAt p) j (U.BW 5 j) tags y ok.home hj ph ?_ y₂)
    rw [show (faceAt p).past = p.transcript.past by simp only [faceAt, hd], ls rfl]; exact y₁
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
