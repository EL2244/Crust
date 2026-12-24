import MoulinHelped.Sealed.OnBytes.Witness.RunQuick
import MoulinHelped.Sealed.OnBytes.Witness.RunGame
/-! # A helper opens six rounds with no approval, and a reply of false form erases its batch -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type}

set_option exponentiation.threshold 2100
variable {ar : List (Request (types Tri Unit))} {x : OutputShares}
/-- The request for six rounds on attempt 0. -/
abbrev long : Bytes := encode [zeros 64, counted [0], [], [2]]
/-- The task and the replies of the batch, and then this request at each machine. -/
def helping (N : Setting Tri Unit) (key : KeyInfo) (task : Bytes) (B : ℕ → Sit → Message Tri) : Net N (Sit → Word Tri) := do
  let t := tb key
  let _ ← toAll N 0 fun _ => .inr (.open 0 task 0 0)
  let _ ← (List.range 19).mapM fun n => toAll N 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  toAll N 0 fun _ => .inr (.feed 0 (.sign 0 long))
/-- The process has opened six rounds, and cannot read an empty reply. -/
def Opened (N : Setting Tri Unit) (key : KeyInfo) (j : Sit) (a : Proc Tri) : Prop := a.t = tb key ∧ a.depth ≠ 0 ∧ a.live = true ∧ (a.memory.phases 1).isSome ∧
  ∀ l, a.reads j N.form l (.online 0 []) = pure (.spoil 0)
theorem reads_long (w) (ht : a.t = tb key) (hr : a.rid = 0) : eval w (a.reads j N.form l (.sign 0 long)) =
    .sign 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ := by
  have dec : decodeParts long = some [zeros 64, counted [0], [], [2]] :=
    Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (Nat.pow_le_pow_right (by decide) (by decide)))
  simp only [Proc.reads, dec, ht, hr, eval_pure, show (tb key).afterCommit = tb key from rfl]
  rw [if_pos ⟨by decide +kernel, by decide +kernel, by decide⟩, if_neg (by decide), if_pos trivial]; rfl
theorem signer_waits (m : j ∈ (tb key).signers) (S : Stand key n a) : fed N g j l [] a (.sign 0 long) = none := by
  rw [fed, reads_long _ S.task S.rid]
  unfold Proc.take; rw [if_neg (by simp [S.live])]; dsimp only
  rw [if_neg fun u => by cases u.2 (S.task ▸ m)]; rfl
theorem no_tags (f : Face Tri) (ht : f.task = tb key) {rest} (hp : f.past = { request := ([0], []) } :: rest) (e : Vals) :
    ({ linkOf f j with last := { entry := fun _ => e } } : Link Tri).cut [] [] = none ∧ (linkOf f j).cut [] [] = none := by
  have d : f.depth = 0 := by simp [Face.depth, hp, List.findIdx_cons]
  have one (k : Link Tri) (a : k.task = tb key) (b : k.party = j) (c : k.fields = [.echo "sign" (tb key).partyList (tb key).partyList]) : k.cut [] [] = none := by
    have src : (Field.echo "sign" (tb key).partyList (tb key).partyList : Field Tri).sources (tb key) j ≠ [] := by
      rw [show (tb key).partyList = List.finRange 3 from Fin.sort_univ 3]
      exact (by decide : ∀ i : Fin 3, (List.finRange 3).filter (fun x => decide (i ∈ (List.finRange 3).erase x)) ≠ []) j
    obtain ⟨i, r, es⟩ := List.exists_cons_of_ne_nil src
    have no : cutBy ((([Field.echo "sign" (tb key).partyList (tb key).partyList].flatMap fun f => (f.sources (tb key) j).map (f, ·)).map fun x => x.1.pieceAt (tb key) x.2)) [] = none := by
      rw [List.flatMap_singleton, es, cutBy, if_neg]
      rintro ⟨-, u⟩
      simp [pieces, Field.pieceAt, Field.piece] at u
    unfold Link.cut
    simp only [a, b, c, no]
    cases cutBy _ _ <;> rfl
  have lk : linkOf f j = { party := j, task := f.task, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := 0, attempts := 1, live := (linkOf f j).live
                           taken := (linkOf f j).taken, picks := (linkOf f j).picks } := by
    have lt : f.depth < f.past.length := by rw [d, hp]; exact Nat.succ_pos _
    simp only [linkOf, if_pos lt]
    rw [d, hp]; rfl
  rw [lk]
  exact ⟨one _ ht rfl (by rw [← ht]; rfl), one _ ht rfl (by rw [← ht]; rfl)⟩
theorem help_step (Q : Quiet g h T) (m : j ∉ (tb key).signers) {own p} (S : Stand key n a) (E : Ready key j own p a.memory) (hk : p.key = key) (him : p.image 0 ≠ none) :
    ∃ b tags a', fed N g j l [] a (.sign 0 long) = some (.clear b tags, a') ∧ Opened N key j a' := by
  obtain ⟨x₀, x, hb, hp, h1, ow, ht, res⟩ := E
  obtain ⟨s, k, sv, ec⟩ : ∃ s k, (servedW h ((fun _ => none) <$> signing (tb key) j p [0] [] : PostCommit Tri (Option ReadyBatch))).2 = .send s k ∧ s.echo = univ ∧ s.step = .other :=
    ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨tags, ei, -⟩ := inner_eq (N := N) (j := j) (l := l) (a := a) Q 0 0 0 1
    (.inl (.sign (⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ : Request (types Tri Unit))))
  simp only [Sessions.step, hb, hp, Option.elim_some, Sessions.sign, ht, res] at ei
  rw [if_pos ⟨h1, rfl, rfl, nofun, by decide, by simp, fun τ u => by cases List.mem_singleton.1 u; exact him⟩, eval_bind, proceed_eq Q, sv, eval_send, eval_pure] at ei
  unfold fed
  rw [reads_long _ S.task S.rid, Proc.take, if_neg (by simp [S.live])]
  try dsimp only
  rw [if_pos ⟨by simp [ready, hp, res], fun u => (m (S.task ▸ u)).elim⟩, Proc.sign]
  rw [eval_bind, ev_want, asks_hash Q, eval_bind]
  erw [ei]
  refine ⟨_, tags, _, eval_pure .., S.task, by simp [Proc.depth, hb], S.live, by simp, fun l' => ?_⟩
  have no := no_tags (j := j) (key := key) ⟨tb key, { request := ([0], []) } :: x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ rfl rfl
  simp only [Proc.reads, zero_add, update_self, List.head?_cons, faceAt]
  rw [show unframe [] = ([], []) from rfl]
  have e₁ : N.form.wire.sum ⟨tb key, { request := ([0], []) } :: x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ j [] [] = none := congrArg (Option.map _) (no 0).2
  have e₂ (e) : N.form.wire.entries ⟨tb key, { request := ([0], []) } :: x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ j e [] [] = none := by
    show entriesAt ⟨tb key, { request := ([0], []) } :: x.transcript.past, s.step, s.echo, s.lists, s.spread⟩ j e [] [] = none
    rw [entriesAt, (no _).1]; split <;> rfl
  have ne : ¬ s.echo = ∅ := by rw [ec.1]; decide
  rw [e₁, e₂]
  simp only [ne, ec.2, if_false, Bool.false_eq_true]
  split <;> rfl
end MoulinHelped.Sealed.OnBytes.Run
