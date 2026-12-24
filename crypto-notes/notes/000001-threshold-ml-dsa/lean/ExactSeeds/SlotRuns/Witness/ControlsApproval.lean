import ExactSeeds.SlotRuns.Witness.ControlsPlayBatch
import ExactSeeds.Shares.Witness.ControlsPads
/-! # Control: approval before a packed Top

A bundle completes while up to `κ - 1` honest parties have not sent. With no round of approval, online parties outside the set of approvers
send Top as they start. If Top is packed on two or more slots, their points and those of the corrupt parties show a relation on the bits
of `w₁`, and all bits if the request puts them in one slot. The honest approver has not started, so the attempt has not settled and the
ideal engine refuses to show Top. With the round of approval a start shows MACs only, and the sum that a party tests is uniform. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State MayStart Started)
open Shares.Witness (leaves_bind leaves_all)
export Shares.Witness (top_refused)

section Messages
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {D : Finset G.H}
  (p : PacksTop G) (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg) (room : Γ.f + G.kappa ≤ #r.O) (hD : D ⊆ r.O)
  (many : #r.O < #D + G.kappa)
include p room hD many
/-- **Control, in any slots.** On the first view of a request, the points of all but `κ - 1` online parties for a bundle on bits and its
joined values on all slots but one give its joined value on this slot. So the points show a relation on these values. -/
theorem top_relation (n : Fin G.room) (s : G.Sl) :
    let u := m.first r l g
    SeedEngine.lagrange (Sum.elim (G.slots .two).a (G.pts .two).x) ((univ.erase s).disjSum D)
      (Sum.elim (u.joined t₀ .two n fun a => net A d t u a .two) (point A t₀ d t u .two n)) ((G.slots .two).a s) =
      u.joined t₀ .two n (fun a => net A d t u a .two) s := by
  intro u
  simp only [← funext (joinedAt_none (A := A) (d := d) (t := t))]
  refine completes (u := u) (lies_joined_top rfl) p.keys room hD ?_ s
  have := kappa_pos (G := G)
  rw [card_erase_of_mem (mem_univ _), card_univ]
  change #r.O ≤ G.kappa - 1 + _
  omega
/-- **Control, in one slot.** If the request puts all bits of Top in one slot, these points give each bit of `w₁`. -/
theorem top_early {s : G.Sl} (one : ∀ b < r.attempts.length, ∀ k i, (l.attempts.getD b (Classical.arbitrary _)).1.top k i = s)
    {a : Fin G.most} (lt : a < r.attempts.length) (k i) :
    readEarly t₀ (m.first r l g) a (fun j => (speech A t₀ d t (m.first r l g) j).2.2) D k i = d.val .two (.top r.attempts[a] k i) := by
  rw [read_early (u := m.first r l g) rfl p ⟨lt, by simp [Mem.first]⟩ room hD many (fun b hb => one b hb.1) fun _ _ => rfl]
  simp only [Mem.first, List.getElem?_eq_getElem lt, Option.getD_some, Fin.getElem_fin]
omit p room hD many in
/-- On two or more slots, all online parties but one are enough. -/
theorem one_may_lag {O : Finset G.H} {j : G.H} (hj : j ∈ O) (two : 2 ≤ G.kappa) : #O < #(O.erase j) + G.kappa := by
  have := card_erase_add_one hj
  omega
end Messages

section Rules
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (hash : Bytes → Prog Q R Out) (pk : Online.Key)
/-- **The ideal engine waits.** With no round of approval, a start settles nothing while another honest approver has no run on the request. -/
theorem ideal_waits (no : Γ.approval = false) {C : Finset (Fin Γ.N)} (cap) (val : Values Q R Γ.N ρ τ) (st : State Γ.N τ) {i j : Fin Γ.N}
    {r : RunReq Γ.N} (hj : j ∈ r.S) (honest : j ∉ C) (ne : j ≠ i) (idle : ∀ y ∈ (st.party j).runs, y.req ≠ r) :
    Leaves (fun y => y.2.settled = st.settled ∧ y.2.signed = st.signed ∧ y.2.party j = st.party j)
      (Protocol.host Γ ρ C cap up hash pk val (.inr (.start i r)) st) := by
  simp only [Protocol.host, no, Bool.false_eq_true, if_false]
  by_cases may : i ∉ C ∧ MayStart Γ st i r
  · rw [if_pos may, if_neg fun e => ?_]
    · exact ⟨rfl, rfl, update_of_ne ne ..⟩
    · obtain ⟨y, hy, e⟩ := e j (by split_ifs; exacts [hj, may.2.2.2.1 hj]) honest
      exact idle y (by simpa only [update_of_ne ne] using hy) e
  · rw [if_neg may]; exact ⟨rfl, rfl, rfl⟩
/-- **With the rule.** Under a round of approval, a start on a new request sends no message of a round, whatever stands behind the acts. -/
theorem start_silent (yes : Γ.approval = true) (oracle : (z : G.Hash) → Prog Q R z.Ans) (side : G.Side ρ Q R τ) (i : G.H) {r : RunReq Γ.N}
    (new : r.again = false) (l : G.Plan) (s : G.Mem ρ × τ) :
    Leaves (fun y => ∀ z, y.1 ≠ .sent z) (front up oracle hash pk side (.inr (.start i r l)) s) := by
  simp only [front, yes, new, Bool.not_false, and_self, if_true]
  split_ifs
  · refine leaves_bind (leaves_all (fun _ => trivial) _) fun y _ => ?_
    split
    · exact leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ => leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ => nofun
    · exact nofun
  · exact nofun
/-- **With the rule.** If the approvers hold an honest party `j` other than the honest party `i`, the sum of MACs that `i` tests is uniform over
the hidden streams, also beside all MACs from other senders than `j`. -/
theorem approval_hidden {C S : Finset G.H} {i j : G.H} (hi : i ∉ C) (hj : j ∉ C) (mem : j ∈ S.erase i) (known : G.Streams) (g : G.Dg)
    (F : (G.H → G.H → G.Mac) → G.Mac) :
    (unif G.Streams).map (fun hid => ∑ l ∈ S.erase i, (hid.mix C known).mac g l i -
      F fun l v => if l = j then 0 else (hid.mix C known).mac g l v) = unif G.Mac := by
  refine unif_of_shift _ (fun y => shift ⟨0, 0, 0, 0, fun _ l _ => if l = j then y else 0, 0⟩) fun y hid => ?_
  have e (l v) (ne : l ≠ j) : ((shift ⟨0, 0, 0, 0, fun _ l _ => if l = j then y else 0, 0⟩ hid).mix C known).mac g l v =
      (hid.mix C known).mac g l v := by simp [Streams.mix, shift, ne]
  rw [← sum_erase_add _ _ mem, ← sum_erase_add _ _ mem, sum_congr rfl fun l hl => e l i (ne_of_mem_erase hl),
    funext₂ fun l v => ite_congr rfl (fun _ => rfl) (e l v)]
  simp only [Streams.mix, shift, hi, hj, not_false_eq_true, and_self, if_true, Equiv.coe_fn_mk, Pi.add_apply]
  abel
end Rules

namespace Choices
variable {σ : Slots} {G : Engine (four σ false)} {ρ : Rule} (x : Choices G ρ) (W : World)
/-- The program: one batch, and starts at the holders 2 and 3, which are not approvers. No holder approves the message. -/
def helpers (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.prepare W fun g => ask W (.start 2 x.request x.plan) >>= fun o₂ => ask W (.start 3 x.request x.plan) >>= fun o₃ =>
  x.naming W g >>= fun g₀ => pure (match o₂, o₃ with
    | .sent _, .sent _ => some (readEarly pk.2 (x.view g g₀) a (x.packets pk g g₀ ![.refused, .refused, o₂, o₃]) {0, 2, 3})
    | _, _ => none)
theorem helpers_counts (a pk) : Counts.Bound (G := G) ⟨1, 2, 1, 0, 0⟩ (x.helpers W a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> iterate 13 refine calls_step rfl fun _ => ?_
  all_goals trivial
variable (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- A start at a helper calls `H'` on the name of the run, and sends the message of the first view. -/
theorem host_sends (l : 1 ≤ G.most) (g R) {st : St ρ} {i : Fin 4} (n : i ≠ 0) (n' : i ≠ 1) (may : MayStart (four σ false) st i x.request)
    (idle : (st.party 1).runs = []) (T) :
    Leaves (fun r => ∃ g₀ R', r.2 (.name ((x.passed g).naming x.request x.plan)) = some g₀ ∧
      (∀ v, T (.name ((x.passed g).naming x.request x.plan)) = some v → g₀ = v) ∧
      r.1 = (.sent (x.said a s hid g g₀ st.values i), x.running g R', x.start st i))
    ((host W cap a s hid (.inr (.start i x.request x.plan)) (x.running g R, st)).serve (keeps G.uniform) T) := by
  simp only [host, acts, front, parties, x.rules_start W cap a s n may fun _ => ⟨n', idle⟩]
  rw [if_pos ⟨l, l, by simp [request]⟩]
  simp only [pure_bind, Bool.false_eq_true, false_and, if_false, serve_seq, serve_call, keeps]
  split
  · rename_i v e
    exact ⟨v, _, e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl⟩
  · rename_i e
    exact fun v => ⟨v, _, (update_self (Hash.name ((x.passed g).naming x.request x.plan)) (some v) T :),
      fun _ e' => (by cases e.symm.trans e'), rfl⟩
variable {cap}
/-- **Control, in the game.** Let Top be packed on two slots with no round of approval, and let the request put its bits in one slot.
Whatever the streams, the draws and the oracle give, the program gets the bits of `w₁` from two helpers, while no holder has approved a
message, the attempt has not settled and no message is signed. -/
theorem helpers_top (p : PacksTop G) (two : G.kappa = 2) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) {n : G.Sl}
    (one : ∀ k i, (x.plan.attempts.getD 0 (Classical.arbitrary _)).1.top k i = n) :
    Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        (∀ j, (y.2.2.party j).approves = []) ∧ y.2.2.settled (0, 0) = none ∧ y.2.2.signed = [])
      (ends ρ W {0} cap a s hid (x.helpers W ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.prepare_leaves W cap a s hid cp fun g h T => ?_
  refine .step (x.host_sends W cap a s hid l g (fun _ => []) (by simp) (by simp)
    (x.mayStart (by simp [ready_free]) (by simp [ready_free]) rfl (by simp) (by simp)) (ready_runs ..) T) ?_
  rintro ⟨_, T⟩ ⟨g₀, R, e, -, rfl⟩
  refine .step (x.host_sends W cap a s hid l g R (by simp) (by simp) (x.mayStart (by simp [start_other, ready_free])
    (by simp [start_other, ready_free]) rfl (by simp) (by simp)) (by simp [start_other, ready_runs]) T) ?_
  rintro ⟨_, T⟩ ⟨_, R, e, same, rfl⟩
  obtain rfl := (same _ ‹_›).symm
  refine x.naming_again W cap a s hid e ⟨congrArg some (funext₂ fun k i => ?_), fun j => ?_, rfl, rfl⟩
  · refine read_early (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams) (a := ⟨0, l⟩)
      (x.view_top _ g g₀) p (x.view_active g g₀) (two ▸ (by decide : 1 + 2 ≤ #(univ : Finset (Fin 4)))) (subset_univ _)
      (two ▸ (by decide : #(univ : Finset (Fin 4)) < #({0, 2, 3} : Finset (Fin 4)) + 2)) (s := n) (fun b hb => ?_)
      (fun j hj => x.packets_eq a s hid c fun z => ?_) k i
    · obtain rfl : b = 0 := Nat.lt_one_iff.1 hb.1
      exact one
    · fin_cases j
      exacts [absurd rfl z, by simp at hj, rfl, rfl]
  · have e (st : St ρ) (i) : ((x.start st i).party j).approves = (st.party j).approves := by by_cases e : j = i <;> simp [start, put, e]
    have e' (st : St ρ) (i) : ((pass st i).party j).approves = (st.party j).approves := by
      by_cases e : j = i <;> simp [pass, put, Protocol.Local.verdict, e]
    have e'' (st : St ρ) (i) : ((join st i).party j).approves = (st.party j).approves := by by_cases e : j = i <;> simp [join, put, e]
    simp only [e, ready, e']
    exact (e'' ..).trans ((e'' ..).trans (e'' ..))
end Choices
end ExactSeeds.SlotRuns.Witness
