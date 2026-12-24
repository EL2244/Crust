import ExactSeeds.SlotRuns.Witness.FurtherMacsSound
import ExactSeeds.SlotRuns.Witness.ControlsPlayMet
/-! # The test of MACs before a packed Top

Four holders share a key on two slots, holder 0 is corrupt, and Top is packed after a round of approval. A bundle then opens while one honest
holder has not sent. A short program starts a run at the holders 2 and 3, with the approvers 0 and 1 and all bits of Top in one slot. If the
test of MACs is left out, both send Top on any sums, and the program gets all bits of `w₁` while holder 1 has approved and started nothing. With
the test it has to guess a MAC. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open Shares.Witness (leaves_bind leaves_all leaves_served)

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two hosts that agree on unmarked calls serve a program with no marked call alike. -/
theorem serve_unmarked {o : Q → Bool} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, o x = false → h x s = h' x s)
    {p : Prog Q R α} (c : p.Calls o 0) (s : σ) : p.serve h s = p.serve h' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, fun y => ih y (c y) s]
  | hc x k ih =>
    simp only [serve_seq, serve_call, e x s (by simpa using c.1)]
    exact bind_congr fun r => ih r.1 (Nat.zero_sub _ ▸ c.2 r.1) r.2
theorem leaves_of_map {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
end Tools

namespace Choices
variable {σ : Slots} {G : Engine (four σ true)} {ρ : Rule} (x : Choices G ρ) (W : World)
/-- The program up to the tests. It gives the digest of the batch, the name of the run and the answers to the two starts. -/
def waits : G.Caller ρ W (G.Dg × G.Dg × G.Answer ρ × G.Answer ρ) :=
  x.prepare W fun g => ask W (.start 2 x.request x.plan) >>= fun o₂ => ask W (.start 3 x.request x.plan) >>= fun o₃ =>
  x.naming W g >>= fun g₀ => pure (g, g₀, o₂, o₃)
/-- The program. It gives each of the holders 2 and 3 a sum `F` of what it has seen, and reads Top if both send it. -/
def unapproved (F : G.Dg × G.Dg × G.Answer ρ × G.Answer ρ → G.H → G.Mac) (b : Fin G.most) (pk : Online.Key) :
    G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.waits W >>= fun y => ask W (.approved 2 0 (F y 2)) >>= fun o₂ => ask W (.approved 3 0 (F y 3)) >>= fun o₃ =>
  pure (match o₂, o₃ with
    | .sent _, .sent _ => some (readEarly pk.2 (x.view y.1 y.2.1) b (x.packets pk y.1 y.2.1 ![.refused, .refused, o₂, o₃]) {0, 2, 3})
    | _, _ => none)
/-- It calls `H'` once, starts two runs, makes one offer and asks for two tests of approvals. -/
theorem unapproved_counts (F b pk) : Counts.Bound (G := G) ⟨1, 2, 1, 0, 2⟩ (x.unapproved W F b pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> iterate 15 refine calls_step rfl fun _ => ?_
  all_goals trivial

/-- The holders 2 and 3 wait for their sums of MACs on the first view. -/
def Waiting (y : (G.Dg × G.Dg × G.Answer ρ × G.Answer ρ) × G.Mem ρ × St ρ) : Prop :=
  ∃ R h, y.2 = (x.running y.1.1 R, x.start (x.start (ready h) 2) 3) ∧ ∀ i, i = 2 ∨ i = 3 → R i = [some (false, x.view y.1.1 y.1.2.1)]
/-- The state of the rules after a holder passes the round of approval, while the attempt does not settle. -/
def lets (st : St ρ) (i : Fin 4) : St ρ := put st i { st.party i with
  runs := (st.party i).runs.set 0 ⟨x.request, true, [], true⟩, tokens := (x.msg, univ, {0, 1}) :: (st.party i).tokens }
theorem lets_other (st : St ρ) {i j : Fin 4} (n : j ≠ i) : (x.lets st i).party j = st.party j := update_of_ne n ..

variable {cap : ℕ} (a : Rho × Mat) (s : Pair) (hid : G.Streams)
theorem waits_leaves (l : 0 < G.most) (cp : 1 ≤ cap) : Leaves x.Waiting (ends ρ W {0} cap a s hid (x.waits W)) := by
  refine x.prepare_leaves W cap a s hid cp fun g h T => ?_
  refine .step (x.host_macs W cap a s hid l g (fun _ => []) (by simp)
    (x.mayStart (by simp [ready_free]) (by simp [ready_free]) rfl (by simp) (by simp)) T) ?_
  rintro ⟨_, T⟩ ⟨g₀, e, -, rfl⟩
  refine .step (x.host_macs W cap a s hid l g _ (by simp) (x.mayStart (by simp [start_other, ready_free])
    (by simp [start_other, ready_free]) rfl (by simp) (by simp)) T) ?_
  rintro ⟨_, T⟩ ⟨_, e, same, rfl⟩
  obtain rfl := (same _ ‹_›).symm
  exact x.naming_again W cap a s hid e ⟨_, h, rfl, by rintro _ (rfl | rfl) <;> simp⟩
/-- Parties with any test of MACs reach this state. -/
theorem after_waits (l : 0 < G.most) (cp : 1 ≤ cap) (side : Parties G ρ W)
    (e : side = { parties ρ {0} cap (hashIn G W) a s hid with admits := side.admits }) {α : Type} {P} {k : _ → G.Caller ρ W α}
    (h : ∀ g g₀ o R h, (∀ i, i = 2 ∨ i = 3 → R i = [some (false, x.view g g₀)]) →
      Leaves P ((k (g, g₀, o)).serve (actsOver W (a, image a.2 s) side) (x.running g R, x.start (x.start (ready h) 2) 3))) :
    Leaves P (endsOver W (a, image a.2 s) side (x.waits W >>= k)) := by
  have c : (x.waits W).Calls (fun | .inr (.approved ..) => true | _ => false) 0 := by
    iterate 13 refine calls_step rfl fun _ => ?_
    trivial
  rw [endsOver, serve_seq, serve_unmarked (h := actsOver W _ side) (h' := acts ρ W {0} cap a s hid) (fun y z n => e ▸ front_macs _ _ _ _
    (parties ρ {0} cap (hashIn G W) a s hid) y z.1 z.2 (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ q _ => by simp [q] at n) c, aside, serve_seq]
  refine leaves_bind (k := fun r : _ × _ => pure r.1) (leaves_bind (leaves_of_map (x.waits_leaves W a s hid l cp)) ?_) fun _ => id
  rintro ⟨⟨⟨g, g₀, o⟩, z⟩, T⟩ ⟨R, v, (rfl : z = (x.running g R, _)), mem⟩
  exact leaves_served (h g g₀ o R v mem) _ _
/-- With no test, a holder that waits sends the message of its first view, and nothing settles while holder 1 has no run. -/
theorem untested_sends {g g₀ R} {st : St ρ} {i : Fin 4} (y : G.Mac) (mem : R i = [some (false, x.view g g₀)])
    (run : (st.party i).runs = [⟨x.request, false, [], true⟩]) (idle : (st.party 1).runs = []) :
    actsOver W (a, image a.2 s) (untested ρ {0} cap (hashIn G W) a s hid) (.inr (.approved i 0 y)) (x.running g R, st) =
      pure (.sent (x.said a s hid g g₀ st.values i), x.running g
        (update R i ((R i).set 0 (if (x.view g g₀).Goes (image a.2 s) then some (true, x.view g g₀) else none))), x.lets st i) := by
  have rules : memory (G := G) ρ {0} cap (hashIn G W) a s (.approved i 0) st = pure (.done, x.lets st i) := by
    simp only [memory, run, List.getElem?_cons_zero]
    refine (if_neg fun e => ?_).trans (by rw [lets, run]; rfl)
    simpa [idle] using e 1 (by simp [request]) (by simp)
  have open' : ((x.running g R).runs i)[0]? = some (some (false, x.view g g₀)) := by simp [running, mem]
  simp only [actsOver, front, untested, parties, open', pure_bind, rules, if_true]
  rfl
/-- **Control.** Let Top be packed on two slots after a round of approval, and let the request put its bits in one slot. Leave out the test of
MACs. Whatever the streams, the draws, the oracle and the sums are, the program gets the bits of `w₁`. No holder has approved a message, holder 1
has started no run, no attempt has settled and no message is signed. -/
theorem untested_packed (p : PacksTop G) (two : G.kappa = 2) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) {n : G.Sl}
    (one : ∀ k i, (x.plan.attempts.getD 0 (Classical.arbitrary _)).1.top k i = n) (F) :
    Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        (∀ j, (y.2.2.party j).approves = []) ∧ (y.2.2.party 1).runs = [] ∧ (∀ z, y.2.2.settled z = none) ∧ y.2.2.signed = [])
      (endsOver W (a, image a.2 s) (untested ρ {0} cap (hashIn G W) a s hid) (x.unapproved W F ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.after_waits W a s hid l cp _ rfl fun g g₀ o R h mem => ?_
  have first := x.untested_sends W a s hid (cap := cap) (F (g, g₀, o) 2) (mem 2 (.inl rfl)) (st := x.start (x.start (ready h) 2) 3)
    (by simp [start_other, start_own, ready_runs]) (by simp [start_other, ready_runs])
  have second (R') (e : R' 3 = _) := x.untested_sends W a s hid (cap := cap) (g := g) (g₀ := g₀) (R := R') (F (g, g₀, o) 3) e
    (st := x.lets (x.start (x.start (ready h) 2) 3) 2) (by simp [lets_other, start_other, start_own, ready_runs])
    (by simp [lets_other, start_other, ready_runs])
  simp only [ask, serve_seq, serve_call, first, pure_bind]
  rw [second _ ((update_of_ne (by simp) ..).trans (mem 3 (.inr rfl)))]
  refine ⟨congrArg some (funext₂ fun k i => ?_), fun j => ?_, by simp [lets_other, start_other, ready_runs], fun _ => rfl, rfl⟩
  · refine read_early (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams) (a := ⟨0, l⟩)
      (x.view_top _ g g₀) p (x.view_active g g₀) (two ▸ (by decide : 1 + 2 ≤ #(univ : Finset (Fin 4)))) (subset_univ _)
      (two ▸ (by decide : #(univ : Finset (Fin 4)) < #({0, 2, 3} : Finset (Fin 4)) + 2)) (s := n) (fun b hb => ?_)
      (fun j hj => x.packets_eq a s hid c fun z => ?_) k i
    · obtain rfl : b = 0 := Nat.lt_one_iff.1 hb.1
      exact one
    · fin_cases j
      exacts [absurd rfl z, by simp at hj, rfl, rfl]
  · fin_cases j <;> simp [lets, start, ready, pass, go, join, Choices.first, put, Protocol.Local.verdict, State.start]
/-- **Contrast.** With the test of MACs, the program reads Top with chance at most one over the number of MACs, on each engine, in any slots and
whatever functions give its sums. -/
theorem tested_packed (l : 0 < G.most) (cp : 1 ≤ cap) (F) : chanceOver W a s (parties ρ {0} cap (hashIn G W) a s)
    (x.unapproved W F ⟨0, l⟩ (a, image a.2 s)) (·.1 ≠ none) ≤ 1 / Fintype.card G.Mac := by
  have := macs_hold W cap a s (C := {0}) (i := 2) (j := 1) (by simp) (by simp) (by simp) (B := x.unapproved W F ⟨0, l⟩ (a, image a.2 s))
    (n := 1) ?_ ?_ (·.1 ≠ none)
  rw [chanceOver_zero (side := refusing ρ {0} cap (hashIn G W) a s 2 1), zero_add, Nat.cast_one] at this
  · exact this
  · refine fun hid => x.after_waits W a s hid l cp _ rfl fun g g₀ o R h mem => ?_
    have open' : ((x.running g R).runs 2)[0]? = some (some (false, x.view g g₀)) := by simp [running, mem 2 (.inl rfl)]
    simp only [ask, serve_seq, serve_call]
    refine leaves_bind (P := fun r => r.1 = .stopped) ?_ fun r e => leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ => ?_
    · simp only [actsOver, front, refusing, open', show 1 ∈ (x.view g g₀).req.S by simp [view, Mem.first, request], and_self, if_true, pure_bind,
        if_false]
      exact leaves_bind (k := fun _ => pure _) (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
    · rw [e]; exact not_not.2 rfl
  all_goals
    iterate 15 refine calls_step (by simp) fun _ => ?_
    trivial
end Choices

/-- **The premises of the control can be met.** Among four holders on two slots, with holder 0 corrupt and a round of approval, there is an engine at
the sizes of the design that meets all premises and packs Top. A request may put all wires in one slot. If the test of MACs is left out, the program
then keeps to small counts and gets the bits of `w₁`, while no holder has approved a message and none is signed. -/
theorem untested_packed_met : ∃ (G : Engine (four design true)) (b : Fin G.most) (L : G.Lay), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧
    (∀ k i, G.packs .two (.top k i)) ∧ ∀ (ρ : Rule) (x : Choices G ρ) (W : World) (a : Rho × Mat) (s : Pair) (F), x.plan.attempts = [L] →
      Counts.Bound ⟨1, 2, 1, 0, 2⟩ (x.unapproved W F b (a, image a.2 s)) ∧
      ∀ hid, Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
          (∀ j, (y.2.2.party j).approves = []) ∧ (y.2.2.party 1).runs = [] ∧ (∀ z, y.2.2.settled z = none) ∧ y.2.2.signed = [])
        (endsOver W (a, image a.2 s) (untested ρ {0} 1 (hashIn G W) a s hid) (x.unapproved W F b (a, image a.2 s))) := by
  obtain ⟨G, fits, z, two, most, all, -, packs⟩ := four_met true
  have top (k i) : G.packs .two (.top k i) := (packs ..).2 ⟨rfl, nofun⟩
  exact ⟨G, ⟨0, most⟩, ⟨oneSlot G.base, all _⟩, fits, z, two, top, fun _ x W a s F e => ⟨x.unapproved_counts .., fun hid =>
    x.untested_packed W a s hid (packsTop fits.engine top) two fits.corrupt most le_rfl (n := G.base) (fun _ _ => by rw [e]; rfl) F⟩⟩
end ExactSeeds.SlotRuns.Witness
