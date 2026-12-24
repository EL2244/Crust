import Refine.SeedEngineFirm.Proof.SearchEnds.Base
import Refine.SeedEngineFirm.Proof.SearchEnds.Vectors
import Refine.SeedEngineFirm.Proof.Honest.Round.Shows
import Refine.SeedEngineFirm.Proof.HonestSearch.Plain
import Refine.SeedEngineFirm.Proof.HonestSearch.Start
/-! # Replies are sums of messages -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
open SeedEngineFirm.Proof (Desk.shown_mem Desk.senders_listed Desk.mem_sendersAt)
open SeedEngineFirm.Proof.Vectors (IsBundle IsSingle)
open Honest.Rows (Lane)
variable {p i : ℕ} {c : Carrier}

theorem bundle_nodup {P : Plan} (h : FirmOk P) {r l s} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (e : l.carry = .packed s) :
    (s.map (·.1)).Nodup := by
  rcases SeedEngineFirm.Proof.Message.mem_loads hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 c
    obtain ⟨k, -, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    obtain ⟨ring, -, c⟩ := List.mem_filterMap.1 c
    dsimp only at e
    generalize (List.flatMap _ _)[i] = u at c e
    unfold bundleOn at c
    extract_lets all lanes most count at c
    split at c
    · cases c
    rw [← Option.some.inj c] at e
    obtain rfl := Carry.packed.inj e
    have sub : (all.map (·.1)).Sublist (places P r) := SeedEngineFirm.Proof.Vectors.firsts_sublist _ _ fun p q c => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 c
      rfl
    rw [map_mapIdx', show (all.mapIdx fun _ a => a.1) = all.map (·.1) from List.ext_getElem (by simp) (by simp)]
    exact ((h.toFramed.places_sorted h1 h2).imp Nat.ne_of_lt).sublist sub
  · unfold single at e
    dsimp only at e
    split_ifs at e
/-- The vector of holder j at place p. -/
def message (log : ℕ → ℕ → Bytes) (P : Plan) (p : ℕ) (c : Carrier) (j : ℕ) : Vec := (vectorOf log P p c j).getD .none

variable (h : Setting C I v len log A) (hp : Padded v.P p i) (hc : carrier v.P p = some c)
include h hp hc
theorem message_eq {j} (hj : j ∈ members (step v.P p).senders.val) : vectorOf log v.P p c j = some (message log v.P p c j) := by
  have := (h.logged j (mem_iff.2 (Honest.Round.sender_mem h.framed hp.1 hj))).2 p hp.1 c hc
    (by rw [(carrier_facts h.facts hp.1 hc).2.2.2.1]; exact (mem_members.1 hj).2)
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 this
  rw [message, e]; rfl
/-- The reply of the coordinator, from the vectors of the senders. -/
theorem reply_mem : let r := (step v.P p).round.val; let m := (List.range (members (preparers v.P)).card).map (log r)
    let sent := (listed (step v.P p).senders.val).map (message log v.P p c)
    (p, Desk.shownAt v.P m r p) ∈ if c.load.Packed then openedOf v.P c.load sent else
      [(p, encode (deg v.P) (step v.P p).ring (sent.foldl Vec.add (.zero (step v.P p).ring (step v.P p).count.val)))] := by
  intro r m sent
  obtain ⟨r1, r2⟩ := round_facts h.facts hp.1
  obtain ⟨e, hi, kind⟩ := carrier_kinds h.facts hp.1 hc
  obtain ⟨-, -, er, es, -⟩ := carrier_facts h.facts hp.1 hc
  have el : (loads v.P r)[c.i]! = c.load := by rw [Carrier.load, e]
  rw [e] at hi
  have pts : InPoints v.P c.load ↔ c.load.Packed := ⟨fun k => k.elim id fun k => by
    rcases kind with ⟨s, _, _, B, -⟩ | ⟨-, b, -⟩
    · exact ⟨s, B.carry⟩
    · rcases k with ⟨q, k⟩ | ⟨-, k, -⟩
      · cases b.symm.trans k
      · exact absurd (h.rules.plan.2.1.symm.trans k) (by simp), .inl⟩
  have sole : ¬ c.load.Packed → Desk.sole v.P c.load = p := fun k => by
    rcases kind with ⟨s, _, _, B, -⟩ | ⟨S, -⟩
    · exact (k ⟨s, B.carry⟩).elim
    · rw [Desk.sole, S.places]; rfl
  have key : p ∈ SeedEngineFirm.Proof.Desk.keys v.P (loads v.P r)[c.i]! := by
    rw [el, SeedEngineFirm.Proof.Desk.keys]
    rcases kind with ⟨s, _, _, B, m⟩ | ⟨S, -⟩
    · rw [Load.places, B.carry]; exact List.mem_map_of_mem m
    · rw [S.places]; exact .head _
  have parts : (Desk.sendersAt v.P r c.i).filterMap (Desk.partAt v.P m r c.i) = sent := by
    rw [show sent = _ from congrArg (List.map _) (es ▸ el ▸ Desk.senders_listed h.firm.carried r1 r2 hi).symm, List.map_map, ← List.filterMap_eq_map']
    refine List.filterMap_congr fun j hj => ?_
    obtain ⟨a, b⟩ := Desk.mem_sendersAt.1 hj
    have lt : j < (listed (preparers v.P)).length := by rwa [ranks, List.mem_range, h.firm.targets] at a
    have eh : holder v.P j = (listed (preparers v.P))[j] := by rw [holder, h.firm.targets, getElem!_pos (listed (preparers v.P)) j lt]
    rw [el, es] at b
    rw [Function.comp, ← message_eq h hp hc (mem_members.2 ⟨(mem_listed.1 (eh ▸ List.getElem_mem lt)).1, b⟩), Desk.partAt, vectorOf]
    simp only [el, pts, piece, e, eh, rank_of_listed v.P lt, getElem!_pos m j (by simpa [m, ← listed_length] using lt), m, List.getElem_map,
      List.getElem_range]
    split
    · rfl
    · rw [sole ‹_›, er]
  have := Desk.shown_mem (m := m) (r := r) h.firm.carried r1 r2 hi key
  simp only [Desk.repliesAt, el, pts, parts] at this
  split
  · rwa [if_pos ‹_›] at this
  · rwa [if_neg ‹_›, sole ‹_›, er] at this
theorem reply_eq {y} (t : Wide.Told (deg v.P) (step v.P p).ring (step v.P p).count.val y) (e : Desk.shownAt v.P ((List.range (members (preparers v.P)).card).map
    (log (step v.P p).round.val)) (step v.P p).round.val p = encode (deg v.P) (step v.P p).ring y) : Check.shownAt v.P v.x p = y := by
  have st := (h.framed.steps p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨u, eu⟩ : ∃ u, (step v.P p).public = some u := by
    rcases hp.2.2 with k | k | k <;> simp only [k] at st
    exacts [let ⟨_, _, u, _, _, e, _⟩ := st.1; ⟨u, e⟩, Option.isSome_iff_exists.1 st.1.2.2, Option.isSome_iff_exists.1 st.2.2.2.2]
  rw [Check.shownAt, eu]
  exact h.replied p hp.1 u eu y (e ▸ t.reads h.framed.degree)
variable (E : Tame C v.P) (cls : classOf (step v.P p).ring = C.cls)
include cls
theorem desk_plain (pk : (step v.P p).packed = none) : let s := step v.P p; let y := C.lane s.ring (Check.shownAt v.P v.x p) i
    C.shift s.ring * y = C.shift s.ring * ∑ j ∈ members s.senders.val, C.lane s.ring (message log v.P p c j) i ∧
    (¬ IsWhole s.ring → (∀ j ∈ members s.senders.val, C.lane s.ring (message log v.P p c j) i ∈ E.J) ∧ y ∈ E.J ∧
      ∃ a : ℕ, C.shift s.ring * y = C.shift s.ring * a) := by
  intro s y
  have np : ¬ c.load.Packed := by simp [(carrier_facts h.facts hp.1 hc).2.2.2.2.2.1, pk]
  have hm := h.framed.degree
  have ok := (h.framed.sized hp.1).ring
  have fr := h.facts.rings p hp.1
  have told (j) (hj : j ∈ members s.senders.val) : Wide.Told (deg v.P) s.ring s.count.val (message log v.P p c j) :=
    .of_decode ok ((if_neg np).symm.trans (message_eq h hp hc hj))
  refine seen h.laws h.firm fr cls fun S _ V F => ?_
  obtain ⟨t, g⟩ := fold_told V hm ((listed s.senders.val).map (message log v.P p c)) _ (.zero ok) fun x m => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact told j (mem_iff.1 hj)
  have m := reply_mem h hp hc
  simp only [if_neg np, List.mem_singleton, Prod.mk.injEq, true_and] at m
  have a := told_in V F hm t hp.2.1
  have eq := reply_eq h hp hc t m
  rw [← eq] at a t g
  have b := pair_total V.G (s := members s.senders.val) fun j hj => told_in V F hm (told j hj) hp.2.1
  rw [g, (Lane.at_zero (A := V.A)).get, ite_self, zero_add, List.map_map, Wide.sum_listed] at a
  refine ⟨same V E (h.ring fr cls) h.alg a b, fun w => ⟨fun j hj => (E.small _).1 (V.small w (told_in V F hm (told j hj) hp.2.1)),
    (E.small _).1 (V.small w a), ?_⟩⟩
  obtain ⟨x, e⟩ := (F w).number t i
  exact ⟨x, same V E (h.ring fr cls) h.alg (told_in V F hm t hp.2.1) (e ▸ natCast_mem V.G x)⟩
theorem desk_packed {u} (pk : (step v.P p).packed = some u) : let s := step v.P p; let y := C.lane s.ring (Check.shownAt v.P v.x p) i
    let e := (c.first + i) % c.load.count; let b := (c.first + i) / c.load.count
    C.narrow s.ring ∧ b < eachOf v.P s.ring ∧ (∀ j ∈ members (preparers v.P), C.lane s.ring (message log v.P p c j) e ∈ E.J) ∧ y ∈ E.J ∧
    C.shift s.ring * y = Tame.part C s.ring b (∑ j ∈ members (preparers v.P),
      C.weight v.P.terms (preparers v.P) j u.val * C.lane s.ring (message log v.P p c j) e) := by
  intro s y e b
  obtain ⟨el, mem, er, es, pos, pack, -⟩ := carrier_facts h.facts hp.1 hc
  have pd : c.load.Packed := by simp [pack, pk]
  obtain ⟨r1, r2⟩ := round_facts h.facts hp.1
  have hm := h.framed.degree
  have fr := h.facts.rings p hp.1
  obtain ⟨S, most, k, B, mk⟩ := (carrier_kinds h.facts hp.1 hc).2.2.resolve_right fun a => a.1.unpacked pd
  obtain ⟨-, -, slot, -, -, room⟩ := B.places _ mk
  obtain rfl : u.val = k := by simpa [pk] using slot
  have w : ¬ IsWhole s.ring := by
    rw [show s.ring = _ from er.symm]
    rcases B.ring with (c | c | c) | ⟨_, c, -⟩ <;> rw [c] <;> exact id
  have nr := (h.alg.classes _ fr cls).2 w
  have all : s.senders.val = preparers v.P := es.symm.trans B.senders
  have hb : b < eachOf v.P s.ring := by
    have := (B.room (degree_pos hm)).2
    have := hp.2.1
    rw [Nat.div_lt_iff_lt_mul pos, eachOf, show s.ring = _ from er.symm]
    dsimp only at room
    split <;> rename_i c <;> simp only [c, if_true, if_false] at * <;> omega
  refine seen h.laws h.firm fr cls fun _ _ V F => ?_
  have F := F w
  have taken (j) (hj : j ∈ members (preparers v.P)) := F.taken c.load _ _ er ((if_pos pd).symm.trans (message_eq h hp hc (all ▸ hj)))
  have pt (j) (hj : j ∈ members (preparers v.P)) := lane_in V (taken j hj).1 (fun i _ => (taken j hj).2 i) (Nat.mod_lt (c.first + i) pos)
  have m := reply_mem h hp hc
  simp only [if_pos pd, openedOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq, Load.places, B.carry] at m
  obtain ⟨_, -, a, ⟨ha, rfl⟩, ea, m⟩ := m
  obtain rfl : a = (p, u.val, c.first) := List.inj_on_of_nodup_map (bundle_nodup h.firm r1 r2 (el ▸ mem) B.carry) ha mk ea
  have np : ¬ c.load.Plain := fun ⟨_, c⟩ => nomatch B.carry.symm.trans c
  simp only [if_neg np, B.senders, er, show (step v.P p).senders.val = _ from all] at m
  rw [Honest.Round.combine_listed h.valid (Honest.Pair.placed h.firm hp.1) fun j => weightsAt v.P.terms (preparers v.P) j u.val] at m
  have t := F.told c.load.count c.first s.count.val (combine s.ring c.load.count (members (preparers v.P))
    (fun j => weightsAt v.P.terms (preparers v.P) j u.val) (message log v.P p c))
  have sum := pair_total V.G (s := members (preparers v.P)) fun j hj =>
    mul_mem (V.weight _ j u.val h.all_lt (lt_of_member h.all_lt hj)).1 (pt j hj)
  have get := (show V.A.At _ _ _ from V.A.combine c.load.count (members (preparers v.P)) (fun j => weightsAt v.P.terms (preparers v.P) j u.val)
    (message log v.P p c)).get e
  rw [if_pos (Nat.mod_lt _ pos)] at get
  have lane := F.lane c.load.count c.first s.count.val _ i hp.2.1 _ hb pos (get ▸ sum)
  have a := told_in V (fun _ => F) hm t hp.2.1
  rw [lane, ← reply_eq h hp hc t m.symm] at a
  exact ⟨nr, hb, fun j hj => (E.small _).1 (V.small w (pt j hj)), (E.small _).1 (V.small w a), same V E (.inr nr) h.alg a (natCast_mem V.G _)⟩
omit hc in
/-- A lane of a reply is a number. -/
theorem reply_number (w : ¬ IsWhole (step v.P p).ring) : let y := C.lane (step v.P p).ring (Check.shownAt v.P v.x p) i
    y ∈ E.J ∧ ∃ a : ℕ, C.shift (step v.P p).ring * y = C.shift (step v.P p).ring * a := by
  obtain ⟨c, hc⟩ := carrier_there h.facts hp
  cases pk : (step v.P p).packed with
  | none => exact ((desk_plain h hp hc E cls pk).2 w).2
  | some u => exact let ⟨_, _, _, a, b⟩ := desk_packed h hp hc E cls pk; ⟨a, _, b⟩

end Refine.SeedEngineFirm.Dispute.Ends
