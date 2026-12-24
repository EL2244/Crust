import Refine.GlazeLasting.Proof.Pool.Toss
import Refine.GlazeLasting.Proof.Pool.List
/-! # The rounds after Upload -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open Glaze (Runs.step Runs.bind Runs.map Runs.some)

def Went (ρ : Run) (l : Loaded) (x : core.result.Result pool.Next error.Abort × pool.Run) (z : Except error.Abort (Next × Run)) : Prop :=
  Alike (fun n v => NextIs n v.1 ∧ RunIs x.2 v.2 ∧ ρ.Then l (v.1, v.2, l)) x.1 z
def Sits (ρ : Run) (σ : Sess) : Prop := σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load
theorem Sits.then {ρ σ σ' n} (h : Sits ρ σ) (t : σ.Then n σ') : Sits ρ σ' := by
  obtain ⟨a, b, c, -⟩ := t
  rw [Sits, a, b, c]; exact h
theorem Sits.size {ρ σ} (h : Sits ρ σ) : σ.size = ρ.ask.set.length := by rw [Sess.size, h.2.1]
theorem Sits.on {ρ σ l} (h : Sits ρ σ) (e : ρ.session = some σ) (on : ρ.On l) : σ.On l := fun _ => by
  rw [on.2 (by simp [e]), Pairs.party, h.2.1, h.2.2.1]; rfl
theorem cast_true : UScalar.cast_fromBool .Usize true = 1#usize := UScalar.eq_of_val_eq (by simp)
theorem cast_false : UScalar.cast_fromBool .Usize false = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem one_val {T} (a : T) : (alloc.slice.Slice.into_vec (Array.make 1#usize [a]).to_slice).val = [a] := MoulinUnaided.Wire.listed_val _ _
variable [Ext] (w : Words64) [Requests] {r : pool.Run} {ρ : Run} {L l}
omit w in
theorem get_session (h : RunIs r ρ) (late : 1 ≤ ρ.round) : ∃ s σ, r.session = some s ∧ ρ.session = some σ ∧ SessionIs s σ ∧ Sits ρ σ := by
  obtain ⟨-, -, -, σ, e, k⟩ := h.2.upload late
  have := h.1.session
  rw [e] at this
  generalize r.session = o at this
  cases this with | some p => exact ⟨_, _, rfl, e, p, k⟩
omit w in
theorem went_err {e s} {f : Result (core.result.Result pool.Next error.Abort)} (hf : f = ok (.Err e)) :
    (do let x ← f; ok (x, s)) ⦃ x => Went ρ l x (.error e) ⦄ := by
  rw [hf, bind_tc_ok]; exact spec.ret rfl
include w
theorem sends_went {ρ'} (h : Reads r ρ') (s : Seat ρ') (few : ρ'.round < 2 ^ 20) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {data} (hd : owned d.val = data)
    (sized : List.Forall₂ (Sized ρ'.ch) (ρ'.ask.fields (ρ'.round + 1)) data) (fine : (ρ'.send data).2.Fine) (keeps : ρ.Keeps (ρ'.send data).2)
    (on : ρ'.On l) : r.send d ⦃ x => Went ρ l x (.ok (ρ'.sends data)) ⦄ :=
  spec_mono (send_spec w h s few hd sized) fun _ ⟨_, e, hm, hr⟩ => by
    rw [Went, e]; exact ⟨hm, ⟨hr, fine⟩, keeps, on, nofun, rfl⟩
omit w in
theorem opening_spec (h : Reads r ρ) (lr : ρ.rnds.length = 2) (n : U8) (hn : n.val = 1 ∨ n.val = 2) (o : Option Usize) {x ρ'}
    (ho : o = none ∧ x = [] ∧ ρ' = ρ ∨ o = some 0#usize ∧ x = ρ.secrets.1 ∧ ρ' = { ρ with secrets := (zeros 32, ρ.secrets.2) } ∨
      o = some 1#usize ∧ x = ρ.secrets.2 ∧ ρ' = { ρ with secrets := (ρ.secrets.1, zeros 32) }) {Q}
    (go : ∀ r' (d : alloc.vec.Vec (alloc.vec.Vec U8)), Reads r' ρ' → owned d.val = [ρ.rnds[n.val - 1]! ++ x] →
      (ρ.rnds[n.val - 1]! ++ x).length = 64 + (if o = none then 0 else 32) → r'.send d ⦃ Q ⦄) : r.opening n o ⦃ Q ⦄ := by
  have big := usize_big
  have lt : n.val - 1 < ρ.rnds.length := by omega
  have l64 : ρ.rnds[n.val - 1]!.length = 64 := h.tosses.2.2.2.1 _ (by rw [getElem!_pos ρ.rnds _ lt]; exact List.getElem_mem _)
  obtain ⟨a, b, es⟩ : ∃ a b, r.listed.secrets.val = [a, b] := List.length_eq_two.1 (by simp)
  have sec := h.secrets
  simp only [es, strs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at sec
  unfold pool.Run.opening
  refine spec_bind (MoulinUnaided.Wire.tosses_opening h.tosses (i := n) (by omega)) fun y hy => ?_
  have hy : bytes y.val = ρ.rnds[n.val - 1]! := by rw [hy]; simp [lt]
  have ly : y.val.length = 64 := by rw [← bytes_length, hy, l64]
  rcases ho with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [plumb, LawfulMonad.bind_assoc]
  · exact go _ _ h (by simp [one_val, owned, hy]) (by rw [List.append_nil, l64]; rfl)
  all_goals
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    refine spec_bind (Array.index_mut_usize_spec _ _ (by simp)) ?_
    rintro ⟨s', back⟩ ⟨-, hb⟩
    simp only [plumb, LawfulMonad.bind_assoc]
    rw [Glaze.array_zeroize _ 0#u8 fun _ => rfl]
    simp only [plumb]
    refine go _ _ { h with secrets := ?_ } ?_ ?_
  · simp [hb, es, strs, sec.2]; rfl
  · simp [one_val, owned, hv, hy, hs, es, sec.1]
  · rw [List.length_append, l64, ← sec.1]; simp
  · simp [hb, es, strs, sec.1]; rfl
  · simp [one_val, owned, hv, hy, hs, es, sec.2]
  · rw [List.length_append, l64, ← sec.2]; simp

variable {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l) (on : ρ.On l) (dg : Std.Array U8 64#usize) {Y y}
  (heard : Heard ρ.ch (ρ.ask.fields ρ.round) Y y) (open' : ρ.record = none)
include h hl on heard open'
theorem uploaded_runs (e : ρ.round = 1) : Runs (r.uploaded L dg Y) (ρ.uploaded S l (bytes dg.val) y).run (Went ρ l) := by
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  have hj : ρ.ch.place < ρ.ask.set.length := seat.at' ▸ seat.place
  rw [e] at heard
  have l0 := heard_length seat.parties hj heard (i := 0) rfl trivial
  have l1 := heard_length seat.parties hj heard (i := 1) rfl trivial
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  unfold pool.Run.uploaded Run.uploaded
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.uploaded dg 2#usize hs hl (sits.on eσ on) (by
    rw [sits.size, sits.1]; exact heard_came seat.parties hj heard (List.prefix_refl _))) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, s'⟩ ⟨_, σ'⟩ ⟨ha, -⟩
  obtain ⟨_, rfl, -, hs', th⟩ := alike_ok ha
  dsimp only at hs' th
  simp only [plumb, branch_ok, to_vec_eq]
  refine go_pure (spec_bind (MoulinUnaided.Wire.common_spec (wide w) heard.1 (i := 0#usize) (by rw [heard.2.2]; simp [Ask.fields])) fun c0 h0 => ?_)
  have c1 := MoulinUnaided.Wire.common_spec (wide w) heard.1 (i := 1#usize) (by rw [heard.2.2]; simp [Ask.fields])
  have lv := f.leaves; have ts := f.toss
  have fine (roots list secrets data) (ll : (if ρ.ask.tossed then roots else list).length = ρ.size * ρ.ask.entry) :
      (Run.send { ρ with session := some σ', pieces := y.common.getD 0 [], roots, list, secrets } data).2.Fine :=
    ⟨f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => f.ch.2.2.2 (by omega)⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, f.blocks, nofun,
      fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, by revert lv; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp,
      fun _ => ⟨by simp only [Run.send, l0]; simp [len, Run.size, mul_comm], ll⟩, fun z => by simp [Run.send, e] at z,
      by revert ts; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩
  have keeps (roots list secrets data) : ρ.Keeps (Run.send { ρ with session := some σ', pieces := y.common.getD 0 [], roots, list, secrets } data).2 :=
    ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun t => by have := f.late t; split at this <;> omega⟩
  have sized {x : Bytes} (lx : x.length = 64 + 32) : List.Forall₂ (Sized ρ.ch) (ρ.ask.fields (ρ.round + 1)) [x] := by
    rw [e]; exact .cons (sized_plain (.inl trivial) (by simpa using lx)) .nil
  have l1' : (y.common.getD 1 []).length = ρ.size * ρ.ask.entry := by simpa [Run.size] using l1
  rw [h.1.request.tossed]
  split <;> rename_i t <;> simp only [LawfulMonad.bind_assoc, plumb, cast_true, cast_false] <;> refine spec_bind c1 fun c1 h1 => ?_
  · refine opening_spec (ρ := { ρ with session := some σ', pieces := y.common.getD 0 [], roots := y.common.getD 1 [] })
      ?_ u1 1#u8 (.inl rfl) _ (.inr (.inr ⟨rfl, rfl, rfl⟩)) fun r' d hr hd ld => ?_
    · exact { h.1 with request := { h.1.request with tossed := t.symm }, session := .some hs', pieces := h0, heard := ⟨h.1.heard.1, h1, h.1.heard.2.2⟩ }
    exact sends_went w hr ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) hd (sized ld) (fine _ _ _ _ (by simpa [t] using l1')) (keeps _ _ _ _)
      ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
  · refine opening_spec (ρ := { ρ with session := some σ', pieces := y.common.getD 0 [], list := y.common.getD 1 [] })
      ?_ u1 1#u8 (.inl rfl) _ (.inr (.inl ⟨rfl, rfl, rfl⟩)) fun r' d hr hd ld => ?_
    · exact { h.1 with request := { h.1.request with tossed := by simpa using t }, session := .some hs', pieces := h0, heard := ⟨h1, h.1.heard.2⟩ }
    exact sends_went w hr ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) hd (sized ld) (fine _ _ _ _ (by simpa [t] using l1')) (keeps _ _ _ _)
      ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
omit hl in
theorem projected_runs (e : ρ.round = 3) : Runs (r.projected Y) (ρ.projected S y).run (Went ρ l) := by
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  have hj : ρ.ch.place < ρ.ask.set.length := seat.at' ▸ seat.place
  rw [e] at heard
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have cast : (UScalar.cast_fromBool .Usize r.request.tossed).val = ρ.ask.tossed.toNat := by rw [h.1.request.tossed]; cases ρ.ask.tossed <;> simp
  unfold pool.Run.projected Run.projected
  simp only [es, eσ, due, Option.elim, lift_ok, plumb, ← cast]
  refine go_bind (Session.Laws.projected _ hs (by
    rw [sits.size, sits.1, cast]; refine heard_came seat.parties hj heard ?_
    simp only [Ask.fields]; cases ρ.ask.tossed <;> exact List.prefix_refl _)) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, s'⟩ ⟨_, σ'⟩ ⟨ha, -⟩
  obtain ⟨_, rfl, -, hs', th⟩ := alike_ok ha
  dsimp only at hs' th
  simp only [plumb, branch_ok, to_vec_eq]
  have lv := f.leaves; have ts := f.toss; have hd := f.heard (by omega)
  have fine (list secrets data) (ll : list.length = ρ.size * ρ.ask.entry) (same : ¬ ρ.ask.tossed → list = ρ.list) :
      (Run.send { ρ with session := some σ', list, secrets } data).2.Fine :=
    ⟨f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => f.ch.2.2.2 (by omega)⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, f.blocks, nofun,
      fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, by revert lv; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp,
      fun _ => ⟨hd.1, by have := hd.2; show (if ρ.ask.tossed then ρ.roots else list).length = ρ.size * ρ.ask.entry; split <;> simp_all⟩, fun _ => ll,
      by revert ts; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩
  have on' : l.load = ρ.load ∧ (some σ' ≠ none → l.store.party = ρ.party) := ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
  refine go_pure ?_
  rw [h.1.request.tossed]
  split <;> rename_i t <;> simp only [LawfulMonad.bind_assoc, plumb, if_true, Bool.false_eq_true, if_false]
  · have l0 := heard_length seat.parties hj heard (i := 0) (r := .listed) (entry := [.bytes ρ.ask.entry]) (by simp [Ask.fields, t]) trivial
    refine spec_bind (MoulinUnaided.Wire.common_spec (wide w) heard.1 (i := 0#usize) (by rw [heard.2.2]; simp [Ask.fields, t])) fun c0 h0 => ?_
    refine opening_spec (ρ := { ρ with session := some σ', list := y.common.getD 0 [] }) ?_ u1 2#u8 (.inr rfl) _
      (.inr (.inl ⟨rfl, rfl, rfl⟩)) fun r' d hr hd ld => ?_
    · exact { h.1 with request := { h.1.request with tossed := t.symm }, session := .some hs', heard := ⟨h0, h.1.heard.2⟩ }
    refine sends_went w hr ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) hd ?_ (fine _ _ _ (by simpa [Run.size] using l0) fun n => absurd t n)
      ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun z => by have := f.late z; simp [t, e] at this⟩ on'
    simp only [e, Ask.fields, t, if_true]
    exact .cons (sized_plain (.inl trivial) (by simpa using ld)) .nil
  · refine opening_spec (ρ := { ρ with session := some σ' }) ?_ u1 2#u8 (.inr rfl) _ (.inl ⟨rfl, rfl, rfl⟩) fun r' d hr hd' ld => ?_
    · exact { h.1 with request := { h.1.request with tossed := by simpa using t }, session := .some hs' }
    rw [List.append_nil] at hd' ld
    refine sends_went w hr ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) hd' ?_ (fine _ _ _ (by simpa [t] using hd.2) fun _ => rfl)
      ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun _ => rfl⟩ on'
    simp only [e, Ask.fields, t, Bool.false_eq_true, if_false]
    exact .cons (sized_plain (.inl trivial) (by simpa using ld)) .nil
end Refine.GlazeLasting.Pool
