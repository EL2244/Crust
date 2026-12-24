import Refine.GlazeLasting.Main
import Refine.GlazeLasting.Proof.Pool
import Refine.GlazeLasting.Witness.Session
import Refine.GlazeLasting.Witness.Coin
/-! # The reading of a pool is met at each round -/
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
open Session (many many_val)
open Coin (small small_fits)

section
variable [Arith.Laws] [Q : Quad.Laws] [Code.Laws]
theorem session_at (p : session.Plan) (fits : (planOf p).Fits) (k : U8) :
    ∃ s σ, SessionIs s σ ∧ σ.plan = planOf p ∧ σ.pairs.set = [0, 1] ∧ σ.pairs.place = 0 ∧ σ.load = 0 ∧ σ.stage = k.val := by
  have zs (n h) : AreZ (many zq.Zq.ZERO n h).val (.replicate n 0) := by rw [many_val]; exact .replicate isZ_zero n
  obtain ⟨l5, lg, r58, -, p187, -⟩ := fits.small
  obtain ⟨n0, ⟨m', em⟩, n14, g64, -⟩ := id fits
  obtain ⟨m, -, hm⟩ := spec_imp_exists (Usize.div_spec p.opened.len (y := 256#usize) (by simp))
  have hm : 256 * m.val = (planOf p).n := by rw [hm]; simp only [Plan.n, planOf] at em ⊢; simp; omega
  obtain ⟨u, -, hu⟩ := spec_imp_exists (Code.Laws.encode (many zq.Zq.ZERO (12 * (planOf p).places) (by omega)).slice _ (zs ..) (by simp; omega))
  generalize hU : Code.encode (List.replicate _ 0) = U at hu
  have lU : U.length = (planOf p).places := by rw [← hU, Code.encode_length, List.length_replicate]; omega
  have hV : IsVectors ⟨m, 32#usize, many zq.four.Four.ZERO (64 * m.val * 32) (by omega)⟩ 32 (.replicate m.val []) :=
    ⟨by simp, rfl, by simp; omega, by omega, by simp, fun a ha j hj b hb => by
      rw [List.length_replicate] at hj ⊢
      have : a * m.val + j + 1 ≤ 64 * m.val := by nlinarith
      rw [many_val, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      exact (Q.zero.mono (by norm_num)).congr fun l _ => by simp [entry, hj]; rfl⟩
  let z64 := Array.repeat 64#usize 0#u8
  let late (n a : ℕ) := if k.val ≤ a then 0 else n
  have few (n a) (h : n ≤ 2 ^ 20) : late n a ≤ 2 ^ 20 := by simp only [late]; split <;> omega
  have pads : 2 * (planOf p).pads ≤ 2 ^ 20 := by unfold Plan.pads; rw [mul_assoc]; omega
  obtain ⟨n, en⟩ : ∃ n, (planOf p).n = n := ⟨_, rfl⟩
  have n14 : n ≤ 16384 := en ▸ n14
  refine ⟨⟨⟨.from [0#usize, 1#usize] (by simp; scalar_tac), 0#usize, ⟨many (Array.repeat 32#usize 0#u8) 2⟩⟩, p, z64, ⟨0⟩, z64, z64, k, none, _,
      many zq.Zq.ZERO 2, many zq.Zq.ZERO n (by omega), many zq.Zq.ZERO n (by omega), many zq.Zq.ZERO (late n 1) (few _ _ (by omega)), many 0#i64 n (by omega),
      many 0#u64 n (by omega), many 0#u64 n (by omega), many moulin_mpc.ring.int192.I192.ZERO 48, many 0#i128 (late 48 2) (few _ _ (by omega)), none, none,
      many zq.Zq.ZERO ((planOf p).lanes * (planOf p).groups) (by omega), many zq.Zq.ZERO _ pads, many ⟨u, u⟩ 1, many ⟨u⟩ (late 1 1) (few _ _ (by omega)),
      Array.repeat 2#usize 0#u64, 0#u64⟩,
    { pairs := _, plan := planOf p, store := _, sid := _, tossed := _, load := 0, stage := k.val, spent := 0, draws := none, a := _, weights := _, keyed := _, rest := _
      ct := _, masks := _, pads := _, phase := .replicate n 0, y := .replicate 48 0, z := .replicate (late 48 2) 0, slots := .replicate n 0
      squares := .replicate n 0, matrix := none, early := none, fresh := [⟨U, U⟩], keys := .replicate (late 1 1) U, off := false, failed := false },
    ⟨⟨rfl, by simp [-List.reduceReplicate, nats, Glaze.strs]⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, .none, hV, 
      ⟨zs 2 (by omega), zs n (by omega), zs n (by omega), zs _ (few n 1 (by omega)), zs ((planOf p).lanes * (planOf p).groups) (by omega), zs _ pads⟩,
      ⟨by simp, by simp [-List.reduceReplicate, MoulinUnaided.Ring.big_zero], by simp⟩, ⟨by simp [Holding, nats], by simp [Holding, nats]⟩, .none, .none,
      by simpa using ⟨hu, hu⟩, ?_, by simp [-List.reduceReplicate], ?_⟩, rfl, by simp [nats], rfl, rfl, rfl⟩
  · rw [many_val]; simp only [late]; split
    · exact .nil
    · exact .cons hu .nil
  · refine ⟨fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun, ?_, ?_⟩ <;> simp [-List.reduceReplicate, Sess.size, nats, lU, late, en, hm.trans en] <;>
      first | omega | (split <;> simp_all)

variable [Ext] (w : Words64) [Layout.Laws] [Program.Laws] [Requests]
include w
omit [Arith.Laws] Q [Code.Laws] in
theorem program_at (j : ℕ) (hj : j ≤ small.rounds + 1) : ∃ q p, ProgramIs q p ∧ p.L = small ∧ p.round = j := by
  induction j with
  | zero =>
    obtain ⟨⟨l, -, hl, -⟩, -⟩ := Coin.met w
    have hz : Holding (many 0#u64 16384).deref.val (List.replicate 16384 (0 : F)) := by simp [-List.reduceReplicate, Holding, nats]
    have ho : Holding (many 1#u64 200).val (List.replicate 200 (1 : F)) := by simp [-List.reduceReplicate, Holding, nats, ZMod.val_one]
    have u : small.used ≤ (List.replicate 16384 (0 : F)).length := by rw [List.length_replicate]; exact small_fits.used_le
    obtain ⟨r, -, h⟩ := spec_imp_exists (Program.Laws.start 5#u64 true hl (by decide) hz hz u u ho)
    have e : ∃ p, Program.start small (5#u64).val (List.replicate 16384 0) (List.replicate 16384 0) true (List.replicate 200 1) = .ok p := by
      unfold Program.start need
      rw [if_pos (by rw [List.length_replicate]; rfl), if_pos fun x hx => List.eq_of_mem_replicate hx ▸ ⟨one_ne_zero, IsSquare.one⟩]
      exact ⟨_, rfl⟩
    obtain ⟨p, e⟩ := e
    obtain ⟨q, -, hq⟩ := alike_ok (e ▸ h)
    exact ⟨q, p, hq, (Program.start_round e).2.1, (Program.start_round e).1⟩
  | succ j ih =>
    obtain ⟨q, p, hp, e, er⟩ := ih (by omega)
    have few := small_fits.openings_le j
    obtain ⟨q', -, h'⟩ := spec_imp_exists (Program.Laws.take (sums := (many 0#u64 (small.openings j) few).deref) (x := .replicate (small.openings j) 0) hp
      (by rw [e]; omega) (by simp [Holding, nats]) (by rw [e, er]; simp))
    exact ⟨q', _, h', e, congrArg (· + 1) er⟩
theorem some_run (tossed : Bool) (k : Usize) (one : 1 ≤ k.val) (st : U8) (due : Bool) {q} {p : Option Program} {x y} (hp : Option.Rel ProgramIs q p) (hx : Option.Rel (RecordIs · small ·) x y)
    (h1 : due → y = none) (h2 : y ≠ none → 7 ≤ k.val) (h3 : 7 ≤ k.val → y = none → st.val = 8 ∧ ∃ z ∈ p, z.L = small ∧ z.round + 7 = k.val ∧ z.round ≤ z.L.rounds) :
    ∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.round = k.val ∧ (ρ.waiting ≠ none ↔ due) ∧ ρ.record = y ∧ ρ.session.map (·.stage) = some st.val := by
  obtain ⟨⟨l, -, hl, -⟩, -⟩ := Coin.met w
  obtain ⟨pl, -, p1, p2, p3⟩ := spec_imp_exists (Layout.Laws.plan hl (if tossed then 3#usize else 5#usize))
  let z64 := Array.repeat 64#usize 0#u8
  let a : Ask := ⟨[0, 1], small, tossed, 0, bytes z64.val, bytes (Array.repeat 65#usize 0#u8).val, bytes z64.val, params.Form.LATE⟩
  have fits : a.Fits := ⟨by simp [a], by simp [a], by simp [a], by simp [a], small_fits, show 0 < Moulin.P by decide⟩
  have ep : planOf pl = a.plan := by simp only [planOf, Ask.plan, p1, p2, p3, a]; split <;> rfl
  let rq : pool.Request := ⟨.from [0#usize, 1#usize] (by simp; scalar_tac), l, pl, tossed, 0#u64, z64, Array.repeat 65#usize 0#u8, z64, params.Form.LATE⟩
  have hq : RequestIs rq a := ⟨by simp [rq, a, nats], hl, ep, rfl, rfl, rfl, rfl, rfl, rfl, fits⟩
  obtain ⟨s, σ, hs, s1, s2, s3, s4, s5⟩ := session_at pl (ep ▸ fits.plan) st
  obtain ⟨v, -, hv⟩ := spec_imp_exists (Requests.fields k hq)
  have few : (a.fields k.val).length ≤ 2 ^ 20 := hv.few.trans (by norm_num)
  let listed (t : Prop) [Decidable t] := if t then 1 else 0
  have lt (t : Prop) [Decidable t] : listed t ≤ 1 := by simp only [listed]; split <;> omega
  let t := (if tossed then 3 else 1) ≤ k.val
  let none' := alloc.vec.Vec.new U8
  have z (n h) : bytes (many 0#u8 n h).val = zeros n := by simp [bytes, zeros]; exact .inr rfl
  obtain ⟨pc, lpc⟩ : ∃ v, (text v).length = 256 * a.set.length := ⟨many 0#u8 512, by simp [-List.reduceReplicate, text, a]⟩
  obtain ⟨en, len'⟩ : ∃ v, (text v).length = a.set.length * a.entry := ⟨many 0#u8 224, by simp [-List.reduceReplicate, text, a, Ask.entry, small]⟩
  let rnds := many (many 0#u8 64) 2
  let ls : pool.Listed := ⟨many glaze_proof.field.Fp.ZERO 10, many (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) 1, many (Array.repeat 32#usize 0#u8) 1, many none' 1,
    many (many 0#u8 480) (listed t) ((lt _).trans (by norm_num)), en, en, z64,
    many 0#u8 (48 * listed (t ∧ tossed)) (by have := lt (t ∧ tossed); omega), Array.repeat 2#usize (Array.repeat 32#usize 0#u8)⟩
  let toss := if (if tossed then 5 else 3) ≤ k.val then some z64 else none
  refine ⟨⟨rq, ⟨0⟩, 0#usize, ⟨⟨.Batch, .from [1#u8, 2#u8] (by simp; scalar_tac), 0#usize⟩, 0#usize, true, z64, z64, none, many 0#u8 64, 0#u16, none,
      if due then some v else none, many none' _ few⟩, ⟨none', none', none', none', none'⟩, ⟨1#u8, 2#usize, rnds, none', 0#usize, 0#usize⟩,
      ⟨Array.repeat 2#usize z64⟩, none, some s, q, pc, k, ls, toss, x⟩,
    ⟨a, 0, 0, k.val, ⟨a.ps, 0, fun _ => zeros 32, bytes z64.val, bytes z64.val, true, none, 0, some (zeros 64)⟩,
      if due then some ⟨a.fields k.val, .replicate (a.fields k.val).length []⟩ else none, ⟨[], none, fun _ => none⟩, owned rnds.val, (bytes z64.val, bytes z64.val),
      none, some σ, p, text pc, ls.e.val.map fp, ls.mu.val.map fourOf, strs ls.seeds.val, owned ls.caps.val, owned ls.leaves.val, text ls.list,
      text ls.roots, bytes z64.val, text ls.halves, (zeros 32, zeros 32), toss.map (bytes ·.val), y⟩,
    ⟨⟨hq, ⟨rfl, rfl, rfl⟩, ⟨by simp [seeded, MoulinUnaided.Wire.partiesOf, Ask.ps, Ask.indices, a, nats], fits.fine, rfl, rfl, rfl, rfl, rfl, rfl, nofun,
        by simp [seeded, bytes, zeros]; rfl, nofun, fun _ => ⟨by simp [Parties.places, a], by simp [seeded, Parties.places, a], fun j hj => ?_⟩⟩, fun r hr => ?_,
      ⟨nofun, rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, by simp [-List.reduceReplicate, owned, rnds], nofun⟩, rfl, .none, .some hs, hp, rfl, ⟨?_, rfl⟩, ⟨rfl, ?_⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hx, ⟨rfl, by cases due <;> simp⟩, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨by simp [Run.size, a], ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun r hr => ?_, ⟨by simp [strs, a, small, ls], by simp [a, small, ls]⟩, fun e => by dsimp only at e; omega,
      fun _ => ⟨by simp [owned, rnds], by simp [a, small, Layout.coins, ls], by simp [owned, a, small, ls], σ, rfl, s1.trans ep, s2, s3, s4⟩, ?_,
      fun _ => ⟨lpc, (congrArg List.length (ite_self _)).trans len'⟩, fun _ => len',
      by simp only [a, toss]; split_ifs <;> simp_all, fun c e => ⟨fun _ m => by cases m; rw [s5]; exact (h3 c e).1, (h3 c e).2⟩, h2⟩⟩,
    rfl, rfl, by cases due <;> simp, rfl, congrArg some s5⟩
  · obtain rfl : j = 1 := by simpa [Parties.others, Parties.places, a, List.range_succ] using hj
    show zeros 32 = ((bytes (many 0#u8 64).val).drop 32).take 32
    rw [z]; rfl
  · cases due <;> cases hr
    exact ⟨v, rfl, hv, by
      simp only [many_val, owned, List.map_replicate]
      exact List.ext_getElem (by simp) fun _ _ _ => by simp [none'], by simp⟩
  · intro f hf
    rw [many_val] at hf
    rw [List.eq_of_mem_replicate hf]; simp [Canon, glaze_proof.field.Fp.ZERO, Moulin.P]
  · intro f hf g hg
    rw [many_val] at hf
    rw [List.eq_of_mem_replicate hf] at hg
    rw [List.eq_of_mem_replicate (by simpa using hg : g ∈ List.replicate 4 glaze_proof.field.Fp.ZERO)]; simp [Canon, glaze_proof.field.Fp.ZERO, Moulin.P]
  · cases due <;> cases hr
    exact ⟨rfl, h1 rfl⟩
  · show if t then _ else _
    by_cases c : t <;> cases tossed <;> simp [-List.reduceReplicate, c, listed, owned, text, a, small, ls]
theorem each_round (tossed : Bool) (st : U8) : (∀ k : Usize, 1 ≤ k.val → k.val ≤ small.rounds + 7 → (7 ≤ k.val → st.val = 8) →
      ∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.round = k.val ∧ ρ.Due ∧ ρ.session.map (·.stage) = some st.val) ∧
    (∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.Owes ∧ ρ.session.map (·.stage) = some st.val) ∧
    ∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.record ≠ none ∧ ρ.session.map (·.stage) = some st.val := by
  refine ⟨fun k one top late => ?_, ?_, ?_⟩
  · obtain ⟨q, p, hp, e, er⟩ := program_at w (k.val - 7) (by omega)
    obtain ⟨r, ρ, h, a, b, c, -, d⟩ := some_run w tossed k one st true (.some hp) .none (fun _ => rfl) (fun z => absurd rfl z)
      fun c _ => ⟨late c, p, rfl, e, by omega, by rw [e]; omega⟩
    exact ⟨r, ρ, h, a, b, c.2 rfl, d⟩
  · obtain ⟨r, ρ, h, a, b, c, -, d⟩ := some_run w tossed 5#usize (by simp) st false .none .none nofun (fun z => absurd rfl z) fun c => by simp at c
    exact ⟨r, ρ, h, a, ⟨by simpa using c, b⟩, d⟩
  · obtain ⟨q, p, hp, e, -⟩ := program_at w 0 (by omega)
    obtain ⟨r, ρ, h, a, -, -, c, d⟩ := some_run w tossed 7#usize (by simp) st false .none (.some (e ▸ hp.record)) nofun (fun _ => by simp) fun _ => nofun
    exact ⟨r, ρ, h, a, by simp [c], d⟩
end
/-- **In both forms some value is read as a pool at each round after the first**, with a reply due and the session at any stage below round 7,
with Multiply due, and as a ready pool. Sign.met gives round 0. -/
theorem met [Ext] (w : Words64) (tossed : Bool) (st : U8) : (∀ k : Usize, 1 ≤ k.val → k.val ≤ small.rounds + 7 → (7 ≤ k.val → st.val = 8) →
      ∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.round = k.val ∧ ρ.Due ∧ ρ.session.map (·.stage) = some st.val) ∧
    (∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.Owes ∧ ρ.session.map (·.stage) = some st.val) ∧
    ∃ r ρ, RunIs r ρ ∧ ρ.ask.tossed = tossed ∧ ρ.record ≠ none ∧ ρ.session.map (·.stage) = some st.val := by
  obtain ⟨⟨_, _⟩, -⟩ := Main.field; obtain ⟨-, -, -, _, -⟩ := Main.ringed w; obtain ⟨_, _, -⟩ := Main.coined w; obtain ⟨_, -⟩ := Main.pooled w
  exact each_round w tossed st

end Refine.GlazeLasting.Pool
