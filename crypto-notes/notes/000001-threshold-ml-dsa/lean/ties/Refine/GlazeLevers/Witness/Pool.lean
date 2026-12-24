import Refine.GlazeLevers.Proof.Pool.Advance
import Refine.GlazeLevers.Witness.Session
import Refine.GlazeLevers.Witness.Coin
import Refine.GlazeLevers.Main
/-! # The reading of a pool is met at each round -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers

/-- Three blocks of two attempts and one group, on a chain of 13 with the tree and 128 points, in class A or its dash. -/
def cls (d : Bool) : class.Class := if d then .HashedA else .A
def three (d : Bool) : Layout := ⟨2, 3, 1, 13, 7, true, cls d, [11, 12, 1]⟩
variable (d : Bool)
theorem three_fits : (three d).Fits := by
  have p : (three d).pairs ≤ 12 := by
    have := List.length_filter_le (fun i => @decide ((three d).Ends i) (Classical.propDecidable _)) (List.range' 1 ((three d).chain - 1))
    simp only [Layout.pairs, Layout.units, List.length_cons, List.length_map]
    simp only [three, List.length_range'] at this ⊢; omega
  have f : (three d).fours = 1 := by rw [Layout.fours, show (three d).coins = 6 from rfl]; omega
  have s : (three d).samples = 4 := by rw [Layout.samples, f, show (three d).values = 507 by cases d <;> rfl]; rfl
  cases d <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, .inr rfl, by rw [s]; decide, by decide⟩

/-- The text has a layout that fits, and under the laws the code holds it, with a chain of each kind. -/
theorem held [Ext] : Layout.of 2 3 1 13 128 true (cls d) = some (three d) ∧ (Layout.Laws → Chain.Laws →
    ∃ l, layout.Layout.new 2#usize 3#usize 1#usize 13#usize 128#usize true (cls d) = ok (some l) ∧ LayoutIs l (three d) ∧
      ∀ ahead, ∃ x, chain.Chain.new l ahead = ok x ∧ ChainIs x (.start (three d) ahead)) := by
  have e : Layout.of 2 3 1 13 128 true (cls d) = some (three d) := by
    rw [Layout.of, show Nat.log2 128 = 7 by decide, small_real]; exact if_pos ⟨.inl rfl, (three_fits d)⟩
  refine ⟨e, fun K C => ?_⟩
  obtain ⟨r, er, h⟩ := spec_imp_exists (K.new 2#usize 3#usize 1#usize 13#usize 128#usize true (cls d))
  rw [show Layout.of (2#usize).val (3#usize).val (1#usize).val (13#usize).val (128#usize).val true (cls d) = some (three d) from e] at h
  cases h with | some h => exact ⟨_, er, h, fun ahead => spec_imp_exists (C.new h ahead)⟩
end Refine.GlazeLevers.Lay

set_option linter.unusedSectionVars false
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting (error.Abort)
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeLasting.Session (many many_val)
open Lay (three three_fits cls)

section
variable [Arith.Laws] [Quad.Laws] [Ext] (w : Words64) [Layout.Laws] [Chain.Laws] [Program.Laws] [Requests] (d : Bool)
include w
theorem program_at (j : ℕ) (hj : j ≤ (three d).rounds + 1) : ∃ q p, ProgramIs q p ∧ p.L = (three d) ∧ p.round = j := by
  induction j with
  | zero =>
    obtain ⟨l, -, hl, -⟩ := (Lay.held d).2 ‹_› ‹_›
    have hz : Holding (many 0#u64 (2 ^ 20)).deref.val (List.replicate (2 ^ 20) (0 : F)) := by simp [-List.reduceReplicate, Holding, nats]
    have ho : Holding (many 1#u64 40).val (List.replicate 40 (1 : F)) := by simp [-List.reduceReplicate, Holding, nats, ZMod.val_one]
    have u : (three d).Holds (List.replicate (2 ^ 20) (0 : F)) (List.replicate (2 ^ 20) 0) := by
      have := (Lay.values_le (three_fits d)).2.1; have := Lay.products_length (three_fits d)
      unfold Layout.Holds; rw [List.length_replicate]; omega
    obtain ⟨r, -, h⟩ := spec_imp_exists (Program.Laws.start 5#u64 0#usize true hl (by decide) (show 0 < 3 by decide) hz hz u ho)
    obtain ⟨p, e⟩ : ∃ p, Program.start (three d) (5#u64).val (0#usize).val (List.replicate (2 ^ 20) 0) (List.replicate (2 ^ 20) 0) true (List.replicate 40 1) = .ok p := by
      unfold Program.start need
      rw [if_pos (by rw [List.length_replicate]; rfl), if_pos fun x hx => List.eq_of_mem_replicate hx ▸ ⟨one_ne_zero, IsSquare.one⟩]
      exact ⟨_, rfl⟩
    obtain ⟨q, -, hq⟩ := alike_ok (e ▸ h)
    exact ⟨q, p, hq, start_ok e⟩
  | succ j ih =>
    obtain ⟨q, p, hp, e, er⟩ := ih (by omega)
    have few : (three d).openings j ≤ 2 ^ 20 := by
      have : Layout.Good (three d) := e ▸ hp.fits.1
      have := Chain.openings_le this j; simp only [three] at this ⊢; omega
    obtain ⟨q', -, h'⟩ := spec_imp_exists (Program.Laws.take (sums := (many 0#u64 ((three d).openings j) few).deref) (x := .replicate ((three d).openings j) 0) hp
      (by rw [e]; omega) (by simp [Holding, nats]) (by rw [e, er]; simp))
    exact ⟨q', _, h', e, congrArg (· + 1) er⟩
theorem some_run (ahead : Bool) (k : Usize) (one : 1 ≤ k.val) (top : k.val < 2 ^ 32) (st : U8) (due : Bool) {x c} (hx : ChainIs x c) (fit : c.Fits (three d))
    (round : c.round = k.val - (5 - d.toNat) + if c.Empty ∧ ¬ c.Waits then 1 else 0) (first : c.round = 0 → c = .start (three d) ahead)
    (stage : (5 - d.toNat) ≤ k.val → st.val = if c.round = 0 then 7 else 8) (busy : due → ¬ (c.Empty ∧ ¬ c.Waits)) :
    ∃ r ρ, RunIs r ρ ∧ ρ.round = k.val ∧ (ρ.waiting ≠ none ↔ due) ∧ ρ.chain = c ∧ ρ.ask.multiply = (5 - d.toNat) ∧ ρ.session.map (·.stage) = some st.val := by
  obtain ⟨l, -, hl, -⟩ := (Lay.held d).2 ‹_› ‹_›
  obtain ⟨pl, -, hpl⟩ := spec_imp_exists (Layout.Laws.plan hl)
  have all (j) : ∃ y : program.Program × Program, j ≤ (three d).rounds + 1 → ProgramIs y.1 y.2 ∧ y.2.L = (three d) ∧ y.2.round = j := by
    by_cases c : j ≤ (three d).rounds + 1
    · obtain ⟨q, p, h⟩ := program_at w d j c; exact ⟨(q, p), fun _ => h⟩
    · obtain ⟨q, p, -⟩ := program_at w d 0 (by omega); exact ⟨(q, p), fun z => absurd z c⟩
  choose f hf using all
  let P (b : ℕ) := c.steps[b]?.bind fun s => if 0 < s ∧ s < c.ready then some (f (s - 1)) else none
  let R (b : ℕ) := if c.steps[b]? = some c.ready then some (((f 0).1.record, Array.repeat 64#usize 0#u8), ((f 0).2.record, bytes (Array.repeat 64#usize 0#u8).val)) else none
  have hP (b) : Option.Rel ProgramIs ((P b).map (·.1)) ((P b).map (·.2)) := by
    simp only [P]
    cases c.steps[b]? with
    | none => exact .none
    | some s =>
      simp only [Option.bind_some]; split
      · exact .some (hf _ (by have := fit.2.1; omega)).1
      · exact .none
  have hR (b) : Option.Rel (fun x y => RecordIs x.1 (three d) y.1 ∧ bytes x.2.val = y.2) ((R b).map (·.1)) ((R b).map (·.2)) := by
    simp only [R]; split
    · exact .some ⟨(hf 0 (by omega)).2.1 ▸ (hf 0 (by omega)).1.record, rfl⟩
    · exact .none
  let z64 := Array.repeat 64#usize 0#u8
  let nb : glaze_lasting_samples.relation.Numbers := ⟨1#i64, 0#i64, 1#i64, 0#i64, 268435456#i64, 49#i64⟩
  let a : Ask := ⟨[0, 1], three d, GlazeSamples.Score.numbersOf nb, 0, ahead, bytes z64.val, bytes (Array.repeat 65#usize 0#u8).val, bytes z64.val, glaze_lasting_samples.params.Form.SAMPLES⟩
  have fits : a.Fits := ⟨by simp [a], by simp [a], by simp [a], by simp [a], (three_fits d), show 0 < Moulin.P by decide, by simp [a, nb, GlazeSamples.Score.numbersOf, GlazeSamples.Score.Numbers.Taken]⟩
  have ep : planOf pl = a.plan := by simp [planOf, Ask.plan, Layout.plan, hpl, a]
  let rq : pool.Request := ⟨.from [0#usize, 1#usize] (by simp; scalar_tac), l, pl, nb, 0#u64, ahead, z64, Array.repeat 65#usize 0#u8, z64, glaze_lasting_samples.params.Form.SAMPLES⟩
  have hq : RequestIs rq a := ⟨by simp [rq, a, nats], hl, ep, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fits⟩
  obtain ⟨s, σ, hs, s1, s2, s3, s4, s5⟩ := Session.session_at pl (ep ▸ fits.plan) st
  obtain ⟨v, -, hv⟩ := spec_imp_exists (Requests.fields k hq top)
  have few : (a.fields k.val).length ≤ 2 ^ 20 := hv.few.trans (by norm_num)
  have m5 : a.multiply = (5 - d.toNat) := by cases d <;> simp [Ask.multiply, Ask.hashed, a, three, cls, kind]
  obtain ⟨nx, enx⟩ : ∃ x : U16, x.val = (k.val + 1) % 2 ^ 16 := ⟨.ofNatCore _ (Nat.mod_lt (k.val + 1) (by norm_num)), by simp⟩
  let none' := alloc.vec.Vec.new U8
  have z (n h) : bytes (many 0#u8 n h).val = zeros n := by simp [bytes, zeros]; exact .inr rfl
  obtain ⟨pc, lpc⟩ : ∃ v, (text v).length = 128 * a.set.length := ⟨many 0#u8 256, by simp [-List.reduceReplicate, text, a]⟩
  obtain ⟨en, len'⟩ : ∃ v, (text v).length = a.set.length * a.entry := ⟨many 0#u8 416, by simp [-List.reduceReplicate, text, a, Ask.entry, three]⟩
  let rnds := many (many 0#u8 64) 1
  let ls : pool.Listed := ⟨many glaze_proof.field.Fp.ZERO 6, many (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) 3, many (Array.repeat 32#usize 0#u8) 3,
    many (many 0#u8 96) 3, en, Array.repeat 32#usize 0#u8⟩
  let toss := if 3 ≤ k.val then some z64 else none
  refine ⟨⟨rq, ⟨0⟩, 0#usize, ⟨⟨.Batch, .from [1#u8, 2#u8] (by simp; scalar_tac), 0#usize⟩, 0#usize, true, z64, z64, none, many 0#u8 64, nx, none,
      if due then some v else none, many none' _ few⟩, ⟨none', none', none', none', none'⟩, ⟨1#u8, 1#usize, rnds, none', 0#usize, 0#usize⟩,
      ⟨Array.repeat 2#usize z64⟩, none, some s, x, .from [(P 0).map (·.1), (P 1).map (·.1), (P 2).map (·.1)] (by simp; scalar_tac), z64, pc, k, ls, toss,
      .from [(R 0).map (·.1), (R 1).map (·.1), (R 2).map (·.1)] (by simp; scalar_tac), many 0#u64 5⟩,
    ⟨a, 0, 0, k.val, ⟨a.ps, 0, fun _ => zeros 32, bytes z64.val, bytes z64.val, true, none, (k.val + 1) % 2 ^ 16, some (zeros 64)⟩,
      if due then some ⟨a.fields k.val, .replicate (a.fields k.val).length []⟩ else none, ⟨[], none, fun _ => none⟩, owned rnds.val, (bytes z64.val, bytes z64.val),
      none, some σ, c, [(P 0).map (·.2), (P 1).map (·.2), (P 2).map (·.2)], bytes z64.val, text pc, ls.e.val.map fp, ls.mu.val.map fourOf, strs ls.seeds.val, owned ls.leaves.val, text ls.list,
      bytes ls.secret.val, toss.map (bytes ·.val), [(R 0).map (·.2), (R 1).map (·.2), (R 2).map (·.2)], .replicate 5 0⟩,
    ⟨⟨hq, ⟨rfl, rfl, rfl⟩, ⟨by simp [seeded, MoulinUnaided.Wire.partiesOf, Ask.ps, Ask.indices, a, nats], fits.fine, rfl, rfl, rfl, rfl, enx, rfl, nofun,
        by simp [seeded, bytes, zeros]; rfl, nofun, fun _ => ⟨by simp [Parties.places, a], by simp [seeded, Parties.places, a], fun j hj => ?_⟩⟩, fun r hr => ?_,
      ⟨nofun, rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, by simp [-List.reduceReplicate, owned, rnds], nofun⟩, rfl, .none, .some hs, hx, by simpa using ⟨hP 0, hP 1, hP 2⟩, ⟨rfl, rfl⟩, ⟨?_, rfl⟩, ⟨rfl, ?_⟩,
      ⟨rfl, rfl⟩, rfl, rfl, rfl, by simpa using ⟨hR 0, hR 1, hR 2⟩, by simp [Holding, nats], ⟨rfl, by cases due <;> simp⟩, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨by simp [Run.size, a], ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun r hr => ?_, ⟨by simp [strs, a, three, ls], by simp [a, three, ls], rfl, rfl⟩, fun e => by dsimp only at e; omega,
      fun _ => ⟨by simp [owned, rnds], by simp [a, three, Layout.coins, ls], by simp [-List.reduceReplicate, owned, a, three, ls], σ, rfl, s1.trans ep, s2, s3, s4⟩,
      fun _ => ⟨lpc, len'⟩,
      by simp only [toss]; split_ifs <;> simp_all, ⟨fit, round.trans (congrArg₂ (· + ·) (congrArg (k.val - ·) m5.symm) (if_congr Iff.rfl rfl rfl)), first⟩,
      fun t _ m => by cases m; rw [s5]; exact stage (m5 ▸ t), fun y m => ?_, fun b => ?_, fun _ => rfl, rfl⟩⟩,
    rfl, by cases due <;> simp, rfl, m5, congrArg some s5⟩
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
    exact ⟨rfl, busy rfl⟩
  · obtain ⟨e, lt⟩ := Chain.mem_running.1 m
    have two := (fit.running_lt m).1
    have : [(P 0).map (·.2), (P 1).map (·.2), (P 2).map (·.2)][y.1]! = (P y.1).map (·.2) := by
      obtain z | z | z : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 := by simp only [three] at two; omega
      all_goals rw [z]; rfl
    have le : y.2 ≤ (three d).rounds + 1 := by have := fit.2.1; change _ < c.ready at lt; omega
    exact ⟨(f y.2).2, by rw [this]; simp [P, show c.steps[y.1]? = _ from e, show y.2 + 1 < c.ready from lt], (hf _ le).2⟩
  · have two : c.steps.length ≤ 3 := fit.2.2.1
    show [(R 0).map (·.2), (R 1).map (·.2), (R 2).map (·.2)][b]! ≠ none ↔ c.steps[b]? = _
    rcases b with _ | _ | _ | b
    · simp [R]
    · simp [R]
    · simp [R]
    · simp [show c.steps.length ≤ b + 1 + 1 + 1 by omega]; rfl
theorem reached (ahead : Bool) (words : List Bool) (h : ∀ i < words.length, let c := (words.take i).foldl Chain.advance (.start (three d) ahead)
    (words[i]! → c.Waits) ∧ (¬ c.Empty ∨ words[i]!)) : let c := words.foldl Chain.advance (.start (three d) ahead)
    ∃ x, ChainIs x c ∧ c.Fits (three d) ∧ c.round = words.length := by
  obtain ⟨l, -, hl, start⟩ := (Lay.held d).2 ‹_› ‹_›
  induction words using List.reverseRecOn with
  | nil => obtain ⟨x, -, hx⟩ := start ahead; exact ⟨x, hx, Chain.start_fits (show 1 ≤ 3 by decide) _, rfl⟩
  | append_singleton l b ih =>
    obtain ⟨x, hx, fit, e⟩ := ih fun i hi => by simpa [List.take_append_of_le_length hi.le, List.getElem?_append_left hi] using h i (by simp; omega)
    have last := h l.length (by simp)
    have few := fit.small hl.good
    simp only [List.take_left', List.getElem!_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at last
    obtain ⟨y, -, hy⟩ := spec_imp_exists (Chain.Laws.advance hx (by omega) (by omega) b)
    rw [List.foldl_append]
    exact ⟨y, hy, fit.advance last.1 last.2, by simp [Chain.advance, e]⟩
end
/-- On three blocks with one block ahead, five rounds leave two blocks ready, and a word after the empty round opens the third. -/
theorem passes (d : Bool) : let words := [false, false, false, false, false, true, false]
    (∀ i < words.length, let c := (words.take i).foldl Chain.advance (.start (three d) true); (words[i]! → c.Waits) ∧ (¬ c.Empty ∨ words[i]!)) ∧
    (words.foldl Chain.advance (.start (three d) true)).steps = [5, 5, 1] := by
  unfold Chain.Empty Chain.Waits; cases d <;> decide
/-- **Some value is read as a pool at each round after the first**: with a reply due and the session at any stage before Multiply, with Multiply due, and after each
list of words that the tests pass, due or over. Sign.met gives round 0. -/
theorem met [Ext] [Requests] (w : Words64) (d ahead : Bool) : (∀ (k : Usize) (st : U8), 1 ≤ k.val → k.val < (5 - d.toNat) → ∃ r ρ, RunIs r ρ ∧ ρ.round = k.val ∧ ρ.Due ∧
      ρ.session.map (·.stage) = some st.val ∧ ρ.ask.multiply = 5 - d.toNat) ∧ (∃ r ρ, RunIs r ρ ∧ ρ.Owes ∧ ρ.ask.multiply = 5 - d.toNat) ∧
    (∀ words : List Bool, (∀ i < words.length, let c := (words.take i).foldl Chain.advance (.start (three d) ahead); (words[i]! → c.Waits) ∧ (¬ c.Empty ∨ words[i]!)) →
      ∃ r ρ, RunIs r ρ ∧ ρ.chain = words.foldl Chain.advance (.start (three d) ahead) ∧ (ρ.Due ∨ ρ.Over) ∧ ρ.ask.multiply = 5 - d.toNat) := by
  obtain ⟨⟨_, _⟩, -⟩ := GlazeLasting.Main.field; have := Main.laid.1 w; have := Main.chained.1 w; obtain ⟨_, -⟩ := Main.coined.1 w
  have busy : ¬ ((Chain.start (three d) ahead).Empty ∧ ¬ (Chain.start (three d) ahead).Waits) := fun z => Chain.start_busy (show 1 ≤ 3 by decide) _ z.1
  have one := Bool.toNat_le d
  obtain ⟨x, hx, fit, -⟩ := reached w d ahead [] nofun
  rw [List.foldl_nil] at hx fit
  refine ⟨fun k st pos few => ?_, ?_, fun words h => ?_⟩
  · obtain ⟨r, ρ, h, a, b, -, m5, c⟩ := some_run w d ahead k pos (by omega) st true hx fit (by rw [if_neg busy]; show 0 = _; omega) (fun _ => rfl) (by omega) fun _ => busy
    exact ⟨r, ρ, h, a, b.2 rfl, c, m5⟩
  · obtain ⟨r, ρ, h, a, b, -, c, -⟩ := some_run w d ahead (if d then 3#usize else 4#usize) (by cases d <;> simp) (by cases d <;> simp) 0#u8 false hx fit
      (by rw [if_neg busy]; cases d <;> rfl) (fun _ => rfl) (by cases d <;> simp) nofun
    exact ⟨r, ρ, h, ⟨by simpa using b, by rw [a, c]; cases d <;> rfl⟩, c⟩
  · obtain ⟨x, hx, fit, e⟩ := reached w d ahead words h
    obtain ⟨l, -, hl, -⟩ := (Lay.held d).2 ‹_› ‹_›
    have few := fit.small hl.good
    have first : (words.foldl Chain.advance (.start (three d) ahead)).round = 0 → words.foldl Chain.advance (.start (three d) ahead) = .start (three d) ahead := fun z => by
      rw [List.length_eq_zero_iff.1 (e.symm.trans z)]; rfl
    generalize words.foldl Chain.advance (.start (three d) ahead) = c at hx fit e few first ⊢
    have num (n : ℕ) (hn : n < 2 ^ 32) : ∃ k : Usize, k.val = n := ⟨.ofNatCore n (by have := usize_big; scalar_tac), by simp⟩
    by_cases o : c.Empty ∧ ¬ c.Waits
    · have pos : c.round ≠ 0 := fun z => busy (first z ▸ o)
      obtain ⟨k, ek⟩ := num (c.round + (5 - d.toNat) - 1) (by omega)
      obtain ⟨r, ρ, h, -, -, a, m5, -⟩ := some_run w d ahead k (by omega) (by omega) 8#u8 false hx fit (by rw [if_pos o]; omega) first (fun _ => by rw [if_neg pos]; rfl) nofun
      exact ⟨r, ρ, h, a, .inr (by rw [Run.Over, a]; exact o), m5⟩
    · obtain ⟨k, ek⟩ := num (c.round + (5 - d.toNat)) (by omega)
      obtain ⟨r, ρ, h, -, b, a, m5, -⟩ := some_run w d ahead k (by omega) (by omega) (if c.round = 0 then 7#u8 else 8#u8) true hx fit (by rw [if_neg o]; omega) first
        (fun _ => by split <;> rfl) fun _ => o
      exact ⟨r, ρ, h, a, .inl (b.2 rfl), m5⟩

end Refine.GlazeLevers.Pool
