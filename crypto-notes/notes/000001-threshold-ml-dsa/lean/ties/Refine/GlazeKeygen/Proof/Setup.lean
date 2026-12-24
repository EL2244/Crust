import Refine.GlazeKeygen.Proof.Setup.Parts
/-! # (G0) and describe -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_within run_map take need orElse within take_reads array_reads take_length
  branch_ok branch_err residual_err)
open Refine.Pingo.Kg (bind_ok shared_ne)
open ControlFlow

variable [pingo.Keys]

theorem words_spec' (b : Slice U8) : store.words b ⦃ v => nats v.val = (range (b.length / 4)).map fun x => number (slice (bytes b.val) 4 x) ⦄ := by
  unfold store.words store.words_loop
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  have hn : n.val = b.val.length / 4 := by simpa using hn
  have big : b.val.length ≤ Usize.max := b.property
  refine index_loop _ (fun k (v : Vec U32) => nats v.val = (range k).map fun x => number (slice (bytes b.val) 4 x)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro x it it' v hx e p
    have l : v.val.length = x.val := by simpa using congrArg List.length p
    simp only [store.words_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a0, h0⟩
    step as ⟨y0, e0⟩
    step as ⟨a1, h1⟩
    step as ⟨b1, g1⟩
    step as ⟨y1, e1⟩
    step as ⟨a2, h2⟩
    step as ⟨b2, g2⟩
    step as ⟨y2, e2⟩
    step as ⟨a3, h3⟩
    step as ⟨b3, g3⟩
    step as ⟨y3, e3⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, nats_append, p, List.range_succ, List.map_append]
    congr 1
    simp only [nats, List.map_cons, List.map_nil, u32_from_le, slice, ← bytes_drop, ← bytes_take]
    congr 3
    refine List.ext_getElem (by simp; omega) fun i i1 i2 => ?_
    have : i < 4 := by simpa using i1
    simp only [List.getElem_take, List.getElem_drop]
    interval_cases i <;> simp [e0, e1, e2, e3, h0, g1, h1, g2, h2, g3, h3]
  · rintro it it' v e p
    simp only [store.words_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [p, hn]⟩
theorem level192_spec : glaze_proof.params.Params.level192 ⦃ p => Glaze.Dealer.Proved p ∧ p.lambda.val = 192 ⦄ :=
  (spec_ok _).2 ⟨⟨Glaze.Argument.level192, by simp [Glaze.Argument.levels], by constructor <;> rfl⟩, rfl⟩
theorem level228_spec : glaze_proof.params.Params.level228 ⦃ p => Glaze.Dealer.Proved p ∧ p.lambda.val = 228 ⦄ := by
  simp only [glaze_proof.params.Params.level228, glaze_proof.params.Params.level192, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨Glaze.Argument.level228, by simp [Glaze.Argument.levels], by constructor <;> rfl⟩, rfl⟩
variable {C} (hC : Obeys C) (hw : Words64)
include hC hw
theorem read_does (desc : Slice U8) : Doing IsSetup (store.Setup.read desc) (setup C (bytes desc.val)) := by
  intro m
  have big := Pingo.Words64.max hw
  rw [setup_run]
  unfold store.Setup.read parse
  refine Glaze.Runs.step (spec_mono (Pingo.reader_new_spec desc) ?_)
  rintro r0 ⟨b0, l0⟩
  have bad {α : Type} {f : core.result.Result α Abort × pingo.wire.Reader → Result (core.result.Result store.Setup Abort)}
      (h : ∀ e r, f (.Err e, r) = ok (.Err e)) (e r) :
      Runs (f (.Err e, r)) (some (.error e : Except Abort (Setup × Bytes))) (Res fun u v => IsSetup u v.1 ∧ v.2 = m) := by
    rw [h]; exact Glaze.Runs.ok rfl
  refine reading_then (array_reads l0 3#usize) (fun a r1 start s1 b1 ea l1 e1 => ?_)
    (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
  have at' (i : Usize) (hi : i.val < 3) : Array.index_usize a i ⦃ y => y.val = (start.map (·.val))[i.val]! ⦄ := by
    refine spec_mono (Pingo.Sto.aget a i hi) fun y hy => ?_
    rw [hy, ← ea, getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi)]; simp [bytes]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine Glaze.Runs.step (spec_mono (at' 2#usize (by decide)) fun n en => ?_)
  refine reading_then (Pingo.Kg.take_at l1 _ _ (Eq.trans (by scalar_tac) en)) (fun rows r2 rows' s2 b2 ⟨er, _⟩ l2 _ => ?_)
    (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine reading_then (array_reads l2 4#usize) (fun k r3 k' s3 b3 ek l3 _ => ?_)
    (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
  have vk : (UScalar.cast .Usize (core.num.U32.from_le_bytes k)).val = number k' := by rw [← ek, ← u32_from_le]; scalar_tac
  have lk : number k' < 2 ^ 32 := by rw [← ek, ← u32_from_le]; scalar_tac
  obtain ⟨z, ez, hz⟩ : ∃ z, Usize.checked_mul (UScalar.cast .Usize (core.num.U32.from_le_bytes k)) 4#usize = some z ∧ z.val = 4 * number k' := by
    have cm := Usize.checked_mul_bv_spec (UScalar.cast .Usize (core.num.U32.from_le_bytes k)) 4#usize
    generalize Usize.checked_mul _ _ = o at cm
    rw [vk] at cm
    cases o with
    | none => simp at cm; omega
    | some z => exact ⟨z, rfl, by simp at cm; omega⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ez, core.option.Option.ok_or]
  refine reading_then (Pingo.Kg.take_at l3 _ _ hz) (fun sets r4 sets' s4 b4 ⟨es, ls⟩ l4 _ => ?_)
    (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (words_spec' sets) fun v hv => ?_)
  refine Glaze.Runs.step (spec_mono (class_of_spec rows v.deref) fun o ho => ?_)
  rw [deref_val, hv, es, show sets.length / 4 = number k' by rw [← es, bytes_length] at ls; simp [ls],
    show nats rows.val = rows'.map (·.val) by rw [← er]; simp [nats, bytes]] at ho
  rw [run_bind, run_orElse]
  generalize classOf _ _ = oc at ho ⊢
  rcases ho with @⟨x, c, hx⟩ | _
  swap; · simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  have F := hx.facts.sizes
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (at' 1#usize (by decide)) fun lv el => ?_)
  rw [show (1#usize : Usize).val = 1 from rfl] at el
  rw [run_bind, run_need, ← el]
  split
  rotate_left 2
  · next n1 n2 =>
    rw [if_neg (by rintro (e | e); exacts [n1 (UScalar.eq_of_val_eq e), n2 (UScalar.eq_of_val_eq e)])]; exact Glaze.Runs.ok rfl
  all_goals
    rw [if_pos (by first | exact .inl rfl | exact .inr rfl)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    first | refine Glaze.Runs.step (spec_mono level192_spec fun π hπ => ?_) | refine Glaze.Runs.step (spec_mono level228_spec fun π hπ => ?_)
    refine reading_then (Pingo.Kg.take_at l4 64#usize 64 rfl) (fun _ r5 _ s5 b5 _ l5 _ => ?_)
      (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, keys_eq]
    refine Glaze.Runs.step (spec_mono hx.n fun n' en' => ?_)
    refine Glaze.Runs.step ?_
    step as ⟨w, ew⟩
    refine reading_then (Pingo.Kg.take_at l5 w (4160 * c.N) (by rw [ew, en'])) (fun ks r6 ks' s6 b6 ⟨eks, lks⟩ l6 e6 => ?_)
      (bad fun e r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err])
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq, run_pure, Option.bind_eq_bind, Option.bind_some]
    refine Glaze.Runs.some (spec_bind (Pingo.done_spec l6) ?_)
    rintro _ rfl
    by_cases d : s6 = []
    swap; · simp only [if_neg d, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    have whole : bytes desc.val = (bytes desc.val).take r5.at.val ++ ks' := by
      rw [← List.append_nil ks', ← d, ← Pingo.Kg.took (v := (ks', s6)) e6, l5.2, b5, b4, b3, b2, b1, b0, List.take_append_drop]
    have l5' : r5.at.val ≤ desc.val.length := by have := l5.1; rwa [b5, b4, b3, b2, b1, b0] at this
    have ld : desc.val.length = r5.at.val + ks.val.length := by
      have := congrArg List.length whole
      rw [List.length_append, List.length_take, bytes_length, ← eks, bytes_length] at this; omega
    simp only [if_pos d, branch_ok, bind_tc_ok]
    have sub (a b : Usize) (ha : a.val = desc.val.length) (hb : b.val = ks.val.length) : (a - b : Result Usize) ⦃ u => u.val = r5.at.val ⦄ := by
      step as ⟨u, eu⟩; omega
    refine spec_bind (sub _ _ (by simp) (by simp)) fun u eu => ?_
    step as ⟨h1, eh, _⟩
    step with at' 1#usize (by decide) as ⟨lv', el'⟩
    step with IsClass.head hx hw lv' as ⟨hd, ehd⟩
    rw [Pingo.Kg.vec_full, bind_tc_ok, slice_eq, bind_tc_ok]
    refine spec_bind (hash_spec "glaze/key-description" _ (labels _ (by decide)) _) fun y hy => ?_
    step with Pingo.Kg.digest64_spec hy as ⟨did, edid⟩
    have st : IsSetup ⟨x, did, store.FEW, π, ⟨ks⟩⟩ ⟨c, _, bytes desc.val, ks'⟩ :=
      ⟨hx, by simpa [Setup.did] using edid, by simp [store.FEW], hπ, eks, lks⟩
    step with IsSetup.valid st hC as ⟨b, hb⟩
    have named : h1.val = hd.deref.val ↔ bytes desc.val = c.head lv'.val ++ ks' := by
      rw [deref_val, ← bytes_inj, ← text, ehd, eh, show bytes (desc.val.slice 0 u.val) = (bytes desc.val).take r5.at.val by
        rw [← bytes_take, eu]; simp [List.slice]]
      exact ⟨fun e => by rw [← e]; exact whole, fun e => List.append_cancel_right (whole.symm.trans e)⟩
    rw [el', ← el] at named
    by_cases g : b = true
    · rw [if_pos g]
      by_cases g' : h1.val = hd.deref.val
      · rw [if_pos (by simpa using g'), if_pos ⟨named.1 g', hb.1 g⟩]; exact (spec_ok _).2 ⟨st, rfl⟩
      · rw [if_neg (by simpa using g'), if_neg fun a => g' (named.2 a.1)]; exact (spec_ok _).2 rfl
    · rw [if_neg g, if_neg fun a => g (hb.2 a.2)]; exact (spec_ok _).2 rfl
theorem describe_does (l : glaze.list.List) (c) (level : U8) (keys : Slice (Vec U8)) (h : Glaze.Listed.CheckList c (nats l.rows.val) (nats l.sets.val))
    (hk : keys.length ≤ 2 ^ 32) : Does (store.describe l level keys)
      (described C (nats l.rows.val) (nats l.sets.val) level.val (keys.val.map text)) [] fun r y => text r = y := by
  have big := Pingo.Words64.max hw
  have whole : store.whole keys ⦃ b => (b = true ↔ ∀ k ∈ keys.val.map text, k.length = 4160) ⦄ := by
    unfold store.whole store.whole_loop
    refine spec_mono (all_loop _ (fun j => (keys.val[j]!).val.length = 4160) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
    · intro j it it' b _ hj e
      simp only [store.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair, keys_eq]
      step with Pingo.Sto.sget keys j (by simpa using hj) as ⟨v, hv⟩
      exact ⟨_, rfl, by rw [Bool.and_eq_true, decide_eq_true_iff, ← hv, UScalar.eq_equiv]; simp⟩
    · intro it it' b e; simp [store.whole_loop.body, e]
    · rw [hr]
      simp only [true_and, List.forall_mem_map, text, bytes_length]
      refine ⟨fun a k hk => ?_, fun a j _ hj => a _ (Pingo.Sto.bang_mem (by simpa using hj))⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      rw [← getElem!_pos keys.val]; exact a j (by simp) (by simpa using hj)
  unfold Does store.describe described
  refine Glaze.Runs.step (spec_mono whole fun b hb => ?_)
  rw [run_bind, run_need]
  by_cases g : b = true
  swap; · rw [if_neg g, if_neg fun a => g (hb.2 a)]; exact Glaze.Runs.ok rfl
  rw [if_pos g, if_pos (hb.1 g)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (new_spec l c h) fun o ho => ?_)
  rw [run_bind, run_orElse]
  generalize classOf _ _ = oc at ho ⊢
  rcases ho with @⟨x, y, hx⟩ | _
  swap; · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (hx.head hw level) fun out ho => ?_)
  have lo : out.val.length ≤ 2 ^ 30 := by
    have F := hx.facts.counts
    have := congrArg List.length ho
    rw [text, bytes_length, Class.head] at this
    simp only [List.length_append, Pingo.Sto.flat_len _ _ 1 (le_length 1), Pingo.Sto.flat_len _ _ 4 (le_length 4), le_length, Class.digest,
      Pingo.Kg.hashed_length, Class.numbers, List.length_map, List.length_cons, List.length_nil] at this
    omega
  have all : store.describe_loop ⟨0#usize, keys.len⟩ keys out ⦃ o => text o = text out ++ (keys.val.map text).flatten ⦄ := by
    unfold store.describe_loop
    refine index_loop _ (fun j (o : Vec U8) => text o = text out ++ ((keys.val.map text).take j).flatten ∧ o.val.length = out.val.length + 4160 * j)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' o hj e ⟨p, pl⟩
      have hj : j.val < keys.val.length := by simpa using hj
      simp only [store.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v, hv⟩
      have lv : v.val.length = 4160 := by simpa [text] using hb.1 g (text v) (List.mem_map_of_mem (hv ▸ List.getElem_mem _))
      have : keys.val.length ≤ 2 ^ 32 := hk
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ho']; simp; omega⟩
      rw [text, ho', bytes_append, ← text, p, List.take_add_one, List.getElem?_eq_getElem (by simpa using hj)]
      simp [hv, text]
    · rintro it it' o e p
      simp only [store.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [p.1, List.take_of_length_le (by simp)]⟩
  refine Glaze.Runs.step (spec_mono all fun o eo => ?_)
  rw [ho] at eo
  rw [run_map, ← eo]
  have := read_does hC hw o.deref []
  rw [deref_val, ← text] at this
  refine Glaze.Runs.map this ?_
  rintro (u | e) (e' | v) hy hr
  · exact hr.elim
  · simp only [branch_ok, bind_tc_ok]; exact (spec_ok _).2 (setup_ok (s := v.1) (m' := v.2) hy).2.1.symm
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 hr
  · exact hr.elim

end Refine.GlazeKeygen
