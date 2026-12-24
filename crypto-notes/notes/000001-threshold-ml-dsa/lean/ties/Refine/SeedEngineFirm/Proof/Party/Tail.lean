import Refine.SeedEngineFirm.Proof.Party.Sums
import Refine.SeedEngineFirm.Proof.Party.Tails
import Refine.SeedEngineFirm.Proof.Vectors.Loads
/-! # Firm parties: the tail of a message -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan} {k : keys.Keys}

theorem worded_pos (W : Words64) (F : FirmOk P) {n : ℕ} (hn : n ≤ rounds P) : ∀ a ∈ worded P n, 0 < a.count.val := by
  intro a ha
  unfold worded at ha
  split at ha
  · cases ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hl, w⟩ := List.mem_filter.1 hl
  have um := umax W
  have := cap_eq
  have key (c : ℕ) (h0 : 0 < c) (h1 : c < cap) (e : l.count = wordCount (deg P) l.ring c) : 0 < (askFor l.ring l.count l.slots).count.val := by
    have : 0 < l.count ∧ l.count < 2 ^ 60 := by
      rw [e]
      clear e
      generalize l.ring = ring
      rcases F.toFramed.degree with d | d | d <;> rw [d] <;> cases ring <;> simp only [wordCount, Check.upto] <;> omega
    have v : (Build.word l.count).val = l.count := usize_mk_val _ (by omega)
    exact lt_of_lt_of_eq this.1 v.symm
  obtain ⟨s, most, B⟩ | ⟨p, S⟩ := Vectors.load_cases (Vectors.spaced F.laid) (by omega) hn hl
  · exact key most B.full.1 B.full.2 B.count
  · obtain ⟨hp, -, u, e⟩ := S.place
    obtain ⟨-, c0, c1, -⟩ := F.steps p hp
    refine key _ c0 c1 ?_
    rw [S.ring]
    subst e
    unfold single at w ⊢
    dsimp only at w ⊢
    split_ifs at w ⊢ <;> first | rfl | cases w

theorem sums_keeps {aes c w a} (g : x.sums aes k c w = .ok a) : a.2 = { x with mem := a.2.mem, works := a.2.works } := by
  simp only [Member.sums] at g
  obtain rfl := halts_pure.1 (need_bind.1 g).2
  rfl
theorem reveal_keeps : x.reveal.2 = { x with tally := x.reveal.2.tally } := by
  unfold Member.reveal; split; split; all_goals rfl
theorem reveal_length (R : Acts r x) {b} (e : x.reveal.1 = .ok b) : b.length < cap := by
  obtain ⟨⟨s, -, S⟩, -⟩ := R.firm
  have T := S.tally
  unfold Member.reveal at e
  generalize s.pending = p at T
  generalize x.tally = y at T e
  cases T with
  | none => cases e
  | some T => dsimp only at e; split at e <;> cases e; exact T.2.2.2.2.2

theorem put_tail_spec (O : Others) (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) (F : FirmOk x.plan) (R : Acts r x)
    (E : Either k) (fit : x.On k) (n : Usize) (d : Slice store.Data) {w : List Vec} (H : HoldsWords x.plan n.val d.val w)
    (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 59) {a} (g : x.tail aes k n.val w = .ok a) :
    run.firm.Run.put_tail r k n d out ⦃ o r' u => Ends (fun _ b => bytes u.val = bytes out.val ++ b) o r' a ∧
      a.2 = { x with mem := a.2.mem, works := a.2.works, tally := a.2.tally } ⦄ := by
  have um := umax W
  have := cap_eq
  simp only [Member.tail] at g
  obtain ⟨b, g1, g⟩ := halts_bind.1 g
  obtain rfl := halts_pure.1 g
  unfold run.firm.Run.put_tail
  rw [R.fixed.1]
  step with ((B.reads x.plan).2.2.2.2.2 n).2.2.1 as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun u => bytes u.2.val = bytes out.val ++ b.1 ∧ b.1.length ≤ 64 ∧ Acts u.1 b.2 ∧
    b.2 = { x with mem := b.2.mem, works := b.2.works, tally := b.2.tally }) ?_ ?_
  · rw [← ho] at g1
    cases o with
    | none => obtain rfl := halts_pure.1 g1; exact (spec_ok _).2 ⟨by simp, by simp, R, rfl⟩
    | some c =>
      have hc := commit_lt ho.symm
      obtain ⟨s, g2, g1⟩ := halts_bind.1 g1
      obtain rfl := halts_pure.1 g1
      have cm : committed x.plan n.val = ringsOf x.plan c.val := by rw [committed, ← ho]; rfl
      obtain ⟨l, el, hl⟩ := tallies_eq B x.plan
      obtain ⟨h1, h2, -, h4⟩ := H
      have la : d.val.length = (worded x.plan n.val).length + (ringsOf x.plan c.val).length := by simp [h1, asks, cm]
      have at' : l.index_usize c ⦃ T => T = (tallies x.plan)[c.val]! ⦄ :=
        spec_mono (Slice.index_usize_spec l c (by simpa [hl] using hc)) fun T e => by rw [e, getElem!_pos (tallies x.plan) _ hc]; simp [hl]
      simp only [el, bind_tc_ok]
      step with at' as ⟨T, hT⟩
      have lt : T.tests.val.length = (ringsOf x.plan c.val).length := by simp [hT, ringsOf]
      step as ⟨first, hf⟩
      have hf : first.val = (worded x.plan n.val).length := by simp [lt] at hf; omega
      step as ⟨rest, hr⟩
      step with sums_spec O B W A L F R E fit c hc rest (by simp [hr]; omega) (fun i hi => by
        have hi : i < (ringsOf x.plan c.val).length := by simp [hr] at hi; omega
        simpa [cm, hr, hf] using h4 i (cm ▸ hi)) g2 as ⟨sums, r2, A2, R2⟩
      have k2 := sums_keeps g2
      have p2 : s.2.plan = x.plan := by rw [k2]
      simp only [R2.fixed.1, p2, el, bind_tc_ok]
      step with at' as ⟨T', hT'⟩
      step with ((B.commits W).2 r2.rid r2.rid T'.«name» c out.deref).1 as ⟨nm, hn⟩
      step with (B.loads W _ F.laid).1 c hc as ⟨v, hv⟩
      have C := F.laid.tallies.2 (tallies x.plan)[c.val]! (by rw [getElem!_pos (tallies x.plan) _ hc]; exact List.getElem_mem hc)
      step with run_commit_spec B W R2 nm c v.deref sums.deref (fun a ha => by
        rw [deref_val, hv] at ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha; exact C.2 t ht) (by simpa [hv, ringsOf] using C.1)
        (by rw [deref_val, deref_val, hv, p2]; exact A2) as ⟨cm', r3, h5, R3⟩
      simp only [lift, bind_tc_ok]
      step as ⟨u, hu⟩
      have rid : bytes r2.rid.val = x.rid := R2.fixed.2.2.2.1.trans (by rw [k2])
      rw [hn, rid, hT', deref_val, hv] at h5 R3
      exact ⟨by simp [hu, h5], by rw [← h5]; simp, R3, by simp only [Member.commit]; rw [k2]⟩
  rintro ⟨r1, u⟩ ⟨h1, h2, R1, k1⟩
  dsimp only at h1 R1
  have p1 : b.2.plan = x.plan := by rw [k1]
  have q1 : r1.plan = x.plan := R1.fixed.1.trans p1
  simp only [Std.uncurry_apply_pair, q1]
  step with ((B.reads x.plan).2.2.2.2.2 n).2.2.2.1 as ⟨o1, ho1⟩
  simp only [← ho1, core.option.Option.is_some, Option.isSome_map]
  by_cases q : o1.isSome <;> simp only [q, if_true, Bool.false_eq_true, if_false]
  swap
  · exact (spec_ok _).2 ⟨⟨h1, R1⟩, k1⟩
  step with reveal_spec R1 as ⟨e, r2, E2⟩
  have k2 := reveal_keeps (x := b.2)
  have len := @reveal_length _ _ R1
  generalize b.2.reveal = c at *
  obtain ⟨e', y⟩ := c
  have k3 : y = { x with mem := y.mem, works := y.works, tally := y.tally } := by simp only at k2; rw [k2, k1]
  rcases e with val | _ <;> cases e' <;> simp only [Ends] at E2
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have := len rfl
    have := congrArg List.length h1
    have := congrArg List.length (show bytes _ = _ from E2.1)
    simp only [bytes_length, List.length_append] at *
    have : u.val.length + val.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
    step as ⟨v, hv⟩
    exact ⟨⟨by simp [hv, h1, show bytes _ = _ from E2.1], E2.2⟩, k3⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact ⟨E2, k3⟩

end Refine.SeedEngineFirm.Proof
