import Refine.SeedEngineFirm.Proof.Party.Prepare
/-! # Firm parties: the own words of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.firm.words (Ask)
variable {r : run.Run} {x : Member} {P : Plan} {k : keys.Keys}

theorem combine_there {ι : Type} (ring : Ring) (c : ℕ) (I : Finset ι) (w y) : (combine ring c I w y).There := by
  cases ring <;> simp [combine, Vec.There]
theorem word_there {aes k label U all i j} : (wordOf aes k label U all i j).There := combine_there _ _ _ _ _
theorem word_bits {aes k label U all i j} h l (e : wordOf aes k label U all i j = .two h l) : h = 32 := by
  simp only [wordOf, askRing] at e
  generalize all[i]! = a at e
  cases c : a.«class» <;> simp only [c, classNo, unitRing, combine] at e <;> cases e
  rfl
theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (Build.word n).val = n := usize_mk_val _ (by have := usize_big; omega)
theorem ring_at {c i : ℕ} (hi : i < (ringsOf P c).length) : (ringsOf P c)[i] = (testAt P c i).ring := by
  rw [testAt, getElem!_pos (tallies P)[c]!.tests.val i (by simpa [ringsOf] using hi)]; exact List.getElem_map _
theorem committed_ring (F : FirmOk P) {n : ℕ} {a : Ring} (h : a ∈ committed P n) :
    a = .K ∨ a = .F ∨ a = .P26 ∨ ∃ b, a = .L b ∧ b.val = firmBits P ∧ 1 ≤ b.val := by
  unfold committed at h
  cases e : commitIn P n with
  | none => rw [e] at h; simp only [Option.elim] at h; split at h <;> simp_all
  | some c =>
    have hc : c < (tallies P).length := by simpa using (List.mem_filter.1 (List.mem_of_getLast? e)).1
    rw [e] at h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show a ∈ ringsOf P c from h)
    have T := test_in F hc hi
    rw [ring_at hi]
    rcases test_ring F T with h | h | h | ⟨b, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨b, h, (wide_bits F T h).1, (wide_bits F T h).1 ▸ (wide_bits F T h).2.1⟩))]

/-- The code holds the words of round n: those of vectors as they are drawn, and those of a commit as whole values. -/
def HoldsWords (P : Plan) (n : ℕ) (d : List store.Data) (v : List Vec) : Prop := d.length = (asks P n).length ∧ v.length = d.length ∧
  (∀ i < (worded P n).length, IsVec (deg P) (deg P) (askRing (asks P n)[i]!) (asks P n)[i]!.count.val d[i]! v[i]! ∧ v[i]!.There ∧
    ∀ k l, v[i]! = .two k l → k = 32) ∧
  ∀ i < (committed P n).length, let j := (worded P n).length + i
    IsVec (deg P) 1 (widened (committed P n)[i]!) 1 d[j]! v[j]! ∧ v[j]!.There

theorem words_spec (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (F : FirmOk x.plan) (R : Acts r x) (E : Either k) (fit : x.On k)
    (n : Usize) (hn : n.val ≤ rounds x.plan) (hd : n.val - 1 ≤ x.done) (pos : ∀ a ∈ worded x.plan n.val, 0 < a.count.val) :
    run.firm.Run.words r k n ⦃ d => HoldsWords x.plan n.val d.val (x.words aes k n.val) ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  have um := umax W
  have dm : Degree (deg x.plan) := (degree_of F.terms).1
  unfold run.firm.Run.words
  rw [R.fixed.1]
  obtain ⟨⟨all, first⟩, ea, ha, hf⟩ := spec_imp_exists ((B.counts W _ F.laid).2 n hn).1
  simp only [ea, state_eq e, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨b, hb⟩
  have la : (asks x.plan n.val).length = (worded x.plan n.val).length + (committed x.plan n.val).length := by simp [asks]
  split <;> rename_i c
  · have : (asks x.plan n.val).length = 0 := by simpa [hb, ha] using c
    exact (spec_ok _).2 ⟨by simp [this], by simp [Member.words, this], fun i hi => by omega, fun i hi => by omega⟩
  step with view_at R e 0#usize (by simp) as ⟨g0, h0⟩
  simp only [lift, bind_tc_ok]
  have hj : (core.num.Usize.saturating_sub n 1#usize).val = n.val - 1 := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
    exact (usize_mk_val _ (by simp; scalar_tac)).trans (by simp)
  step with view_at R e _ (hj ▸ hd) as ⟨g1, h1⟩
  step with (B.words W).1 as ⟨label, hl⟩
  unfold firm.rule.WORD_VIEW
  step as ⟨u, hu⟩
  simp only [holds_eq, if_true, bind_tc_ok]
  step with fromElem_spec core.clone.CloneBool true rfl as ⟨want, hw⟩
  have ok' := (B.onFirm W _ F).2.2 n.val hn
  have m := me_lt F.toFramed R.remains
  have two := F.parties.2.2.1
  step with ((B.words W).2 X aes A k label x.plan.parties.preparers all.deref want.deref ⟨E.keyed, E.fit.sets⟩ (by rw [fit.2.2.1, deref_val, ha]; exact ok')
    (by change 1 ≤ (members (preparers x.plan)).card; omega) (by simp [hw])).1 r.me (by rw [fit.2.2.1, R.fixed.2.1]; exact m) as ⟨out, ho⟩
  obtain ⟨lo, ho⟩ := ho
  simp only [deref_val, ha, hw, hl, h0, h1, hj, R.fixed.2.1, show degreeOf k.terms = deg x.plan by rw [fit.2.2.1]; rfl] at lo ho
  have raw (i : ℕ) (hi : i < (asks x.plan n.val).length) (p : 0 < (asks x.plan n.val)[i]!.count.val) :
      IsVec (deg x.plan) (deg x.plan) (askRing (asks x.plan n.val)[i]!) (asks x.plan n.val)[i]!.count.val out.val[i]!
        (wordOf aes k (wordLabel x.views[0]! n.val x.views[n.val - 1]!) (preparers x.plan) (asks x.plan n.val) i x.me) := by
    have := ho i (lo ▸ hi)
    rwa [if_pos ⟨by simp [ha, hi], p⟩, ← getElem!_pos out.val i (lo ▸ hi)] at this
  step with (B.reads x.plan).2.2.2.2.2 n |>.2.2.1 as ⟨o, hc⟩
  refine spec_bind (Pₘ := fun v => ∀ i < (committed x.plan n.val).length, v.val[i]? = (committed x.plan n.val)[i]?) ?_ fun rings hr => ?_
  · cases o with
    | none => simp only [Option.map_none] at hc; simp only [spec_ok, committed, ← hc, Option.elim]; split <;> simp [alloc.slice.Slice.into_vec]
    | some c =>
      have hc' : c.val < (tallies x.plan).length := by simpa using (List.mem_filter.1 (List.mem_of_getLast? hc.symm)).1
      exact spec_mono ((B.loads W _ F.laid).1 c hc') fun v hv => by simp [hv, committed, ← hc]
  unfold run.firm.Run.words_loop
  have at' (i : ℕ) (hi : i < (asks x.plan n.val).length) : (x.words aes k n.val)[i]! =
      let w := wordOf aes k (wordLabel x.views[0]! n.val x.views[n.val - 1]!) (preparers x.plan) (asks x.plan n.val) i x.me
      if i < (worded x.plan n.val).length then w else wholeOf (deg x.plan) (committed x.plan n.val)[i - (worded x.plan n.val).length]! 1 w := by
    simp [Member.words, hi]
  refine spec_mono (set_loop (·.val) _ (fun j d => IsVec (deg x.plan) 1 (widened (committed x.plan n.val)[j - first.val]!) 1 d
    (x.words aes k n.val)[j]! ∧ (x.words aes k n.val)[j]!.There) (fun _ => True) _ _ out (by simp; omega) (by simp) trivial ?_ ?_) ?_
  · intro i it it' y lo' hi nx ly _ same
    have hi : i.val < y.val.length := by simpa [ly] using hi
    have hi' : i.val - first.val < (committed x.plan n.val).length := by omega
    simp only [run.firm.Run.words_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨d, back, hd', hb'⟩
    step as ⟨j, hj'⟩
    have q := hr _ hi'
    have lr : j.val < rings.val.length := by rw [hj']; exact (List.getElem?_eq_some_iff.1 (q.trans (List.getElem?_eq_getElem hi'))).1
    step as ⟨ring, hring⟩
    have er : ring = (committed x.plan n.val)[i.val - first.val]! := by
      rw [getElem!_pos (committed x.plan n.val) _ hi', hring]; simpa [hj', List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (hj' ▸ lr)] using q
    have ask : (asks x.plan n.val)[i.val]! = askFor ring (wordCount (deg x.plan) ring 1) (0, 1) := by
      rw [asks, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_map, er,
        getElem!_pos (committed x.plan n.val) _ hi']
      simp only [hf]
    have cr := committed_ring F (n := n.val) (a := ring) (by rw [er, getElem!_pos (committed x.plan n.val) _ hi']; exact List.getElem_mem _)
    have shape : askRing (asks x.plan n.val)[i.val]! = (wordsFor (deg x.plan) ring 1).1 ∧
        (asks x.plan n.val)[i.val]!.count.val = (wordsFor (deg x.plan) ring 1).2 ∧ 0 < (wordsFor (deg x.plan) ring 1).2 := by
      rw [ask]
      rcases cr with rfl | rfl | rfl | ⟨b, rfl, -⟩ <;> rcases dm with e | e | e <;> rw [e] <;>
        exact ⟨rfl, word_val (by simp [wordCount]), by simp [wordsFor]⟩
    have iv := raw i.val (by omega) (by omega)
    rw [shape.1, shape.2.1, ← same, getElem!_pos y.val _ hi, ← hd'] at iv
    step with (B.wholes W).1 x.plan.terms ring 1#usize d _ F.terms (by simp [cap_eq]) word_there iv (fun h l e => by
      rw [wordOf, shape.1] at e
      rcases cr with rfl | rfl | rfl | ⟨b, rfl, -⟩ <;> simp [wordsFor, combine] at e
      first | exact e.1 | exact e.1.symm) as ⟨d2, h2⟩
    rw [if_pos (by rcases cr with rfl | rfl | rfl | ⟨b, rfl, -⟩ <;> simp)] at h2
    have : i.val < (back .None).val.length := by simpa [hb'] using hi
    step as ⟨_, back1, _, hb1⟩
    refine ⟨_, d2, rfl, by simp [hb1, hb'], ?_⟩
    rw [at' _ (by omega), if_neg (by omega), ← hf, ← er]
    exact ⟨h2, by rcases cr with rfl | rfl | rfl | ⟨b, rfl, -⟩ <;> simp [wholeOf, wholeF, Vec.There]⟩
  · intro it it' y nx
    simp [run.firm.Run.words_loop.body, nx]
  · rintro d ⟨ld, -, h1, h2⟩
    refine ⟨ld.trans lo, by simp [Member.words, ld, lo], fun i hi => ?_, fun i hi => ?_⟩
    · have p : 0 < (asks x.plan n.val)[i]!.count.val := by
        rw [asks, getElem!_pos _ _ (by simp; omega), List.getElem_append_left hi]; exact pos _ (List.getElem_mem hi)
      rw [h2 i (.inl (by omega)), at' i (by omega), if_pos hi]
      exact ⟨raw i (by omega) p, word_there, word_bits⟩
    · simpa [hf] using h1 ((worded x.plan n.val).length + i) (by omega) (by simp; omega)

end Refine.SeedEngineFirm.Proof
