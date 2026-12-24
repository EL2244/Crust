import Refine.MoulinMajorityFull.Proof.KeyOpenRunSums
import Refine.MoulinMajorityFull.Proof.ReshareOpen
import Refine.MoulinMajorityFull.Proof.ReshareRounds
import Refine.MoulinMajorityFull.Proof.ReshareTrade
open Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem sumRound_gen (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task)
    (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) (S' : List (Party G)) (φ : Form)
    (hφ : φ.size ≤ 2 ^ 20) (hfl : H.l.task.rounds.getD H.l.n [] = [.sum S' φ])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.sum S' φ)) (hφl : φ.length ≤ 4) {b : Message G}
    {e : alloc.vec.Vec U8} (he : H.l.party ∈ S' → bytes e.val = MoulinMajority.pack φ b.sum) (htf : TradeFits fs H .committed .other) :
    LinkRoundK .committed fs (vecOne e) H b ∅ false false .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.sum S' φ] := by rw [Again.fields_of htr, hfl]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.sum S' φ][i]? = some f → i = 0 ∧ f = .sum S' φ := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry b (.sum S' φ)) (MoulinMajority.pack φ b.sum) := by
    simp only [Here.entry]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b f)
        (bytes ((vecOne e).val[i]'(by simp [vecOne_val, hfs] at hi ⊢; omega)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    have hS : H.l.party ∈ S' := by simpa [Field.senders] using hs
    rw [staged_entry]
    simpa [vecOne_val, he hS] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨⟨?_, ?_, ?_, ht, hnp, hsm⟩, htf⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [vecOne_val, hfs]) hsent hfacts ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl (by rw [hf0, hF]; simp [*]))
    · intro i f hf _ htag _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      simp [tagCount] at htag
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp
    · rw [hf0, hF]; simp [Tagged]
    · rw [hf0, hF]; simp [Listed]
    · intro f hf htag
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      simp [Tagged] at htag
    · exact listsPass_of X.toTables H _ _ _ _ _ fun h _ => absurd h (by simp)
    · simp [htt]
  · have hall := allParties_length_le hok ht
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = φ.length ∧ c'.other_entry.val.length = φ.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, h1, h2⟩ := hc false
      exact ⟨by simpa using h1.length_eq, by rw [h2]; simpa using h1.length_eq⟩
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (φ.length + φ.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      by_cases hS : H.l.party ∈ S'
      · have hsize : entrySize H.l H.l.party (.sum S' φ : MoulinMajority.Field G) = φ.size := by
          have := entry_length X.toTables H b (.sum S' φ) (by simpa [Field.senders] using hS) (by simp) (by simp)
            (by simp) (by simp) hy
          rw [← this, Byte.pack_length]
        rw [if_pos (by simpa [Field.senders] using hS), hsize]
        simp [tagCount]
        scalar_tac
      · rw [if_neg (by simpa [Field.senders] using hS)]
        scalar_tac

omit X in
theorem summed_spec (a b : Usize) : moved.summed (Array.make 2#usize [a, b]) ⦃ fs => ∃ c, fs.val = [c] ∧ c.from = .Old ∧
    ∀ (t : MoulinMajority.Task G) n kept, FieldIs t n kept c (.sum t.partyList [(false, a.val), (true, b.val)]) ⦄ := by
  unfold moved.summed
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨i1, hi1⟩
  step as ⟨v1, hv1⟩
  refine spec_bind (field_new_spec _ _) fun c hc => ?_
  step*
  refine ⟨f1, by subst y_post; rfl, by rw [f1_post], fun t n kept => ?_⟩
  subst f1_post
  obtain ⟨h1, -, h3, h4, -, -⟩ := hc
  have ea : i = a := by simp [hi]
  have eb : i1 = b := by simp [hi1]
  subst ea eb
  refine ⟨rfl, fun _ => by simp, ?_⟩
  refine ⟨by rw [h1]; rfl, ?_, h4⟩
  unfold VecsAre
  rw [h3]
  exact .cons hv (.cons hv1 .nil)

omit X in
theorem reshare_round3 (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : (Task.reshare S key ρ : MoulinMajority.Task G).rounds.getD 3 [] =
    [.sum (Task.reshare S key ρ : MoulinMajority.Task G).partyList [(false, 2960), (true, 1312)]] := by
  simp [Task.rounds]

theorem sums_reshare (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} (keep : OutputShares) {x : link.Link} {H : Here G}
    (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i 3) (entry : alloc.vec.Vec U8)
    (he : H.l.party ∈ H.l.task.partyList → bytes entry.val = MoulinMajority.pack [(false, 2960), (true, 1312)] ((sumSent H.l.task H.l.party).body keep).sum) :
    Meets X.toTables (·.line) endKind
      (moved.sums link.Link.Insts.Moulin_majority_fullPrepRunning x (Array.make 2#usize [2960#usize, 1312#usize]) entry)
      ((lateRound (partyRole X.K) keep (sumSent H.l.task H.l.party)).run H) x.line
      (fun r x' v => ∃ dp dq y, r = .Ok (dp, dq) ∧ v.1 = .done y ∧ LinkRel .committed x' v.2 ∧ x'.passed = x.passed ∧
        x'.keys = x.keys ∧ ReshareAt v.2 S key ρ i 4 ∧
        Check.Tab Check.IsP dp.val 2960 (fun k => (y.1.sum k).1) ∧
        Check.Tab Check.IsQ dq.val 1312 (fun k => (y.1.sum k).2)) := by
  have hfl : H.l.task.rounds.getD H.l.n [] = [.sum H.l.task.partyList [(false, 2960), (true, 1312)]] := by
    rw [hA.task, hA.count]; exact reshare_round3 S key ρ
  have htt : H.l.task.attempts = 0 := by rw [hA.task]; rfl
  have hflight : ∀ fs, moved.summed (Array.make 2#usize [2960#usize, 1312#usize]) = ok fs →
      LinkRoundK .committed fs (vecOne entry) H ((sumSent H.l.task H.l.party).body keep) ∅ false false .other := by
    intro fs hfs
    have hs := summed_spec (G := G) 2960#usize 1312#usize
    rw [hfs] at hs
    obtain ⟨c, hcs, hfr, hc⟩ := (spec_ok _).1 hs
    exact sumRound_gen hok hA.ok hA.np hA.small hA.attempts htt H.l.task.partyList _ (by decide) hfl hcs
      (fun kept => hc H.l.task H.l.n kept) (by decide) he
      (tradeFits_sum hA.attempts htt H.l.task.partyList _ hfl hcs hfr (by decide) (by decide) hA.seeds hA.runs hA.part
        (by rw [hA.count]; omega))
  refine meets_weaken (sums_of_lands keep (sumSent H.l.task H.l.party) 2960#usize 1312#usize entry
    (Q := fun ld x' r l H' => LinkRel .committed x' H' ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ H'.report = H.report ∧
      ReshareAt H' S key ρ i 4 ∧
      ∃ fs yy H'', SendOut fs ld H'' yy ∧ HeadFrame H H'' false yy ∧ r = yy.r ∧ l = yy.lst)
    (fun fs hfs => meets_weaken (landsLate_reshare hok hx hA (by norm_num) _ (hflight fs hfs))
      (fun _ _ h => h) (by
        rintro t x' v ⟨d, w, rfl, hv, hR, hp, hkk, hrp, hA', yy, H'', hO, hf, hr, hl⟩
        exact ⟨d, w, rfl, hv, hR, hp, hkk, hrp, hA', fs, yy, H'', hO, hf, hr, hl⟩)) ?_ (by norm_num) (by norm_num))
    (fun _ _ h => h) ?_
  · rintro fs d x' r l σ' - ⟨-, -, -, -, -, fs', yy, H'', hO, hf, hr, -⟩
    rw [hr]
    refine summed_common (s := H.l.task.partyList) hO ?_ hf.common
    rw [Again.fields_of (by simp only; rw [hf.attempts]; exact hA.attempts)]
    simp only
    rw [hf.t, hf.n]
    exact hfl
  · rintro t x' v ⟨d, dp, dq, y, rfl, hv, ⟨hR, hp, hkk, -, hA', -⟩, h1, h2⟩
    exact ⟨dp, dq, y, rfl, hv, hR, hp, hkk, hA', h1, h2⟩

end Refine.MoulinMajorityFull
