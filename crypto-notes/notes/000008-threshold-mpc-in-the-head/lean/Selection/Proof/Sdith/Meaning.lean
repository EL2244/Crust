import Selection.Proof.Search
import Selection.Proof.Sdith.Bound
import Selection.Proof.Sdith.Correct
import Selection.Proof.Sdith.Share
import Selection.Proof.Sdith.Zero
import Selection.Proof.Ratio.Toy
import Selection.Spec.Sdith.Meaning
/-! The tests of the definitions for SDitH. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds Ratio
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure ev_lift)
variable {P : Params} {α : Type}

theorem constants : Constants := ⟨by decide, fun P => by cases P <;> decide⟩

theorem yields_ev {f : Fns P} {p : Prog (O P) α} (h : Deterministic p) : ∃ r, Yields f p r := ⟨_, (yields_iff h).2 rfl⟩

theorem algorithmsYield : AlgorithmsYield := fun P f pk w salt root i o z c y free h =>
  ⟨yields_ev (det_walk_paths ..), yields_ev (det_preFrom ..), yields_ev (det_preWith ..), yields_ev (det_recompute ..),
    yields_ev (det_constraints ..), by
      have ⟨r, hr⟩ := yields_ev (f := f) (det_keyPair pk.seed fun _ => 0)
      have : r.1.seed = pk.seed := by
        rw [← (yields_iff (det_keyPair ..)).1 hr]; simp only [keyPair, ev_bind, ev_pure]
      exact ⟨r.1.y, r.2, fun _ => 0, fun _ => Nat.zero_lt_succ _, by rw [← this] at hr ⊢; exact hr⟩⟩

theorem wordsBelow : WordsBelow := by
  refine ⟨by decide, fun P f seed n words h => ?_⟩
  rw [← (yields_iff (det_acceptedWords ..)).1 h]
  suffices ∀ found, (∀ x ∈ found, x < 185 * 23216039) →
    ∀ x ∈ ev (S := O P) f (acceptedWords seed n found), x < 185 * 23216039 from this [] (by simp)
  clear h
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro found h
    unfold acceptedWords
    split
    · exact h
    · rw [ev_bind]
      refine ih _ fun x hx => (List.mem_append.1 hx).elim (h x) fun hx => of_decide_eq_true (List.mem_filter.1 hx).2

theorem admissible_val {x} {i : Indices P} (h : admissible x = some i) : i.val = x := by
  unfold admissible at h
  split at h
  · dsimp only at h
    split at h <;> cases h
    rfl
  · cases h

theorem zero_bits {n a w j : Nat} {x : BitVec n} (h : x.extractLsb' a w = 0) (hj : j < w) : x.getLsbD (a + j) = false := by
  simpa [hj] using congrArg (·.getLsbD j) h

theorem low_bits {w j : Nat} {x y : Block} (h : (x ^^^ y).extractLsb' 0 w = 0) (hj : j < w) : x.getLsbD j = y.getLsbD j := by
  simpa using zero_bits h hj

theorem recompute_pk (f : Fns P) (pk salt) (i : Indices P) (z c y free) :
    (ev (S := O P) f (recompute pk salt i z c y free)).1.pk = pk := by
  simp only [recompute, ev_bind, ev_pure']

theorem challengeAt_grinds (f : Fns P) {row ctr} {i : Indices P} (h : ev (S := O P) f (challengeAt row ctr) = some i) :
    ∃ x, Grinds f row ctr x ∧ i.val = x.setWidth _ := by
  unfold challengeAt at h
  unfold Grinds
  split at h
  · simp only [ev_bind] at h
    split at h
    · rename_i hc h0
      refine ⟨_, ?_, admissible_val h⟩
      rw [ite_eq_left hc]
      exact ⟨fun j hj => low_bits h0 hj, rfl⟩
    · cases h
  · simp only [ev_bind, ev_pure] at h
    split at h
    · rename_i hc h0
      refine ⟨_, ?_, admissible_val h⟩
      rw [ite_eq_right hc]
      exact ⟨rfl, fun j hj => zero_bits h0 hj⟩
    · cases h

attribute [local irreducible] recompute challengeAt in
theorem acceptedMeans : AcceptedMeans := by
  intro P F pk μ σ f h
  rw [withFns_det' F (det_check ..)] at h
  injection h with h
  rw [Scheme.check, ev_lift] at h
  generalize hG : (fun q => ev F _) = G at h
  have h1 {α : Type} (p : Prog (O P) α) :
      ev G (p.lift fun q => ask (S := VerSig (O P) 0 256 1 256) (.other q)) = ev (S := O P) f p := by
    rw [ev_lift, ← hG]; rfl
  change ev G (verify pk _) = _ at h
  cases σ with
  | none => cases h
  | some s =>
    rw [verify, ev_bind, h1] at h
    cases hc : ev (S := O P) f (challengeAt s.row s.ctr) with
    | none => rw [hc] at h; cases h
    | some i =>
      rw [hc] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hp
        obtain ⟨x, hx, hi⟩ := challengeAt_grinds f hc
        rw [ev_bind, h1] at h
        generalize hz : rearrange (pathOrder i) i.cover s.path.toList = z, hy : (Vector.ofFn _ : Vector Com P.tau) = c at h
        refine ⟨s, x, i, rfl, hx, hi, challengeAt_le f hc, fun j hj => ?_, ?_⟩
        · simp only [List.any_eq_true, bne_iff_ne, not_exists, not_and, Decidable.not_not] at hp
          refine hp _ (List.mem_drop_iff_getElem.2 ⟨j - i.cover.length, by simp; omega, ?_⟩)
          simp [Nat.add_sub_cancel' hj]
        · dsimp only
          rw [hz, hy]
          refine ⟨_, _, (yields_iff (det_recompute ..)).2 rfl, ?_⟩
          subst hG
          have h : F (.last (link _ _) μ 0) = s.row := eq_of_beq (α := BitVec 256) h
          rwa [link, recompute_pk] at h

theorem atMost_decrypt (l : List Nat) (done) (q : Nat) :
    ((each (fun _ => ask (S := O P) (.dec 0 0)) l done).bind fun a => .pure a.isEmpty).AtMost Call.isCipher q ↔
      l.length ≤ q := by
  induction l generalizing done q with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | cons a l ih =>
    refine ⟨fun h => ?_, fun h => ⟨by simp at h; omega, fun r => (ih _ _).2 (by simp at h; omega)⟩⟩
    have := (ih _ _).1 (h.2 (0 : Block))
    have := h.1
    simp; omega

theorem budgetCounts : BudgetCounts := by
  intro P hashes qp n q'
  have e (pk l q) : (decrypting (P := P) n pk l).AtMost Call.isCipher q ↔ n ≤ q :=
    (atMost_decrypt _ _ _).trans (by rw [List.length_range])
  refine ⟨fun ⟨h1, ⟨q, h2, h3⟩, h4⟩ => ⟨h1, ?_, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨n, fun _ _ _ => (e ..).2 (Nat.le_refl _), h2⟩, h3⟩⟩
  let pub : Pub P := ⟨⟨0, 0⟩, 0, .replicate _ (0, 0), ⟨.replicate _ 0, 0, 0⟩, .replicate _ 0, 0⟩
  have : (n : Rat) ≤ q := by
    exact_mod_cast (e ..).1 (h2 ⟨0, 0⟩ (.replicate qp (.replicate _ 0, pub, .replicate _ 0, [])) List.length_replicate)
  grind

/-! One session, with a test of the public part. -/

theorem one_session (f : Fns P) (test : Pub P → Bool) (triple) :
    (scheme P).probOthers f ((scheme P).zkGame triple 1 fun _ l => pure (l.all fun s => test s.2.1)) =
      ex f gen fun k => ex f (vec (bits 256) 1) fun R => ex f (sampleChallenge R[0]) fun ch =>
        ex f (triple k.1 k.2 ch) fun t => ind (test t.1 = true) := by
  show ex f _ accept = _
  simp only [Scheme.zkGame, bind_eq, pure_eq, ex_bind, ex_pure, vec]
  simp [accept, ind_ite]

theorem adv_ge (f : Fns P) (test : Pub P → Bool) {ε : Rat}
    (real : ∀ pk w salt root, test (ev (S := O P) f (preFrom pk w salt root)).1 = true)
    (ideal : ∀ pk salt (i : Indices P) z y free, avg (fun c => ind (test (rebuilt f pk salt i z c y free).1 = true)) ≤ ε) :
    1 - ε ≤ (scheme P).advZk f sim 1 fun _ l => pure (l.all fun s => test s.2.1) := by
  rw [Scheme.advZk, one_session, one_session]
  have real (pk w ch) : (ex f ((scheme P).realTriple pk w ch) fun t => ind (test t.1 = true)) = 1 := by
    simp only [Scheme.realTriple, pre, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_det (det_preFrom ..)]
    exact (avg_congr fun _ => (avg_congr fun _ => ind_true (real ..)).trans (avg_const 1)).trans (avg_const 1)
  have ideal (pk ch) : (ex f (sim pk ch) fun t => ind (test t.1 = true)) ≤ ε := by
    rw [ex_sim]
    refine expect_le _ fun i => avg_le fun salt => expect_le _ fun z => ?_
    have : Nonempty (Masked P) := ⟨⟨.replicate _ 0, 0, 0⟩⟩
    rw [avg_comm]
    refine avg_le fun y => ?_
    rw [avg_comm]
    exact avg_le fun free => ideal ..
  simp only [real, ex_const]
  have := expect_le (withFns f gen) fun k => expect_le (withFns f (vec (bits 256) 1)) fun R =>
    expect_le (withFns f (sampleChallenge R[0])) fun ch => ideal k.1 ch
  simp only [ex] at this ⊢
  grind

theorem avg_entry {n : Nat} (e : Fin n) (g : Com → Rat) : avg (fun c : Vector Com n => g c[e]) = avg g := by
  have := (Reg.restrict (β := Com) (pt := fun _ : Unit => e) fun _ _ _ => rfl).comp Reg.vecToFun fun φ => g (φ ())
  rw [this, ← avg_bij (fun (x : Com) (_ : Unit) => x) (fun _ _ h => congrFun h ()) fun φ => ⟨φ (), rfl⟩]

theorem coms_real (f : Fns P) (pk w salt root) {j} (hj : j < P.leaves) : ∃ k,
    (ev (S := O P) f (preFrom pk w salt root)).1.coms[j] =
      commitment ((leafLabels P salt (P.leaves + j)).map fun x => (f (.enc k x) : Block)) := by
  simp only [preFrom, prove, ev_bind, ev_pure', Vector.getElem_map, expand, ev_each, Vector.getElem_ofFn]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range' hj,
    Option.map_some, Option.getD_some, Nat.one_mul, List.lookup_nil, Option.elim_none, leafValues, ev_encAll]
  exact ⟨_, rfl⟩

theorem salt_real (f : Fns P) (pk w salt root) : (ev (S := O P) f (preFrom pk w salt root)).1.salt = salt := by
  simp only [preFrom, prove, ev_bind, ev_pure']

theorem equalBlocks : EqualBlocks := by
  intro P hashes
  have h (H : Hashes P) (E : Cipher 128 128) (hE : E.Valid) := adv_ge (P := P) ((cipherIn H).fns E)
    (fun pub => pub.coms.all fun c => c.1 != c.2) (ε := 1 - 1 / 2 ^ 128) (fun pk w salt root => by
      simp only [Vector.all_eq_true, bne_iff_ne]
      intro j hj
      obtain ⟨k, e⟩ := coms_real ((cipherIn H).fns E) pk w salt root hj
      rw [e]
      intro h
      have h : E.enc k (leafLabels P salt (P.leaves + j))[0] = E.enc k (leafLabels P salt (P.leaves + j))[1] := by
        simpa [commitment, cipherIn] using h
      have := congrArg (E.dec k) h
      rw [(hE k _).1, (hE k _).1, leafLabels_get, leafLabels_get] at this
      rw [ite_eq_left (by omega), ite_eq_left (by omega)] at this
      have hs := (small P).1
      have := label_inj (by omega) (by omega) this
      omega) fun pk salt i z y free => by
      let e : Fin P.tau := ⟨0, tau_pos P⟩
      refine Rat.le_trans (avg_mono (g := fun c => ind (¬c[e].1 = c[e].2)) fun c => ind_mono fun h => ?_) ?_
      · have := rebuilt_coms ((cipherIn H).fns E) pk salt i z c y free e
        simp only [Vector.all_eq_true', bne_iff_ne] at h
        exact h _ (Vector.mem_of_getElem? this)
      · rw [avg_entry e fun c => ind (¬c.1 = c.2), avg_prod]
        simp only [Toy.ind_not, Toy.avg_sub, avg_const, Toy.avg_eq_right]
        exact Rat.le_refl
  rw [← expect_const hashes (1 / 2 ^ 128)]
  refine expect_mono _ fun H => ?_
  rw [← expect_const (idealCipher 128 128) (1 / 2 ^ 128)]
  refine expect_mono_on (all_valid _ _) fun E hE => ?_
  have := h H E hE
  grind

theorem keylessCipher : KeylessCipher := by
  intro P H
  refine adv_ge _ (fun pub => pub.coms == .ofFn fun j => commitment (leafLabels P pub.salt (P.leaves + j)))
    (fun pk w salt root => ?_) fun pk salt i z y free => ?_
  · rw [beq_iff_eq, salt_real]
    ext j hj : 1
    obtain ⟨k, e⟩ := coms_real _ pk w salt root hj
    rw [e]; simp [commitment, cipherIn]
  · let e : Fin P.tau := ⟨0, tau_pos P⟩
    refine Rat.le_trans (avg_mono (g := fun c => ind (c[e] = commitment (leafLabels P salt (P.leaves + (i.get e * P.tau + e)))))
      fun c => ind_mono fun h => ?_) ?_
    · have := rebuilt_coms ((cipherIn H).fns ⟨fun _ x => x, fun _ x => x⟩) pk salt i z c y free e
      rw [beq_iff_eq, rebuilt_salt] at h
      rw [h, Vector.getElem?_ofFn, dite_eq_left (place_lt e.isLt (get_lt ..))] at this
      exact (Option.some.inj this).symm
    · rw [avg_entry e fun c => ind (c = _), avg_ind_eq]
      simp only [card_prod, card_bitVec]; exact Rat.le_refl

theorem randomIndicesUniform : RandomIndicesUniform := by
  intro P H
  rw [randomIndices]
  have hM' : ∀ x : BitVec 288, x.toNat < 2 ^ 288 := fun x => x.isLt
  have hM : ∀ x : BitVec 544, x.toNat < 2 ^ 544 := fun x => x.isLt
  generalize 2 ^ 288 = M', 2 ^ 544 = M at hM' hM ⊢
  have hv {l} (m) (g : Vector (BitVec l) m → Rat) : (vec (bits _) m).expect g = avg g := (isUnif_bits _).vec m g
  refine ⟨fun n xs hx g => ?_, fun n xs hx g => ?_,
    always_iff.2 (all_bind.2 (all_of_forall (fun T' => all_bind.2 (all_of_forall (fun T t x h' h => ?_) _)) _))⟩
  · simp only [bind_eq, pure_eq, expect_bind, expect_pure, hv, toBits_length, ite_true, ofBits_toBits, avg_const]
    exact Scheme.reg_entries hM' hx g
  · simp only [bind_eq, pure_eq, expect_bind, expect_pure, hv, toBits_length, ite_true, ofBits_toBits, avg_const]
    exact Scheme.reg_entries hM hx g
  · cases t <;> first | rfl | exact ite_eq_right (h.resolve_left fun e => e rfl) | exact ite_eq_right (h'.resolve_left fun e => e rfl)

theorem prfReductions : PrfReductions := by
  intro P qp D q hD B paths worst inMean
  have hs := shape P
  obtain ⟨h1, h2, -⟩ := zkFromPrf _ _ _ _ (tree P) (zeroFns P) sim P.tau P.depth qp D ((treeFits P).1 _) hs
  obtain ⟨h3, h4⟩ := (reductionCalls _ _ _ _ children leafValues Call.isCipher 2 11 worst qp (fun _ _ _ => encAll_calls _ _)
    fun _ _ _ => encAll_calls _ _).1 B (P.tau * P.depth) P.tau
    (treeAdv_names (tree P) qp D fun i => ⟨inner_le (hs i).1 (hs i).2.1, (hs i).2.2.1⟩) (treeAdv_calls gen_calls (fun _ => sel_calls _) hD)
  refine ⟨fun j => ⟨h1 j, h3 j, fun H => Rat.le_trans (mean_via (c := paths) qp (spends_of hD) uniform_world ?_) (le_of_eq' ?_)⟩,
    h2, h4, fun H => Rat.le_trans (mean_via (c := 0) qp (spends_of hD) uniform_world ?_) (le_of_eq' ?_)⟩
  · rintro i ⟨salt, cs⟩ -
    refine ⟨((resume_calls (a := 2) (b := 11) (fun _ _ _ => encAll_calls _ _) (fun _ _ _ => encAll_calls _ _)
      salt j _ cs).map _).mono ?_, (resume_format salt j _ cs).bind fun _ h => h⟩
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (inner_le (hs i).1 (hs i).2.1)) (Nat.mul_le_mul_right _ (hs i).2.2.1)
  · simp only [inMean]; push_cast; grind
  · rintro i ⟨salt, outs⟩ hf
    refine ⟨((atMost_mapList (n := 0) fun _ _ => (atMost_bits _ 0).map _).map _).mono (by omega),
      (all_tags _).bind fun _ h => ⟨h, List.map_fst_zip (Nat.le_of_eq (Eq.symm hf))⟩⟩
  · simp only [inMean, Nat.add_zero]

end Selection.Sdith
