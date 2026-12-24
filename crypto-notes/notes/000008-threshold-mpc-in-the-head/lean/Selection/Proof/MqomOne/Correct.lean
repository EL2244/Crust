import Selection.Proof.MqomOne.Law
/-! Correctness, for real and for simulated triples. -/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params} {α : Type}

theorem search_spec (f : Fns P) {id n nonce i} (h : ev f (search id n) = some (nonce, i)) :
    ev f (deriveChallenge id nonce) = some i := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [search, ev_bind] at h
    split at h
    · cases h; assumption
    · exact ih h

theorem det_encode (pub a id y) : Deterministic (encode (P := P) pub a id y) := by
  refine det_bind (det_search _ _) fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact det_bind (det_path _ _ _ _) fun _ => trivial
theorem det_verify (pk σ) : Deterministic (verify (P := P) pk σ) := by
  have h {α : Type} {p : Prog (O P) α} (hp : Deterministic p) :=
    det_lift (fun q => det_ask (S := VerSig (O P) 2 256 1 256) (.other q)) hp
  cases σ with
  | none => trivial
  | some σ =>
    refine det_bind (h (det_deriveChallenge _ _)) fun r => ?_
    cases r with
    | none => trivial
    | some i =>
      exact det_bind (h (det_expandPath _ _ _ _)) fun _ => det_bind (h (det_fromSeeds _ _ _ _ _ _ _)) fun _ =>
        det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => trivial

theorem openCount_mask (i : Indices P) : leafCount P ≤ (mask i).openCount + P.tau := by
  have h0 : 0 < P.tau := by have := two_le_tau (P := P); omega
  have h1 := List.length_eq_countP_add_countP (· == false) (l := (mask i).toList)
  rw [Heap.length_toList, size_shape] at h1
  have h2 : (mask i).toList.countP (fun a => decide ¬((a == false) = true)) ≤ P.tau := by
    rw [mask, Heap.toList_ofFn, List.countP_map, List.countP_eq_length_filter]
    refine Nat.le_trans (List.Nodup.length_le_of_subset (l₂ := (List.range P.tau).map fun e =>
      P.tau * (i.getD e 0).toNat + e) ((List.nodup_range' ..).sublist List.filter_sublist) fun j hj => ?_) (by simp)
    have := (List.mem_filter.1 hj).2
    simp only [Function.comp, beq_false, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq, decide_eq_true_eq] at this
    exact List.mem_map.2 ⟨j % P.tau, List.mem_range.2 (Nat.mod_lt _ h0), by rw [this, Nat.div_add_mod]⟩
  rw [Heap.openCount, List.count]; omega

theorem pathLength : PathLength := by
  intro P (f : Fns P) salt i z p spare hc h
  rw [yields_iff (det_path ..)] at h
  have := (expandPath_path f salt (mask i) z (tOpen P - (mask i).cover) []).2
  have h1 := openCount_mask i
  have h2 : tOpen P + P.tau ≤ leafCount P := by cases P <;> decide
  simp only [h] at this; omega

variable (F : (scheme P).Functions)

def othersOf : Fns P := fun q => F (.other q)

theorem ev_others (p : Prog (O P) α) : ev F ((scheme P).others p) = ev (othersOf F) p := ev_lift _ p
theorem ex_others (p : Prog (O P) α) (g) : ex F ((scheme P).others p) g = ex (othersOf F) p g :=
  ex_lift _ (fun _ => rfl) p g
theorem det_others {p : Prog (O P) α} (hp : Deterministic p) : Deterministic ((scheme P).others p) :=
  det_lift (fun q => det_ask (S := (scheme P).All) (.other q)) hp

def presigId (pub : Pub P) (a : Vector K 4) : Bits :=
  toBits (n := 256) (F (.g 1 (link 1 pub (toBits (n := 256) (F (.g 0 (link 0 pub (vecBits a))))))))

theorem ev_inp (pub a) : ev F ((scheme P).inp pub a) = presigId F pub a := by
  have : List.finRange (scheme P).d = [0, 1] := rfl
  simp only [Scheme.inp, this, Scheme.chain, ev_bind, ev_pure]; rfl
theorem det_inp (pub a) : Deterministic ((scheme P).inp pub a) := fun _ _ => trivial
def lastOf (ι μ : Bits) : BitVec 256 := F (.last ι μ 0)

theorem ev_row (ι μ) : ev F ((scheme P).row ι μ) = (#v[lastOf F ι μ] : Vector (BitVec 256) 1) := rfl
theorem det_row (ι μ) : Deterministic ((scheme P).row ι μ) := fun _ => trivial
theorem det_sample (id) : Deterministic (sampleChallenge (P := P) id) := det_search _ _
theorem sample_spec (f : Fns P) {id nonce i} (h : ev f (sampleChallenge id) = some (nonce, i)) :
    ev f (deriveChallenge id nonce) = some i := search_spec f (n := 2 ^ 32) h
theorem det_challenge (pub a μ) : Deterministic ((scheme P).challenge pub a μ) :=
  det_bind (det_inp _ _) fun _ => det_bind (det_row _ _) fun _ => det_bind (det_others (det_search _ _)) fun _ => trivial
theorem det_check (pk μ σ) : Deterministic ((scheme P).check pk μ σ) :=
  det_lift (fun q => by cases q <;> exact det_ask (S := (scheme P).All) _) (det_verify _ _)
theorem det_fin (p μ) : Deterministic ((scheme P).fin p μ) :=
  det_bind (det_challenge _ _ _) fun _ => det_others (det_encode _ _ _ _)

attribute [local irreducible] sampleChallenge recompute deriveChallenge fromSeeds expandPath path preFrom link

theorem ev_check (pk : PK P) (μ) (σ : Signature P) {i} (h : ev (othersOf F) (deriveChallenge σ.id σ.nonce) = some i) :
    ev F ((scheme P).check pk μ (some σ)) =
      let r := ev (othersOf F) (fromSeeds pk σ.salt i (ev (othersOf F)
        (expandPath σ.salt (mask i) σ.path.toList (tOpen P - (mask i).cover))).1 σ.coms σ.aux σ.α₁)
      (lastOf F (presigId F r.1 r.2) μ == σ.id) := by
  rw [Scheme.check, ev_lift]
  generalize hG : (fun q => ev F _) = G
  have h1 {α : Type} (p : Prog (O P) α) :
      ev G (p.lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)) = ev (othersOf F) p := by
    rw [ev_lift, ← hG]; rfl
  show ev G (verify pk (some σ)) = _
  rw [verify, ev_bind, h1, h]
  dsimp only
  rw [ev_bind, h1, ev_bind, h1]
  subst hG; rfl

theorem cover_le (f : Fns P) {id nonce i} (h : ev f (deriveChallenge id nonce) = some i) : (mask i).cover ≤ tOpen P := by
  unfold deriveChallenge at h
  rw [ev_bind, ev_pure] at h
  exact of_decide_eq_true (Option.filter_eq_some_iff.1 h).2

theorem check_encode (pk : PK P) (μ salt z c aux α₁) {id : BitVec 256} {n i}
    (h : ev (othersOf F) (sampleChallenge id) = some (n, i)) :
    let r := ev (othersOf F) (recompute pk salt i z c aux α₁)
    ev F ((scheme P).check pk μ (ev (othersOf F) (encode r.1 r.2 id z))) =
      (lastOf F (presigId F r.1 r.2) μ == id) := by
  intro r
  obtain ⟨-, h2, h3, h4, h5⟩ := copies_recompute (othersOf F) pk salt i z c aux α₁
  have hc := cover_le _ (sample_spec _ h)
  have hp := expandPath_path (othersOf F) salt (mask i) z (tOpen P - (mask i).cover)
  generalize hq : ev (othersOf F) (path salt (mask i) z (tOpen P - (mask i).cover)) = q at hp
  have : ev (othersOf F) (encode r.1 r.2 id z) = some ⟨id, salt, n, .ofFn fun j => q.1.getD j 0, c, aux, α₁⟩ := by
    simp only [encode, ev_bind, h, ev_pure, r, h2, h3, h4, h5, hq]
  have hl : (Vector.ofFn fun j : Fin (tOpen P) => q.1.getD j 0).toList =
      q.1 ++ .replicate (tOpen P - q.1.length) 0 := by
    have := (hp []).2.1
    apply List.ext_getElem (by simp; omega); intro j h1 h2
    simp [List.getElem_append]; split <;> simp [*]
  rw [this, ev_check F pk μ _ (sample_spec _ h), hl, (hp _).1]
  simp only [r]
  unfold recompute
  rw [ev_bind]; rfl

theorem ev_challenge (pub : Pub P) (a : Vector K 4) (μ) : (ev F ((scheme P).challenge pub a μ)) =
    (#v[lastOf F (presigId F pub a) μ], ev (othersOf F) (sampleChallenge (lastOf F (presigId F pub a) μ))) := by
  simp only [Scheme.challenge, ev_bind, ev_pure, ev_others, ev_inp, ev_row]; rfl

theorem ev_fin (p : (scheme P).Presig) (μ) : ev F ((scheme P).fin p μ) =
    ev (othersOf F) (encode p.1 p.2.1 (lastOf F (presigId F p.1 p.2.1) μ)
      ((scheme P).phi (ev (othersOf F) (sampleChallenge (lastOf F (presigId F p.1 p.2.1) μ))) p.2.2)) := by
  rw [Scheme.fin, ev_bind, ev_challenge]
  exact ev_others ..

theorem prob_eq_one {p : Prog (scheme P).All Bool} (h : ex F p (fun b => if b then 1 else 0) = 1) :
    (scheme P).probWith F p = 1 := h

theorem correct_preFrom {pk w} (hk : KeyPair (othersOf F) pk w) (salt roots μ) :
    let p := ev (othersOf F) (preFrom pk w salt roots)
    ((ev F ((scheme P).challenge p.1 p.2.1 μ)).2.isNone || ev F ((scheme P).check pk μ (ev F ((scheme P).fin p μ)))) =
      true := by
  intro p
  rw [ev_fin, ev_challenge]
  generalize hs : ev (othersOf F) (sampleChallenge _) = ch
  match ch with
  | none => rfl
  | some (n, i) =>
    obtain ⟨z, β, c, θw, θv, hz, hp⟩ : ∃ z β c θw θv, z.length = (mask i).cover ∧
        p = ev (othersOf F) (preWith pk w salt i z β c θw θv) :=
      ⟨_, _, _, _, _, Heap.length_opened .., preFrom_eq _ pk w salt i roots⟩
    rw [hp, ev_preWith] at hs ⊢
    have := check_encode F pk μ salt z c ((linesWith (othersOf F) pk w salt i z c θw θv).map (·.aux))
      ((linesWith (othersOf F) pk w salt i z c θw θv).map (·.α₁)) hs
    rw [ev_recompute, evalLines_linesWith salt i _ _ hk] at this
    rw [phi_table, opened_fill _ _ _ _ hz]
    exact Bool.or_eq_true_iff.2 (.inr (this.trans (beq_self_eq_true _)))

theorem correct : Correct := by
  intro P F μ
  apply prob_eq_one
  simp only [ex_bind, ex_others, ex_gen, pre, ex_block, ex_det (det_preFrom ..), ex_pure,
    ex_det (det_challenge _ _ _), ex_det (det_fin _ _), ex_det (det_check _ _ _)]
  exact (avg_congr fun w => (avg_congr fun seed => (avg_congr fun salt => (avg_congr fun roots =>
    ite_eq_left (correct_preFrom F (keyPair_gen _ w seed) salt roots μ)).trans
    (avg_const 1)).trans (avg_const 1)).trans (avg_const 1)).trans (avg_const 1)

theorem simulatedVerifies : SimulatedVerifies := by
  intro P F pk μ R
  apply prob_eq_one
  simp only [ex_bind, ex_others, ex_det (det_sample _), ex_sim, ex_pure, ex_det (det_inp _ _),
    ex_det (det_row _ _), ex_det (det_check _ _ _)]
  generalize hs : ev (othersOf F) (sampleChallenge _) = ch
  match ch with
  | none => simp [ex_const]
  | some (n, i) =>
    refine (avg_congr fun salt => (avg_congr fun z => (avg_congr fun c => (avg_congr fun aux =>
      (avg_congr fun α₁ => (ex_det (det_encode ..) _).trans (ite_eq_left ?_)).trans
      (avg_const 1)).trans (avg_const 1)).trans (avg_const 1)).trans (avg_const 1)).trans (avg_const 1)
    refine Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((check_encode F pk μ salt z.toList c _ α₁ hs).trans ?_)))
    rw [ev_inp, ev_row, Vector.getElem?_eq_getElem Nat.zero_lt_one, Vector.getElem?_eq_getElem Nat.zero_lt_one]
    rfl

end Selection.MqomOne
