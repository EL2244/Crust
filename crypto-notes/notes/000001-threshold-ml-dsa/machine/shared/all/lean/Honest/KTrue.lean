import Honest.KBase
/-! In an honest key generation all shares fit and all openings are true. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape
noncomputable section

theorem flatten_at {α : Type} : ∀ (L : List (List α)) {t : Nat} {e : α}, L.flatten[t]? = some e →
    ∃ r j, r < L.length ∧ (L.getD r [])[j]? = some e ∧ t = ((L.map List.length).take r).sum + j
  | [], _, _, h => by simp at h
  | l :: L, t, e, h => by
    rw [List.flatten_cons] at h
    by_cases c : t < l.length
    · rw [List.getElem?_append_left c] at h
      exact ⟨0, t, by simp, h, by simp⟩
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨r, j, a, b, d⟩ := flatten_at L h
      refine ⟨r + 1, j, by simpa using a, b, ?_⟩
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega
theorem getD_len {α : Type} (L : List (List α)) (r : Nat) : (L.map List.length).getD r 0 = (L.getD r []).length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases L[r]? <;> rfl
theorem addPad_at {F : Type} [Field F] {α : Type} (st : Lab → Id → Id → Nat → F) (l : Lab) (G : List Id) (i : Id) (L : List α)
    (g : α → F) {j : Nat} {e : α} (h : L[j]? = some e) : (addPad st l G i (L.map g)).getD j 0 = g e + padAt st l G i j := by
  simp [addPad, List.getD_eq_getElem?_getD, List.getElem?_zipIdx, h]
/-- The values of all dealt polynomials. -/
def valP (R : Par) (ω : Om) (v : Val) : FP := dealt R (stP ω) (PE.Snd.keptOf v) (PE.Snd.numOf v) 0
def valQ (R : Par) (ω : Om) (v : Val) : Fq := dealt R (stQ ω) (PE.Snd.keptOf v) (PE.Snd.numOf v) 0

variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .keygen)
omit h hk in
theorem nr_of {R : Par} (hk : R.kind = .keygen) : R.kind ≠ .reshare ∧ R.kind ≠ .batch := by rw [hk]; decide
include h hk
theorem prg_K (c0 : List Common) : PE.Prg R c0 := by
  have := PE.Plain.of_kg hk
  have g := good_keygen realC
  have f := keygen_fits realC (R.zp c0)
  have e : R.rounds c0 = ((keygen realC).run (R.zp c0) 0 (cnt3 0 0 0)).1 := PE.rounds_eq R c0
  refine ⟨fun x hx => ?_, keygen_placed.1, ?_, fun x hx p hp cs => rfl, ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    have := f.chain.reads (e ▸ hj)
    rw [(g.log _).1, keygen_counts.2.2.2] at this
    exact this
  · rw [e]; exact f.M_le
  · rw [e, PE.lens_eq, ← (g.run (R.zp c0) 0).1]; simp [Function.comp_def]
attribute [local irreducible] Par.rounds Par.zp play
theorem rcvH_eq (v : Val) : PE.rcvH R v = R.recv (PE.Snd.keptOf v) := by
  have := PE.Plain.of_kg hk
  rw [← PE.Snd.recv_eq (nr_of hk).1 v, hon_eq h]
/-- The shares after m > 0 replies fit the dealt values. -/
theorem fitP_K {m : Nat} (hm : 0 < m) {v : Val} (hv : PE.InP R v) :
    Fit ptP R.f (PE.rcvH R v) (fun j => R.shP (vw ω j) j ((play R A ω key sd m).tr j) v) (valP R ω v) := by
  have := PE.Plain.of_kg hk
  have hn : PE.Snd.numOf v < R.cntP (PE.Snd.keptOf v) := by
    unfold Par.cntP; rw [if_neg (nr_of hk).1]; cases v <;> exact hv
  refine ⟨dealt R (stP ω) (PE.Snd.keptOf v) (PE.Snd.numOf v), ?_, fun j hj => ?_, rfl⟩
  · have := dealt_poly (stP ω) h.1 (PE.Snd.keptOf v) (PE.Snd.numOf v)
    rwa [PE.deg_eq (nr_of hk).1] at this
  · rw [rcvH_eq h hk] at hj
    have := shP_true A ω key sd h (nr_of hk).2 hm _ hn hj
    rwa [PE.Snd.valOf_eq] at this
theorem fitQ_K {m : Nat} (hm : 0 < m) {v : Val} (hv : PE.InQ R v) :
    Fit ptQ R.f (PE.rcvH R v) (fun j => R.shQ (vw ω j) j ((play R A ω key sd m).tr j) v) (valQ R ω v) := by
  have := PE.Plain.of_kg hk
  have hn : PE.Snd.numOf v < R.cntQ (PE.Snd.keptOf v) := by
    unfold Par.cntQ; rw [if_neg (nr_of hk).1]; cases v <;> exact hv
  refine ⟨dealt R (stQ ω) (PE.Snd.keptOf v) (PE.Snd.numOf v), ?_, fun j hj => ?_, rfl⟩
  · have := dealt_poly (stQ ω) h.1 (PE.Snd.keptOf v) (PE.Snd.numOf v)
    rwa [PE.deg_eq (nr_of hk).1] at this
  · rw [rcvH_eq h hk] at hj
    have := shQ_true A ω key sd h (nr_of hk).2 hm _ hn hj
    rwa [PE.Snd.valOf_eq] at this
omit hk in
theorem shAtP_eq (m : Nat) (j : Id) : PE.shAtP R ω (stAt R A ω key sd m) j = R.shP (vw ω j) j ((play R A ω key sd m).tr j) := by
  unfold PE.shAtP; rw [viewAt_eq A ω key sd h]; rfl
omit hk in
theorem shAtQ_eq (m : Nat) (j : Id) : PE.shAtQ R ω (stAt R A ω key sd m) j = R.shQ (vw ω j) j ((play R A ω key sd m).tr j) := by
  unfold PE.shAtQ; rw [viewAt_eq A ω key sd h]; rfl
theorem secP_eq {m : Nat} (hm : 0 < m) {v : Val} (hv : PE.InP R v) : PE.secP R ω (stAt R A ω key sd m) v = valP R ω v := by
  have := PE.Plain.of_kg hk
  have a := PE.rcvH_facts h.1 (lt_P_q (Nat.le_refl 256)).1 v
  rw [PE.secP, if_pos hv, (fitP_K A ω key sd h hk hm hv).eq_interp a.1 a.2.1]
  simp only [shAtP_eq A ω key sd h]
theorem secQ_eq {m : Nat} (hm : 0 < m) {v : Val} (hv : PE.InQ R v) : PE.secQ R ω (stAt R A ω key sd m) v = valQ R ω v := by
  have := PE.Plain.of_kg hk
  have a := PE.rcvH_facts h.1 (lt_P_q (Nat.le_refl 256)).2 v
  rw [PE.secQ, if_pos hv, (fitQ_K A ω key sd h hk hm hv).eq_interp a.1 a.2.1]
  simp only [shAtQ_eq A ω key sd h]
/-- On D, all values in range fit. -/
theorem fitD_K {m : Nat} (hm : 0 < m) {v : Val} (hv : PE.InP R v) :
    Fit ptP R.f R.D (fun j => R.shP (vw ω j) j ((play R A ω key sd m).tr j) v) (valP R ω v) := by
  have := PE.Plain.of_kg hk
  have a := (PE.rcvH_facts h.1 (lt_P_q (Nat.le_refl 256)).1 v).2.2
  rw [hon_eq h] at a
  exact (fitP_K A ω key sd h hk hm hv).subset a
theorem places_K : R.places = R.S := by
  have := PE.Plain.of_kg hk
  unfold Par.places; rw [PE.N_plain R h.1 (nr_of hk).1, List.append_nil]
/-- All places send up to the echo locked. -/
theorem msg_K {r : Nat} (hr : r < 22) {i : Id} (hi : i ∈ R.S) :
    msg R A ω key sd r i = R.sendKB (vw ω i) i ((play R A ω key sd r).tr i) := by
  have := PE.Plain.of_kg hk
  have s : Sends R r i := ⟨by rw [places_K h hk]; exact hi,
    .inl (by rw [PE.stop_plain R, if_neg (nr_of hk).1, PE.k_kg hk]; omega)⟩
  unfold msg; rw [if_pos s, PE.send_plain R, if_neg (nr_of hk).1]
/-- A sum over S of terms that vanish outside D. -/
theorem sum_D {F : Type} [Field F] (g : Id → F) : lsum R.S (fun i => if i ∈ R.D then g i else 0) = lsum R.D g := by
  have n := PE.S_nodup h.1
  have e : R.S = R.D ++ R.S.drop (2 * R.f + 1) := by
    have := PE.Plain.of_kg hk
    rw [PE.D_eq (nr_of hk).1, List.take_append_drop]
  rw [e] at n
  have a : lsum (R.S.drop (2 * R.f + 1)) (fun i => if i ∈ R.D then g i else 0) = 0 :=
    (lsum_congr fun i hi => if_neg fun x => (List.nodup_append.1 n).2.2 i x i hi rfl).trans (lsum_zero _)
  have b : lsum R.D (fun i => if i ∈ R.D then g i else 0) = lsum R.D g := lsum_congr fun i hi => if_pos hi
  conv => lhs; rw [e]
  rw [lsum_append]
  generalize R.D = D at *
  rw [a, b]; grind
/-- The Sum of round r + 3 holds the true values of its relations. -/
theorem sum_K {r : Nat} (hr : r < 14) {j : Nat} {e : Ent FP} (he : ((R.rounds (play R A ω key sd 21).cs).getD r [])[j]? = some e) :
    (comAt R A ω key sd (r + 1)).sum.p.getD j 0 = e.rel.eval fun p => valP R ω (keygenPlace p) := by
  have := PE.Plain.of_kg hk
  have g := prg_K h hk (play R A ω key sd 21).cs
  have hj : j < R.lens.getD r 0 := by
    rw [← g.lens, getD_len]; exact (List.getElem?_eq_some_iff.1 he).1
  have hm : e ∈ (R.rounds (play R A ω key sd 21).cs).flatten := by
    have x := List.mem_of_getElem? he
    rw [List.getD_eq_getElem?_getD] at x
    cases y : (R.rounds (play R A ω key sd 21).cs)[r]? with
    | none => rw [y] at x; simp at x
    | some l => rw [y] at x; exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? y, x⟩
  have k := PE.k_kg hk
  have sl : (R.sumLen (r + 1)).1 = R.lens.getD r 0 := by
    unfold Par.sumLen; rw [if_neg (nr_of hk).1, if_neg (PE.npk R), if_pos (by omega)]; rfl
  have rt : (R.rounds (play R A ω key sd (r + 1)).cs).getD r [] = (R.rounds (play R A ω key sd 21).cs).getD r [] := by
    rw [← cs_take R A ω key sd (show r + 1 ≤ 21 by omega)]; exact PE.round_take h.1 _ (r + 1)
  have fit := Rel.fit (mapR keygenPlace e.rel) (pt := ptP) (d := R.f) (S := R.D)
    (sh := fun v j => R.shP (vw ω j) j ((play R A ω key sd (r + 1)).tr j) v) (val := valP R ω) fun v hv => by
      have : ∃ p, e.rel.Reads p ∧ keygenPlace p = v := mapR_reads hv
      obtain ⟨p, a, rfl⟩ := this
      exact fitD_K A ω key sd h hk (by omega) (g.low (g.reads e hm p a)).in
  have tot := sum_true (PE.distinct_sub h.1 (lt_P_q (Nat.le_refl 256)).1 (PE.D_nodup h.1) (PE.D_sub h.1))
    (by have := PE.D_len h.1; omega) fit Fin.val fun a b => stP ω (.show (r + 1 + 2)) a b j
  rw [mapR_eval] at tot
  rw [com_sum, ← tot, ← sum_D h hk, places_K h hk]
  simp only [sumV]
  rw [PE.Snd.tab_getD _ _ (by rw [sl]; exact hj)]
  refine lsum_congr fun i hi => ?_
  rw [msg_K A ω key sd h hk (by omega) hi]
  unfold Par.sendKB
  simp only [tr_len, k]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  by_cases c : i ∈ R.D
  · simp only [if_pos c, Par.reveal, tr_com, List.length_map, tr_len, Nat.add_sub_cancel]
    have ln : (play R A ω key sd (r + 1)).cs.length = r + 1 := by rw [cs_eq]; simp [tab]
    rw [ln, Nat.add_sub_cancel, rt, addPad_at _ _ _ _ _ _ he, (reads_p ω i).padAt, Par.wt, if_pos c]
    rfl
  · simp only [if_neg c]; rfl
theorem zp_K {r j : Nat} (hr : r < 14) (hj : j < R.lens.getD r 0) :
    R.zp (play R A ω key sd 21).cs ((R.lens.take r).sum + j) = (comAt R A ω key sd (r + 1)).sum.p.getD j 0 := by
  have ln : (play R A ω key sd 21).cs.length = 21 := by rw [cs_eq]; simp [tab]
  rw [← cs_get R A ω key sd (show r + 1 < 21 by omega)]
  unfold Par.zp
  rw [PE.rowOf_at _ _ r j (by simp; omega) hj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  rw [Nat.add_comm 1 r, List.getElem?_eq_getElem (by omega)]; rfl
theorem true_K : PE.TrueOn R (play R A ω key sd 21).cs (valP R ω) := by
  have := PE.Plain.of_kg hk
  have g := prg_K h hk (play R A ω key sd 21).cs
  intro t e he
  obtain ⟨r, j, a, b, rfl⟩ := flatten_at _ he
  have hr : r < 14 := by
    have := congrArg List.length g.lens
    rw [List.length_map, PE.lens_len] at this; omega
  have hj : j < R.lens.getD r 0 := by
    rw [← g.lens, getD_len]; exact (List.getElem?_eq_some_iff.1 b).1
  rw [g.lens, Nat.zero_add, zp_K A ω key sd h hk hr hj, sum_K A ω key sd h hk hr b]
  rfl
theorem good_K : PE.Good R ω (stAt R A ω key sd 22) (play R A ω key sd 21).cs := by
  have := PE.Plain.of_kg hk
  have g := prg_K h hk (play R A ω key sd 21).cs
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩
  · simp only [shAtP_eq A ω key sd h]; exact (fitP_K A ω key sd h hk (by omega) hv).cons
  · simp only [shAtQ_eq A ω key sd h]; exact (fitQ_K A ω key sd h hk (by omega) hv).cons
  · exact (g.trueOn fun p hp => secP_eq A ω key sd h hk (by omega) (g.low hp).in).2 (true_K A ω key sd h hk)
end
end E2E.Hon
