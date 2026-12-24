import Refine.Nunatak.Proof.Keygen.RoundsOpen
/-! # Round 8: taking t, and the echoes -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {x : nunatak.keygen.Keygen} {P : Party → Bytes}
theorem run_takeT {ext M} {y₁ y₂ : Vec 6 Fq} (h₁ : run H own (st.tPiece ext M (st.me + 1)) = some y₁)
    (h₂ : run H own (st.tPiece ext M (st.me + 2)) = some y₂) {value tag : Bytes} (lv : value.length = 4416) (lt : tag.length = 32) :
    run H own (st.takeT ext M (readT true value) (readT false tag)) =
      if tag ≠ .ofFn (H.mac (openKey H st st.me 1) (label "open") value) then none else
        (unpackQ (6 * 256) value 0).map fun v => y₁ + y₂ + v := by
  unfold PState.takeT
  rw [readT_true, readT_false]
  cases u : unpackQ (6 * 256) value 0 with
  | none => simp
  | some v =>
    have e : packQ v = value := by
      rw [packQ_unpackQ u (by decide) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have i : read32 tag = read32 (.ofFn (H.mac (openKey H st st.me 1) (label "open") value)) ↔
        tag = .ofFn (H.mac (openKey H st st.me 1) (label "open") value) := by
      rw [read32_eq_iff lt.ge, List.take_of_length_le lt.le, str32_read32' (by simp)]
    simp only [Option.elim, run_bind, run_valuesAt, run_macT, run_need, Option.bind_some, e, i, h₁, h₂, run_pure, Option.map_some,
      ne_eq, ite_not]
    split
    · rw [Option.bind_some, add_assoc, add_comm]
    · rfl
theorem takes_last (h : Holds H own x st) (s : st.stage = 8) : ∃ st₁ : State H,
    run H own (([st.roles 1, st.roles 2].filter (· ≠ st.me)).foldlM (fun (y : State H) j => do
      pure (← y.take 7 j (inbox H own st P)).2) st) = some st₁ ∧ Agree 7 st st₁ ∧ st₁.kept = st.kept ∧ st₁.fresh = st.fresh ∧
      ∀ j ≠ st.me, j ≠ st.roles 0 → st₁.got 7 j = some (bodyAt H st P j) := by
  have tk {st₁ j} (A : Agree 7 st st₁) (z : j ≠ st.me) (d : j ≠ st.roles 0) := take_ok (P := P) h s (by omega) A z
    (by by_cases y : j = st.me + 1 <;> simp [bodyLength, z, d, openedT, y] <;> simpa [← y] using d) fun _ => .inl ((heldFrom_le _ _).trans (by omega))
  have n (a b : Role) (e : st.role = a) (o : b ≠ a) : st.roles b ≠ st.me := (role_iff a).1 e ▸ roles_ne o
  have A (j) := (Agree.refl 7 st).keep le_rfl j (bodyAt H st P j)
  rcases role_cases st with e | e | e
  · refine ⟨_, ?_, (A (st.roles 1)).keep le_rfl (st.roles 2) (bodyAt H st P (st.roles 2)), rfl, rfl, fun j z d => ?_⟩
    · simp only [List.filter_cons, n 0 1 e (by decide), n 0 2 e (by decide), ne_eq, not_false_eq_true, decide_true, if_true,
        List.filter_nil, List.foldlM_cons, List.foldlM_nil, run_bind, run_pure, Option.bind_some,
        tk (Agree.refl 7 st) (n 0 1 e (by decide)) (roles_ne (by decide)), tk (A _) (n 0 2 e (by decide)) (roles_ne (by decide))]
    · induction j using each_role st
      exacts [absurd rfl d, by rw [keep_got_ne _ (.inr (roles_ne (by decide))), keep_got], keep_got ..]
  · refine ⟨_, ?_, A (st.roles 2), rfl, rfl, fun j z d => ?_⟩
    · simp only [List.filter_cons, n 1 2 e (by decide), ← (role_iff 1).1 e, ne_eq, not_false_eq_true, decide_true, if_true,
        not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.foldlM_cons, List.foldlM_nil, run_bind,
        run_pure, Option.bind_some, tk (Agree.refl 7 st) (n 1 2 e (by decide)) (roles_ne (by decide))]
    · induction j using each_role st
      exacts [absurd rfl d, absurd ((role_iff 1).1 e).symm z, keep_got ..]
  · refine ⟨_, ?_, A (st.roles 1), rfl, rfl, fun j z d => ?_⟩
    · simp only [List.filter_cons, n 2 1 e (by decide), ← (role_iff 2).1 e, ne_eq, not_false_eq_true, decide_true, if_true,
        not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.foldlM_cons, List.foldlM_nil, run_bind,
        run_pure, Option.bind_some, tk (Agree.refl 7 st) (n 2 1 e (by decide)) (roles_ne (by decide))]
    · induction j using each_role st
      exacts [absurd rfl d, keep_got .., absurd ((role_iff 2).1 e).symm z]
theorem last_piece_loop_spec {me d : Usize} {m D : Party} (hm : me.val = m) (hd : d.val = D) (w : nunatak.keygen.Work)
    (parts t : Std.Array (alloc.vec.Vec U8) 3#usize) :
    nunatak.keygen.Keygen.last_piece_loop ⟨0#usize, 3#usize⟩ me w d parts t ⦃ w' t' => w' = w ∧ ∀ j : Party, j ≠ m →
      (t'.val[j.val]!).val = (if j = D then w.early.val[D.val]! else parts.val[j.val]!).val ⦄ := by
  unfold nunatak.keygen.Keygen.last_piece_loop
  refine index_loop _ (fun k y => ∀ j : Party, j.val < k → j ≠ m →
    (y.val[j.val]!).val = (if j = D then w.early.val[D.val]! else parts.val[j.val]!).val) _ _ _ t (by simp)
    (fun _ h => by simp at h) ?_ ?_
  · intro i it it' y hi e hy
    obtain ⟨p, hp⟩ : ∃ p : Party, i.val = p := ⟨⟨i.val, hi⟩, rfl⟩
    have lt := party_lt hp
    have put (v : alloc.vec.Vec U8) (hv : v.val = (if p = D then w.early.val[D.val]! else parts.val[p.val]!).val) (j : Party)
        (l : j.val < i.val + 1) (n : j ≠ m) : (((y.set i y.val[i.val]!).set i v).val[j.val]!).val =
          (if j = D then w.early.val[D.val]! else parts.val[j.val]!).val := by
      simp only [get3 _ lt]
      by_cases c : j.val = i.val
      · obtain rfl : j = p := Fin.ext (c.trans hp)
        rw [if_pos c, hv]
      · rw [if_neg c, if_neg c, hy j (by omega) n]
    have skip (z : p = m) (j : Party) (l : j.val < i.val + 1) (n : j ≠ m) := hy j (by
      have : j.val ≠ i.val := fun c => n ((Fin.ext (c.trans hp)).trans z)
      omega) n
    simp only [nunatak.keygen.Keygen.last_piece_loop.body, e, bind_tc_ok, uncurry_apply_pair, usize_iff hp hd, bne_iff hm hd,
      bne_iff hp hm, read3 _ lt, read3 _ (party_lt hd), to_vec_eq, assert3 lt, borrow3 _ lt, write3 _ lt]
    by_cases a : p = D <;> by_cases z : p = m
    · rw [if_pos a, if_neg (not_not.2 (z.symm.trans a)), if_neg (not_not.2 z), spec_ok]
      exact ⟨_, rfl, skip z⟩
    · rw [if_pos a, if_pos (fun c => z (a.trans c.symm)), spec_ok]
      exact ⟨_, rfl, put _ (by rw [if_pos a, vec_mk_val, deref_val, hd])⟩
    · rw [if_neg a, if_neg (not_not.2 z), spec_ok]
      exact ⟨_, rfl, skip z⟩
    · rw [if_neg a, if_pos z, spec_ok]
      exact ⟨_, rfl, put _ (by rw [if_neg a, vec_mk_val, deref_val, hp])⟩
  · intro it it' y e hy
    simp only [nunatak.keygen.Keygen.last_piece_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, fun j => hy j j.isLt⟩

variable [nunatak.Ext] (R : Runs H)
include R
theorem acts_eight : Acts H 8 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, pcs, w, rho, tt, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 8 := by rw [F.step, h.place.2.1, s]
  have M : st.step noExt expandA (inbox H own st P) = st.round₈ noExt expandA (inbox H own st P) := by simp only [PState.step, s]
  obtain ⟨st₁, tk, A, kept, fresh, got⟩ := takes_last (P := P) h s
  obtain ⟨S, hS⟩ := h.piecesOf (by omega)
  obtain ⟨ρ, u, hρ, c, -⟩ := h.rho (by split <;> omega)
  have ht := (c (by omega)).eq (run_ownT (fun p n => (hS p n).1) (Agree.refl 4 st) le_rfl ρ)
  have u₁ : run H own (st₁.rhoNow noExt) = some ρ := (congrArg _ (A.rhoNow (by split <;> omega))).trans u
  let O (j : Party) : Bytes := if j = st.roles 0 then early H x st else P j
  have len (j) (n : j ≠ st.me) : (O j).length = openedT j st.me := by
    simp only [O]
    split
    · rename_i d
      exact d ▸ (h.earlyT (fun e => n (d.trans ((role_iff 0).1 e).symm)) s).1
    · rw [hp.length s]; simp [bodyLength, *]
  have l₁ : (O (st.me + 1)).length = 4416 := by rw [len _ (next_ne _).1, openedT, if_pos rfl]
  have l₂ : (O (st.me + 2)).length = 32 := by rw [len _ (next_ne _).2.1, openedT, if_neg (next_ne _).2.2]
  have rc {st₂ : State H} (A₂ : Agree 8 st₁ st₂) :
      run H own st₂.tReceived = some (readT true (O (st.me + 1)), readT false (O (st.me + 2))) := by
    have := run_tReceived (own := own) (st := st₂) (fun j => readT (j = st.me + 1) (O j)) fun j n => by
      rw [A₂.me, A.me] at n
      rw [A₂.roles, A.roles]
      by_cases d : j = st.roles 0
      · obtain ⟨-, y, g⟩ := h.earlyT (fun e => n (d.trans ((role_iff 0).1 e).symm)) s
        exact .inr ⟨y, by simp only [O, d, if_true]; rw [A₂.got 6 (by omega), A.got 6 (by omega)]; exact g⟩
      · refine .inl ?_
        simp only [O, d, if_false]
        rw [A₂.got 7 (by omega), got j n d, bodyAt, s]; rfl
    simpa only [A₂.me, A.me, decide_true, (next_ne st.me).2.2, decide_false] using this
  have tp {st₂ : State H} (A₂ : Agree 4 st st₂) :
      run H own (st₂.takeT noExt (expandA ρ) (readT true (O (st.me + 1))) (readT false (O (st.me + 2)))) =
        if O (st.me + 2) ≠ .ofFn (H.mac (openKey H st st.me 1) (label "open") (O (st.me + 1))) then none else
          (unpackQ (6 * 256) (O (st.me + 1)) 0).map fun v =>
            tOf (expandA ρ) (S (st.me + 1)) + tOf (expandA ρ) (S (st.me + 2)) + v := by
    rw [show openKey H st st.me 1 = openKey H st₂ st₂.me 1 by simp only [openKey, A₂.me, A₂.keys, A₂.sid]]
    exact run_takeT (by rw [A₂.me]; exact run_tPiece (fun p n => (hS p n).1) A₂ le_rfl _ (next_ne _).1)
      (by rw [A₂.me]; exact run_tPiece (fun p n => (hS p n).1) A₂ le_rfl _ (next_ne _).2.1) l₁ l₂
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) ([st.roles 1, st.roles 2].filter (· ≠ st.me)) fun j n => by
    induction j using each_role st <;> simp [s, bodyLength, n, roles_iff, openedT] <;> split <;> simp
  have rf : refusal H own st (early H x st) P = if O (st.me + 2) = .ofFn (H.mac (openKey H st st.me 1) (label "open")
    (O (st.me + 1))) then .Malformed else .Key := by simp only [refusal, s, O]
  have tk₁ := tp (A.mono (by omega))
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  unfold nunatak.keygen.Keygen.last_piece
  simp only [parts_wiped, bind_assoc]
  step as ⟨t₀, h₀⟩
  refine spec_bind (last_piece_loop_spec K.party hr.1 x'.work parts t₀) ?_
  rintro ⟨_, t₁⟩ ⟨rfl, h₁⟩
  simp only [uncurry_apply_pair]
  have rd {i : Usize} {j : Party} (hi : i.val = j) (n : j ≠ st.me) : bytes (t₁.val[i.val]!).deref.val = O j := by
    rw [deref_val, hi, h₁ j n]
    simp only [O]
    split
    · rw [w]; rfl
    · exact (hp j).1
  obtain ⟨i, hi, k₂⟩ := succ_eq (β := _) K.party 1#usize 1 rfl
  rw [k₂, read3 _ (party_lt hi), bind_tc_ok]
  obtain ⟨i', hi', k₃⟩ := succ_eq (β := _) K.party 2#usize 2 rfl
  rw [k₃, read3 _ (party_lt hi'), bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (take_t_spec R K ((congrArg (bytes ·.val) rho).trans hρ) (show Below q x'.t.val _ from tt.symm ▸ ht) _ _
    (by rw [← bytes_length, rd hi (next_ne _).1, l₁])
    fun e => by rw [F.job.trans job] at e; cases e) ?_
  rintro ⟨r, x₁⟩ g
  simp only [uncurry_apply_pair, uncurry'_pair, bind_tc_ok, rd hi (next_ne _).1, rd hi' (next_ne _).2.1,
    eq_false (show x'.job ≠ .Import by rw [F.job.trans job]; exact nofun), false_and, if_false] at g ⊢
  have bad (e : run H own (st₁.takeT noExt (expandA ρ) (readT true (O (st.me + 1))) (readT false (O (st.me + 2)))) = none) :
      run H own (st.step noExt expandA (inbox H own st P)) = none := by
    simp only [M, PState.round₈, run_bind, ex, tk, u₁, rc (Agree.refl 8 st₁), e, Option.bind_some, Option.bind_none]
  by_cases tag : O (st.me + 2) = .ofFn (H.mac (openKey H st st.me 1) (label "open") (O (st.me + 1)))
  swap
  · rw [if_pos tag] at g tk₁
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (bad tk₁) (by rw [rf, if_neg tag])
  rw [if_neg (not_not.2 tag)] at g tk₁
  cases v : unpackQ (6 * 256) (O (st.me + 1)) 0 with
  | none =>
    simp only [v] at g tk₁
    simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
    exact post_err (bad tk₁) (by rw [rf, if_pos tag])
  | some y =>
    simp only [v, Option.map_some] at g tk₁
    obtain ⟨rfl, t, pk, t0, rfl, g₁, g₂, g₃⟩ := g
    have K₂ : Keyed H { x' with t := t, pk := pk, t0 := t0 } st₁ := (K.agree A).fixed ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok]
    step with echo_spec R K₂ ((congrArg (bytes ·.val) rho).trans hρ) (S := S) (fun p n => pcs ▸ (hS p (A.me ▸ n)).2) g₁ as ⟨out, ho⟩
    have A₂ := (Agree.refl 8 st₁).stage 9
    have aft : After H own { x' with t := t, pk := pk, t0 := t0 } { st₁ with stage := 9 } :=
      h.late T s (by omega) (by omega) (A.stage 9) rfl kept fresh ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
        (fun _ _ => by omega) (fun _ _ => by omega) fun _ => ⟨ρ, u₁, (congrArg (bytes ·.val) rho).trans hρ, fun y => by simp at y, fun _ => ⟨_, by
          rw [Option.mem_def, wholeT, run_bind, rc A₂, Option.bind_some, tp ((A.stage 9).mono (by omega)), if_neg (not_not.2 tag), v,
            Option.map_some], g₁, g₂, g₃⟩⟩
    generalize tOf (expandA ρ) (S (st.me + 1)) + tOf (expandA ρ) (S (st.me + 2)) + y = T at ho tk₁
    let f (j : Party) : Body field := .echo (oracle H (.digest ((record H (st₁.keys (third st₁.me j)) st₁.sid).echo st₁.me)
      (.echo st₁.sid ρ T (S (third st₁.me j))))) (oracle H (.digest (record H (st₁.keys j) st₁.sid).hashSalt (.pieceHash (S j))))
    obtain ⟨box, b₁, b₂⟩ := sends_ok (st₁ := st₁) aft step rfl (by omega) (by omega) (fun _ => by omega)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ (map_ne (st := st₁) others_iff f) fun j =>
        (ho j).trans (find_all (st := st₁) others_iff f j).symm
    refine post_ok aft ?_ (F.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [s]) A.me (s ▸ b₂)
    have ms : run H own (st₁.others.mapM fun j => do
        pure (j, Body.echo (G := field) (← st₁.echoTo ρ T st₁.me j) (← st₁.pieceHashOf j))) =
        some (st₁.others.map fun j => (j, f j)) := by
      refine run_others _ _ _ fun j hj => ?_
      have n := (others_iff j).1 hj
      simp only [PState.echoTo, PState.pieceHashOf, run_bind, run_valuesAt, Option.bind_some, run_pure, run_digest,
        run_piece (fun p n => (hS p n).1) A (by omega) (p := j) (A.me ▸ n),
        run_piece (fun p n => (hS p n).1) A (by omega) (p := third st₁.me j)
          (fun e => (by decide : ∀ a b : Party, a ≠ b → third b a ≠ b) _ _ n (e.trans A.me.symm))]
      rfl
    simp only [M, PState.round₈, run_bind, ex, tk, u₁, rc (Agree.refl 8 st₁), tk₁, Option.bind_some, ms, b₁, run_pure]

end Refine.Nunatak.Keygen
