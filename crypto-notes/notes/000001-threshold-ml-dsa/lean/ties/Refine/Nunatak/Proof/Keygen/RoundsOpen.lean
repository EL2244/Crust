import Refine.Nunatak.Proof.Keygen.RoundsLate
/-! # Rounds 6 and 7: taking ρ and t -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {x x' x'' : nunatak.keygen.Keygen} {P : Party → Bytes}
  {parts : Std.Array (alloc.vec.Vec U8) 3#usize} {roles : nunatak.Roles}
theorem next_ne (m : Party) : m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 2 ≠ m + 1 := by revert m; decide
theorem symm_zero {j : Party} : st.roles.symm j = 0 ↔ j = st.roles 0 := Equiv.symm_apply_eq _
theorem run_rhoNow (V : Party → Rho) (h : ∀ j ≠ st.me, st.got (if j = st.roles 0 then 6 else 5) j = some (.rho (V j)) ∨
    ∃ y, st.got (if j = st.roles 0 then 6 else 5) j = some (.rhoT (V j) y)) :
    run H own (st.rhoNow noExt) = run H own (st.takeRho noExt (V (st.me + 1)) (V (st.me + 2))) := by
  unfold PState.rhoNow PState.rhoReceived
  rcases h _ (next_ne st.me).1 with a | ⟨_, a⟩ <;> rcases h _ (next_ne st.me).2.1 with b | ⟨_, b⟩ <;>
    simp only [run_bind, run_body, symm_zero, a, b, Option.bind_some, run_pure]
theorem run_tReceived (Y : Party → Vec 6 Fq ⊕ Str32) (h : ∀ j ≠ st.me,
    st.got (if j = st.roles 0 then 6 else 7) j = some (.t (Y j)) ∨
      ∃ y, st.got (if j = st.roles 0 then 6 else 7) j = some (.rhoT y (Y j))) :
    run H own st.tReceived = some (Y (st.me + 1), Y (st.me + 2)) := by
  unfold PState.tReceived
  rcases h _ (next_ne st.me).1 with a | ⟨_, a⟩ <;> rcases h _ (next_ne st.me).2.1 with b | ⟨_, b⟩ <;>
    simp only [run_bind, run_body, symm_zero, a, b, Option.bind_some, run_pure]
theorem Holds.piecesOf (h : Holds H own x st) (s : 5 ≤ st.stage) : ∃ S : Party → ModPair, ∀ p ≠ st.me,
    run H own (st.piece p) = some (S p) ∧ IsPiece (x.pieces.val[p.val]!).val (S p) := by
  have (p : Party) : ∃ y, p ≠ st.me → run H own (st.piece p) = some y ∧ IsPiece (x.pieces.val[p.val]!).val y := by
    by_cases z : p = st.me
    · exact ⟨0, fun n => absurd z n⟩
    · obtain ⟨y, a, b⟩ := h.pieces p z (by split_ifs <;> omega)
      exact ⟨y, fun _ => ⟨a, b⟩⟩
  exact skolem.1 this
variable {S : Party → ModPair} (hS : ∀ p ≠ st.me, run H own (st.piece p) = some (S p)) {n : ℕ} (A : Agree n st st') (l : 4 ≤ n)
section
include hS A l
theorem run_piece {p} (z : p ≠ st.me) : run H own (st'.piece p) = some (S p) := by
  rw [A.piece (by split_ifs <;> omega) z, hS p z]
theorem run_tPiece (M) {p} (z : p ≠ st.me) : run H own (st'.tPiece noExt M p) = some (tOf M (S p)) := by
  simp only [PState.tPiece, run_bind, run_piece hS A l z, Option.bind_some, run_pure]
theorem run_ownT (ρ) : run H own (ownT H st' ρ) =
    some (tOf (expandA ρ) (S (st.me + 1)) + tOf (expandA ρ) (S (st.me + 2))) := by
  simp only [ownT, A.me, run_bind, run_tPiece hS A l _ (next_ne st.me).1, run_tPiece hS A l _ (next_ne st.me).2.1,
    Option.bind_some, run_pure]
end
theorem third_other (n : st.role ≠ 0) : third st.me (st.roles 0) = (if st.role = 1 then st.roles 2 else st.roles 1) ∧
    third st.me (st.roles 0) ≠ st.me ∧ third st.me (st.roles 0) ≠ st.roles 0 ∧ st.roles 0 ≠ st.me ∧
    ∀ j, j ≠ st.me → j ≠ st.roles 0 → j = third st.me (st.roles 0) := by
  have z : st.roles 0 ≠ st.me := fun e => n ((role_iff 0).2 e.symm)
  refine ⟨?_, (by decide : ∀ a b : Party, b ≠ a → third a b ≠ a) _ _ z, (by decide : ∀ a b : Party, b ≠ a → third a b ≠ b) _ _ z,
    z, fun j => (by decide : ∀ a b j : Party, b ≠ a → j ≠ a → j ≠ b → j = third a b) _ _ j z⟩
  have t := (by decide : ∀ u v w : Party, u ≠ v → u ≠ w → v ≠ w → third u w = v)
  rcases role_cases st with e | e | e
  · exact absurd e n
  · rw [if_pos e, (role_iff _).1 e]; exact t _ _ _ (roles_ne (by decide)) (roles_ne (by decide)) (roles_ne (by decide))
  · rw [if_neg (by rw [e]; decide), (role_iff _).1 e]
    exact t _ _ _ (roles_ne (by decide)) (roles_ne (by decide)) (roles_ne (by decide))
theorem signers_mem (e : st.role = 0) (j : Party) : j ∈ [st.roles 1, st.roles 2] ↔ j ≠ st.me := by
  rw [(role_iff 0).1 e]
  induction j using each_role st <;> simp [roles_iff]
theorem join_spec (out t : Std.Array (alloc.vec.Vec U8) 3#usize) (ho : ∀ j : Party, (out.val[j.val]!).val.length ≤ 32)
    (ht : ∀ j : Party, (t.val[j.val]!).val.length ≤ 4416) (z : Std.Array (alloc.vec.Vec U8) 3#usize) :
    nunatak.keygen.Keygen.dealer_opens_loop ⟨0#usize, 3#usize⟩ out t z ⦃ r => ∀ j : Party,
      bytes (r.val[j.val]!).val = bytes (out.val[j.val]!).val ++ bytes (t.val[j.val]!).val ⦄ := by
  unfold nunatak.keygen.Keygen.dealer_opens_loop
  refine three_loop _ (fun j v => bytes v.val = bytes (out.val[j.val]!).val ++ bytes (t.val[j.val]!).val) z ?_ ?_
  · intro i p it it' y hi e _
    have lt := party_lt hi
    simp only [nunatak.keygen.Keygen.dealer_opens_loop.body, e, bind_tc_ok, uncurry_apply_pair, borrow3 _ lt, read3 _ lt,
      assert3 lt, write3 _ lt]
    refine spec_bind (joined_spec _ _ (by have := ho p; have := ht p; rw [deref_val, deref_val, hi]; omega)) fun v hv => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, fun k n => by simp only [get3 _ lt, if_neg (hi ▸ n)]⟩
    rw [get3 _ lt, if_pos hi.symm, hv, bytes_append, deref_val, deref_val, hi]
  · intro it it' y e
    simp [nunatak.keygen.Keygen.dealer_opens_loop.body, e]

variable [nunatak.Ext] (R : Runs H)
include R
theorem acts_six : Acts H 6 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, pcs, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 6 := by rw [F.step, h.place.2.1, s]
  have body (j) : bodyAt H st P j = .rho (fix 32 (P j)) := by unfold bodyAt; rw [s]; rfl
  have len (j) (z : j ≠ st.me) (d : j ≠ st.roles 0) : bodyLength st.roles 5 j st.me = 32 := by simp [bodyLength, z, d]
  have tk {st₁ j} (A : Agree 5 st st₁) (z : j ≠ st.me) (d : j ≠ st.roles 0) := body j ▸ take_ok (P := P) h s (by omega) A z
    (by rw [len j z d]; decide) fun _ => .inl ((heldFrom_le _ _).trans (by omega))
  have M : st.step noExt expandA (inbox H own st P) = st.round₆ noExt expandA (inbox H own st P) := by simp only [PState.step, s]
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  unfold nunatak.keygen.Keygen.dealer_opens
  by_cases e : st.role = 0
  · have me := (role_iff 0).1 e
    have z (j) : j ≠ st.me ↔ j ≠ st.roles 0 := by rw [me]
    have z₁ : st.roles 1 ≠ st.roles 0 := roles_ne (by decide)
    have z₂ : st.roles 2 ≠ st.roles 0 := roles_ne (by decide)
    obtain ⟨S, hS⟩ := h.piecesOf (by omega)
    have A₁ := (Agree.refl 5 st).keep le_rfl (st.roles 1) (.rho (fix 32 (P (st.roles 1))))
    have A₂ := A₁.keep le_rfl (st.roles 2) (.rho (fix 32 (P (st.roles 2))))
    have t₁ := tk (Agree.refl 5 st) ((z _).2 z₁) z₁
    have t₂ := tk A₁ ((z _).2 z₂) z₂
    generalize e₂ : (st.keep 5 (st.roles 1) (.rho (fix 32 (P (st.roles 1))))).keep 5 (st.roles 2)
      (.rho (fix 32 (P (st.roles 2)))) = st₂ at A₂ t₂
    have now : run H own (st₂.rhoNow noExt) = run H own (st₂.takeRho noExt (fix 32 (P (st.me + 1))) (fix 32 (P (st.me + 2)))) := by
      rw [← A₂.me]
      refine run_rhoNow (fun j => fix 32 (P j)) fun j hj => .inl ?_
      rw [A₂.me, z] at hj
      rw [A₂.roles, if_neg hj, ← e₂]
      induction j using each_role st
      exacts [absurd rfl hj, by rw [keep_got_ne _ (.inr (roles_ne (by decide))), keep_got], keep_got ..]
    have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 1, st.roles 2] fun j n => by
      rw [s, show 6 - 1 = 5 from rfl, len j n ((z j).1 n), signers_mem e]; simpa using n
    have rd {i : Usize} {j : Party} (hi : i.val = j) (n : j ≠ st.me) :
        bytes (parts.val[i.val]!).deref.val = rhoBytes (fix 32 (P j)) := by
      have := hp.length s j
      rw [len j n ((z j).1 n)] at this
      rw [hp.read hi, rhoBytes_fix this.ge, List.take_of_length_le this.le]
    rw [if_neg (mt (bne_iff K.party hr.1).1 (not_not.2 me))]
    obtain ⟨i, hi, e₁⟩ := succ_eq (β := _) K.party 1#usize 1 rfl
    rw [e₁, read3 _ (party_lt hi), bind_tc_ok]
    obtain ⟨i', hi', e₁'⟩ := succ_eq (β := _) K.party 2#usize 2 rfl
    simp only []
    rw [e₁', read3 _ (party_lt hi'), bind_tc_ok]
    refine spec_bind (take_rho_spec (own := own) R (K.agree A₂) _ _ (rd hi (next_ne _).1) (rd hi' (next_ne _).2.1))
      fun ⟨r, x₁⟩ g => ?_
    simp only [uncurry_apply_pair, uncurry'_pair] at g ⊢
    rw [← now] at g
    cases u : run H own (st₂.rhoNow noExt) with
    | none =>
      simp only [u] at g
      simp only [g, branch_err, residual_err, bind_tc_ok, spec_ok]
      refine post_err ?_ (by simp only [refusal, s])
      simp only [M, PState.round₆, e, if_true, run_bind, ex, t₁, t₂, Option.bind_some, u, Option.bind_none]
    | some ρ =>
      simp only [u] at g
      obtain ⟨rfl, a, rfl, ha⟩ := g
      have K₂ : Keyed H { x' with rho := a } st₂ := (K.agree A₂).fixed ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [branch_ok, bind_tc_ok, parts_wiped]
      step with rho_openings_spec R K₂ as ⟨out, ho⟩
      refine spec_bind (t_openings_spec R K₂ ha (S := S) fun p n => pcs ▸ (hS p (A₂.me ▸ n)).2) fun ⟨t, x₂⟩ g => ?_
      simp only [uncurry_apply_pair, uncurry'_pair] at g ⊢
      obtain ⟨⟨sum, rfl, hsum⟩, ht⟩ := g
      step as ⟨blank, _⟩
      step with join_spec out t (fun j => by
          have := congrArg List.length (ho j)
          rw [bytes_length] at this
          split at this <;> rw [this] <;> simp)
        (fun j => by
          have := congrArg List.length (ht j)
          rw [bytes_length] at this
          split at this
          · rw [this]; simp
          · rw [tBytes_length] at this; split at this <;> omega) blank as ⟨out₁, h₁⟩
      have aft : After H own { x' with rho := a, t := sum } { st₂ with stage := 7 } :=
        h.late T s (by omega) (by omega) (A₂.stage 7) rfl (by rw [← e₂]; rfl) (by rw [← e₂]; rfl)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (fun n => absurd e n) (fun n => absurd e n) fun _ =>
          ⟨ρ, u, ha, fun _ => ⟨_, run_ownT (fun p n => (hS p n).1) (A₂.stage 7) (by omega) ρ, A₂.me ▸ hsum⟩, fun y => by simp at y⟩
      let f (j : Party) : Body field := .rhoT (rhoOpen H st₂ j) (tOpen H st₂ (tOf (expandA ρ) (S j)) j)
      have mem (j) : j ∈ [st.roles 1, st.roles 2] ↔ j ≠ st₂.me := A₂.me ▸ signers_mem e j
      obtain ⟨box, b₁, b₂⟩ := sends_ok (st₁ := st₂) aft step rfl (by omega) (by omega) (fun _ => by omega)
        ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ (map_ne (st := st₂) mem f) fun j => by
          rw [find_all (st := st₂) mem f j, h₁, ho, ht]; split <;> rfl
      refine post_ok aft ?_ (F.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [s]) A₂.me (s ▸ b₂)
      have ms : run H own ([st.roles 1, st.roles 2].mapM fun j => do
          pure (j, Body.rhoT (G := field) (← st₂.rhoOpening noExt j) (← st₂.tOpening noExt (expandA ρ) j))) =
          some ([st.roles 1, st.roles 2].map fun j => (j, f j)) := by
        refine run_others _ _ _ fun j hj => ?_
        simp only [run_bind, run_rhoOpening, Option.bind_some, run_pure,
          run_tOpening (run_tPiece (fun p n => (hS p n).1) A₂ (by omega) _ ((signers_mem e j).1 hj))]
        rfl
      simp only [M, PState.round₆, e, if_true, run_bind, ex, t₁, t₂, Option.bind_some, u, ms, b₁, run_pure]
  · obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := third_other e
    rw [if_pos ((bne_iff K.party hr.1).2 o₄.symm)]
    obtain ⟨c, hc, e₁⟩ := third_eq (β := _) hr.1 K.party o₄
    have lt := party_lt hc
    rw [e₁]
    simp only [read3 _ lt, bind_tc_ok, to_vec_eq, assert3 lt, borrow3 _ lt, write3 _ lt, uncurry_apply_pair]
    step as ⟨out, ho⟩
    have A := (Agree.refl 5 st).keep le_rfl (third st.me (st.roles 0)) (.rho (fix 32 (P (third st.me (st.roles 0)))))
    refine post_ok (h.late T s (by omega) (by omega) (A.stage 7) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      (fun _ _ => ⟨_, keep_got (st := st) 5 _ _, ?early⟩) (fun _ _ => by omega) fun y => ?part) ?model
      (F.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [s]) rfl (sends_none (by omega) ho)
    case model =>
      have ex := run_expect (own := own) (P := P) (st := st) (by omega) [third st.me (st.roles 0)] fun j n => by
        by_cases d : j = st.roles 0
        · simp [s, bodyLength, d, o₃.symm]
        · rw [s, show 6 - 1 = 5 from rfl, len j n d]; simpa using o₅ j n d
      simp only [M, PState.round₆, e, if_false, run_bind, ← o₁, ex, tk (Agree.refl 5 st) o₂ o₃, Option.bind_some, run_pure]
    case early =>
      have := hp.length s (third st.me (st.roles 0))
      rw [len _ o₂ o₃] at this
      rw [get3 _ lt, if_pos hc.symm, vec_mk_val, hp.read hc, rhoBytes_fix this.ge, List.take_of_length_le this.le]
    case part => exact absurd y (by simp [PState.role, show st.roles.symm st.me ≠ 0 from e])

theorem acts_seven : Acts H 7 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, pcs, w, rho, tt, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 7 := by rw [F.step, h.place.2.1, s]
  have M : st.step noExt expandA (inbox H own st P) = st.round₇ noExt expandA (inbox H own st P) := by simp only [PState.step, s]
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  unfold nunatak.keygen.Keygen.signers_open
  simp only [party_role K hr.1, parts_wiped]
  by_cases e : st.role = 0
  · rw [if_pos e]
    step as ⟨out, ho⟩
    have A := (Agree.refl 6 st).stage 8
    refine post_ok (h.late T s (by omega) (by omega) A rfl rfl rfl (.refl _) rfl rfl rfl rfl (fun n => absurd e n)
      (fun n => absurd e n) fun _ => ?part) ?model F (by rw [s]) rfl (sends_none (by omega) ho)
    case model =>
      have ex := run_expect (own := own) (P := P) (st := st) (by omega) [] fun j n => by
        simp [s, bodyLength, ← (role_iff 0).1 e, n]
      simp only [M, PState.round₇, e, if_true, run_bind, ex, Option.bind_some, run_pure]
    case part =>
      obtain ⟨ρ, a, b, c, -⟩ := h.rho (by simp [e, s])
      exact ⟨ρ, A.rhoNow (by simp [e]) ▸ a, rho ▸ b, fun _ => A.ownT (by omega) ρ ▸ tt ▸ c (by omega), fun y => by simp at y⟩
  obtain ⟨-, o₂, o₃, o₄, o₅⟩ := third_other e
  obtain ⟨S, hS⟩ := h.piecesOf (by omega)
  obtain ⟨y, gy, ey⟩ := h.earlyRho e (.inl s)
  have len : (P (st.roles 0)).length = 32 + openedT (st.roles 0) st.me := by rw [hp.length s]; simp [bodyLength, o₄]
  have tk := take_ok (P := P) h s (by omega) (Agree.refl 6 st) o₄ (by simp [bodyLength, o₄]) fun n => absurd (by simp) n
  rw [show bodyAt H st P (st.roles 0) = .rhoT (fix 32 (P (st.roles 0))) (readT (st.roles 0 = st.me + 1) ((P (st.roles 0)).drop 32))
    by unfold bodyAt; rw [s]; rfl] at tk
  have A := (Agree.refl 6 st).keep le_rfl (st.roles 0) (.rhoT (fix 32 (P (st.roles 0)))
    (readT (st.roles 0 = st.me + 1) ((P (st.roles 0)).drop 32)))
  have g := keep_got (st := st) 6 (st.roles 0) (.rhoT (fix 32 (P (st.roles 0)))
    (readT (st.roles 0 = st.me + 1) ((P (st.roles 0)).drop 32)))
  have kf : ∀ b, (st.keep 6 (st.roles 0) b).kept = st.kept ∧ (st.keep 6 (st.roles 0) b).fresh = st.fresh := fun _ => ⟨rfl, rfl⟩
  replace kf := kf (.rhoT (fix 32 (P (st.roles 0))) (readT (st.roles 0 = st.me + 1) ((P (st.roles 0)).drop 32)))
  generalize st.keep 6 (st.roles 0) _ = st₁ at A tk g kf
  let V (j : Party) : Rho := if j = st.roles 0 then fix 32 (P (st.roles 0)) else y
  have now : run H own (st₁.rhoNow noExt) = run H own (st₁.takeRho noExt (V (st.me + 1)) (V (st.me + 2))) := by
    rw [← A.me]
    refine run_rhoNow V fun j n => ?_
    rw [A.roles]
    by_cases d : j = st.roles 0
    · exact .inr ⟨_, by simp only [V, d, if_true]; exact g⟩
    · exact .inl (by simp only [V, d, if_false]; rw [A.got 5 (by omega), o₅ j (A.me ▸ n) d]; exact gy)
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles 0] fun j n => by
    by_cases d : j = st.roles 0 <;> simp [s, bodyLength, d, o₄]
  have d := party_lt hr.1
  have pl : (parts.val[roles.dealer.val]!).val.length = 32 + openedT (st.roles 0) st.me := by
    rw [← len, ← hp.read hr.1, bytes_length, deref_val]
  rw [if_neg e]
  step as ⟨rho₀, h₀⟩
  simp only [read3 _ d, bind_tc_ok, tag_len]
  step as ⟨s₁, e₁, _⟩
  simp only [to_vec_eq, assert3 d, borrow3 _ d, write3 _ d, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨c, hc, k₁⟩ := third_eq (β := _) hr.1 K.party o₄
  have lt := party_lt hc
  rw [k₁]
  simp only [read3 _ lt, bind_tc_ok]
  rw [k₁]
  simp only [assert3 lt, borrow3 _ lt, write3 _ lt, bind_tc_ok, uncurry_apply_pair]
  generalize ea : Std.Array.set (Std.Array.set _ c _) c _ = arr
  have rd {i : Usize} {j : Party} (hi : i.val = j) (n : j ≠ st.me) : bytes (arr.val[i.val]!).deref.val = rhoBytes (V j) := by
    rw [← ea, deref_val]
    simp only [get3 _ lt, get3 _ d, hi, hc, hr.1, Fin.val_inj, V]
    by_cases z : j = st.roles 0
    · rw [if_neg (z ▸ o₃.symm), if_neg (z ▸ o₃.symm), if_pos z, if_pos z, vec_mk_val, e₁, rhoBytes_fix (by omega), ← hp.read hr.1,
        deref_val, ← bytes_take]
      simp [List.slice]
    · rw [if_pos (o₅ j n z), if_neg z, vec_mk_val, deref_val, w]; exact ey
  obtain ⟨i, hi, k₂⟩ := succ_eq (β := _) K.party 1#usize 1 rfl
  rw [k₂, read3 _ (party_lt hi), bind_tc_ok]
  obtain ⟨i', hi', k₃⟩ := succ_eq (β := _) K.party 2#usize 2 rfl
  rw [k₃, read3 _ (party_lt hi'), bind_tc_ok]
  refine spec_bind (take_rho_spec (own := own) R (K.agree A) _ _ (rd hi (next_ne _).1) (rd hi' (next_ne _).2.1))
    fun ⟨r, x₁⟩ g' => ?_
  simp only [uncurry_apply_pair, uncurry'_pair] at g' ⊢
  rw [← now] at g'
  cases u : run H own (st₁.rhoNow noExt) with
  | none =>
    simp only [u] at g'
    simp only [g', branch_err, residual_err, bind_tc_ok, spec_ok]
    refine post_err ?_ (by simp only [refusal, s])
    simp only [M, PState.round₇, e, if_false, run_bind, ex, tk, Option.bind_some, u, Option.bind_none]
  | some ρ =>
    simp only [u] at g'
    obtain ⟨rfl, a, rfl, ha⟩ := g'
    simp only [branch_ok, bind_tc_ok]
    step as ⟨s₂, e₂, _⟩
    generalize eb : Std.Array.set (Std.Array.set x'.work.early roles.dealer _) roles.dealer _ = early'
    have K₂ : Keyed H { x' with rho := a, work := { x'.work with early := early' } } st₁ :=
      (K.agree A).fixed ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine spec_bind (t_openings_spec R K₂ ha (S := S) fun p n => pcs ▸ (hS p (A.me ▸ n)).2) fun ⟨out, x₂⟩ g' => ?_
    simp only [uncurry_apply_pair, uncurry'_pair, spec_ok] at g' ⊢
    obtain ⟨⟨sum, rfl, hsum⟩, ho⟩ := g'
    have rest : bytes (early'.val[(st.roles 0).val]!).val = (P (st.roles 0)).drop 32 := by
      rw [← eb, get3 _ d, if_pos hr.1.symm, vec_mk_val, e₂, bytes_drop, ← deref_val, hp.read hr.1]
    have aft : After H own { x' with rho := a, work := { x'.work with early := early' }, t := sum } { st₁ with stage := 8 } :=
      h.late T s (by omega) (by omega) (A.stage 8) rfl kf.1 kf.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
        (fun _ _ => ⟨y, (congrFun (A.got 5 (by omega)) _).trans gy, by
          simp only [← eb, get3 _ d, hr.1, Fin.val_inj, if_neg o₃, w]; exact ey⟩)
        (fun _ _ => by simp only [rest]; exact ⟨by rw [List.length_drop, len]; omega, _, g⟩) fun _ =>
        ⟨ρ, u, ha, fun _ => ⟨_, run_ownT (fun p n => (hS p n).1) (A.stage 8) (by omega) ρ, A.me ▸ hsum⟩, fun y => by simp at y⟩
    let f (j : Party) : Body field := .t (tOpen H st₁ (tOf (expandA ρ) (S j)) j)
    obtain ⟨box, b₁, b₂⟩ := sends_ok (st₁ := st₁) aft step rfl (by omega) (by omega) (fun _ => by omega)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ (map_ne (st := st₁) others_iff f) fun j =>
        (ho j).trans (find_all (st := st₁) others_iff f j).symm
    refine post_ok aft ?_ (F.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [s]) A.me (s ▸ b₂)
    have ms : run H own (st₁.others.mapM fun j => do pure (j, Body.t (G := field) (← st₁.tOpening noExt (expandA ρ) j))) =
        some (st₁.others.map fun j => (j, f j)) := by
      refine run_others _ _ _ fun j hj => ?_
      simp only [run_bind, Option.bind_some, run_pure,
        run_tOpening (run_tPiece (fun p n => (hS p n).1) A (by omega) _ (A.me ▸ (others_iff j).1 hj))]
      rfl
    simp only [M, PState.round₇, e, if_false, run_bind, ex, tk, Option.bind_some, u, ms, b₁, run_pure]

end Refine.Nunatak.Keygen
