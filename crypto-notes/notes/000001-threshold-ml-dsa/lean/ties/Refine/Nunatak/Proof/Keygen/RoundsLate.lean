import Refine.Nunatak.Proof.Keygen.RoundsParts
import Refine.Nunatak.Proof.Keygen.Proofs
/-! # Round 5, and lemmas that several rounds use -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st st' : State H} {x x' x'' : nunatak.keygen.Keygen} {P : Party → Bytes}
  {parts : Std.Array (alloc.vec.Vec U8) 3#usize} {roles : nunatak.Roles}
variable (H) in
/-- What act gives. -/
abbrev Post (own : Bytes) (x : nunatak.keygen.Keygen) (st : State H) (P : Party → Bytes)
    (r : core.result.Result (Std.Array (alloc.vec.Vec U8) 3#usize) Abort) (x'' : nunatak.keygen.Keygen) : Prop :=
  match run H own (st.step noExt expandA (inbox H own st P)) with
  | some o => ∃ out, r = .Ok out ∧ x''.step = x.step ∧ o.2.stage = st.stage + 1 ∧ o.2.me = st.me ∧ After H own x'' o.2 ∧
      Outs H o.2 st.stage out o.1 ∧ Heading H x'' o.2 st.stage o.1
  | none => r = .Err (refusal H own st (early H x st) P)
theorem post_ok {box out} (a : After H own x'' st')
    (e : run H own (st.step noExt expandA (inbox H own st P)) = some (box, st')) (F : Fixed x x'')
    (s : st'.stage = st.stage + 1) (me : st'.me = st.me)
    (o : Outs H st' st.stage out box ∧ Heading H x'' st' st.stage box) : Post H own x st P (.Ok out) x'' := by
  unfold Post; rw [e]; exact ⟨out, rfl, F.step, s, me, a, o⟩
theorem post_err {a} (e : run H own (st.step noExt expandA (inbox H own st P)) = none)
    (k : a = refusal H own st (early H x st) P) : Post H own x st P (.Err a) x'' := by
  unfold Post; rw [e, k]
theorem branch_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (E := Abort) (.Ok v) = ok (.Continue v) := rfl
theorem branch_err {T : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl
theorem residual_err (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem party_role (K : Keyed H x st) {a : Usize} {r : Role} (h : a.val = st.roles r) : x.party = a ↔ st.role = r :=
  (usize_iff K.party h).trans (role_iff r).symm
theorem roles_iff {a b : Role} : st.roles a = st.roles b ↔ a = b := st.roles.injective.eq_iff
/-- Each party is in one of the roles. -/
theorem each_role (st : State H) {Q : Party → Prop} (a : Q (st.roles 0)) (b : Q (st.roles 1)) (c : Q (st.roles 2)) (j) : Q j := by
  obtain ⟨r, rfl⟩ := st.roles.surjective j
  fin_cases r <;> assumption
theorem Parts.read (h : Parts H st parts P) {a : Usize} {j : Party} (e : a.val = j) :
    bytes (parts.val[a.val]!).deref.val = P j := by rw [deref_val, e]; exact (h j).1
theorem Parts.length (h : Parts H st parts P) {r : ℕ} (s : st.stage = r + 1) (j : Party) :
    (P j).length = bodyLength st.roles r j st.me := by rw [(h j).2, s]; rfl
/-- The test of a proof against its kind of abort. -/
theorem disagree_eq {p f} (e : run H own (finalAt st p) = some f) (y : Bytes) : disagree H own st p y =
    match readFinal y with | none => some .Malformed | some g => if Passes f g then none else some .Proof := by
  unfold disagree
  cases readFinal y with
  | none => rfl
  | some g => exact if_congr ⟨fun h => Is.eq (P := (Passes · g)) h e, fun h => ⟨f, e, h⟩⟩ rfl rfl
theorem others_iff (j : Party) : j ∈ st.others ↔ j ≠ st.me := by simp [PState.others]
theorem find_all {l : List Party} (hl : ∀ j, j ∈ l ↔ j ≠ st.me) (f : Party → Body field) (j : Party) :
    ((l.map fun k => (k, f k)).find? (·.1 = j)).elim [] (fun m => bodyBytes m.2) = if j = st.me then [] else bodyBytes (f j) := by
  rw [List.find?_map]
  cases e : l.find? ((fun m : Party × Body field => decide (m.1 = j)) ∘ fun k => (k, f k)) with
  | none =>
    rw [if_pos (by_contra fun n => by simpa using List.find?_eq_none.1 e j ((hl j).2 n))]; rfl
  | some k =>
    obtain rfl : k = j := by simpa using List.find?_some e
    rw [if_neg ((hl k).1 (List.mem_of_find?_eq_some e))]; rfl
theorem map_ne {l : List Party} (hl : ∀ j, j ∈ l ↔ j ≠ st.me) (f : Party → Body field) :
    ∀ m ∈ l.map fun k => (k, f k), m.1 ≠ st.me := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
  exact (hl k).1 hk
theorem run_others {β : Type} (l : List Party) (g : Party → Program H β) (f : Party → β) (h : ∀ j ∈ l, run H own (g j) = some (f j)) :
    run H own (l.mapM g) = some (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [run_mapM_cons, h a (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl
/-- From stage 5 on, no digest, piece or final is new. -/
theorem Holds.late {n : ℕ} (h : Holds H own x st) (T : Took H st P x x') (s : st.stage = n + 1) (four : 4 ≤ n) (l : n ≤ 7)
    (A : Agree n st st') (s' : st'.stage = n + 2) (kept : st'.kept = st.kept) (fresh : st'.fresh = st.fresh) (F : Fixed x' x'')
    (held : x''.held = x'.held) (pieces : x''.pieces = x'.pieces) (finals : x''.work.finals = x'.work.finals)
    (chains : x''.work.chains = x'.work.chains)
    (earlyRho : st.role ≠ 0 → n = 5 ∨ n = 6 → ∃ y, st'.got 5 (third st.me (st.roles 0)) = some (.rho y) ∧
      bytes (x''.work.early.val[(third st.me (st.roles 0)).val]!).val = rhoBytes y)
    (earlyT : st.role ≠ 0 → n = 6 → let e := bytes (x''.work.early.val[(st.roles 0).val]!).val
      e.length = openedT (st.roles 0) st.me ∧ ∃ y, st'.got 6 (st.roles 0) = some (.rhoT y (readT (st.roles 0 = st.me + 1) e)))
    (rho : RhoPart own x'' st') : After H own x'' st' := by
  obtain ⟨F', p, w, -⟩ := T.fields
  refine h.later s (by omega) l A s' kept fresh (F'.trans F) (fun r z => ⟨fun k => held ▸ T.known (s ▸ k) z, fun k => ?_⟩)
    (fun p' _ => ⟨fun _ => by rw [pieces, p], fun k => ?_⟩) (fun _ => by omega)
    (fun p' _ => ⟨fun _ => by rw [finals, chains, w]; exact ⟨rfl, rfl⟩, fun k => ?_⟩) earlyRho earlyT rho
  · unfold heldFrom at k; split_ifs at k <;> omega
  · unfold pieceFrom at k; split_ifs at k <;> omega
  · unfold finalFrom at k; split_ifs at k <;> omega
theorem heldFrom_le (st : State H) (r : Role) : heldFrom st r ≤ 5 := by unfold heldFrom; split_ifs <;> omega

/-! ## Round 5 -/

theorem body_final {j} (s : st.stage = 4 ∧ j ≠ st.roles 2 ∨ st.stage = 5) :
    bodyAt H st P j = ((readFinal (P j)).map .final).getD (.rho 0) := by
  unfold bodyAt
  rcases s with ⟨s, n⟩ | s <;> rw [s]
  · simp only [readBody, if_pos n]; rfl
  · rfl
theorem close_loop (w : nunatak.keygen.Work)
    (body : Span × nunatak.keygen.Work → Result (ControlFlow (Span × nunatak.keygen.Work) nunatak.keygen.Work))
    (hb : ∀ it v, body (it, v) = nunatak.keygen.Keygen.close_loop0.body it v) :
    loop body (⟨0#usize, 3#usize⟩, w) ⦃ r => ∃ d, r = { w with digits := d } ⦄ := by
  refine index_loop body (fun _ v => ∃ d, v = { w with digits := d }) _ _ _ w (by simp) ⟨_, rfl⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨d, rfl⟩
    simp only [hb, nunatak.keygen.Keygen.close_loop0.body, e, bind_tc_ok, uncurry_apply_pair, borrow3 _ (show i.val < 3 from hi)]
    step as ⟨v⟩
    exact ⟨_, rfl, _, rfl⟩
  · rintro it it' _ e ⟨d, rfl⟩
    simp [hb, nunatak.keygen.Keygen.close_loop0.body, e]
/-- What close leaves. -/
def Closed (x x' : nunatak.keygen.Keygen) : Prop :=
  ∃ d a b c, x' = { x with work := { x.work with digits := d, dealt1 := a, dealt2 := b, d1 := c } }
abbrev W := nunatak.zeroize.Zeroize.Blanket nunatak.U32.Insts.ZeroizeDefaultIsZeroes
variable [nunatak.Ext] (R : Runs H) (C : Checked)
include C in
theorem close_spec (K : Keyed H x st) (hr : IsRoles roles st.roles) (hp : Parts H st parts P) {f : Final field}
    (hf : st.role ≠ 2 → IsFinal x.work.finals.val[2]! f) : nunatak.keygen.Keygen.close x roles parts ⦃ r x' =>
      if st.role = 2 then r = .Ok () ∧ Closed x x' else match readFinal (P (third st.me (st.roles 2))) with
      | none => r = .Err .Malformed
      | some g => if Passes f g then r = .Ok () ∧ Closed x x' else r = .Err .Proof ⦄ := by
  have tail (Q : Prop) (lp : Result nunatak.keygen.Work) (hl : lp ⦃ r => ∃ d, r = { x.work with digits := d } ⦄) : (do
      let w ← lp
      let v1 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.dealt1
      let v2 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.dealt2
      let v3 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.d1
      ok ((core.result.Result.Ok () : core.result.Result Unit Abort),
        { x with work := { w with dealt1 := v1, dealt2 := v2, d1 := v3 } })) ⦃ r x' => r = .Ok () ∧ Closed x x' ⦄ := by
    refine spec_bind hl ?_
    rintro _ ⟨d, rfl⟩
    step as ⟨a⟩
    step as ⟨b⟩
    step as ⟨c⟩
    exact ⟨d, a, b, c, rfl⟩
  have test (a : Usize) (ha : a.val = third st.me (st.roles 2)) (n : st.role ≠ 2) (lp : Result nunatak.keygen.Work)
      (hl : lp ⦃ r => ∃ d, r = { x.work with digits := d } ⦄) : (do
      let v ← Array.index_usize parts a
      let r ← nunatak.keygen.Keygen.agree x 2#usize v.deref
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let w ← lp
        let v1 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.dealt1
        let v2 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.dealt2
        let v3 ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize W w.d1
        ok ((core.result.Result.Ok () : core.result.Result Unit Abort),
          { x with work := { w with dealt1 := v1, dealt2 := v2, d1 := v3 } })
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
          (core.convert.FromSame Abort) residual
        ok (r1, x)) ⦃ r x' => match readFinal (P (third st.me (st.roles 2))) with
      | none => r = .Err .Malformed
      | some g => if Passes f g then r = .Ok () ∧ Closed x x' else r = .Err .Proof ⦄ := by
    rw [read3 _ (party_lt ha), bind_tc_ok]
    refine spec_bind (agree_spec C (p := 2) rfl (hf n) _) fun r e => ?_
    rw [hp.read ha] at e
    cases u : readFinal (P (third st.me (st.roles 2))) <;> simp only [u] at e ⊢
    · simp [e, branch_err, residual_err]
    · split at e <;> simp only [e, branch_ok, branch_err, residual_err, bind_tc_ok, *, if_true, if_false, spec_ok]
      exacts [tail True lp hl, rfl]
  have t (a b : Role) (e : st.role = a) (h : a ≠ b ∧ a ≠ 2 ∧ b ≠ 2) : st.roles b = third st.me (st.roles 2) := by
    rw [(role_iff a).1 e]
    exact (by decide : ∀ u v w : Party, u ≠ v → u ≠ w → v ≠ w → v = third u w) _ _ _ (roles_ne h.1) (roles_ne h.2.1)
      (roles_ne h.2.2)
  unfold nunatak.keygen.Keygen.close
  simp only [party_role K hr.1, party_role K hr.2.1]
  rcases role_cases st with e | e | e <;> simp +decide only [e, if_true, if_false]
  · exact test _ (t 0 1 e (by decide) ▸ hr.2.1) (by rw [e]; decide) _
      (close_loop _ (fun y => nunatak.keygen.Keygen.close_loop0.body y.1 y.2) fun _ _ => rfl)
  · exact test _ (t 1 0 e (by decide) ▸ hr.1) (by rw [e]; decide) _
      (close_loop _ (fun y => nunatak.keygen.Keygen.close_loop1.body y.1 y.2) fun _ _ => rfl)
  · exact tail True _ (close_loop _ (fun y => nunatak.keygen.Keygen.close_loop2.body y.1 y.2) fun _ _ => rfl)
include R C in
theorem acts_five : Acts H 5 := by
  intro own x x' st parts P s h hp T
  obtain ⟨roles, job, hr⟩ := h.job
  obtain ⟨F, -, w, -⟩ := T.fields
  have K := (h.keyed H (by omega)).fixed F
  have step : x'.step.val = 5 := by rw [F.step, h.place.2.1, s]
  obtain ⟨f, hf⟩ : ∃ f, st.role ≠ 2 → run H own (finalAt st 2) = some f ∧ IsFinal x'.work.finals.val[2]! f := by
    by_cases e : st.role = 2
    · exact ⟨0, fun n => absurd e n⟩
    · obtain ⟨⟨f, a, b⟩, -⟩ := h.finals 2 (Ne.symm e) (by simp [s])
      exact ⟨f, fun _ => ⟨a, w ▸ b⟩⟩
  have fin {st₁ : State H} (A : Agree 4 st st₁) (k : st₁.kept = st.kept ∧ st₁.fresh = st.fresh) {x₁} (c : Closed x' x₁) :
      Fixed x' x₁ ∧ After H own x₁ { st₁ with stage := 6 } := by
    obtain ⟨d, a, b, c, rfl⟩ := c
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.late T s le_rfl (by omega) (A.stage 6) rfl k.1 k.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (fun _ _ => by omega) (fun _ _ => by omega)
      fun y => by split at y <;> simp at y⟩
  have opens {st₁ : State H} (A : Agree 4 st st₁) (k : st₁.kept = st.kept ∧ st₁.fresh = st.fresh) {x₁} (c : Closed x' x₁)
      (e : ∀ box, run H own (st₁.sendWith 5 (st₁.others.map fun j => (j, .rho (rhoOpen H st₁ j)))) = some box →
        run H own (st.step noExt expandA (inbox H own st P)) = some (box, { st₁ with stage := 6 })) :
      (do let a ← nunatak.keygen.Keygen.rho_openings x₁; ok (core.result.Result.Ok a, x₁)) ⦃ r x'' =>
        Post H own x st P r x'' ⦄ := by
    obtain ⟨F₁, a⟩ := fin A k c
    step with rho_openings_spec R ((K.fixed F₁).agree A) as ⟨out, ho⟩
    obtain ⟨box, b₁, b₂⟩ := sends_ok (st₁ := st₁) a (F₁.step ▸ step) rfl (by omega) (by omega) (fun _ => by omega)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ _ (map_ne (st := st₁) others_iff fun j => .rho (rhoOpen H st₁ j)) fun j =>
        (ho j).trans (find_all (st := st₁) others_iff (fun j => .rho (rhoOpen H st₁ j)) j).symm
    exact post_ok a (e box b₁) (F.trans F₁) (by rw [s]) A.me (s ▸ b₂)
  have ms (st₁ : State H) : run H own (st₁.others.mapM fun j => do pure (j, Body.rho (G := field) (← st₁.rhoOpening noExt j))) =
      some (st₁.others.map fun j => (j, .rho (rhoOpen H st₁ j))) :=
    by refine run_others _ _ _ fun j _ => ?_; rw [run_bind, run_rhoOpening]; rfl
  show _ ⦃ r x'' => Post H own x st P r x'' ⦄
  unfold nunatak.keygen.Keygen.act
  simp only [step, F.job.trans job]
  refine spec_bind (close_spec C K hr hp fun n => (hf n).2) fun ⟨r, x₁⟩ e => ?_
  simp only [uncurry_apply_pair, uncurry'_pair] at e ⊢
  have M : st.step noExt expandA (inbox H own st P) = st.round₅ noExt (inbox H own st P) := by simp only [PState.step, s]
  by_cases two : st.role = 2
  · rw [if_pos two] at e
    obtain ⟨F₁, -⟩ := fin (Agree.refl 4 st) ⟨rfl, rfl⟩ e.2
    simp +decide only [e.1, branch_ok, bind_tc_ok, party_role (K.fixed F₁) hr.1, two, if_false]
    refine opens (Agree.refl 4 st) ⟨rfl, rfl⟩ e.2 fun box b => ?_
    have x := run_expect (own := own) (P := P) (st := st) (by omega) [] fun j z => by
      simp [s, bodyLength, (role_iff 2).1 two]
    simp +decide only [M, PState.round₅, two, if_false, run_bind, x, run_pure, Option.bind_some, ms, b]
  rw [if_neg two] at e
  obtain ⟨a, ea, na⟩ : ∃ a : Role, st.roles a = third st.me (st.roles 2) ∧ (st.role = 0 ∧ a = 1 ∨ st.role = 1 ∧ a = 0) := by
    have t (a b : Role) (e : st.role = a) (h : a ≠ b ∧ a ≠ 2 ∧ b ≠ 2) : st.roles b = third st.me (st.roles 2) := by
      rw [(role_iff a).1 e]
      exact (by decide : ∀ u v w : Party, u ≠ v → u ≠ w → v ≠ w → v = third u w) _ _ _ (roles_ne h.1) (roles_ne h.2.1)
        (roles_ne h.2.2)
    rcases role_cases st with e | e | e
    exacts [⟨1, t 0 1 e (by decide), .inl ⟨e, rfl⟩⟩, ⟨0, t 1 0 e (by decide), .inr ⟨e, rfl⟩⟩, absurd e two]
  have me := (role_iff _).1 (rfl : st.role = st.role)
  have z : st.roles a ≠ st.me := by rw [me]; rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact roles_ne (by rw [e]; decide)
  have ex := run_expect (own := own) (P := P) (st := st) (by omega) [st.roles a] (each_role st
    (by rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [s, bodyLength, (role_iff _).1 e, roles_iff])
    (by rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [s, bodyLength, (role_iff _).1 e, roles_iff])
    (by rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [s, bodyLength, (role_iff _).1 e, roles_iff]))
  have tk := take_ok (P := P) h s (by omega) (Agree.refl 4 st) z
    (by rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [bodyLength, (role_iff _).1 e, roles_iff]) fun _ => .inl (heldFrom_le _ _)
  have fa (b) : run H own (finalAt (st.keep 4 (st.roles a) b) 2) = some f :=
    (congrArg _ (((Agree.refl 4 st).keep le_rfl (st.roles a) b).finalAt (p := 2) (by simp))).trans (hf two).1
  have rf : refusal H own st (early H x st) P = (disagree H own st 2 (P (st.roles a))).getD .Malformed := by
    simp only [refusal, s, ea]
  rw [body_final (.inr s)] at tk
  rw [disagree_eq (hf two).1] at rf
  rw [← ea] at e
  cases u : readFinal (P (st.roles a)) with
  | none =>
    simp only [u, Option.map_none, Option.getD_none] at e rf tk
    simp only [e, branch_err, residual_err, bind_tc_ok, spec_ok]
    refine post_err ?_ rf.symm
    rcases na with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      simp +decide only [M, PState.round₅, e, if_true, if_false, run_bind, ex, tk, run_pure, Option.bind_some, run_failure,
        Option.bind_none]
  | some g =>
    simp only [u, Option.map_some, Option.getD_some] at e rf tk
    have fa := fa (.final g)
    by_cases ps : Passes f g
    · rw [if_pos ps] at e
      have A := (Agree.refl 4 st).keep le_rfl (st.roles a) (.final g)
      obtain ⟨F₁, aft⟩ := fin A ⟨rfl, rfl⟩ e.2
      simp only [e.1, branch_ok, bind_tc_ok, party_role (K.fixed F₁) hr.1]
      rcases na with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> simp only [finalAt, keep_role, e'] at fa
      · rw [if_pos e']
        step as ⟨out, ho⟩
        refine post_ok aft ?_ (F.trans F₁) (by rw [s]) rfl (sends_none (by omega) ho)
        simp only [M, PState.round₅, e', if_true, run_bind, ex, tk, run_pure, Option.bind_some, fa, run_need, ps]
      · rw [if_neg (by rw [e']; decide)]
        refine opens A ⟨rfl, rfl⟩ e.2 fun box b => ?_
        simp +decide only [M, PState.round₅, e', if_true, if_false, run_bind, ex, tk, run_pure, Option.bind_some, fa, run_need,
          (passes_comm _ _).1 ps, ms, b]
    · rw [if_neg ps] at e rf
      simp only [e, branch_err, residual_err, bind_tc_ok, spec_ok]
      refine post_err ?_ rf.symm
      rcases na with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> simp only [finalAt, keep_role, e'] at fa <;>
        simp +decide only [M, PState.round₅, e', if_true, if_false, run_bind, ex, tk, run_pure, Option.bind_some, fa, run_need,
          ps, mt (passes_comm _ _).1 ps, Option.bind_none]

end Refine.Nunatak.Keygen
