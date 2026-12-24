import Refine.GlazeLasting.Proof.Check.Hand
import Refine.GlazeLasting.Proof.Check.Context
/-! # The call Check -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open Trees (Fresh IsFresh)
open Moulin (secret_deref)

theorem mapM_fold {α} (f : ℕ → Option α) (n) :
    (List.range n).mapM f = (List.range' 0 n).foldlM (fun xs i => (f i).map (xs ++ [·])) [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih, List.range'_concat, List.foldlM_append]
    simp only [List.mapM_cons, List.mapM_nil, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul]
    cases (List.range' 0 n).foldlM (fun xs i => (f i).map (xs ++ [·])) [] <;> cases f n <;> rfl
/-- A loop on 0..n that computes f k at turn k. -/
theorem runs_each {σ α γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (f : ℕ → Option α) (R : List α → σ → Prop) (post : γ → List α → Prop)
    (n : Usize) (s : σ) (h0 : R [] s)
    (hs : ∀ (k : Usize) it it' s xs, k.val < n.val → nextOf it = ok (some k, it') → xs.length = k.val → R xs s →
      Runs (body (it, s)) (f k.val) fun r x => ∃ s', r = .cont (it', s') ∧ R (xs ++ [x]) s')
    (hd : ∀ it it' s xs, nextOf it = ok (none, it') → xs.length = n.val → R xs s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y xs ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) ((List.range n.val).mapM f) post := by
  rw [mapM_fold]
  refine Glaze.Runs.index_loop body _ (fun k s t => t.length = k ∧ R t s) post 0#usize n s [] (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' s xs - hk e ⟨h1, h2⟩
    refine runs_image ((hs k it it' s xs hk e h1 h2).mono ?_)
    rintro _ x - ⟨s', rfl, h⟩
    exact ⟨s', rfl, by simp [h1], h⟩
  · rintro it it' s xs e ⟨h1, h2⟩
    exact hd it it' s xs e h1 h2
theorem zip_mapM {α β γ} [Inhabited α] [Inhabited β] (a : List α) (b : List β) (h : a.length = b.length) (g : α × β → Option γ) :
    (a.zip b).mapM g = (List.range a.length).mapM fun k => g (a[k]!, b[k]!) := by
  have : a.zip b = (List.range a.length).map fun k => (a[k]!, b[k]!) :=
    List.ext_getElem (by simp [h]) fun i h1 h2 => by
      have : i < a.length := by simpa using h2
      simp [this, h ▸ this]
  rw [this, List.mapM_map]; rfl
theorem set_take {α} {l xs : List α} {x} (h : xs.length < l.length) : (xs ++ l.drop xs.length).set xs.length x = (xs ++ [x]) ++ l.drop (xs.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.drop_eq_getElem_cons h, List.set_cons_zero]; simp
local instance : Inhabited Fresh := ⟨⟨[], []⟩⟩

variable [Ext] [Arith.Laws] [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] [B : Session.Base]
theorem hands_loop (big : 2 ^ 61 ≤ Usize.max) {s σ} {L : store.Loaded} {l c C} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ())
    (hc : CallIs σ.plan c C) (g : Usize) (hg : g.val < σ.plan.groups) (p : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta)
    (lb : beta.length = σ.plan.lanes) (k : alloc.vec.Vec zq.Zq) {keyed} (hk : AreZ k.val keyed) (lk : keyed.length = σ.plan.lanes)
    (v : alloc.vec.Vec Usize) (hv : nats v.val = σ.others) (x : alloc.vec.Vec (Std.Array zq.Zq 31#usize))
    (hx : AreCols x.val ((List.range σ.plan.lanes).map fun i => σ.weights[σ.pairs.place]! • Code.dot C.lasting[i]! l.rows 0)) :
    Runs (check.Session.check_loop ⟨0#usize, alloc.vec.Vec.len v⟩ s L.store L.hat L.rows L.marks L.owed L.keys L.load g c p k v x (alloc.vec.Vec.new U8))
      ((σ.others.zip σ.fresh).mapM fun (place, V) =>
        hand σ l C ((List.range σ.plan.lanes).map fun i => joined beta (σ.held place g.val) i - keyed[i]!) place V) fun r made =>
      SessionIs r.1 { σ with fresh := made.map (·.1) } ∧ bytes r.2.val = made.flatMap (·.2) ∧ r.2.val.length = (σ.size - 1) * size σ.plan.lanes := by
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  have lf := h.fine.fresh.1
  have lv : v.val.length = σ.others.length := by rw [← hv, nats_length]
  have small := h.fine.plan.small.1
  have most := h.fine.size.2
  have sz : size σ.plan.lanes < 2 ^ 11 := by unfold size; omega
  rw [zip_mapM _ _ (by omega), ← lv, ← vec_len_val]
  unfold check.Session.check_loop
  refine runs_each _ _ (fun xs r => SessionIs r.1 { σ with fresh := xs.map (·.1) ++ σ.fresh.drop xs.length } ∧ bytes r.2.val = xs.flatMap (·.2) ∧
    r.2.val.length = xs.length * size σ.plan.lanes) _ _ _ ⟨by simpa using h, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, out⟩ xs hi e ex ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < v.val.length := by simpa using hi
    have eo := nats_at hv hi'
    have lt := (partner_of h hl on ad (k := i.val) (by omega)).2.1
    simp only [check.Session.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, secret_deref, vec_at v i hi']
    refine .step (spec_mono (omega_spec h1 _ (by simpa using hp) lb _ (deref_z hk) lk _ g (eo ▸ lt) hg) fun sent hs => ?_)
    have li : i.val < (xs.map (·.1) ++ σ.fresh.drop xs.length).length := by simp; omega
    have mul : xs.length * size σ.plan.lanes ≤ 32 * 2 ^ 11 := Nat.mul_le_mul (by omega) sz.le
    have := hand_spec big h1 hl on ad hc x.deref (deref_cols hx) i li sent hs (by simp) out (by omega)
    have ef : (xs.map (·.1) ++ σ.fresh.drop xs.length)[i.val] = σ.fresh[i.val]! := by
      rw [List.getElem_append_right (by simp; omega), getElem!_pos σ.fresh _ (by omega)]; simp [ex]
    dsimp only at this
    rw [ef, eo] at this
    rw [← Option.map_id_apply (x := hand _ _ _ _ _ _)]
    refine Glaze.Runs.map this ?_
    rintro ⟨t1, o1⟩ z - ⟨g1, g2, g3⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [g2, h2], ?_⟩
    · have := set_take (l := σ.fresh) (xs := xs.map (·.1)) (x := z.1) (by simp; omega)
      simp only [List.length_map] at this
      rw [← ex, this] at g1
      simpa using g1
    · have := congrArg List.length g2
      simp only [bytes_length, List.length_append, g3, h3] at this
      simp [this, Nat.succ_mul]
  · rintro it it' ⟨t, out⟩ xs e ex ⟨h1, h2, h3⟩
    simp only [check.Session.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val] at ex
    rw [List.drop_of_length_le (by omega), List.append_nil] at h1
    exact ⟨_, rfl, h1, h2, by rw [h3, ex]; congr 1; omega⟩

omit B in
theorem unspent_spec {s σ} (h : SessionIs s σ) (g : Usize) : check.Session.unspent s g ⦃ b => b = true ↔ g.val < σ.plan.groups ∧ ¬ σ.spent.testBit g.val ⦄ := by
  have eg : s.plan.groups.val = σ.plan.groups := by rw [← h.plan]; rfl
  have := h.fine.plan.2.2.2.1
  unfold check.Session.unspent
  split
  · next c =>
    have c' : g.val < σ.plan.groups := eg ▸ c
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, c', true_and, UScalar.eq_equiv, UScalar.val_and, hi, h.numbers.2.2, Nat.testBit]
    simp [Nat.and_comm]
  · next c => exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun d => c (eg ▸ d.1 :))

variable [Ring.Slots] {R} [Ring.Laws R]
theorem run_spec (big : 2 ^ 61 ≤ Usize.max) {s σ L l} (g : Usize) (x : Slice check.Claim) {X} (vw : Std.Array U8 64#usize) (h : SessionIs s σ) (hl : IsLoaded L l)
    (on : σ.On l) (hx : ClaimsAre x.val X) (few : Few X) : Runs (check.Session.check s L g x vw) (run R σ l g.val X (bytes vw.val)).run fun r y =>
      Alike (fun a b => CallIs σ.plan a.1 b.1.1 ∧ bytes a.2.val = b.1.2 ∧ b.1.2.length = (σ.size - 1) * size σ.plan.lanes ∧
        SessionIs r.2 b.2 ∧ Keeps σ b.2) r.1 y ∧ ∀ e, y = .error e → r.2 = s := by
  have en : (alloc.vec.Vec.len s.slots).val = σ.plan.n := by rw [vec_len_val, held_length h.slots.1, h.fine.lasting.2.2.1]
  have ep : s.pairs.place.val = σ.pairs.place := by rw [h.pairs.1]
  unfold check.Session.check run
  refine .step (spec_mono (B.ready h) fun b hb => .step (spec_mono (?_ : _ ⦃ b1 => b1 = true ↔ σ.stage = 8 ∧ g.val < σ.plan.groups ∧ ¬ σ.spent.testBit g.val ⦄) fun b1 hb1 => ?_))
  · split
    · next c => exact spec_mono (unspent_spec h g) fun r hr => by rw [hr, and_iff_right (hb.1 c)]
    · next c => exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun d => c (hb.2 d.1))
  refine gate (check_alike _ _ hb1) (fun e => by simp [residual_err, Alike]) fun _ _ ok _ => ?_
  obtain ⟨st, hg, -⟩ := need_ok.1 ok
  refine gate (spec_mono (B.admitted h hl) fun _ => alike_of) (fun e => by simp [residual_err, Alike]) fun _ _ ad _ => ?_
  simp only [secret_deref, bind_tc_ok]
  refine .step (spec_mono (context_spec big vw g _ x hx few) fun o ho => ?_)
  rw [en] at ho
  refine gate (Q := fun a b => bytes a.val = b ∧ ∀ a ∈ X, ∀ t ∈ a.terms, t.1 < σ.plan.n) ?_ (fun e => by simp [residual_err, Alike]) ?_
  · cases o with
    | none => simp [← ho, core.option.Option.ok_or, due, Alike]
    | some a =>
      have fit : ∀ a ∈ X, ∀ t ∈ a.terms, t.1 < σ.plan.n := by
        unfold context at ho; split at ho
        · next c => exact fun a m => (c.2 a m).2
        · cases ho
      simpa [← ho, core.option.Option.ok_or, due, Alike] using fit
  rintro cx _ - ⟨rfl, fit⟩
  have := h.fine.plan.2.2.2.1
  refine .step ?_
  step as ⟨i, hi⟩
  have h' : SessionIs { s with spent := s.spent ||| i } { σ with spent := σ.spent ||| 2 ^ g.val } :=
    { h with
      numbers := ⟨h.numbers.1, h.numbers.2.1, by
        have : 2 ^ g.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        simp only [UScalar.val_or, hi, h.numbers.2.2, Nat.one_shiftLeft, U64.size, U64.numBits, UScalarTy.numBits]
        rw [Nat.mod_eq_of_lt this]⟩
      fine := { h.fine with } }
  simp only [lift, bind_tc_ok, go_opt]
  refine .bind (call_spec (R := R) h' (by simp [st]) g hg cx x hx fit) ?_
  rintro ⟨c, p, k⟩ ⟨C, beta, keyed⟩ - ⟨hc, eg, hp, lb, hk, lk⟩
  simp only [uncurry_apply_pair, go_opt]
  refine .step (spec_mono (B.others h') fun v hv => ?_)
  obtain ⟨w, i3, hw⟩ := weight_at h s.pairs.place (ep ▸ h.pairs.2.2.2.2.1)
  rw [ep] at hw
  rw [alloc.vec.Vec.index_slice_index] at i3
  simp only [i3, bind_tc_ok]
  refine .step (spec_mono (over_lasting_spec B.scaled c hc.lasting.1 hc.lasting.2.1 (by rcases h.fine.plan.2.2.2.2 with c | c <;> simp [c])
    hc.lasting.2.2 hw hl.rows.1 hl.rows.2) fun y hy => ?_)
  refine .bind (hands_loop big h' hl on ad hc g hg p hp lb k hk lk v hv y hy) ?_
  rintro ⟨t, out⟩ made - ⟨g1, g2, g3⟩
  simp only [uncurry_apply_pair, ct.open_slice, bind_tc_ok]
  refine .some (spec_bind (lanes_wipe _) fun _ _ => (spec_ok _).2 ⟨⟨hc, g2, ?_, g1, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩)
  exact (congrArg List.length g2).symm.trans ((bytes_length _).trans g3)
end Refine.GlazeLasting.Check
