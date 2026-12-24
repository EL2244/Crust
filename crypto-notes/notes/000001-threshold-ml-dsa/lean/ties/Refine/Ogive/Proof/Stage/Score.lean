import Refine.Ogive.Proof.Stage.Reclaim
import Refine.Ogive.Proof.Stage.Enter
import Refine.Ogive.Proof.Stage.Tables
/-! # Score -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keeper.Keeper} {K : Keeper}

/-- Steps 3 to 11, after the coin or the claim has passed. -/
theorem score_tail (hX : Computes φ) (h : IsKeeper x K) (hf : K.s.g.τ.form = .three) (b : Slice U8) (q : Usize) {p a} (ha : IsPool K.s.g.τ p a)
    (hi : a.i = K.s.i) (back : pool.Pool → alloc.vec.Vec pool.Pool) (hb : ∀ p', (back p').val = x.pools.val.set q.val p')
    (same : IsKeeper { x with pools := back p } K) {y y' : list.List} {l : Listing} (hl : IsListing K.s.g.τ y' l) (e1 : y.done = y'.done)
    (e2 : y.attempts = y'.attempts) (ho : l.last ≠ .released) (room : K.lists.length < 16) (load : K.load + l.attempts.length ≤ 1024)
    (n kit : Usize) (hn : n.val < 256) (hk : kit.val < 2 ^ 16) :
    (do let places : Bool ← if n >= 1#usize then (do let i ← y.done + n; ok (decide (i <= alloc.vec.Vec.len y.attempts))) else ok false
        if places then
          if kit < core.convert.num.FromUsizeU16.from p.counter then ok (.Err Abort.Refused, { x with pools := back p })
          else do
            let i1 ← kit + n
            if i1 > alloc.vec.Vec.len p.kits then ok (.Err Abort.Refused, { x with pools := back p })
            else do
              let a ← stage.asked y'.stage.pb b
              let (pool2, list1) ← stage.enter x.s.g p { y' with stage := { y'.stage with pb := a } } n kit
              let out ← stage.tables x.s.g.terms.row pool2 list1 kit
              let v1 ← alloc.vec.Vec.push x.lists { list1 with step := list.Step.Tested }
              ok (.Ok out, { x with pools := back pool2, lists := v1 })
        else ok (.Err Abort.Refused, { x with pools := back p }) : Result (Res (alloc.vec.Vec U8) × keeper.Keeper)) ⦃ r x' =>
      After Same K (do
                need (1 ≤ n.val ∧ l.done + n.val ≤ l.attempts.length ∧ a.counter ≤ kit.val ∧ kit.val + n.val ≤ a.kits.length) .refused
                let y := enter φ K.s.g a { l with stage := { l.stage with pb := asked φ l.stage.pb (bytes b.val) } } n.val kit.val
                pure (({ K with pools := K.pools.set q.val y.1, lists := K.lists ++ [{ y.2 with last := .tested }] } : Keeper),
                  tables φ K.s.g.τ.row y.1 y.2 kit.val) : Step (Keeper × Bytes)) r x' ⦄ := by
  have l64 := hl.attempts.2
  have ed := hl.done
  have k4 := ha.kits.2.2.2
  have la : (alloc.vec.Vec.len y.attempts).val = l.attempts.length := by rw [e2, vec_len_val, hl.attempts.1.length_eq]
  have lk : (alloc.vec.Vec.len p.kits).val = a.kits.length := by rw [vec_len_val, ha.kits.1.length_eq]
  have ec : (core.convert.num.FromUsizeU16.from p.counter).val = a.counter := by rw [← ha.kits.2.1]; simp
  refine spec_bind (Pₘ := fun c => c = true ↔ 1 ≤ n.val ∧ l.done + n.val ≤ l.attempts.length) ?_ fun c hc => ?_
  · split
    · rename_i c
      refine spec_bind (size_add _ _ (by rw [e1]; omega)) fun i hi => (spec_ok _).2 ?_
      rw [e1, ed.1] at hi
      rw [decide_eq_true_eq]
      exact ⟨fun k => ⟨by scalar_tac, by scalar_tac⟩, fun k => by scalar_tac⟩
    · rename_i c
      exact (spec_ok _).2 ⟨nofun, fun k => absurd (by scalar_tac) c⟩
  split
  swap
  · rename_i c
    rw [need_neg fun k => c (hc.2 ⟨k.1, k.2.1⟩)]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rename_i c
  obtain ⟨c1, c2⟩ := hc.1 c
  split
  · rw [need_neg fun k => by scalar_tac]
    exact (spec_ok _).2 ⟨rfl, same⟩
  have c3 : a.counter ≤ kit.val := by scalar_tac
  refine spec_bind (size_add _ _ (by omega)) fun i hi' => ?_
  split
  · rw [need_neg fun k => by scalar_tac]
    exact (spec_ok _).2 ⟨rfl, same⟩
  have c4 : kit.val + n.val ≤ a.kits.length := by scalar_tac
  rw [need_pos ⟨c1, c2, c3, c4⟩]
  refine spec_bind (asked_spec hX _ _) fun pb hpb => ?_
  rw [hl.stage.1.names.2.1] at hpb
  have hs := hl.stage.1
  have hl' : IsListing K.s.g.τ { y' with stage := { y'.stage with pb := pb } }
      { l with stage := { l.stage with pb := asked φ l.stage.pb (bytes b.val) } } :=
    ⟨hl.names, hl.slots, hl.attempts, hl.done, ⟨⟨⟨hs.names.1, hpb, hs.names.2.2⟩, hs.places, hs.picks, hs.kits, hs.o⟩, hl.stage.2⟩, hl.chain, hl.far⟩
  refine spec_bind (enter_spec hX hf h.s.group ha hl' n kit c2 c3 c4 ho) fun ⟨p2, y2⟩ ⟨h1, h2⟩ => ?_
  generalize hE : enter φ K.s.g a { l with stage := { l.stage with pb := asked φ l.stage.pb (bytes b.val) } } n.val kit.val = E at h1 h2 ⊢
  have e3 : E.1.counter = kit.val + E.2.stage.places.length := by rw [← hE]; simp [enter]
  have e4 : E.1.i = a.i := by rw [← hE]; rfl
  have e5 : E.2.attempts = l.attempts := by rw [← hE]; rfl
  refine spec_bind (tables_spec hX hf h.s.group.terms.row h1 h2 kit (by have := h1.kits.2.2; omega)) fun out ho' => ?_
  have ll : x.lists.val.length < 16 := by rw [h.lists.1.length_eq]; exact room
  have := usize_big
  step as ⟨v, hv⟩
  refine ⟨ho', (h.setPool q.val h1 (e4.trans hi) (hb _)).pushList (y := { y2 with step := .Tested })
    (l := { E.2 with last := .tested }) ⟨⟨h2.names.1, h2.names.2.1, h2.names.2.2.1,
    h2.names.2.2.2.1, h2.names.2.2.2.2.1, h2.names.2.2.2.2.2.1, rfl⟩, h2.slots, h2.attempts, h2.done, ⟨h2.stage.1, h2.stage.2.1, nofun⟩,
    h2.chain, nofun, fun n => absurd hf n, h2.far.2.2⟩ room (by show K.load + E.2.attempts.length ≤ 1024; rwa [e5]) hv⟩
theorem score_spec (hX : Computes φ) (h : IsKeeper x K) (b : Slice U8) : stage.Keeper.score x b ⦃ r x' =>
    Gave Same r (K.score φ (bytes b.val)).2 ∧ IsKeeper x' (K.score φ (bytes b.val)).1 ⦄ := by
  unfold stage.Keeper.score Keeper.score
  refine stage_on_list h b _ (fun self1 val1 => _) fun x K y l h16 h hl room load => ?_
  refine spec_bind (pool_spec h _) fun r hr => ?_
  rw [hl.names.2.1] at hr
  obtain ⟨q, n, rfl, e, rfl⟩ | ⟨w, rfl, e⟩ := hr.cases
  swap
  · simp only [e, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok, bytes_length]
  have hq := (Keeper.pool_ok e).1
  obtain ⟨hq', hp, -⟩ := h.poolAt hq
  refine spec_bind (Pₘ := fun r => r.1 = x.pools.val[q.val] ∧ ∀ p', (r.2 p').val = x.pools.val.set q.val p') ?_ fun ⟨p, back⟩ ⟨ep, hb⟩ => ?_
  · step as ⟨p, e1, e2⟩
    exact ⟨e1, fun p' => by rw [e2]; simp⟩
  obtain ⟨_, ha, hi⟩ := h.poolAt hq
  dsimp only at ep hb
  rw [← ep] at ha
  have same : IsKeeper { x with pools := back p } K := by
    have := h.setPool q.val ha hi (hb p)
    rwa [getElem!_pos K.pools q.val hq, List.set_getElem_self] at this
  generalize K.pools[q.val]! = a at ha hi ⊢
  refine spec_bind (reader_new _) fun r0 h0 => spec_bind (skip_ok h0 b _ (by simpa using h16)) fun ⟨_, r1⟩ ⟨⟨_, e1, _⟩, h1⟩ => ?_
  subst e1
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  by_cases c : 17 ≤ b.val.length
  swap
  · rw [byte_err h1 b (by simpa using h16) (by simpa using c), need_neg (by omega)]
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, same⟩
  refine spec_bind (byte_ok h1 b (by simpa using c)) fun ⟨_, r2⟩ ⟨⟨n8, e2, hn⟩, h2⟩ => ?_
  subst e2
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  by_cases c' : 19 ≤ b.val.length
  swap
  · rw [word_err h2 b (by simpa using c) (by simpa using c'), need_neg c']
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rw [need_pos c']
  refine spec_bind (word_ok h2 b (by simpa using c')) fun ⟨_, r3⟩ ⟨⟨k16, e3, hk⟩, h3⟩ => ?_
  subst e3
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, step_ok]
  refine spec_bind (rest_ok h3 b (by simpa using c')) fun ⟨_, r4⟩ ⟨⟨rest, e4, ht⟩, _⟩ => ?_
  subst e4
  have ht : rest.val = b.val.drop 19 := ht
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, form_ne, step_eq, h.s.group.terms.form, hl.names.2.2.2.2.2.2, form_three,
    decide_eq_true_eq]
  have en : (core.convert.num.FromUsizeU8.from n8).val = num (bytes b.val) 16 1 := by
    rw [← show n8.val = num (bytes b.val) 16 1 from hn]; simp
  have ek : (core.convert.num.FromUsizeU16.from k16).val = num (bytes b.val) 17 2 := by
    rw [← show k16.val = num (bytes b.val) 17 2 from hk]; simp
  generalize core.convert.num.FromUsizeU8.from n8 = n at en ⊢
  generalize core.convert.num.FromUsizeU16.from k16 = kit at ek ⊢
  have bn : n.val < 256 := en ▸ num_lt _ _ _
  have bk : kit.val < 2 ^ 16 := ek ▸ num_lt _ _ _
  rw [← en, ← ek, ← bytes_drop, ← ht]
  by_cases hf : K.s.g.τ.form = .three
  swap
  · rw [if_pos hf, need_neg fun k => hf k.1]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rw [if_neg (fun n => n hf)]
  by_cases ho : l.last = .released
  · rw [if_pos (show l.last = last .Released from ho), need_neg fun k => k.2 ho]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rw [if_neg (show ¬ l.last = last .Released from ho), need_pos ⟨hf, ho⟩, step_ok]
  obtain ⟨-, p3, -⟩ := ha.three hf
  have ep := ha.places.2.2.1
  have hs := hl.stage.1
  unfold Listing.reopen
  by_cases d : l.last = .tested
  · have lp : (alloc.vec.Vec.len y.stage.places).val = l.stage.places.length := by rw [← hs.places.1]; simp
    rw [if_pos (show l.last = last .Tested from d), if_pos d]
    refine spec_bind (claim_spec hX h.s.group.terms.row _ (by omega) hs _ _ _ lp.le) fun ⟨r, st⟩ hr => ?_
    rw [deref_val, ep, lp] at hr
    obtain ⟨_, s', rfl, e', hs'⟩ | ⟨w, rfl, e'⟩ := Gave.cases hr
    swap
    · simp only [show (0#u64).val = 0 from rfl] at e'
      simp only [e', Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, step_err]
      exact (spec_ok _).2 ⟨rfl, same⟩
    simp only [show (0#u64).val = 0 from rfl] at e'
    have sm := claim_same e'
    simp only [e', Std.uncurry_apply_pair, branch_ok, bind_tc_ok, step_ok, step_pure]
    exact score_tail hX h hf b q ha hi back hb same (y' := { y with stage := st }) (l := { l with stage := s' })
      ⟨hl.names, hl.slots, hl.attempts, hl.done, ⟨hs', by rw [sm]; exact hl.stage.2.1, fun k => absurd k ho⟩, hl.chain, hl.far⟩ rfl rfl ho room load
      n kit bn bk
  rw [if_neg (show ¬ l.last = last .Tested from d), if_neg d, bytes_length]
  by_cases c96 : rest.val.length = 96
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using c96), need_neg c96]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rw [if_neg (by simpa [UScalar.eq_equiv] using c96), need_pos c96]
  refine spec_bind (true_coin_spec hX hf ha _ _ (by rw [deref_val]; exact c96)) fun t ht' => ?_
  rw [deref_val, hl.names.2.2.1] at ht'
  split
  swap
  · rename_i k
    rw [need_neg fun n => k (ht'.2 n)]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rename_i k
  rw [need_pos (ht'.1 k)]
  refine spec_bind (opened_spec hX h.s.group _ _) fun d2 hd2 => ?_
  rw [deref_val, hl.names.2.2.1] at hd2
  simp only [wiped_new, bind_tc_ok, step_ok, step_pure]
  rw [← hd2]
  exact score_tail hX h hf b q ha hi back hb same (y' := { y with coin := rest, opened := d2, stage := { y.stage with d := d2 } })
    (l := { l with opened := bytes d2.val, coin := bytes rest.val, stage := { l.stage with d := bytes d2.val } })
    ⟨⟨hl.names.1, hl.names.2.1, hl.names.2.2.1, hl.names.2.2.2.1, rfl, rfl, hl.names.2.2.2.2.2.2⟩, hl.slots, hl.attempts, hl.done,
      ⟨⟨⟨rfl, hs.names.2⟩, hs.places, hs.picks, hs.kits, hs.o⟩, hl.stage.2⟩, hl.chain, hl.far⟩ rfl rfl ho room load n kit bn bk
end Refine.Ogive
