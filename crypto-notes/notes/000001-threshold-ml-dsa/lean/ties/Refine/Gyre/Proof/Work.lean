import Refine.Gyre.Proof.WorkTake
/-! # The circuits of a batch side by side: work.rs

`Work` runs the circuits of a batch in rounds: one circuit of key generation, or `B` attempts side by side as `together` joins
them. Each round it opens one vector of local values, and it keeps a claim for each opened value, as `bySums` does. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

theorem work_kind_eq (a b : task.Kind) : task.Kind.Insts.CoreCmpPartialEqKind.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, task.Kind.read_discriminant]
@[step] theorem rounds_spec [Ext] (k : task.Kind) :
    work.rounds k ⦃ r => r.val = match k with | .Keygen => 2 | .Sign => 10 | .Reshare => 0 ⦄ := by
  cases k <;> simp only [work.rounds, spec_ok] <;> first | (unfold circuit.KEY_ROUNDS; rfl) | (unfold circuit.ATTEMPT_ROUNDS; rfl) | rfl
@[step] theorem taken_spec [Ext] (w : work.Work) : work.Work.impl.taken w ⦃ r => r = w.taken ⦄ := by
  simp [work.Work.impl.taken]
@[step] theorem live_spec [Ext] (w : work.Work) : work.Work.impl.live w ⦃ r => r.val = w.live.val.count true ⦄ := by
  unfold work.Work.impl.live work.Work.impl.live_loop
  have hl := w.live.property
  refine index_loop _ (fun j (c : Usize) => c.val = (w.live.val.take j).count true) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' c hj e h1
    simp only [work.Work.impl.live_loop.body, e, bind_tc_ok]
    have hj' : j.val < w.live.val.length := by simpa using hj
    step as ⟨b, hb⟩
    have ht : (w.live.val.take (j.val + 1)).count true = (w.live.val.take j.val).count true + if w.live.val[j.val] then 1 else 0 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, List.count_append]; cases w.live.val[j.val] <;> simp
    have hc : (w.live.val.take j.val).count true ≤ j.val := (List.count_le_length).trans (by simp)
    split
    · step as ⟨c', hc'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hc', h1, ht, if_pos (by simp_all)]
    · refine ⟨_, rfl, ?_⟩
      rw [h1, ht, if_neg (by simp_all)]; rfl
  · intro it it' c e h1
    simp only [work.Work.impl.live_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h1]; simp
@[step] theorem work_opens_spec [Ext] (x : task.Task) (i : Usize) (hi : i.val < match x.kind with | .Keygen => 2 | _ => 10) :
    work.opens x i ⦃ r => r.val = match x.kind with | .Keygen => [5904, 5640].getD i.val 0 | _ => (sizes x.form).getD i.val 0 ⦄ := by
  unfold work.opens
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  cases hk : x.kind <;> simp only [hk] at hb hi ⊢
  · rw [if_pos (by simpa using hb)]; exact sizes_hold.2.2.2.2.2.2 i hi
  · rw [if_neg (fun h => by simpa using hb.1 h)]; exact sizes_hold.2.2.2.2.2.1 x.form i hi
  · rw [if_neg (fun h => by simpa using hb.1 h)]; exact sizes_hold.2.2.2.2.2.1 x.form i hi

section
variable [Ext] {β : Type} {a : mldsa.ring.Matrix} {Is : circuit.Ready → β → Prop} {n : ℕ} {ns : List ℕ}
  {atts : List circuit.Attempt} {live : List Bool} {cs : List (Circ Fq (Option β))}

theorem Stand.part (hS : Stand a Is (n :: ns) atts live cs) {c} (hc : c ∈ cs) : (partOf c).length ≤ n := by
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨s, c, -, e, -, h1, h2⟩ := hS.asks hb
  rw [List.getElem?_eq_getElem hb, Option.some.injEq] at e
  rw [e]
  cases h : live.getD b false
  · rw [h2 h]; simp [partOf]
  · obtain ⟨r, k, rfl, hn, -⟩ := h1 h
    rw [partOf, gatesOf_length, hn]
theorem Stand.size (hS : Stand a Is (n :: ns) atts live cs) : (cs.flatMap partOf).length ≤ cs.length * n := by
  rw [List.length_flatMap, ← List.length_map (fun c => (partOf c).length), ← smul_eq_mul]
  refine List.sum_le_card_nsmul _ _ fun m hm => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
  exact hS.part hc
theorem Stand.some (hS : Stand a Is (n :: ns) atts live cs) (h : true ∈ live) :
    (∃ c ∈ cs, Asks c) ∧ n ≤ (cs.flatMap partOf).length := by
  obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 h
  obtain ⟨s, c, -, hc, -, h1, -⟩ := hS.asks (hS.2.1 ▸ hb)
  obtain ⟨r, k, rfl, hn, -⟩ := h1 (by rw [List.getD_eq_getElem _ _ hb, e])
  have hm := List.mem_of_getElem? hc
  refine ⟨⟨_, hm, r, k, rfl⟩, ?_⟩
  have := List.single_le_sum (l := cs.map fun c => (partOf c).length) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hm)
  rwa [partOf, gatesOf_length, hn, ← List.length_flatMap] at this
theorem Stand.void (hS : Stand a Is ns atts live cs) (h : true ∉ live) : Stand a Is [] atts live cs := by
  refine ⟨hS.1, hS.2.1, fun b hb s c hs hc => ?_⟩
  have e : live.getD b false = false := by
    rw [List.getD_eq_getElem _ _ (hS.2.1 ▸ hb), ← Bool.not_eq_true]
    exact fun e => h (e ▸ List.getElem_mem _)
  have := hS.2.2 b hb s c hs hc
  rw [e] at this ⊢
  exact this
theorem Stand.ended (hS : Stand a Is [] atts live cs) : ∀ c ∈ cs, ¬ Asks c := by
  rintro c hc ⟨r, k, rfl⟩
  obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 hc
  have := hS.2.2 b hb _ _ (List.getElem?_eq_getElem (hS.1 ▸ hb)) (e ▸ List.getElem?_eq_getElem hb)
  split at this
  · exact this
  · cases this

theorem ask_sign (w : work.Work) (hk : w.keygen = none) (hS : Stand a Is (n :: ns) w.attempts.val w.live.val cs)
    (hn : n ≤ 2 ^ 17) (hc : cs.length ≤ 64) :
    work.Work.ask w ⦃ l w' => Holds l.val (sums (cs.flatMap partOf)) ∧
      ∃ rs, w' = { w with asked := rs } ∧ List.Forall₂ RoundIs rs.val (cs.filterMap roundOf) ⦄ := by
  unfold work.Work.ask
  rw [hk]
  refine spec_bind (ask_rounds _ _ cs hS hn hc) ?_
  rintro ⟨rs, size⟩ ⟨h1, -⟩
  have := hS.size.trans (Nat.mul_le_mul hc hn)
  refine spec_bind (with_room_spec size) fun loc hl =>
    spec_bind (ask_local rs _ h1 loc hl (by rw [← flatMap_partOf]; omega)) fun l h => ?_
  exact (spec_ok _).2 ⟨by rwa [flatMap_partOf], rs, rfl, h1⟩
/-- The result of a circuit that has ended and is not void. -/
def kept : Circ Fq (Option β) → Option β | .ret r => r | _ => none
theorem ready_spec (w : work.Work) (hS : Stand a Is [] w.attempts.val w.live.val cs) :
    work.Work.ready w ⦃ rs => List.Forall₂ Is rs.val (cs.filterMap kept) ⦄ := by
  unfold work.Work.ready work.Work.ready_loop
  have h1 := hS.1; have h2 := hS.2.1
  refine index_loop _ (fun j (s : alloc.vec.Vec circuit.Ready) => List.Forall₂ Is s.val ((cs.take j).filterMap kept)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e hs
    have hj : j.val < cs.length := by simpa [h1] using hj
    simp only [work.Work.ready_loop.body, e, bind_tc_ok]
    have h := hS.2.2 j.val hj _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj)
    step as ⟨b, hb⟩
    rw [List.getD_eq_getElem _ _ (by omega), ← hb] at h
    rw [take_succ_getElem cs hj, List.filterMap_append]
    split
    · rw [if_pos ‹_›] at h
      step as ⟨a1, ha1⟩
      rw [← ha1] at h
      generalize cs[j.val] = c at h
      obtain (_ | m) | _ := c
      · exact h.elim
      · refine spec_bind h fun r hr => ?_
        have := hs.length_eq.trans_le ((List.length_filterMap_le _ _).trans (List.length_take_le _ _))
        step as ⟨v, hv⟩
        exact ⟨_, rfl, hv ▸ List.rel_append hs (.cons hr .nil)⟩
      · exact h.elim
    · rw [if_neg ‹_›] at h
      exact (spec_ok _).2 ⟨_, rfl, by rw [h]; exact (List.append_nil _).symm ▸ hs⟩
  · intro it it' s e hs
    simp only [work.Work.ready_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h1] using hs⟩
/-- The attempts run round by round up to the check. -/
theorem sign_run {x : task.Task} {sharing : gyre.task.Sharing} (hk : x.kind = .Sign) (hsh : x.sharing = some sharing) (τ : ℕ → Fq)
    (K : List (Circ Fq (Option β)) → Plan Fq) (After : work.Work → Plan Fq → Prop) {B : ℕ} (hB : B ≤ 64)
    (hA : ∀ (w : work.Work) cs, w.keygen = none → Stand sharing.key.stock.a Is [] w.attempts.val w.live.val cs → cs.length = B →
      After w (K cs)) (ns : List ℕ) : ∀ (w : work.Work) cs CS, w.keygen = none → w.taken.val + ns.length = 10 →
      Stand sharing.key.stock.a Is ns w.attempts.val w.live.val cs → cs.length = B → ClaimsAre w.claims CS →
      CS.length + 64 * ns.sum ≤ 2 ^ 24 → (∀ m ∈ ns, 2 ≤ m ∧ m ≤ 2 ^ 17) → ns ≠ [] → true ∈ w.live.val →
      WorkAt x τ After ns.length w (bySums (fun l c => check τ c (K l)) (together true ns.length cs) CS) := by
  induction ns with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
  | cons n ns ih =>
    intro w cs CS hkey ht hS hlen hC hsum hm _ hlive
    obtain ⟨hn, hn'⟩ := hm n (List.mem_cons_self ..)
    obtain ⟨hask, hlow⟩ := hS.some hlive
    have hsize := hS.size.trans (Nat.mul_le_mul_right n (hlen ▸ hB))
    rw [List.sum_cons] at hsum
    rw [List.length_cons] at ht
    rw [List.length_cons, together_ask _ _ hask, bySums_ask, gatesOf_joint]
    refine ⟨_, _, rfl, by rw [List.length_map]; omega, spec_mono (ask_sign w hkey hS hn' (hlen ▸ hB)) ?_⟩
    rintro ⟨l, _⟩ ⟨hl, rs, rfl, hrs⟩
    refine ⟨hl, fun o u hu hul => ?_⟩
    rw [List.length_map] at hul
    unfold work.Work.take
    dsimp only
    rw [hkey]
    refine spec_bind (take_loop_spec x sharing hsh _ _ cs hS rs hrs _ CS hC o u hu hul (by omega) _) ?_
    rintro ⟨i1, v, v1, o', c⟩ ⟨rfl, rfl, h1, h2⟩
    dsimp only at h1 h2 ⊢
    step as ⟨i2, hi2⟩
    refine spec_mono (taken_spec _) fun tk e1 => spec_mono (rounds_spec _) fun b e2 => spec_mono (live_spec _) fun k e3 => ?_
    rw [hk] at e2
    dsimp only at e1 e2 e3 ⊢
    subst tk
    have hl' : (fed cs u).length = B := by rw [fed, List.length_mapIdx, hlen]
    have hcl : (CS ++ claimsOf (cs.flatMap partOf) u).length = CS.length + (cs.flatMap partOf).length := by
      rw [List.length_append, claimsOf, List.length_mapIdx]
    split
    · rename_i h
      exact ih ⟨i2, v, v1, none, _, c⟩ _ _ rfl (by dsimp only; omega) h1 hl' h2 (by omega)
        (fun m h => hm m (List.mem_cons_of_mem _ h)) (by rintro rfl; simp at ht; omega) (List.count_pos_iff.1 (e3 ▸ h.2))
    · rename_i h
      have h0 : Stand sharing.key.stock.a Is [] v.val v1.val (fed cs u) := by
        by_cases e : true ∈ v1.val
        · have := List.count_pos_iff.2 e
          obtain rfl : ns = [] := List.length_eq_zero_iff.1 (by omega)
          exact h1
        · exact h1.void e
      rw [together_ret _ _ h0.ended, bySums_ret]
      exact ⟨_, _, rfl, h2, by omega, by omega, hA ⟨i2, v, v1, none, _, c⟩ _ rfl h0 hl'⟩
theorem work_new_loop (form : circuit.Form) (fresh : Slice U32) (B size : Usize) {m : ℕ} {τ : ℕ → Fq}
    (hf : Holds fresh.val ((List.range m).map τ)) (hn : 2944 + B.val * size.val ≤ m) (P : ℕ → circuit.Attempt → Prop)
    (h : ∀ b < B.val, ∀ tape : field.Shares, Has tape.val size.val (fun i => τ (2944 + size.val * b + i)) → circuit.Attempt.new form tape ⦃ P b ⦄) :
    work.Work.new_loop ⟨0#usize, B⟩ form fresh 2944#usize size (alloc.vec.Vec.with_capacity circuit.Attempt B) ⦃ l =>
      l.val.length = B.val ∧ ∀ b s, l.val[b]? = some s → P b s ⦄ := by
  unfold work.Work.new_loop
  have hm : fresh.val.length = m := by simpa using hf.length
  refine index_loop _ (fun j (l : alloc.vec.Vec circuit.Attempt) => l.val.length = j ∧ ∀ b s, l.val[b]? = some s → P b s) _ _ _ _
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro j it it' l hj e ⟨h1, h2⟩
    simp only [work.Work.new_loop.body, e, bind_tc_ok]
    have : (j.val + 1) * size.val ≤ B.val * size.val := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    step as ⟨i, hi⟩
    step as ⟨f, hf'⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (stretch hf f i1 (by simp; omega)) fun s hs => spec_bind (to_vec32 s) fun v hv => spec_bind (h j.val hj v ?_) fun s' hs' => ?_
    · rw [← holds_range, hv]
      convert hs using 1
      refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
      simp [hf', hi, mul_comm]
    step as ⟨l', hl'⟩
    refine ⟨_, rfl, by simp [hl', h1], fun b s e => ?_⟩
    rw [hl'] at e
    rcases lt_or_ge b l.val.length with c | c
    · exact h2 b s (by rwa [List.getElem?_append_left c] at e)
    · rw [List.getElem?_append_right c, List.getElem?_singleton] at e
      split at e <;> cases e
      rwa [show b = j.val by omega]
  · intro it it' l e hl
    simp only [work.Work.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl⟩
end

theorem prepares_form [Ext] (form : circuit.Form) {a} (ha : Shaped a) (tape : field.Shares) (τ : ℕ → Fq)
    (h : Has tape.val (suite form).len τ) : circuit.Attempt.new form tape ⦃ s =>
      Attempts a (Prepared form) (sizes form) ((suite form).prepare (matrixOf a) fun i => τ i) s ⦄ := by
  have e : Holds tape.val (List.ofFn fun i : Fin (suite form).len => τ i) :=
    holds_ofFn.2 (h.congr fun i hi => by rw [nth, dif_pos hi])
  cases form
  exacts [(prepares a ha).1 tape _ e, (prepares a ha).2 tape _ e]
theorem values_form [Ext] (form : circuit.Form) : circuit.attempt_values form ⦃ n => n.val = (suite form).len ∧ n.val ≤ 155759 ⦄ := by
  cases form
  exacts [spec_mono sizes_hold.1 fun _ h => ⟨h, by omega⟩, spec_mono sizes_hold.2.1 fun _ h => ⟨h, by omega⟩]
/-- **Signing.** `B` attempts under the sharing's matrix, on the values from place 2,944 on, run the model's `sign` up to its check. -/
theorem work_sign [Ext] (x : task.Task) (hk : x.kind = .Sign) (sharing : gyre.task.Sharing) (hs : x.sharing = some sharing)
    (rho : Rho) (t : Vec 6 Fq) (hkey : KeyIs sharing.key rho t) (s1 : Vec 5 Fq) (k : ℕ) (B : Usize) (hB : 1 ≤ B.val ∧ B.val ≤ 64)
    (fresh : Slice U32) (τ : ℕ → Fq) (n : ℕ) (hf : Holds fresh.val ((List.range n).map τ))
    (hn : 2944 + B.val * (suite x.form).len ≤ n) :
    work.Work.new x B fresh 2944#usize ⦃ w => WorkAt x τ (AfterSign x.form rho t s1 k B.val) 10 w
      (sign (suite x.form) H (rho, E rho) t s1 k B.val τ) ⦄ := by
  unfold work.Work.new
  have := N2_val
  refine spec_bind (values_form x.form) fun size ⟨hsize, hle⟩ => ?_
  refine spec_bind (work_new_loop x.form fresh B size hf (hsize ▸ hn) _ fun b _ tape h =>
    prepares_form x.form hkey.shaped tape (fun i => τ (2944 + (suite x.form).len * b + i)) (hsize ▸ h)) fun l ⟨hl, hP⟩ => ?_
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_neg (by rw [hb, hk]; nofun), bind_tc_ok]
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_neg (by rw [hb, hk]; nofun), bind_tc_ok]
  step as ⟨i, hi⟩
  have : B.val * i.val ≤ 64 * 160000 := Nat.mul_le_mul hB.2 (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  have e : sign (suite x.form) H (rho, E rho) t s1 k B.val τ = bySums (fun l c => check τ c (spend (suite x.form) H (.of (rho, E rho) t)
      t s1 k (2 * B.val) none (l.filterMap kept))) (together true (sizes x.form).length ((List.range B.val).map fun b =>
        (suite x.form).prepare (matrixOf sharing.key.stock.a) fun i => τ (2944 + (suite x.form).len * b + i))) [] := by
    rw [hkey.matrix, Engine.sign, show (suite x.form).rounds = (sizes x.form).length by cases x.form <;> rfl]
    congr; funext l c; congr; funext c; cases c <;> rfl
  have h10 : (sizes x.form).length = 10 := by cases x.form <;> rfl
  rw [e, ← h10]
  refine sign_run hk hs τ _ _ hB.2 (fun w cs h1 h2 h3 => ⟨spec_mono (ready_spec w h2) fun rs h =>
      ⟨_, h, h3 ▸ List.length_filterMap_le _ _, rfl⟩, by unfold work.Work.fresh_key; rw [h1]; exact (spec_ok _).2 rfl⟩)
    _ _ _ _ rfl (by simpa using h10) ⟨by simpa using hl, by simp [hv], fun b hb s c hs hc => ?_⟩ (by simp) hc
    (by cases x.form <;> decide) (by cases x.form <;> decide) (by cases x.form <;> nofun) (by simp [hv]; omega)
  have hb : b < B.val := by simpa using hb
  rw [List.getElem?_map, List.getElem?_range hb] at hc
  cases hc
  rw [if_pos (by simp [hv, hb])]
  exact hP b s hs
section
variable [Ext] {n : ℕ} {ns : List ℕ} {r : Round Fq}
/-- The work of key generation, with its one flag. -/
def KeyRun (w : work.Work) (run : circuit.Keygen) (l : Bool) : Prop := w.keygen = some run ∧ w.attempts.val = [] ∧ w.live.val = [l]
theorem ask_key {w : work.Work} {run} (hw : KeyRun w run true) (h : circuit.Keygen.ask run ⦃ x => RoundIs x r ⦄)
    (hn : (gatesOf r).length ≤ 2 ^ 20) :
    work.Work.ask w ⦃ l w' => Holds l.val (sums (gatesOf r)) ∧ ∃ rs, w' = { w with asked := rs } ∧ List.Forall₂ RoundIs rs.val [r] ⦄ := by
  obtain ⟨hk, -, hl⟩ := hw
  unfold work.Work.ask work.Work.ask_loop0
  rw [hk]
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec circuit.Round × Usize) =>
    List.Forall₂ RoundIs s.1.val ([r].take j) ∧ (j = 0 → s.2.val = 0)) (fun s : alloc.vec.Vec circuit.Round × Usize =>
    List.Forall₂ RoundIs s.1.val [r]) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro j it it' ⟨rs, size⟩ hj e ⟨h1, h2⟩
    have hj : j.val = 0 := by simpa [hl] using hj
    have : j.val < w.live.val.length := by simp [hl, hj]
    rw [hj] at h1 ⊢
    have h1 : rs.val = [] := by simpa using h1
    have h2 : size.val = 0 := h2 hj
    simp only [work.Work.ask_loop0.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, hl])]
    refine spec_bind h fun x hx => spec_bind (hx.opens (by omega)) fun i hi => ?_
    step as ⟨size1, _⟩
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simpa [hv, h1] using hx, nofun⟩
  · rintro it it' ⟨rs, size⟩ e ⟨h1, -⟩
    simp only [work.Work.ask_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using h1⟩
  rintro ⟨rs, size⟩ h1
  refine spec_bind (with_room_spec size) fun loc hl =>
    spec_bind (ask_local rs _ h1 loc hl (by rw [List.flatMap_singleton]; omega)) fun l h => ?_
  exact (spec_ok _).2 ⟨by rwa [List.flatMap_singleton] at h, rs, rfl, h1⟩
theorem take_key {w : work.Work} {run} (hw : KeyRun w run true) (x : task.Task) (hr : List.Forall₂ RoundIs w.asked.val [r])
    {CS} (hc : ClaimsAre w.claims CS) {o : Slice U32} {u} (hu : Holds o.val u) (hul : u.length = (gatesOf r).length)
    (hn : CS.length + (gatesOf r).length ≤ 2 ^ 20) (ht : w.taken.val ≤ 2) {P : Bool → circuit.Keygen → Prop}
    (h : ∀ s : Slice U32, Holds s.val u → circuit.Keygen.take run s ⦃ l run' => P l run' ⦄) :
    work.Work.take w x o ⦃ w' => ∃ l run', KeyRun w' run' l ∧ P l run' ∧ w'.taken.val = w.taken.val + 1 ∧
      ClaimsAre w'.claims (CS ++ claimsOf (gatesOf r) u) ⦄ := by
  obtain ⟨hk, ha, hl⟩ := hw
  unfold work.Work.take work.Work.take_loop
  let Q (i : Usize) (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool) (k : Option circuit.Keygen) (c : check.Claims) :=
    i = w.taken ∧ v = w.attempts ∧ ∃ l run', v1.val = [l] ∧ k = some run' ∧ P l run' ∧ ClaimsAre c (CS ++ claimsOf (gatesOf r) u)
  refine spec_bind (index_loop _ (fun j st => if j = 0 then st = (w.taken, w.attempts, w.live, w.keygen, w.asked, w.claims, 0#usize, 0#usize)
    else Q st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.2.1) (fun s => Q s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) _ _ _ (by simp)
    (by simp) ?_ ?_) ?_
  · intro j it it' st hj e hs
    have hj : j.val = 0 := by simpa [hl] using hj
    have : j.val < w.live.val.length := by simp [hl, hj]
    rw [if_pos hj] at hs
    subst hs
    obtain ⟨x0, hx0, hxr⟩ := forall₂_at hr (i := 0) rfl
    obtain ⟨h0, hx0⟩ := List.getElem?_eq_some_iff.1 hx0
    have hg := gatesOf_length r
    simp only [work.Work.take_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, hl])]
    step as ⟨r0, hr0⟩
    obtain rfl : r0 = x0 := hr0.trans hx0
    refine spec_bind (hxr.opens (by omega)) fun size hsize => ?_
    step as ⟨r1, hr1⟩
    obtain rfl : r1 = r0 := hr1.trans hx0
    refine spec_bind (claims_add_spec hc hxr hu (by simp; omega) (by omega)) fun c1 hc1 => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (stretch hu _ i1 (by simp; omega)) fun sl hsl => ?_
    have hsl : Holds sl.val u := by simpa [List.take_of_length_le (show u.length ≤ i1.val by simp at hi1; omega)] using hsl
    have one : work.Work.take_one ⟨w.taken, w.attempts, w.live, w.keygen, w.asked, c1⟩ x j sl ⦃ l w' =>
        ∃ run', w' = ⟨w.taken, w.attempts, w.live, some run', w.asked, c1⟩ ∧ P l run' ⦄ := by
      simp only [work.Work.take_one, hk]
      refine spec_bind (h sl hsl) ?_
      rintro ⟨l, run'⟩ hp
      exact (spec_ok _).2 ⟨_, rfl, hp⟩
    refine spec_bind one ?_
    rintro ⟨l, _⟩ ⟨run', rfl, hp⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨at1, _⟩
    step as ⟨k1, _⟩
    exact ⟨_, rfl, if_neg (Nat.succ_ne_zero _) ▸ ⟨rfl, rfl, l, run', by simp [hback, hl, hj], rfl, hp, hc1⟩⟩
  · intro it it' st e hs
    rw [if_neg (by simp [hl])] at hs
    simp only [work.Work.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  rintro ⟨i, v, v1, k, c⟩ ⟨rfl, rfl, l, run', h1, rfl, h2, h3⟩
  step as ⟨i2, hi2⟩
  exact ⟨l, run', ⟨rfl, ha, h1⟩, h2, hi2, h3⟩
theorem no_ready {w : work.Work} (h : w.attempts.val = []) : work.Work.ready w ⦃ rs => rs.val = [] ⦄ := by
  unfold work.Work.ready work.Work.ready_loop
  refine index_loop _ (fun _ (s : alloc.vec.Vec circuit.Ready) => s.val = []) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j _ _ _ hj
    simp [h] at hj
  · intro it it' s e hs
    simp only [work.Work.ready_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem key_void {w : work.Work} {run} (hw : KeyRun w run false) : AfterKeygen w .stop := by
  refine ⟨no_ready hw.2.1, ?_⟩
  unfold work.Work.fresh_key
  rw [hw.1]
  have : 0 < w.live.val.length := by simp [hw.2.2]
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, hw.2.2])]
  exact (spec_ok _).2 (by trivial)
theorem work_key {w : work.Work} {run m} (hw : KeyRun w run true) (h : circuit.Keygen.ready run ⦃ r => MaterialIs r m ⦄) :
    AfterKeygen w (.echo (byShows (fun x => .store x.1 x.2 m.s1) (keyFinish E m))) := by
  refine ⟨no_ready hw.2.1, ?_⟩
  unfold work.Work.fresh_key
  rw [hw.1]
  have : 0 < w.live.val.length := by simp [hw.2.2]
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, hw.2.2])]
  refine spec_bind h fun key ⟨h1, h2, h3⟩ => ?_
  have l1 := h1.length; have l2 := h2.length; have l3 := h3.length
  rw [List.length_ofFn] at l1 l2 l3
  step as ⟨i1, _⟩
  step as ⟨i3, _⟩
  step as ⟨out, ho⟩
  have := Usize.bounds_eq
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [ho, deref_val]; scalar_tac)) fun v3 e3 => ?_
  rw [ho, deref_val, List.nil_append] at e3
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [e3, deref_val]; scalar_tac)) fun v4 e4 => ?_
  rw [e3, deref_val] at e4
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [e4, deref_val, List.length_append]; scalar_tac)) fun v5 e5 => ?_
  rw [e4, deref_val] at e5
  exact (spec_ok _).2 ⟨m, e5 ▸ (h1.append h2).append h3, rfl⟩
/-- The circuit of key generation runs round by round up to the check. -/
theorem key_run {x : task.Task} (hk : x.kind = .Keygen) (τ : ℕ → Fq) (ns : List ℕ) : ∀ (w : work.Work) run c CS, KeyRun w run true →
    w.taken.val + ns.length = 2 → Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs ns c run →
    ClaimsAre w.claims CS → CS.length + ns.sum ≤ 2 ^ 20 → (∀ m ∈ ns, 2 ≤ m) → ns ≠ [] →
    WorkAt x τ AfterKeygen ns.length w (bySums (fun k cs => check τ cs <| k.elim .stop fun k =>
      .echo <| byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) c CS) := by
  induction ns with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
  | cons n ns ih =>
    intro w run c CS hw ht hF hC hsum hm _
    obtain _ | ⟨r, k⟩ := c
    · exact hF.elim
    obtain ⟨hsz, hask, htake⟩ := hF
    have hn := hm n (List.mem_cons_self ..)
    have hg := gatesOf_length r
    rw [List.sum_cons] at hsum
    rw [List.length_cons] at ht
    rw [List.length_cons, bySums_ask]
    refine ⟨_, _, rfl, by rw [List.length_map]; omega, spec_mono (ask_key hw hask (by omega)) ?_⟩
    rintro ⟨l, _⟩ ⟨hl, rs, rfl, hrs⟩
    refine ⟨hl, fun o u hu hul => ?_⟩
    rw [List.length_map] at hul
    refine spec_mono (take_key (w := { w with asked := rs }) hw x hrs hC hu hul (by omega) (by dsimp only; omega)
      fun s hs => htake s u hs (by omega)) ?_
    rintro w' ⟨l, run', hw', hP, ht', hC'⟩
    refine spec_mono (taken_spec _) fun tk e1 => spec_mono (rounds_spec _) fun b e2 => spec_mono (live_spec _) fun cnt e3 => ?_
    rw [hk] at e2
    rw [hw'.2.2] at e3
    subst tk
    dsimp only at ht' e2
    have hcl : (CS ++ claimsOf (gatesOf r) u).length = CS.length + (gatesOf r).length := by
      rw [List.length_append, claimsOf, List.length_mapIdx]
    cases l
    · rw [if_neg (by simp [e3]), show k u = .ret none from hP, bySums_ret]
      exact ⟨_, _, rfl, hC', by omega, by omega, key_void hw'⟩
    split
    · exact ih w' run' _ _ hw' (by omega) hP hC' (by omega) (fun m h => hm m (List.mem_cons_of_mem _ h)) (by rintro rfl; simp at ht; omega)
    · obtain rfl : ns = [] := List.length_eq_zero_iff.1 (by simp at e3; omega)
      generalize k u = c at hP
      obtain (_ | m) | _ := c
      · exact hP.elim
      · exact ⟨_, _, rfl, hC', by omega, by omega, work_key hw' hP⟩
      · exact hP.elim
end
/-- **Key generation**: one circuit of two rounds on the values from place 2,944 on. -/
theorem work_keygen [Ext] (x : task.Task) (hk : x.kind = .Keygen) (ht : x.target = none) (fresh : Slice U32) (τ : ℕ → Fq)
    (n : ℕ) (hf : Holds fresh.val ((List.range n).map τ)) (hn : 2944 + 11544 ≤ n) :
    work.Work.new x 0#usize fresh 2944#usize ⦃ w => WorkAt x τ AfterKeygen 2 w (keygen E τ) ⦄ := by
  unfold work.Work.new
  have := N2_val
  have hm : fresh.val.length = n := by simpa using hf.length
  refine spec_bind (values_form x.form) fun size ⟨hsize, hle⟩ => ?_
  refine spec_bind (work_new_loop x.form fresh 0#usize size hf (by simp; omega) (fun _ _ => True) nofun) fun l ⟨hl, _⟩ => ?_
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_pos (hb.2 hk)]
  have one : (do
      let i ← task.Task.work_values x
      let i1 ← 2944#usize + i
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) fresh ⟨2944#usize, i1⟩
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let k ← circuit.Keygen.new v
      ok (some k)) ⦃ r => ∃ run, r = some run ∧ Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs
        [5904, 5640] (keyPrepare fun i => τ (2944 + i)) run ⦄ := by
    have values : task.Task.work_values x ⦃ i => i.val = 11544 ⦄ := by
      simp only [task.Task.work_values, ht]
      exact spec_bind (work_kind_eq _ _) fun b hb => if_pos (hb.2 hk) ▸ sizes_hold.2.2.1
    refine spec_bind values fun i hi => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (stretch hf _ i1 (by simp; omega)) fun s hs => spec_bind (to_vec32 s) fun v hv =>
      spec_bind (generates.1 v _ ?_) fun run h => (spec_ok _).2 ⟨run, rfl, h⟩
    refine holds_ofFn.2 (Has.congr (f := fun i => τ (2944 + i)) ?_ fun i hi => by rw [nth, dif_pos hi])
    have e : i1.val - 2944 = 11544 := by omega
    rw [← holds_range, hv, ← e]
    convert hs using 1
    refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
    simp
  refine spec_bind one ?_
  rintro _ ⟨run, rfl, hF⟩
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_pos (hb.2 hk), bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  exact key_run hk τ [5904, 5640] _ run _ [] ⟨rfl, List.length_eq_zero_iff.1 hl, by simp [hv]⟩ rfl hF hc (by decide) (by decide) nofun
end Refine.Gyre
