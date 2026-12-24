import Refine.Stateless.Proof.RoundsLate
import Refine.Stateless.Proof.LinkSeal
import Refine.Stateless.Proof.StartReport
/-! # A round seals what it sends -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem short {v : Buf} (h : v.val.length < 2 ^ 31) : v.deref.val.length < 2 ^ 59 ∧ v.deref.val.length + 80 ≤ Usize.max := by
  have := usize_big
  rw [deref_val]; omega
theorem three {α : Type} [Inhabited α] (a : Std.Array α 3#usize) : a.val = (List.range 3).map (a.val[·]!) := by
  have hl : a.val.length = 3 := a.property
  generalize a.val = l at hl
  match l, hl with
  | [a, b, c], _ => rfl
theorem bang_mem {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) {j : ℕ} (h : j < N.val) : a.val[j]! ∈ a.val := by
  have hl : a.val.length = N.val := a.property
  rw [getElem!_pos a.val j (by omega)]; exact List.getElem_mem _
theorem bang_set {α : Type} [Inhabited α] (a : Std.Array α 3#usize) (j : Usize) (x : α) (hj : j.val < 3) (l : ℕ) :
    (a.set j x).val[l]! = if l = j.val then x else a.val[l]! := by
  have hl : a.val.length = 3 := a.property
  simp only [Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j.val = l
  · subst h; simp [hl, hj]
  · simp [h, Ne.symm h]
variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys}
/-- The message for the role in place l, sealed if it is due. -/
abbrev outAt (T : Streams) (O : Oracles) (k : keys.Keys) (r : party.Run) (out : Std.Array Buf 3#usize) (due : Std.Array Bool 3#usize)
    (l : ℕ) : Option Bytes :=
  let w := (r.parties.val[l]!).val
  if due.val[l]! then some (sealedAs T O.mac (bytes (k.pair.val[w]!).val) (bytes (k.names.val[w]!).val) (bytes r.view.val)
    r.me.val w (bytes (out.val[l]!).val)) else none
theorem encrypt_reply_spec (R : Runs O) (D : Draws T) (r : party.Run) (out : Std.Array Buf 3#usize) (due : Std.Array Bool 3#usize)
    (hp : ∀ j < 3, (r.parties.val[j]!).val < 4) (hm : ∀ m ∈ out.val, m.val.length < 2 ^ 30) :
    party.Run.encrypt_reply r k out due ⦃ reply r' => r' = { r with sent := reply.out } ∧
      reply.out.val.map (·.map (bytes ·.val)) = (List.range 3).map (outAt T O k r out due) ∧ reply.report.val = [] ∧
      reply.signature = none ∧ reply.done = false ⦄ := by
  have := usize_big
  unfold party.Run.encrypt_reply party.Run.encrypt_reply_loop link.Reply.Insts.CoreDefaultDefault.default
  simp only [bind_tc_ok]
  let I (i : ℕ) (y : Std.Array (Option Buf) 3#usize × link.Reply) : Prop := y.1 = y.2.out ∧ y.2.report.val = [] ∧
    y.2.signature = none ∧ y.2.done = false ∧
    ∀ l < 3, (y.2.out.val[l]!).map (bytes ·.val) = if l < i then outAt T O k r out due l else none
  refine spec_bind (index_loop _ I (I 3) _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl, fun l hl => ?_⟩ ?_ ?_) ?_
  · interval_cases l <;> rfl
  · rintro i it it' ⟨a, y⟩ hi en ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    subst h0
    have hi : i.val < 3 := hi
    have hw := hp _ hi
    simp only [party.Run.encrypt_reply_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, at_eq due i hi, at_eq r.parties i hi,
      at_eq out i hi, at_eq k.pair _ (show _ < (4#usize).val from hw), at_eq k.names _ (show _ < (4#usize).val from hw)]
    split
    · rename_i c
      have := hm _ (bang_mem out hi)
      refine spec_bind (encrypt_named_spec R D _ _ _ _ _ _ (by rw [deref_val]; omega) (by rw [deref_val]; omega)) fun x ex => ?_
      simp only [clone_vec core.clone.CloneU8 (fun _ => rfl), asserted i hi, mut_eq _ i hi, update_eq _ i _ hi, bind_tc_ok,
        Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3, fun l hl => ?_⟩
      simp only [bang_set _ i _ hi]
      by_cases d : l = i.val
      · subst d; simp [outAt, c, ex, alloc.vec.Vec.deref]
      · rw [if_neg d, if_neg d, h4 l hl]
        exact if_congr (by omega) rfl rfl
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3, fun l hl => ?_⟩
      rw [h4 l hl]
      by_cases d : l = i.val
      · subst d; simp [outAt, c]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, y⟩ en h
    simp only [party.Run.encrypt_reply_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨a, y⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  subst h0
  simp only [Std.uncurry_apply_pair, wipe_array]
  refine (spec_ok _).2 ⟨rfl, ?_, h1, h2, h3⟩
  rw [three y.out, List.map_map]
  exact List.map_congr_left fun l hl => by simpa [List.mem_range.1 hl] using h4 l (List.mem_range.1 hl)
/-- The end of a round, after the role's part gave y and r₁. -/
def closes (k : keys.Keys) (y : Res (Std.Array Buf 3#usize × Std.Array Bool 3#usize)) (r₁ : party.Run) :
    Result (Res link.Reply × party.Run) :=
  match y with
  | .Ok (out, due) => do
    let i ← r₁.round + 1#usize
    let (reply, r₂) ← party.Run.encrypt_reply { r₁ with round := i } k out due
    let v ← party.Run.reported r₂ k
    if r₂.done then ok (.Ok { reply with report := v, signature := r₂.signature, done := true },
      { r₂ with reported_until := r₂.report.len, signature := none })
    else ok (.Ok { reply with report := v }, { r₂ with reported_until := r₂.report.len })
  | .Err a => ok (.Err a, r₁)
theorem step_eq (D : Draws T) {r : party.Run} {d x p v} (hd : r.done = false) (hx : IsCarried d x)
    (ho : party.Run.open_delivery r k d = ok (.Ok p)) (hv : bytes v.val = nextView T (bytes r.view.val) x.2) :
    party.Run.step r k d = (if r.role = .Dealer then party.Run.dealer_round { r with view := v } k p
      else party.Run.evaluator_round { r with view := v } k p r.view) >>= fun y => closes k y.1 y.2 := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (next_view_spec D r.view d.slots)
  obtain rfl : a = v := by ext1; exact bytes_inj.1 (by rw [ha, hv, hx.2])
  unfold party.Run.step
  simp only [hd, ho, ea, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
  cases hr : r.role <;> simp only [reduceCtorEq, if_true, if_false, wipe_array]
  all_goals
    refine (bind_assoc_eq _ _ _).trans (bind_congr fun ⟨y, r₁⟩ => ?_)
    rcases y with ⟨out, due⟩ | a <;> simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok, closes]
    rfl
theorem step (hw : Words64) (R : Runs O) (D : Draws T) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (r : party.Run)
    (d x p v y r₁ told) (hd : r.done = false) (hx : IsCarried d x) (ho : party.Run.open_delivery r k d = ok (.Ok p))
    (hv : bytes v.val = nextView T (bytes r.view.val) x.2)
    (hy : (if r.role = .Dealer then party.Run.dealer_round { r with view := v } k p
      else party.Run.evaluator_round { r with view := v } k p r.view) = ok (y, r₁))
    (h : ∀ o, y = .Ok o → r₁.me.val = e ∧ (∀ j < 3, (r₁.parties.val[j]!).val < 4) ∧ r₁.round.val < 2 ^ 32 ∧
      List.Forall₂ IsTold r₁.report.val told ∧ told.length < 2 ^ 20 ∧ ∀ m ∈ o.1.val, m.val.length < 2 ^ 30) :
    party.Run.step r k d ⦃ z r' => match y, z with
      | .Err a, .Err b => a = b ∧ r' = r₁
      | .Ok o, .Ok reply => reply.out = r'.sent ∧ reply.out.val.map (·.map (bytes ·.val)) = (List.range 3).map (fun l =>
          let w := (r₁.parties.val[l]!).val
          if o.2.val[l]! then some (sealedAs T O.mac (bytes (k.pair.val[w]!).val) (bytes (k.names.val[w]!).val)
            (bytes r₁.view.val) e w (bytes (o.1.val[l]!).val)) else none) ∧
        List.Forall₂ (fun (x : link.Reported) f => IsTold x.fact f ∧ reportBytes x f.bytes = K.report (bytes r₁.mu.val) e f)
          reply.report.val (told.drop r₁.reported_until.val) ∧ reply.done = r₁.done ∧
        reply.signature = (if r₁.done then r₁.signature else none) ∧ r'.round.val = r₁.round.val + 1 ∧
        r' = { r₁ with
          round := r'.round, sent := r'.sent, reported_until := r₁.report.len,
          signature := if r₁.done then none else r₁.signature }
      | _, _ => False ⦄ := by
  rw [step_eq D hd hx ho hv, hy, bind_tc_ok]
  rcases y with ⟨out, due⟩ | a
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h _ rfl
    obtain ⟨i, ei, hi⟩ := add_eq hw r₁.round 1#usize h3 (by simp)
    simp only [closes, ei, bind_tc_ok]
    refine spec_bind (encrypt_reply_spec R D { r₁ with round := i } out due h2 h6) ?_
    rintro ⟨reply, r₂⟩ ⟨rfl, e1, e2, e3, e4⟩
    refine spec_bind (reported_spec R hm hk _ told h1 h4 h5) fun l hl => ?_
    rw [← h1]
    cases c : r₁.done
    · exact (spec_ok _).2 ⟨rfl, e1, h1 ▸ hl, e4, e3, hi, by simp [c]⟩
    · exact (spec_ok _).2 ⟨rfl, e1, h1 ▸ hl, rfl, rfl, hi, by simp⟩
  · exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.Stateless.Round
