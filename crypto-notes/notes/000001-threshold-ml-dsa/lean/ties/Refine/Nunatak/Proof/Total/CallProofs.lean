import Refine.Nunatak.Proof.Total.CallParts
import Refine.Nunatak.Proof.Total.Store
/-! # The calls of a batch, on the byte forms of the engine -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

variable [nunatak.Ext] {Now Live} (w : Words64) (D : Defined) (E : EngineOk Now Live) {S : List Bytes}
  {x : nunatak.party.Party} (G : Good Live x) (hn : Room x)
omit [nunatak.Ext] in
theorem in_work_eq : nunatak.party.Party.batch_in_work x = ok (decide (InWork x)) := by
  unfold nunatak.party.Party.batch_in_work InWork
  rcases x.preparing with _ | _ | _ | _ | _ <;> simp
omit [nunatak.Ext] in
theorem copy_out {β : Type} (i) (u : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U8))) (k : alloc.vec.Vec (alloc.vec.Vec U8) → Result β) :
    (do let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i u
        let v1 ← alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8) v.deref
        k v1) = k u.val := by
  obtain ⟨v, e, h⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU8)
    u.val.deref fun y _ => vec_clone y)
  obtain rfl : v = u.val := vec_ext (by rw [← deref_val u.val, h]; rfl)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e]
include D G in
theorem begin_total' (plan seed clock) :
    nunatak.party.Party.begin x plan seed clock ⦃ r x' => Opening x plan seed clock r x' ∧ Good Live x' ⦄ := by
  unfold nunatak.party.Party.begin Opening
  rw [in_work_eq, bind_tc_ok]
  by_cases e : InWork x
  · rw [if_pos (decide_eq_true e)]; exact (WP.spec_ok _).2 ⟨by simp [e], G⟩
  rw [if_neg (by simpa using e)]
  simp only [e, if_false]
  step with Engine.forms.valid plan as ⟨b, hb⟩
  replace hb : b = true ↔ PlanOk plan := hb
  by_cases v : PlanOk plan
  swap
  · rw [if_neg (by rwa [hb])]; exact (WP.spec_ok _).2 ⟨by simp [v], G⟩
  rw [if_pos (hb.2 v)]
  by_cases c : plan.roles.first = x.number
  swap
  · rw [if_pos (bne_iff_ne.2 c)]; exact (WP.spec_ok _).2 ⟨by simp [v, c], G⟩
  rw [if_neg (by simp [c])]
  simp only [v, c, not_true_eq_false, if_false, ne_eq]
  step with old_roundings_spec x plan (by have := v.facts.2.2.1; omega) as ⟨r, hr⟩
  rcases o : olds x plan with a | l <;> simp only [o] at hr ⊢
  · simp only [hr, res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
    exact ⟨⟨rfl, rfl⟩, G⟩
  obtain ⟨u, rfl, -⟩ := hr
  obtain ⟨n1, h1⟩ := D.hedge seed clock x.secret.pair.val[plan.roles.second.val]!
  simp only [res_branch_ok, nunatak.Roles.a, bind_tc_ok, index3 _ _ v.facts.1.2.2.1, h1, Std.lift, ct.open_slice]
  step with begin_spec v n1 as ⟨m, hm⟩
  obtain ⟨S, a₁, a₂, a₃, -⟩ := G
  exact ⟨⟨n1, m, rfl, rfl, hm, rfl⟩, (Rest.next ⟨a₁, a₂, a₃⟩ _).good ⟨v, c⟩⟩
include D G in
theorem join_total' (roles msg seed clock) (s : Short msg) : nunatak.party.Party.join x roles msg seed clock
    ⦃ r x' => Joining x roles msg seed clock r x' ∧ Good Live x' ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.join Joining
  rw [in_work_eq, bind_tc_ok]
  by_cases e : InWork x
  · rw [if_pos (decide_eq_true e)]; exact (WP.spec_ok _).2 ⟨by simp [e], G⟩
  rw [if_neg (by simpa using e)]
  simp only [e, if_false]
  step with read_begin_spec msg s as ⟨b, hb⟩
  split at hb
  swap
  · rename_i v
    simp only [hb, res_branch_err, res_back, bind_tc_ok, WP.spec_ok, dif_neg v]
    exact ⟨⟨rfl, rfl⟩, G⟩
  rename_i ex
  have v := (IsBegin.iff.1 ex.choose_spec).1
  simp only [hb, res_branch_ok, bind_tc_ok, dif_pos ex]
  generalize ex.choose = y at v
  obtain ⟨plan, n1⟩ := y
  simp only [uncurry_apply_pair, roles_ne, bind_tc_ok] at v ⊢
  by_cases c' : plan.roles = roles
  swap
  · rw [if_pos (decide_eq_true c')]; exact (WP.spec_ok _).2 ⟨by simp [c'], G⟩
  rw [if_neg (by simp [c'])]
  by_cases c : plan.roles.second = x.number
  swap
  · rw [if_pos (bne_iff_ne.2 c)]; exact (WP.spec_ok _).2 ⟨by simp [c], G⟩
  rw [if_neg (by simp [c])]
  have z : ¬ (plan.roles ≠ roles ∨ plan.roles.second ≠ x.number) := fun z => z.elim (· c') (· c)
  simp only [z, if_false]
  step with old_roundings_spec x plan (by have := v.facts.2.2.1; omega) as ⟨r, hr⟩
  rcases o : olds x plan with a | l <;> simp only [o] at hr ⊢
  · simp only [hr, res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
    exact ⟨⟨rfl, rfl⟩, G⟩
  obtain ⟨u, rfl, -⟩ := hr
  obtain ⟨n2, h2⟩ := D.hedge seed clock x.secret.pair.val[plan.roles.first.val]!
  obtain ⟨rq, h₃, hq⟩ := WP.spec_imp_exists (request_spec v x.public.tr n1 n2)
  obtain ⟨sid, h₄⟩ := D.sid rq.deref
  obtain ⟨tag, h₅⟩ := request_tag_returns D x.secret.pair.val[plan.roles.first.val]! sid false
  simp only [res_branch_ok, nunatak.Roles.b, bind_tc_ok, index3 _ _ v.facts.1.2.1, h2, h₃, h₄, h₅, Std.lift, ct.open_slice]
  step as ⟨m₀, hm₀⟩
  step as ⟨m, hm⟩
  try (case h => simp [hm₀]; omega)
  obtain ⟨S, a₁, a₂, a₃, -⟩ := G
  exact ⟨⟨n2, sid, tag, m, rq.deref, rfl, by rw [deref_val]; exact hq, h₄, h₅, rfl, by simp [hm, hm₀], rfl⟩,
    (Rest.next ⟨a₁, a₂, a₃⟩ _).good ⟨v, c⟩⟩
omit [nunatak.Ext] in
theorem IsRequest.length {tr r n1 n2 y} (h : IsRequest tr r n1 n2 y) (t : tr.length = 64) : y.length ≤ 4600 := by
  obtain ⟨rq, a, b, -, -, rfl⟩ := h
  have := planWire_length ⟨_, a, b⟩
  simp only [Engine.requestBytes, List.length_append, planBytes_eq a, t, Engine.b32Bytes_length,
    show (Engine.lab "request").length = 15 by decide]
  omega
include w D G in
theorem ask_total' (n2) : nunatak.party.Party.ask x n2 ⦃ r x' => Asking x n2 r x' ∧ Good Live x' ⦄ := by
  have := usize_room
  have tag32 : nunatak.engine.REQUEST_TAG.val = 32 := by simp [global_simps]
  obtain ⟨S, a₁, a₂, a₃, work⟩ := G
  have R : Rest S x := ⟨a₁, a₂, a₃⟩
  have out := out_of_turn_good (Live := Live) w D R
  unfold nunatak.party.Party.ask Asking
  unfold Working at work
  rcases e : x.preparing with _ | ⟨plan, n1⟩ | _ | _ | _ <;> simp only [e, core.option.Option.take, uncurry_apply_pair] at out work ⊢
  case some.Begun =>
    step as ⟨i, hi⟩
    by_cases c : n2.val.length = 64
    swap
    · rw [if_pos (by simp; scalar_tac)]
      exact WP.spec_bind (drop_good (Live := Live) w D (R.next none) rfl plan) fun y h =>
        (WP.spec_ok _).2 ⟨by rw [if_pos c]; exact ⟨rfl, h.1⟩, h.2.1⟩
    rw [if_neg (by simp; scalar_tac)]
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    step with request_spec work.1 _ n1 _ as ⟨rq, hq⟩
    have := hq.length (by simp)
    rw [bytes_length] at this
    obtain ⟨sid, h₄⟩ := D.sid rq.deref
    obtain ⟨tag, h₅⟩ := request_tag_returns D x.secret.pair.val[plan.roles.second.val]! sid true
    simp only [vec_clone, nunatak.Roles.a, bind_tc_ok, index3 _ _ work.1.facts.1.2.2.1, h₄, h₅]
    step as ⟨m₀, hm₀⟩
    try (case h => simp; omega)
    step as ⟨z, hz⟩
    step as ⟨m, hm⟩
    try (case h => simp [hm₀, hz]; omega)
    refine ⟨?_, (R.next _).good ⟨work.1, work.2, _, _, hq⟩⟩
    rw [if_neg (by simpa using c)]
    exact ⟨rq, m, sid, tag, by simpa [Array.from_slice, ht, hs, c] using hq, h₄, h₅, rfl, by simp [hm, hm₀, hz], rfl⟩
  all_goals
    exact WP.spec_bind out fun ⟨a, y⟩ ⟨h₁, h₂, h₃⟩ => (WP.spec_ok _).2 ⟨⟨congrArg _ h₁, h₂⟩, h₃⟩
omit [nunatak.Ext] in
theorem IsRequest.roles {tr r r' n1 n2 n1' n2' y} (h : IsRequest tr r n1 n2 y) (h' : IsRequest tr r' n1' n2' y) :
    r.roles = r'.roles := by
  obtain ⟨rq, a, b, -, -, e⟩ := h
  obtain ⟨rq', a', b', -, -, e'⟩ := h'
  obtain rfl := Engine.requestBytes_inj b b' (e.symm.trans e')
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := r
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := r'
  simp only [nunatak.Roles.mk.injEq, UScalar.eq_equiv]
  exact ⟨a.roles.1.trans a'.roles.1.symm, a.roles.2.1.trans a'.roles.2.1.symm, a.roles.2.2.trans a'.roles.2.2.symm⟩
include w E G in
theorem deal_total' (roles rq) (s : Short rq) : nunatak.party.Party.deal x roles rq ⦃ r => Dealing x roles rq r ⦄ := by
  have := room64 w
  have tag32 : nunatak.engine.REQUEST_TAG.val = 32 := by simp [global_simps]
  obtain ⟨S, M, -⟩ := G
  obtain ⟨o, e, h⟩ := WP.spec_imp_exists (E.dealer (keysIn x) rq M.keys s)
  unfold nunatak.party.Party.deal Dealing
  unfold Short at s
  step as ⟨i, hi⟩
  by_cases c : 64 ≤ rq.val.length
  swap
  · rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).2 (by rw [dif_neg fun z => c z.1])
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨pl, hp⟩
  replace hp : pl.val = rq.val.take (rq.val.length - 64) := by
    rw [show rq.val.length - 64 = k.val by scalar_tac]; simpa using hp
  step with Engine.forms.readRequest x.public.tr pl (by rw [hp]; simp; omega) as ⟨o', ho⟩
  rw [hp] at ho
  rcases o' with _ | ⟨plan, n1, n2⟩
  · simp only [core.option.Option.ok_or, bind_tc_ok, res_branch_err, res_back, WP.spec_ok]
    rw [dif_neg fun ⟨_, _, _, _, z, i, a, _, _, b⟩ => ho z a i.once b]
    trivial
  have ex : 64 ≤ rq.val.length ∧ ∃ plan, ∃ n1 n2, IsRequest (bytes x.public.tr.val) plan n1 n2
      (bytes (rq.val.take (rq.val.length - 64))) := ⟨c, plan, _, _, ho⟩
  obtain ⟨_, _, q⟩ := ex.2.choose_spec
  simp only [core.option.Option.ok_or, bind_tc_ok, res_branch_ok, uncurry_apply_pair, roles_ne, dif_pos ex, q.roles ho]
  by_cases d : plan.roles = roles
  swap
  · rw [if_pos (decide_eq_true d)]; exact (WP.spec_ok _).2 (by rw [if_pos d])
  rw [if_neg (by simp [d])]
  simp only [d, ne_eq, not_true_eq_false, if_false, nunatak.party.Party.keys, bind_tc_ok]
  erw [e]
  rcases o with ⟨one, two⟩ | a
  · have := h one two rfl
    simp only [res_branch_ok, bind_tc_ok, uncurry_apply_pair]
    refine WP.spec_bind (put_spec _ _ (by simp; omega)) fun u hu => ?_
    have : u.val.length = 4 + one.val.length := by simpa [le] using congrArg List.length hu
    refine WP.spec_bind (extend_spec _ _ (by simp; omega)) fun m hm => (WP.spec_ok _).2 ⟨_, rfl, m, rfl, ?_⟩
    rw [hm, bytes_append, hu]; simp
  · simp only [res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl⟩
include w E in
theorem open_batch_spec {S} (M : Marked' S x) {plan} (v : PlanOk plan) (now : Now plan) (role : plan.roles.first = x.number) {rq : Slice U8} {n1 n2 : Std.Array U8 32#usize} {sid}
    (hq : IsRequest (bytes x.public.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.val))
    (hs : nunatak.hash.sid rq = ok sid) (reply : Slice U8) (s : Short reply) :
    nunatak.party.Party.open_batch x plan rq reply ⦃ r =>
      let k := number ((bytes reply.val).take 4)
      if reply.val.length < 4 + k then r = .Err .Malformed else match olds x plan with
        | .error e => r = .Err e
        | .ok old => ∃ (u : alloc.vec.Vec _) (one two : Slice U8), u.val = old ∧ one.val = (reply.val.drop 4).take k ∧
            two.val = reply.val.drop (4 + k) ∧ nunatak.engine.open_first (keysIn x) rq u one two = ok r ∧
            ∀ s m, r = .Ok (s, m) → Live plan sid s ⦄ := by
  have := room64 w
  unfold Short at s
  unfold nunatak.party.Party.open_batch
  step as ⟨r, a, hr⟩
  split at hr
  swap
  · simp only [hr.1, res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
    rw [if_pos (by omega)]; trivial
  obtain ⟨⟨k, rfl, hk⟩, ha⟩ := hr
  replace hk : k.val = number ((bytes reply.val).take 4) := by simpa using hk
  replace ha : a.val = 4 := by simpa using ha
  have kl : k.val < 2 ^ 32 := by scalar_tac
  have ck : (UScalar.cast .Usize k).val = k.val := by simp
  simp only [res_branch_ok, bind_tc_ok, Std.lift, ← hk]
  step as ⟨r, b, hr⟩
  rw [ck, ha] at hr
  split at hr
  swap
  · simp only [hr.1, res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
    rw [if_pos (by omega)]; trivial
  obtain ⟨⟨one, rfl, h1⟩, hb⟩ := hr
  simp only [res_branch_ok, bind_tc_ok, if_neg (show ¬ reply.val.length < 4 + k.val by omega)]
  step with old_roundings_spec x plan (by have := v.facts.2.2.1; omega) as ⟨r, hr⟩
  rcases o : olds x plan with e | l <;> simp only [o] at hr ⊢
  · simp only [hr, res_branch_err, res_back, bind_tc_ok, WP.spec_ok]
  obtain ⟨u, rfl, hu⟩ := hr
  simp only [res_branch_ok, bind_tc_ok, nunatak.party.Party.keys, copy_out]
  step as ⟨two, h2, _⟩
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (E.first (keysIn x) plan n1 n2 rq sid u.val one two now role M.keys hq hs (hu ▸ M.olds o)
    (by unfold Short; rw [h1]; simp; omega) (by unfold Short; rw [h2]; simp; omega))
  erw [e]
  exact (WP.spec_ok _).2 ⟨u.val, one, two, hu, h1, by rw [h2, hb], e, h⟩
include w D E G hn in
theorem dealt_total' (now : ∀ y ∈ x.preparing, Now (planIn y)) (reply) (s : Short reply) :
    nunatak.party.Party.dealt x reply ⦃ r x' => Taking x reply r x' ∧ Good Live x' ⦄ := by
  have := room64 w
  have room : x.seen.val.length < 2 ^ 20 := hn
  obtain ⟨S, a₁, a₂, a₃, work⟩ := G
  have R : Rest S x := ⟨a₁, a₂, a₃⟩
  have out := out_of_turn_good (Live := Live) w D R
  unfold nunatak.party.Party.dealt
  unfold Working at work
  rcases e : x.preparing with _ | _ | ⟨plan, rq⟩ | _ | _ <;> simp only [e, core.option.Option.take, uncurry_apply_pair] at out work ⊢
  case some.Asked =>
    obtain ⟨v, c, n1, n2, hq⟩ := work
    obtain ⟨sid, hs⟩ := D.sid rq.deref
    simp only [hs, bind_tc_ok]
    step with saw_spec _ sid as ⟨b, hb⟩
    by_cases g : sid ∈ x.seen.val
    · rw [if_pos (hb.2 g)]
      exact (WP.spec_ok _).2 ⟨by unfold Taking; rw [e]; dsimp only; exact ⟨sid, hs, by rw [if_pos g]; exact ⟨rfl, rfl⟩⟩, R.idle⟩
    rw [if_neg (by rwa [hb])]
    step with open_batch_spec w E (R.next none).1 v (now _ e) c (n1 := n1) (n2 := n2) (by simpa using hq) hs reply s as ⟨r, hr⟩
    have same : olds { x with preparing := none } plan = olds x plan := rfl
    rw [same] at hr
    rcases r with ⟨sg, m⟩ | a
    · have : ¬ reply.val.length < 4 + number ((bytes reply.val).take 4) := fun y => by simp [y] at hr
      simp only [if_neg this] at hr
      rcases o : olds x plan with e | l <;> simp only [o] at hr
      · cases hr
      obtain ⟨a, one, two, h₁, h₂, h₃, h₄, h₅⟩ := hr
      simp only [res_branch_ok, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      refine ⟨?_, (R.sees _ hu g).good ⟨v, .inl c, sid, h₅ _ _ rfl, by simp [hu], R.unseen g⟩⟩
      unfold Taking; rw [e]; dsimp only; rw [o]
      refine ⟨sid, hs, ?_⟩
      rw [if_neg g, if_neg this]
      exact ⟨a, one, two, _, h₁, h₂, h₃, h₄, rfl, { x with seen := u }, ⟨hu, rfl⟩, rfl⟩
    · simp only [res_branch_err, res_back, bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨?_, R.idle⟩
      unfold Taking; rw [e]; dsimp only
      refine ⟨sid, hs, ?_⟩
      rw [if_neg g]
      split_ifs at hr ⊢
      · cases hr; exact ⟨rfl, rfl⟩
      rcases o : olds x plan with e | l <;> simp only [o] at hr ⊢
      · cases hr; exact ⟨rfl, rfl⟩
      obtain ⟨a, one, two, h₃, h₄, h₅, h₆, -⟩ := hr
      exact ⟨a, one, two, _, h₃, h₄, h₅, h₆, rfl, rfl⟩
  all_goals
    exact WP.spec_bind out fun ⟨a, y⟩ ⟨h₁, h₂, h₃⟩ => (WP.spec_ok _).2
      ⟨by unfold Taking; rw [e]; dsimp only; exact ⟨congrArg _ h₁, h₂⟩, h₃⟩
/-- The end of exchange_batch, once the engine has given the signer s and the reply m. -/
def goes (x : nunatak.party.Party) (plan : nunatak.engine.Plan) (s : nunatak.engine.Signer) (m : Option (alloc.vec.Vec U8)) :
    Result (core.result.Result (Option (alloc.vec.Vec U8)) Abort × nunatak.party.Party) := do
  let b ← nunatak.engine.Signer.finished s
  if b then
    let o ← nunatak.engine.Signer.prepared s
    match o with
    | .Ok y => do
      let (r, x') ← nunatak.party.Party.keep x y
      match r with
      | .Ok _ => ok (.Ok m, x')
      | .Err e => ok (.Err e, x')
    | .Err e => ok (.Err e, x)
  else ok (.Ok m, { x with preparing := some (.Running plan s) })
/-- The end of exchange: an abort drops the plan if drops is set, and the party forgets. -/
def ending (plan : nunatak.engine.Plan) (drops : Bool)
    (f : Result (core.result.Result (Option (alloc.vec.Vec U8)) Abort × nunatak.party.Party)) :
    Result (core.result.Result (Option (alloc.vec.Vec U8)) Abort × nunatak.party.Party) := do
  let (r, x) ← f
  let b ← core.result.Result.is_err r
  let x₂ ← if b then if drops then nunatak.party.Party.drop_plan x plan else ok x else ok x
  let x₃ ← nunatak.party.Party.forget x₂
  ok (r, x₃)
/-- How a batch ends at an abort. -/
def ends (x : nunatak.party.Party) (plan : nunatak.engine.Plan) : Bool → nunatak.party.Party → Prop
  | true => Drops x plan
  | false => (· = idle x)
include w D in
theorem then_forget {r : core.result.Result (Option (alloc.vec.Vec U8)) Abort} {P : nunatak.party.Party → Prop} (h : P x)
    (G : Good Live x) (u : x.preparing = none ∨ ∃ a b, x.preparing = some (.Running a b)) : (do let x₃ ← nunatak.party.Party.forget x; ok (r, x₃)) ⦃ r' x' =>
      r' = r ∧ (∃ x₂, Forgets x₂ x' ∧ P x₂) ∧ Good Live x' ⦄ := by
  obtain ⟨y, e, g⟩ := WP.spec_imp_exists (forget_good w D G u)
  rw [e, bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨rfl, ⟨x, g.1, h⟩, g.2⟩
include w D in
theorem ending_err (R : Rest S x) (idle : x.preparing = none) (plan drops e) : ending plan drops (ok (.Err e, x)) ⦃ r x' =>
    r = .Err e ∧ (∃ x₂, Forgets x₂ x' ∧ ends x plan drops x₂) ∧ Good Live x' ⦄ := by
  simp only [ending, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_err, if_true]
  cases drops
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact then_forget w D (by show x = _; unfold Refine.Nunatak.idle; rw [← idle]) (R.good (by simp only [Working, idle]))
      (.inl idle)
  · simp only [if_true]
    exact WP.spec_bind (drop_good w D R idle plan) fun y h => then_forget w D h.1 h.2.1 (.inl h.2.2)
theorem ending_ok (plan drops m) :
    ending plan drops (ok (.Ok m, x)) = (do let x₃ ← nunatak.party.Party.forget x; ok (.Ok m, x₃)) := by
  simp [ending, core.result.Result.is_err]
include w D E in
theorem goes_spec (R : Rest S x) (idle : x.preparing = none) (cnt : S.length < 2 ^ 20) {plan sid s} (drops m) (v : PlanOk plan)
    (now : Now plan) (role : plan.roles.first = x.number ∨ plan.roles.second = x.number) (L : Live plan sid s)
    (seen : x.seen.val.getLast? = some sid) (new : bytes sid.val ∉ S) : ending plan drops (goes x plan s m) ⦃ r x' =>
      (∃ x₂, Forgets x₂ x' ∧ Goes x plan s m (ends x plan drops) r x₂) ∧ Good Live x' ⦄ := by
  unfold goes Goes
  obtain ⟨b, hb⟩ : ∃ b, nunatak.engine.Signer.finished s = ok b := by
    unfold nunatak.engine.Signer.finished; split_ifs <;> exact ⟨_, rfl⟩
  cases b
  · have : ¬ (ok false : Result Bool) = ok true := fun e => by cases Result.ok_injective e
    simp only [hb, bind_tc_ok, Bool.false_eq_true, if_false, ending_ok, this]
    exact WP.spec_mono (then_forget w D (P := (· = { x with preparing := some (.Running plan s) })) rfl
      ⟨S, R.1.frame _ x.seen, R.2.1, R.2.2, v, role, sid, L, seen, new⟩ (.inr ⟨_, _, rfl⟩))
      fun ⟨r, x'⟩ ⟨a, ⟨y, b, c⟩, d⟩ => ⟨⟨y, b, a, c⟩, d⟩
  obtain ⟨r, e, y, rfl, k, rfl, rfl, -⟩ := WP.spec_imp_exists (E.prepared _ _ _ now L hb)
  obtain ⟨⟨r, x'⟩, e', h⟩ := WP.spec_imp_exists (keep_total R.1 idle cnt k role new)
  simp only [hb, e, e', bind_tc_ok, if_true, uncurry_apply_pair]
  rw [WP.uncurry'_pair] at h
  have fresh : ∀ k ∈ x.nonces.val, k.name.sid ≠ y.sid := fun k hk e => new (e ▸ (R.1.named.1 k hk).1)
  rcases o : olds x y.plan with a | l <;> simp only [o] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact WP.spec_mono (ending_err w D R idle y.plan drops a) fun ⟨r, x'⟩ ⟨h₁, ⟨z, h₂, h₃⟩, h₄⟩ =>
      ⟨⟨z, h₂, y, rfl, k, rfl, seen, R.2.1, R.1.fresh new, fresh, h₁, h₃⟩, h₄⟩
  obtain ⟨rfl, St, M⟩ := h
  simp only [ending_ok]
  obtain ⟨s', p'⟩ : x'.seen = x.seen ∧ x'.preparing = none := by
    obtain ⟨U, τs, -, -, -, -, -, rest⟩ := St
    exact ⟨congrArg (·.seen) rest, congrArg (·.preparing) rest⟩
  have G : Good Live x' := by
    refine ⟨_, M, s' ▸ R.2.1, fun b m => ?_, by simp only [Working, p']⟩
    rw [s']
    rcases List.mem_append.1 m with m | m
    · exact R.2.2 b m
    · exact List.mem_singleton.1 m ▸ List.mem_map_of_mem (List.mem_of_getLast? seen)
  exact WP.spec_mono (then_forget w D (P := Stores x y) St G (.inl p')) fun ⟨r, x'⟩ ⟨a, ⟨z, b, c'⟩, d⟩ =>
    ⟨⟨z, b, y, rfl, k, rfl, seen, R.2.1, R.1.fresh new, fresh, a, c'⟩, d⟩
theorem Goes.idle {plan s m F r x'} (h : Goes { x with preparing := none } plan s m F r x') : Goes x plan s m F r x' := h
theorem running_eq (plan s msg) : nunatak.party.Party.exchange_batch x (.Running plan s) msg = (do
    let (o, s') ← nunatak.engine.Signer.exchange s msg
    match o with
    | .Ok m => goes x plan s' m
    | .Err e => ok (.Err e, x)) := by
  unfold nunatak.party.Party.exchange_batch goes
  dsimp only
  congr 1; funext ⟨o, s'⟩
  rcases o with m | e
  · simp only [uncurry_apply_pair, res_branch_ok, bind_tc_ok]
    congr 1; funext b
    split
    · congr 1; funext r
      rcases r with y | e
      · simp only [res_branch_ok, bind_tc_ok]
        congr 1; funext ⟨r, x'⟩
        cases r <;> simp only [uncurry_apply_pair, res_branch_ok, res_branch_err, res_back, bind_tc_ok]
      · simp only [res_branch_err, res_back, bind_tc_ok]
    · rfl
  · simp only [uncurry_apply_pair, res_branch_err, res_back, bind_tc_ok]
theorem joined_eq (plan n1 n2 msg) : nunatak.party.Party.exchange_batch x (.Joined plan n1 n2) msg = (do
    let rq ← nunatak.engine.request x.public.tr plan n1 n2
    let sid ← nunatak.hash.sid rq.deref
    let b ← nunatak.party.Party.saw x sid
    if b then ok (.Err .Used, x) else
      let r ← nunatak.party.Party.old_roundings x plan
      match r with
      | .Err e => ok (.Err e, x)
      | .Ok old =>
        let o ← nunatak.engine.open_second (keysIn x) plan n1 n2 old.val msg
        match o with
        | .Err e => ok (.Err e, x)
        | .Ok y =>
          let u ← alloc.vec.Vec.push x.seen sid
          goes { x with seen := u } plan y.1 (some y.2)) := by
  unfold nunatak.party.Party.exchange_batch goes
  dsimp only
  congr 1; funext rq
  congr 1; funext sid
  congr 1; funext b
  split
  · rfl
  congr 1; funext r
  rcases r with old | e
  swap; simp only [res_branch_err, res_back, bind_tc_ok]
  simp only [res_branch_ok, bind_tc_ok, nunatak.party.Party.keys, plan_clone, copy_out]
  congr 1; funext o
  rcases o with ⟨s, m⟩ | e
  swap; simp only [res_branch_err, res_back, bind_tc_ok]
  simp only [uncurry_apply_pair, res_branch_ok, bind_tc_ok]
  congr 1; funext u
  congr 1; funext b
  split
  · congr 1; funext r
    rcases r with y | e
    · simp only [res_branch_ok, bind_tc_ok]
      congr 1; funext ⟨r, x'⟩
      cases r <;> simp only [uncurry_apply_pair, res_branch_ok, res_branch_err, res_back, bind_tc_ok]
    · simp only [res_branch_err, res_back, bind_tc_ok]
  · rfl
include w D E G hn in
theorem exchange_total' (now : ∀ y ∈ x.preparing, Now (planIn y)) (msg) (s : Short msg) :
    nunatak.party.Party.exchange x msg ⦃ r x' => Exchanging x msg r x' ∧ Good Live x' ⦄ := by
  have := room64 w
  have room : x.seen.val.length < 2 ^ 20 := hn
  obtain ⟨S, a₁, a₂, a₃, work⟩ := G
  have R : Rest S x := ⟨a₁, a₂, a₃⟩
  have cnt := R.length.trans_lt room
  have out := out_of_turn_good (Live := Live) w D R
  unfold nunatak.party.Party.exchange
  unfold Working at work
  rcases e : x.preparing with _ | _ | _ | ⟨plan, n1, n2⟩ | ⟨plan, sg⟩ <;>
    simp only [e, core.option.Option.take, uncurry_apply_pair, plan_of_eq, planOf, nunatak.party.drops_plan, bind_tc_ok]
      at out work ⊢
  case some.Running =>
    obtain ⟨v, role, sid, L, seen, new⟩ := work
    obtain ⟨⟨o, s'⟩, h, hl⟩ := WP.spec_imp_exists (E.exchange plan sid sg msg (now _ e) L s)
    show ending plan true _ ⦃ _ ⦄
    rw [running_eq, h]
    rcases o with m | a <;> simp only [bind_tc_ok, uncurry_apply_pair]
    · exact WP.spec_mono (goes_spec w D E (R.next none) rfl cnt true m v (now _ e) role (hl m rfl) seen new)
        fun ⟨r, x'⟩ ⟨⟨z, h₀, h₁⟩, h₂⟩ => ⟨by unfold Exchanging; rw [e]; dsimp only; exact ⟨z, _, _, h₀, h, h₁.idle⟩, h₂⟩
    · exact WP.spec_mono (ending_err w D (R.next none) rfl plan true a) fun ⟨r, x'⟩ ⟨h₁, ⟨z, h₀, h₂⟩, h₃⟩ =>
        ⟨by unfold Exchanging; rw [e]; dsimp only; exact ⟨z, _, _, h₀, h, h₁, h₂⟩, h₃⟩
  case some.Joined =>
    obtain ⟨v, role⟩ := work
    obtain ⟨rq, h₁, hq⟩ := WP.spec_imp_exists (request_spec v x.public.tr n1 n2)
    obtain ⟨sid, hs⟩ := D.sid rq.deref
    obtain ⟨b, h₂, hb⟩ := WP.spec_imp_exists (saw_spec { x with preparing := none } sid)
    replace hq : IsRequest (bytes x.public.tr.val) plan (bytes n1.val) (bytes n2.val) (bytes rq.deref.val) := by
      rw [deref_val]; exact hq
    show ending plan false _ ⦃ _ ⦄
    rw [joined_eq]
    simp only [h₁, hs, h₂, bind_tc_ok]
    by_cases g : sid ∈ x.seen.val
    · rw [if_pos (hb.2 g)]
      exact WP.spec_mono (ending_err w D (R.next none) rfl plan false _) fun ⟨r, x'⟩ ⟨a₁, ⟨z, a₀, a₂⟩, a₃⟩ =>
        ⟨by unfold Exchanging; rw [e]; dsimp only; exact ⟨z, _, sid, a₀, hq, hs, by rw [if_pos g]; exact ⟨a₁, a₂⟩⟩, a₃⟩
    rw [if_neg (by rwa [hb])]
    obtain ⟨u, h₃, hu⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec x.seen sid (by omega))
    obtain ⟨r, h₄, hr⟩ := WP.spec_imp_exists
      (old_roundings_spec { x with preparing := none } plan (by have := v.facts.2.2.1; omega))
    have same : olds { x with preparing := none } plan = olds x plan := rfl
    rw [same] at hr
    simp only [h₄, bind_tc_ok]
    rcases o : olds x plan with a | l <;> simp only [o] at hr
    · subst hr
      exact WP.spec_mono (ending_err w D (R.next none) rfl plan false _) fun ⟨r, x'⟩ ⟨a₁, ⟨z, a₀, a₂⟩, a₃⟩ =>
        ⟨by
          unfold Exchanging; rw [e]; dsimp only; rw [o]
          exact ⟨z, _, sid, a₀, hq, hs, by rw [if_neg g]; exact ⟨a₁, a₂⟩⟩, a₃⟩
    obtain ⟨old, rfl, ho⟩ := hr
    obtain ⟨r, h₅, hl⟩ := WP.spec_imp_exists (E.second (keysIn x) plan n1 n2 _ sid old.val msg (now _ e) role R.1.keys hq hs
      (ho ▸ R.1.olds o) s)
    dsimp only
    erw [h₅]
    rcases r with ⟨s', m⟩ | a <;> simp only [bind_tc_ok, h₃]
    · exact WP.spec_mono (goes_spec w D E (R.sees none hu g) rfl cnt false (some m) v (now _ e) (.inr role)
        (hl _ _ rfl) (by simp [hu]) (R.unseen g)) fun ⟨r, x'⟩ ⟨⟨z, a₀, a₁⟩, a₂⟩ =>
        ⟨by
          unfold Exchanging; rw [e]; dsimp only; rw [o]
          exact ⟨z, _, sid, a₀, hq, hs, by
            rw [if_neg g]; exact ⟨old.val, _, ho, h₅, { x with seen := u }, ⟨hu, rfl⟩, Goes.idle a₁⟩⟩, a₂⟩
    · exact WP.spec_mono (ending_err w D (R.next none) rfl plan false _) fun ⟨r, x'⟩ ⟨a₁, ⟨z, a₀, a₂⟩, a₃⟩ =>
        ⟨by
          unfold Exchanging; rw [e]; dsimp only; rw [o]
          exact ⟨z, _, sid, a₀, hq, hs, by rw [if_neg g]; exact ⟨old.val, _, ho, h₅, a₁, a₂⟩⟩, a₃⟩
  all_goals
    exact WP.spec_bind out fun ⟨a, y⟩ ⟨h₁, h₂, h₃⟩ => (WP.spec_ok _).2
      ⟨by unfold Exchanging; rw [e]; dsimp only; exact ⟨congrArg _ h₁, h₂⟩, h₃⟩

end Refine.Nunatak
