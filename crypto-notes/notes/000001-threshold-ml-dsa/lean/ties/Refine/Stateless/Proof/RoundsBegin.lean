import Refine.Stateless.Proof.RoundsSeal
import Refine.Stateless.Proof.RoundsTags
import Refine.Stateless.Proof.SignRing
import Refine.Stateless.Proof.Listing
import Refine.Stateless.Proof.Total.Adder
import Refine.Stateless.Proof.Start
/-! # What a session holds at its start -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H)

variable [nunatak_stateless.Ext] {T : Streams} {K : Keys} {e : Party} {k : keys.Keys}
/-- The parts of a run that its start sets before the adder is made. -/
@[reducible] def set (r : party.Run) :=
  (r.session, r.role, r.me, r.parties, r.mu, r.view, r.round, r.exchanges, r.words, r.report, r.signature, r.done)
theorem commit_summands_kept {F} {r : party.Run} {i xs sh} (h : set r = F) :
    Part (party.Run.commit_summands r k i xs sh) fun y => set y.1 = F := by
  unfold party.Run.commit_summands
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals exact h
theorem make_adder_kept {F} {r : party.Run} {w} (h : set r = F) : Part (party.Run.make_adder r k w) fun y => set y.2 = F := by
  have loop (it : Span) (r : party.Run) (xs sh) (h : set r = F) :
      Part (party.Run.make_adder_loop0 it r k xs sh) fun y => set y.1 = F := by
    unfold party.Run.make_adder_loop0
    refine Part.range _ (fun y => set y.1 = F) ?_ it (r, xs, sh) h
    rintro it ⟨r, xs, sh⟩ h
    simp only [party.Run.make_adder_loop0.body]
    refine Part.use (Part.next it) fun ⟨o, it'⟩ hn => Part.pair ?_
    cases o with
    | none => exact Part.ret h
    | some i => exact Part.use (commit_summands_kept h) fun _ h' => Part.pair (Part.pair (Part.ret ⟨h', hn rfl⟩))
  unfold party.Run.make_adder
  repeat' first
    | with_reducible refine Part.use (loop _ _ _ _ (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
theorem encrypt_reply_part {r : party.Run} {out due} :
    Part (party.Run.encrypt_reply r k out due) fun y => y.2 = { r with sent := y.1.out } := by
  unfold party.Run.encrypt_reply party.Run.encrypt_reply_loop link.Reply.Insts.CoreDefaultDefault.default
  simp only [bind_tc_ok]
  refine Part.use (Part.range (P := fun y => y.1 = y.2.out) _ (fun y => y.1 = y.2.out) ?_ _ _ rfl) fun ⟨a, y⟩ h =>
    Part.pair (Part.bind fun _ _ => Part.ret (by rw [show a = y.out from h]))
  rintro it ⟨a, y⟩ h
  obtain rfl : a = y.out := h
  simp only [party.Run.encrypt_reply_loop.body]
  refine Part.use (Part.next it) fun ⟨o, it'⟩ hn => Part.pair ?_
  cases o with
  | none => exact Part.ret rfl
  | some l =>
    refine Part.bind fun _ _ => Part.ite (fun _ => ?_) fun _ => Part.ret ⟨rfl, hn rfl⟩
    refine Part.bind fun _ _ => Part.bind fun _ _ => Part.bind fun _ _ => Part.bind fun _ _ => Part.bind fun x _ => ?_
    simp only [clone_vec core.clone.CloneU8 (fun _ => rfl), bind_tc_ok]
    refine Part.bind fun _ _ => Part.bind fun ⟨o₁, b₁⟩ e₁ => Part.pair (Part.bind fun a₁ e₂ => Part.bind fun _ _ => ?_)
    rw [e₁, bind_tc_ok, Std.uncurry_apply_pair]
    dsimp only at e₂ ⊢
    rw [e₂, bind_tc_ok]
    exact Part.ret ⟨rfl, hn rfl⟩
omit [nunatak_stateless.Ext] in
theorem words_part (s : link.Session) (hv : (listing s).Valid) {β : Type} {P : β → Prop} {f : Usize → Result β}
    (h : ∀ w : Usize, w.val = (listing s).items.length * (if (listing s).attempts then 24 else 20) → Part (f w) P) :
    Part (do
      let b ← link.Kind.Insts.CoreCmpPartialEqKind.eq s.kind .Nonces
      let per ← (if b then ok params.NONCE_LEN else ok params.COMMIT_LEN)
      let i ← s.items.len * per
      let words ← i / 64#usize
      f words) P := by
  rw [kind_eq, bind_tc_ok]
  refine Part.bind fun per ep => Part.use (mul_part _ _) fun i ei => ?_
  refine Part.use (Part.of_spec (Usize.div_spec i (by simp))) fun w ew => h w ?_
  have n : params.NONCE_LEN.val = 1280 := by simp [global_simps]
  have c : params.COMMIT_LEN.val = 1536 := by simp [global_simps]
  have l : (listing s).items.length = s.items.val.length := by simp [listing]
  rw [attempts_eq, l]
  cases hk : s.kind <;> simp only [hk, reduceCtorEq, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, ok.injEq] at ep ⊢
  all_goals subst ep; scalar_tac
theorem exchanges_part {w : Usize} {β : Type} {P : β → Prop} {f : Usize → Result β}
    (h : ∀ x : Usize, x.val = Total.PD.E (planData w.val) → Part (f x) P) :
    Part (do let p ← adder.plan_of w; let x ← adder.Plan.exchanges p; f x) P :=
  Part.use (Part.of_spec (plan_of_spec w)) fun _ hp => Part.use (Part.of_spec (Total.exchanges_exact _ hp)) h
theorem begins (D : Draws T) (hk : HoldsKeys K e k) (s : link.Session) (l r reply)
    (h : party.Run.start k s l = ok (.Ok (r, reply))) : let z := listing s
    r.session = s ∧ z.Valid ∧ r.me.val = e ∧ r.parties = s.roles ∧ (s.roles.val[placeOf r.role]!).val = e ∧
    bytes r.mu.val = muOf H (.of K.a K.t) z.msg ∧ bytes r.view.val = firstView T K.Z.kd (bytes r.mu.val) z ∧
    r.exchanges.val = (if z.plan = 1 then 3 else if z.attempts then 5 else 6) ∧ r.round.val = 0 ∧ r.sent = reply.out ∧
    r.words.val = z.items.length * (if z.attempts then 24 else 20) ∧ r.report.val = [] ∧ r.signature = none ∧ r.done = false ∧
    K.Fits z e := by
  suffices Part (party.Run.start k s l) fun y => ∀ r reply, y = .Ok (r, reply) → let z := listing s
    r.session = s ∧ z.Valid ∧ r.me.val = e ∧ r.parties = s.roles ∧ (s.roles.val[placeOf r.role]!).val = e ∧
    bytes r.mu.val = muOf H (.of K.a K.t) z.msg ∧ bytes r.view.val = firstView T K.Z.kd (bytes r.mu.val) z ∧
    r.exchanges.val = (if z.plan = 1 then 3 else if z.attempts then 5 else 6) ∧ r.round.val = 0 ∧ r.sent = reply.out ∧
    r.words.val = z.items.length * (if z.attempts then 24 else 20) ∧ r.report.val = [] ∧ r.signature = none ∧ r.done = false by
    obtain ⟨a1, hv, a3, a4, hr, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := this _ h r reply rfl
    refine ⟨a1, hv, a3, a4, hr, a6, a7, a8, a9, a10, a11, a12, a13, a14, by_contra fun n => ?_⟩
    rw [lacking_spec hk s l hv (by
      revert hr
      cases r.role <;> intro hr
      exacts [.inl hr.symm, .inr (.inl hr.symm), .inr (.inr hr.symm)]) n] at h
    cases Result.ok_injective h
  unfold party.Run.start
  refine Part.use (Part.of_spec (valid_spec s)) fun b hb => Part.ite (fun c => ?_) fun _ => Part.ret (by rintro _ _ ⟨⟩)
  have hv := hb.1 c
  refine Part.use (Part.of_spec (role_of_spec s k.me)) fun o ho => Part.bind fun y ey => ?_
  refine Part.tried (fun role er => ?_) fun _ _ => Part.passes (by rintro _ _ ⟨⟩)
  have hr : (s.roles.val[placeOf role]!).val = e := by
    subst er ho
    rw [← hk.me.1]
    split_ifs at ey with c₀ c₁ c₂ <;> simp [core.option.Option.ok_or] at ey <;> subst ey
    exacts [c₀, c₁, c₂]
  refine Part.use (Part.of_spec (adder_plan_spec s)) fun o ho => Part.bind fun y ey => ?_
  refine Part.tried (fun w ew => ?_) fun _ _ => Part.passes (by rintro _ _ ⟨⟩)
  have hw : Total.PD.E (planData w.val) = if (listing s).plan = 1 then 3 else if (listing s).attempts then 5 else 6 := by
    subst ew ho
    have p : (listing s).plan = s.plan.val := rfl
    rw [p]
    split_ifs at ey ⊢ <;> simp [core.option.Option.ok_or] at ey <;> first | omega | (subst ey; simp only [global_simps]; decide)
  refine Part.bind fun _ _ => Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro _ _ ⟨⟩)
  refine Part.bind fun _ _ => Part.ite (fun _ => ?_) fun _ => Part.ret (by rintro _ _ ⟨⟩)
  simp only [keys.Keys.tr, bind_tc_ok]
  refine Part.use (Part.of_spec (Sign.mu_key hk.key.1 _)) fun mu hmu => ?_
  refine Part.use (Part.of_spec (first_view_exact D s k.kd mu (by
    have := hv.length_le; simp only [listing, List.length_map] at this; omega))) fun v hview => ?_
  rw [deref_val] at hmu
  rw [hk.me.2.1] at hview
  repeat' first
    | with_reducible refine words_part s hv fun _ _ => ?_
    | with_reducible refine exchanges_part fun _ _ => ?_
    | with_reducible refine Part.use (make_adder_kept rfl) fun _ _ => ?_
    | with_reducible refine Part.use encrypt_reply_part fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => Part.passes (by rintro _ _ ⟨⟩)
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals
    rintro r reply ⟨⟩
    rename_i hx _ hs _ _ _ _ _ he
    simp only [set, Prod.mk.injEq] at hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
    rw [he]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    exact ⟨trivial, hv, hk.me.1, trivial, hr, hmu, hview, hx.trans hw, rfl, trivial, by assumption, rfl, trivial, trivial⟩

end Refine.Stateless.Round
