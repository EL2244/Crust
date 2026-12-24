import Sylvanite.Spec.Code.Tokens.UnlinkTie
import Sylvanite.Proof.Impl.Tokens.MachineView
import Sylvanite.Spec.Tokens.Unlink
import Sylvanite.Proof.Math.Tokens.Pub
import Sylvanite.Proof.Math.Tokens.Bis
/-! Given that machine.rs refines the model (`Refined`), the unlinkability game on the Rust is the game on the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme

/-- The refinement of the client. -/
structure Refined : Prop where
  config : ∀ c, accept.config_ok c ⦃ r => r = true → ConfigOk (cfgV c) ⦄
  start : ∀ c m op field origin now, ConfigOk (cfgV c) → machine.start c m op field origin now ⦃ r =>
    Sim c r.1 r.2 (Client.start (cfgV c) (memV m) op.val (bytesV field.val) (bytesV origin.val) now.val) ⦄
  step : ∀ c m a ev, ConfigOk (cfgV c) → (atV a).Inv (cfgV c) → machine.step c m a ev ⦃ r =>
    Sim c r.1 r.2 (Client.step (cfgV c) (memV m) (atV a) ((eventV ev).typed (atV a))) ⦄

theorem val_of_spec {α} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) : ∃ a, val x = some a ∧ P a := by
  obtain ⟨a, rfl, ha⟩ := WP.spec_imp_exists h
  exact ⟨a, rfl, ha⟩

theorem bytesV_inj : Function.Injective bytesV :=
  List.map_injective_iff.2 fun _ _ h => U8.bv_eq_imp_eq _ _ h

theorem vV_inj : Function.Injective vV := fun _ _ h => alloc.vec.Vec.ext _ _ (bytesV_inj h)

theorem errV_inj : Function.Injective errV := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h | skip
  simp only [errV, Err.oprf.injEq] at h
  rw [UScalar.eq_of_val_eq h]

theorem actionV_inj : Function.Injective actionV := by
  have hv : ∀ a b : V, vV a = vV b ↔ a = b := fun _ _ => vV_inj.eq_iff
  have hu : ∀ {t} (a b : UScalar t), a.val = b.val ↔ a = b := fun _ _ => ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
  have hl : ∀ a b : alloc.vec.Vec V, vsV a.val = vsV b.val ↔ a = b := fun _ _ =>
    ⟨fun h => alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 vV_inj h), fun h => h ▸ rfl⟩
  intro a b h
  cases a <;> cases b <;> simp only [actionV, reduceCtorEq] at h <;>
    simp_all only [BAction.read.injEq, BAction.swap.injEq, BAction.get.injEq, BAction.post.injEq,
      BAction.random.injEq, BAction.seal.injEq, BAction.check.injEq, BAction.validate.injEq, BAction.load.injEq,
      BAction.blind.injEq, BAction.finalize.injEq, BAction.header.injEq, BAction.count.injEq, BAction.fail.injEq,
      errV_inj.eq_iff]

theorem back_view (a) : back (actionV a) = a := Function.leftInverse_invFun actionV_inj a

theorem two (r : U8) : r.val = 2 ↔ r = 2#u8 := ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem redact_view (a) : Pub.redact (actionV a) = actionV (redact a) := by
  cases a <;> try rfl
  case Swap r o n => simp only [actionV, Pub.redact, redact, two]; split <;> rfl

theorem ofBytes_view (b) : eventV (ofBytes b) = Pub.ofBytes Usize.max b := by
  rcases b with _ | b
  · rfl
  · simp only [ofBytes, Pub.ofBytes, toVec, Option.bind_some, Option.filter_some, decide_eq_true_eq]
    split
    · simpa [eventV] using bytesV_from b
    · rfl

theorem outputs_view (r : Option (List Sylvanite.Tok.Bytes)) :
    eventV (((r.bind toOutputs).map .Outputs).getD failed) =
      ((r.filter fun ys => (∀ y ∈ ys, y.length = num(digestBytes)) ∧ ys.length ≤ Usize.max).map .outputs).getD Pub.failedB := by
  rcases r with _ | l
  · rfl
  have := mapM_arrays l
  simp only [Option.bind_some, toOutputs, Option.filter_some, decide_eq_true_eq]
  revert this
  rcases List.mapM (m := Option) _ l with _ | a <;> intro this <;> by_cases c : ∀ y ∈ l, y.length = num(digestBytes) <;>
    first | rw [if_pos c] at this | rw [if_neg c] at this
  · cases this
  · rw [if_neg (fun h => c h.1)]; rfl
  swap
  · cases this
  · replace this := Option.some.inj this
    have hl : a.length = l.length := by rw [← this, asV, List.length_map]
    simp only [Option.bind_some]
    by_cases h : a.length ≤ Usize.max
    · rw [dif_pos h, if_pos ⟨c, hl ▸ h⟩]; simp [eventV, this]
    · rw [dif_neg h, if_neg fun x => h (hl ▸ x.2)]; rfl

structure ORel (o : Obj) (o' : Pub.BObj pd) : Prop where
  cfg : o'.cfg = cfgV o.cfg
  ok : ConfigOk (cfgV o.cfg)
  mem : o'.mem = memV o.mem
  pos : o'.pos = atV o.pos
  inv : (atV o.pos).Inv (cfgV o.cfg)
  todo : o'.todo.map Action.bytes = o.todo.map actionV
  wallet : o'.wallet = o.wallet
  key : o'.key = o.key
  opened : o'.opened = o.opened

structure WRel (w : World) (w' : Pub.BWorld pd) : Prop where
  objs : List.Forall₂ ORel w.objs w'.objs
  wallets : w'.wallets = w.wallets
  headers : w'.headers = w.headers
  refs : w'.refs = w.refs
  loads : w'.loads = w.loads
  starts : w'.starts = w.starts

theorem forall₂_set {α β} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') (n) {a b} (e : P a b) :
    List.Forall₂ P (l.set n a) (l'.set n b) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons x h ih => cases n; exacts [.cons e h, .cons x (ih _)]

theorem forall₂_get {α β} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) :
    l[n]? = none ∧ l'[n]? = none ∨ ∃ a b, l[n]? = some a ∧ l'[n]? = some b ∧ P a b := by
  induction h generalizing n with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x h ih => cases n; exacts [.inr ⟨_, _, rfl, rfl, x⟩, ih _]

theorem enter_rel {w w' o o'} (hw : WRel w w') (ho : ORel o o') (n) {r x}
    (hr : r ⦃ r => Sim o.cfg r.1 r.2 x ⦄) :
    (w.enter n o r).1 = (Pub.enter Pub.seeB Cred.header w' n o' x).1.map back ∧
      WRel (w.enter n o r).2 (Pub.enter Pub.seeB Cred.header w' n o' x).2 := by
  obtain ⟨⟨⟨pos, a⟩, m⟩, e, h1, h2, h3, h4⟩ := val_of_spec hr
  obtain ⟨m', p', a'⟩ := x
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  simp only [World.enter, e, Pub.enter, Pub.seeB, ← h3, redact_view, Option.map_some, back_view, true_and]
  refine ⟨forall₂_set hw.objs _ ⟨ho.cfg, ho.ok, rfl, rfl, h4, ?_, ho.wallet, ho.key, ?_⟩, hw.wallets, ?_,
    hw.refs, hw.loads, hw.starts⟩
  · cases a <;> cases a' <;> first | rfl | exact congrArg some h3.symm | cases h3
  · rw [ho.opened]; cases a <;> cases a' <;> first | rfl | cases h3
  · dsimp only; rw [hw.headers]; congr 1
    cases a <;> cases a' <;> first | rfl | cases h3 | skip
    simp only [actionV, Action.bytes, BAction.header.injEq] at h3
    simp [← h3]

variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

theorem perform_rel (lim) {w w' o o'} (hw : WRel w w') (ho : ORel o o') (ev fault a) :
    Bis (fun x y => x.1 = y.1 ∧ eventV x.2.1 = y.2.1 ∧ WRel x.2.2.1 y.2.2.1 ∧ ORel x.2.2.2 y.2.2.2)
      (perform (M := M) (Leak := Leak) lim w o ev fault a) (Pub.performB Usize.max w' o' (eventV ev) fault (actionV a)) := by
  have ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  have ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := ho
  cases a <;> simp only [perform, Pub.performB, actionV]
  case Read r =>
    refine .pure ?_
    simp only [ne_eq, two]
    split
    · exact ⟨rfl, rfl, hw, ho⟩
    · refine ⟨rfl, ?_, hw, ho⟩
      dsimp only; split
      · rfl
      · rw [ofBytes_view, w2, o7]
  case Swap r x y =>
    refine .pure ?_
    simp only [ne_eq, two]
    split
    · exact ⟨rfl, rfl, hw, ho⟩
    · simp only [w2, o7, vV]
      refine ⟨trivial, by split <;> rfl, ?_, ho⟩
      split
      · exact ⟨w1, rfl, w3, w4, w5, w6⟩
      · exact hw
  case Random n =>
    split
    · exact .pure ⟨rfl, rfl, hw, ho⟩
    exact (Bis.refl _).map fun a b e => e ▸ ⟨rfl, ofBytes_view _, hw, ho⟩
  case Validate ref pk =>
    refine .same _ fun ⟨l, r⟩ => .pure ?_
    dsimp only; split
    · exact ⟨rfl, rfl, ⟨w1, w2, w3, w4, by simp [w5], w6⟩, ho⟩
    · exact ⟨rfl, rfl, ⟨w1, w2, w3, by simp [w4], by simp [w5], w6⟩,
        ⟨o1, o2, o3, o4, o5, o6, o7, by simp [w5], o9⟩⟩
  case Load ref sh =>
    refine .same _ fun ⟨l, r⟩ => .pure ?_
    dsimp only; split
    · exact ⟨rfl, rfl, ⟨w1, w2, w3, w4, by simp [w5], w6⟩, ho⟩
    · exact ⟨rfl, rfl, ⟨w1, w2, w3, by simp [w4], by simp [w5], w6⟩,
        ⟨o1, o2, o3, o4, o5, o6, o7, by simp [w5], o9⟩⟩
  case Blind xs tag =>
    split
    · exact .pure ⟨rfl, rfl, hw, ho⟩
    rcases e : o.key with _ | k <;> simp only [o8, e]
    · exact .pure ⟨rfl, rfl, hw, ho⟩
    · exact .same _ fun ⟨l, r⟩ => .pure ⟨rfl, ofBytes_view _, ⟨w1, w2, w3, w4, w5, by simp [w6]⟩,
        ⟨o1, o2, o3, o4, o5, o6, o7, rfl, by simp [o9, w6]⟩⟩
  case Finalize resp =>
    rcases e : o.opened with _ | ⟨j, rest⟩ <;> simp only [o9, e]
    · exact .pure ⟨rfl, rfl, hw, ho⟩
    · exact .same _ fun ⟨l, r⟩ => .pure ⟨rfl, outputs_view _, ⟨w1, w2, w3, w4, w5, w6⟩,
        ⟨o1, o2, o3, o4, o5, o6, o7, o8, rfl⟩⟩
  all_goals exact .pure ⟨rfl, rfl, hw, ho⟩

theorem call_rel (h : Refined) (k lim b) (q : UQ) (w) (t : Unit × Pub.BWorld pd) (hw : WRel w t.2) :
    Bis (fun o o' => o.1 = o'.1 ∧ WRel o.2 o'.2.2) (tokenClients (M := M) (Leak := Leak) k lim b q w)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (Pub.plain Usize.max k b) (trans q t.1) t.2) := by
  obtain ⟨u, w'⟩ := t
  dsimp only at hw ⊢
  cases q with
  | new cfg i =>
    obtain ⟨r, e, hr⟩ := val_of_spec (h.config cfg)
    have em : val machine.memory = some ⟨false, .new _⟩ := rfl
    cases r
    · simp only [tokenClients, trans, e, em]; exact .pure ⟨rfl, hw⟩
    · simp only [tokenClients, trans, e, em, if_true, wrap_map, wrap_call, Pub.plain, hr rfl, true_and]
      refine .pure ?_
      change _ = (if kindV cfg.kind = k then _ else _ : _ × _).1 ∧ WRel _ (if kindV cfg.kind = k then _ else _ : _ × _).2
      split
      · exact ⟨rfl, List.rel_append hw.objs (.cons ⟨rfl, hr rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl⟩ .nil),
          hw.wallets, hw.headers, hw.refs, hw.loads, hw.starts⟩
      · exact ⟨rfl, hw⟩
  | start n op field origin now =>
    simp only [tokenClients, trans, wrap_map, wrap_call, Pub.plain]
    refine .pure ?_
    rcases forall₂_get hw.objs n with ⟨e, e'⟩ | ⟨o, o', e, e', ho⟩ <;> simp only [e, e']
    · exact ⟨rfl, hw⟩
    · have := enter_rel hw (o := { o with opened := [] }) (o' := { o' with opened := [] }) { ho with opened := rfl } n
        (h.start _ o.mem op field origin now ho.ok)
      rw [← ho.cfg, ← ho.mem] at this
      exact this
  | step n ev fault =>
    simp only [tokenClients, trans, wrap_map, wrap_call, Pub.plain]
    rcases forall₂_get hw.objs n with ⟨e, e'⟩ | ⟨o, o', e, e', ho⟩ <;> simp only [e, e']
    · exact .pure ⟨rfl, hw⟩
    · have ht := ho.todo
      rcases h1 : o.todo with _ | a <;> rcases h2 : o'.todo with _ | a' <;> rw [h1, h2] at ht
      · exact .pure ⟨rfl, hw⟩
      · cases ht
      · cases ht
      · dsimp only
        rw [show a'.bytes = actionV a from Option.some.inj ht, Functor.map_map, Functor.map_map]
        refine (perform_rel lim hw ho ev fault a).map ?_
        rintro ⟨l, ev, w, o⟩ ⟨_, _, w', o'⟩ ⟨rfl, rfl, hw, ho⟩
        have := enter_rel hw ho n (h.step _ o.mem _ ev ho.ok ho.inv)
        dsimp only at ho this ⊢
        rw [ho.cfg, ho.mem, ho.pos]
        exact ⟨congrArg _ this.1, this.2⟩
  | reveal j =>
    simp only [tokenClients, trans, wrap_map, wrap_call, Pub.plain, hw.headers]
    exact .pure ⟨rfl, hw.objs, hw.wallets, rfl, hw.refs, hw.loads, hw.starts⟩
  | pair j j' =>
    simp only [tokenClients, trans, wrap_map, wrap_call, Pub.plain, hw.headers, hw.refs]
    refine .pure ?_
    rcases w.headers[j]?.join with _ | x <;> rcases w.headers[j']?.join with _ | x' <;> try exact ⟨rfl, hw⟩
    dsimp only
    by_cases c : j ≠ j' ∧ Alike w.refs x x'
    · rw [if_pos c, if_pos (show j ≠ j' ∧ Pub.Alike w'.refs x x' from hw.refs ▸ c)]
      exact ⟨rfl, hw.objs, hw.wallets, rfl, rfl, hw.loads, hw.starts⟩
    · rw [if_neg c, if_neg (show ¬ (j ≠ j' ∧ Pub.Alike w'.refs x x') from hw.refs ▸ c)]
      exact ⟨rfl, hw⟩

theorem rust_eq_plain (h : Refined) {α} (k lim b) (A : M.Adv UQ (UQ.Ans Leak) α) :
    Prod.fst <$> wrap (tokenClients k lim b) A {} =
      Prod.fst <$> wrap (Pub.plain Usize.max k b) (toModel A) { wallets := fun _ => [] } := by
  rw [Bis.wrap_fst (fun w (t : Unit × Pub.BWorld pd) => WRel w t.2) (call_rel h k lim b) A
    (t := ((), { wallets := fun _ => [] })) ⟨.nil, rfl, rfl, rfl, rfl, rfl⟩, toModel, wrap_map, wrap_wrap]
  simp

end Sylvanite.Impl.Tok.Un
