import Refine.GyreHelped.Proof.Store.Head
/-! # Store and load -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Classical
open gyre_helped
open List (ofFn)

/-- What the claims on moved strings need of a kind of key. -/
structure Good {K : Type} (F : Kind K) (role : Fin 256) : Prop where
  starts : ∀ {p x}, F.Held p x → (∃ rest, F.body p x = head role (F.me x) p ++ rest) ∧ (F.me x).val < 256 ^ 4 ∧
    Pinned (F.kid x) (F.pin x) p ∧ (F.body p x).length + 64 < 2 ^ 32
  inj : ∀ {p x p' x'}, F.Held p x → F.Held p' x' → F.body p x = F.body p' x' → x = x'
section
variable {K K' : Type} {F : Kind K} {G : Kind K'} {r r' : Fin 256} {O : Oracles}
theorem split_mac {c c' g g' d d'} (e : c ++ mac O g d = c' ++ mac O g' d') : c = c' ∧ mac O g d = mac O g' d' :=
  List.append_inj' e ((mac_length ..).trans (mac_length ..).symm)
theorem split_mark {p p' x x'} (e : F.whole O p x = G.whole O p' x') : F.body p x = G.body p' x' :=
  (List.append_inj' e ((mark_length ..).trans (mark_length ..).symm)).1
theorem Good.small (h : Good F r) {g p x} {b : Slice U8} (hx : F.Held p x) (e : bytes b.val = F.stored O g p x) : Small b.val := by
  rw [Small, ← bytes_length, e, Kind.stored, Kind.whole, List.length_append, List.length_append, mac_length, mark_length]
  exact (h.starts hx).2.2.2
theorem Good.returns (h : Good F r) (L : F.Loads O) : F.Returns O := fun g p x b hx e => by
  obtain ⟨_ | ⟨p', x'⟩, e1, o⟩ := spec_imp_exists (L g p.kid (F.me x) b (h.small hx e))
  · exact absurd e.symm (o p x hx rfl rfl)
  obtain rfl := h.inj o.1 hx (split_mark (split_mac (o.2.2.2.trans e)).1)
  obtain ⟨P', hp', -⟩ := id o.1
  exact ⟨p', e1, fun P hp => one_setting hp hp' (h.starts hx).2.2.1 (h.starts o.1).2.2.1 ▸ hp'⟩
theorem Good.names (h : Good F r) (h' : Good G r') (L : G.Loads O) {g g' p x kid me} {b : Slice U8} (hx : F.Held p x)
    (e : bytes b.val = F.stored O g p x) (no : r = r' → me = F.me x → kid = p.kid → False) : G.load g' kid me b = ok none := by
  obtain ⟨_ | ⟨p', x'⟩, e1, o⟩ := spec_imp_exists (L g' kid me b (h.small hx e))
  · exact e1
  obtain ⟨⟨_, s⟩, m, -⟩ := h.starts hx
  obtain ⟨⟨_, s'⟩, m', -⟩ := h'.starts o.1
  obtain ⟨_, hp, -⟩ := hx
  obtain ⟨_, hp', -⟩ := o.1
  have same := split_mark (split_mac (o.2.2.2.trans e)).1
  rw [s, s'] at same
  obtain ⟨a, c, d, -⟩ := head_inj (fine hp') (fine hp) m' m
    (List.append_inj same ((head_length (fine hp') ..).trans (head_length (fine hp) ..).symm)).1
  exact (no a.symm (o.2.2.1.symm.trans c) (o.2.1.symm.trans d)).elim
theorem Good.moved (h : Good F r) (L : F.Loads O) : F.Moved O := fun g g' p x b c kid me hx hb e => by
  obtain ⟨out, e1, o⟩ := spec_imp_exists (L g' kid me b hb)
  have key (p' x') (q : out = some (p', x')) : mac O g' c = mac O g (F.whole O p x) ∧ (c = F.whole O p x → x' = x) := by
    subst q
    obtain ⟨a, m⟩ := split_mac (o.2.2.2.trans e)
    exact ⟨a ▸ m, fun same => h.inj o.1 hx (split_mark (a.trans same))⟩
  refine ⟨fun p' x' q => key p' x' (Result.ok_injective (e1.symm.trans q)), fun ne => ?_⟩
  rcases out with _ | ⟨p', x'⟩
  exacts [e1, absurd (key p' x' rfl).1 ne]
theorem Good.claim (h : Good F r) (h' : Good G r') (ne : r ≠ r') (W : F.Writes O) (L : F.Loads O) (L' : G.Loads O) : F.Claim G O :=
  ⟨W, L, h.returns L, fun _ _ _ _ _ _ _ hx e => ⟨fun c => h.names h L hx e fun _ a b => c.elim (· b) (· a),
    h.names h' L' hx e fun a _ _ => ne a⟩, h.moved L⟩
end

theorem row_of {l n} {y : Fin n → F11} (h : HoldsF l (ofFn y)) : Row n l := by
  refine ⟨by simpa using h.length_eq, fun a m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  exact (low_of (h.get hi (h.length_eq ▸ hi))).2
theorem rows_of {l : List (alloc.vec.Vec (extension.Ext 11#usize))} {N n} {y : Fin N → Fin n → F11}
    (h : List.Forall₂ (fun v i => HoldsF v.val (ofFn (y i))) l (List.finRange N)) : l.length = N ∧ ∀ v ∈ l, Row n v.val := by
  refine ⟨by simpa using h.length_eq, fun a m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  exact row_of (h.get hi (h.length_eq ▸ hi))
theorem pin_sizes {p p'} (e : pinOf p = pinOf p') : p.holders = p'.holders ∧ p.helpers = p'.helpers := by
  have := congrArg (·.shape.val) e
  simp only [pinOf, Array.make, Array.from_val] at this
  simp_all

variable [X : Ext] {O : Oracles}
/-- The lengths and ranges of a holder's key under a public value. -/
structure HolderFit (p : key.Public) (x : key.HolderKey) : Prop where
  names : x.me.val < 256 ^ 4 ∧ Pinned x.kid x.pin p
  s1 : x.s1.val.length = 1280 ∧ Low x.s1.val
  sigma : x.sigma.val.length = p.holders.val ∧ ∀ v ∈ x.sigma.val, Row 256 v.val
  k : Row 284 x.k.val
  keys : x.holders.val.length = p.holders.val ∧ x.helpers.val.length = p.helpers.val
structure HelperFit (p : key.Public) (x : key.HelperKey) : Prop where
  names : x.me.val < 256 ^ 4 ∧ Pinned x.kid x.pin p
  k : x.k.val.length = p.holders.val ∧ ∀ v ∈ x.k.val, Row 284 v.val
  keys : x.holders.val.length = p.holders.val ∧ x.peers.val.length = p.helpers.val
theorem holder_fit {p x} (h : holder.Held p x) : Fine p ∧ HolderFit p x := by
  obtain ⟨P, hp, y, hy⟩ := h
  obtain ⟨a, -, b, -⟩ := hp.sizes
  have := P.signers; have := y.me.2
  exact ⟨fine hp, ⟨by rw [hy.me]; omega, hy.pin.serves hp hy.kid⟩, low_of hy.s1, a ▸ rows_of hy.sigma, row_of hy.K,
    a ▸ strings_exist.1 ⟨_, hy.holder⟩, b ▸ strings_exist.1 ⟨_, hy.helper⟩⟩
theorem helper_fit {p x} (h : helper.Held p x) : Fine p ∧ HelperFit p x := by
  obtain ⟨P, hp, y, hy⟩ := h
  obtain ⟨a, -, b, -⟩ := hp.sizes
  have := P.helpers; have := y.me.2
  exact ⟨fine hp, ⟨by rw [hy.me]; omega, hy.pin.serves hp hy.kid⟩, a ▸ rows_of hy.K,
    a ▸ strings_exist.1 ⟨_, hy.holder⟩, b ▸ strings_exist.1 ⟨_, hy.peer⟩⟩
theorem holder_length {p x} (f : Fine p) (h : HolderFit p x) :
    (holder.body p x).length = 17946 + 8480 * p.holders.val + 32 * p.helpers.val := by
  simp only [holder, List.length_append, head_length f, triples_length, lists_length h.sigma.2, elements_length, strings_length, h.s1.1,
    h.sigma.1, h.k.1, h.keys.1, h.keys.2]
  omega
theorem helper_length {p x} (f : Fine p) (h : HelperFit p x) : (helper.body p x).length = 4734 + 9404 * p.holders.val + 32 * p.helpers.val := by
  simp only [helper, List.length_append, head_length f, lists_length h.k.2, strings_length, h.k.1, h.keys.1, h.keys.2]
  omega
theorem holder_inj {p x p' x'} (f : Fine p) (f' : Fine p') (h : HolderFit p x) (h' : HolderFit p' x')
    (e : holder.body p x = holder.body p' x') : x = x' := by
  simp only [holder, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e ((head_length f ..).trans (head_length f' ..).symm)
  obtain ⟨-, a1, a2, a3⟩ := head_inj f f' h.names.1 h'.names.1 a
  obtain ⟨n, m⟩ := pin_sizes a3
  obtain ⟨b, e⟩ := List.append_inj e (by rw [triples_length, triples_length, h.s1.1, h'.s1.1])
  obtain ⟨c, e⟩ := List.append_inj e (by rw [lists_length h.sigma.2, lists_length h'.sigma.2, h.sigma.1, h'.sigma.1, n])
  obtain ⟨d, e⟩ := List.append_inj e (by rw [elements_length, elements_length, h.k.1, h'.k.1])
  obtain ⟨u, v⟩ := List.append_inj e (by rw [strings_length, strings_length, h.keys.1, h'.keys.1, n])
  have e1 := alloc.vec.Vec.ext _ _ (triples_inj (h.s1.1.trans h'.s1.1.symm) h.s1.2 h'.s1.2 b)
  have e2 := alloc.vec.Vec.ext _ _ (lists_inj (by rw [h.sigma.1, h'.sigma.1, n]) h.sigma.2 h'.sigma.2 c)
  have e3 := alloc.vec.Vec.ext _ _ (elements_inj h.k h'.k d)
  have e4 := alloc.vec.Vec.ext _ _ (strings_inj (by rw [h.keys.1, h'.keys.1, n]) u)
  have e5 := alloc.vec.Vec.ext _ _ (strings_inj (by rw [h.keys.2, h'.keys.2, m]) v)
  have e6 := h.names.2.1.trans (a2.trans h'.names.2.1.symm)
  have e7 := h.names.2.2.trans (a3.trans h'.names.2.2.symm)
  cases x; cases x'; dsimp only at *; subst_vars; rfl
theorem helper_inj {p x p' x'} (f : Fine p) (f' : Fine p') (h : HelperFit p x) (h' : HelperFit p' x')
    (e : helper.body p x = helper.body p' x') : x = x' := by
  simp only [helper, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e ((head_length f ..).trans (head_length f' ..).symm)
  obtain ⟨-, a1, a2, a3⟩ := head_inj f f' h.names.1 h'.names.1 a
  obtain ⟨n, m⟩ := pin_sizes a3
  obtain ⟨c, e⟩ := List.append_inj e (by rw [lists_length h.k.2, lists_length h'.k.2, h.k.1, h'.k.1, n])
  obtain ⟨u, v⟩ := List.append_inj e (by rw [strings_length, strings_length, h.keys.1, h'.keys.1, n])
  have e2 := alloc.vec.Vec.ext _ _ (lists_inj (by rw [h.k.1, h'.k.1, n]) h.k.2 h'.k.2 c)
  have e4 := alloc.vec.Vec.ext _ _ (strings_inj (by rw [h.keys.1, h'.keys.1, n]) u)
  have e5 := alloc.vec.Vec.ext _ _ (strings_inj (by rw [h.keys.2, h'.keys.2, m]) v)
  have e6 := h.names.2.1.trans (a2.trans h'.names.2.1.symm)
  have e7 := h.names.2.2.trans (a3.trans h'.names.2.2.symm)
  cases x; cases x'; dsimp only at *; subst_vars; rfl
theorem holder_good : Good holder 1 where
  starts h := let ⟨f, g⟩ := holder_fit h
    ⟨⟨_, by simp only [holder, List.append_assoc]; rfl⟩, g.names.1, g.names.2, by have := f.sizes; rw [holder_length f g]; omega⟩
  inj h h' := holder_inj (holder_fit h).1 (holder_fit h').1 (holder_fit h).2 (holder_fit h').2
theorem helper_good : Good helper 2 where
  starts h := let ⟨f, g⟩ := helper_fit h
    ⟨⟨_, by simp only [helper, List.append_assoc]; rfl⟩, g.names.1, g.names.2, by have := f.sizes; rw [helper_length f g]; omega⟩
  inj h h' := helper_inj (helper_fit h).1 (helper_fit h').1 (helper_fit h).2 (helper_fit h').2

omit X in
theorem consts : key.N1.val = 1280 ∧ key.V_LEN.val = 284 ∧ store.ELEMENT.val = 33 ∧ byte store.HOLDER = 1 ∧ byte store.HELPER = 2 :=
  ⟨by simp [key.N1], by simp [key.V_LEN], element_val, by unfold store.HOLDER; rfl, by unfold store.HELPER; rfl⟩
omit X in
theorem holder_len_spec {p} (f : Fine p) : store.holder_len p ⦃ r => r.val = 18010 + 8480 * p.holders.val + 32 * p.helpers.val ⦄ := by
  have := usize_big; have := f.sizes; have := tail_val
  obtain ⟨n1, vl, el, -⟩ := consts
  unfold store.holder_len
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  refine spec_bind (Usize.mul_spec (by rw [el]; omega)) fun i hi => ?_
  rw [el] at hi
  step*
omit X in
theorem helper_len_spec {p} (f : Fine p) : store.helper_len p ⦃ r => r.val = 4798 + 9404 * p.holders.val + 32 * p.helpers.val ⦄ := by
  have := usize_big; have := f.sizes; have := tail_val
  obtain ⟨n1, vl, el, -⟩ := consts
  unfold store.helper_len
  refine spec_bind (Usize.mul_spec (by rw [el, vl]; omega)) fun a ha => ?_
  rw [el, vl] at ha
  refine spec_bind (Usize.mul_spec (by rw [ha]; omega)) fun b hb => ?_
  rw [ha] at hb
  step*
omit X in
theorem len_of {o : alloc.vec.Vec U8} {b} (e : bytes o.val = b) : o.val.length = b.length := by rw [← e, bytes_length]

variable (hX : Plays X O)
include hX
theorem holder_writes [Wide] : holder.Writes O := fun g p x => by
  refine ⟨fun h => ?_, fun no => ?_⟩
  swap
  · show store.HolderKey.store x p g = _
    unfold store.HolderKey.store; rw [holder_serves, decide_eq_false (show ¬ Pinned x.kid x.pin p from no), bind_tc_ok,
      if_neg Bool.false_ne_true]
  obtain ⟨f, k⟩ := holder_fit h
  have := usize_big; have := f.sizes
  have whole := holder_length f k
  simp only [holder, List.length_append, head_length f] at whole
  show store.HolderKey.store x p g ⦃ _ ⦄
  unfold store.HolderKey.store
  simp only [holder_serves, decide_eq_true k.names.2, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, if_true, Std.uncurry_apply_pair]
  step with holder_len_spec f as ⟨n, hn⟩
  step with put_head_spec f store.HOLDER x.me (alloc.vec.Vec.with_capacity U8 n) rfl as ⟨o1, e1⟩
  have l1 := (len_of e1).trans (head_length f ..)
  step with put_values_spec x.s1.deref o1 (by rw [deref_val]; omega) as ⟨o2, e2⟩
  have l2 := len_of e2
  rw [deref_val, List.length_append, bytes_length] at l2
  step with put_lists_spec x.sigma.deref o2 (by rw [deref_val]; omega) as ⟨o3, e3⟩
  have l3 := len_of e3
  rw [deref_val, List.length_append, bytes_length] at l3
  step with put_elements_spec x.k.deref o3 (by rw [deref_val]; omega) as ⟨o4, e4⟩
  have l4 := len_of e4
  rw [deref_val, List.length_append, bytes_length] at l4
  step with put_keys_spec x.holders.deref o4 (by rw [deref_val]; omega) as ⟨o5, e5⟩
  have l5 := len_of e5
  rw [deref_val, List.length_append, bytes_length] at l5
  step with put_keys_spec x.helpers.deref o5 (by rw [deref_val]; omega) as ⟨o6, e6⟩
  have l6 := len_of e6
  rw [deref_val, List.length_append, bytes_length] at l6
  obtain ⟨P, hp, -⟩ := id h
  step with close_spec hX g hp o6 (by omega) as ⟨o7, e7⟩
  refine ⟨_, rfl, ?_⟩
  simp only [e7, e6, e5, e4, e3, e2, e1, deref_val, consts.2.2.2.1]; rfl
theorem helper_writes [Wide] : helper.Writes O := fun g p x => by
  refine ⟨fun h => ?_, fun no => ?_⟩
  swap
  · show store.HelperKey.store x p g = _
    unfold store.HelperKey.store; rw [helper_serves, decide_eq_false (show ¬ Pinned x.kid x.pin p from no), bind_tc_ok,
      if_neg Bool.false_ne_true]
  obtain ⟨f, k⟩ := helper_fit h
  have := usize_big; have := f.sizes
  have whole := helper_length f k
  simp only [helper, List.length_append, head_length f] at whole
  show store.HelperKey.store x p g ⦃ _ ⦄
  unfold store.HelperKey.store
  simp only [helper_serves, decide_eq_true k.names.2, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, if_true, Std.uncurry_apply_pair]
  step with helper_len_spec f as ⟨n, hn⟩
  step with put_head_spec f store.HELPER x.me (alloc.vec.Vec.with_capacity U8 n) rfl as ⟨o1, e1⟩
  have l1 := (len_of e1).trans (head_length f ..)
  step with put_lists_spec x.k.deref o1 (by rw [deref_val]; omega) as ⟨o3, e3⟩
  have l3 := len_of e3
  rw [deref_val, List.length_append, bytes_length] at l3
  step with put_keys_spec x.holders.deref o3 (by rw [deref_val]; omega) as ⟨o5, e5⟩
  have l5 := len_of e5
  rw [deref_val, List.length_append, bytes_length] at l5
  step with put_keys_spec x.peers.deref o5 (by rw [deref_val]; omega) as ⟨o6, e6⟩
  have l6 := len_of e6
  rw [deref_val, List.length_append, bytes_length] at l6
  obtain ⟨P, hp, -⟩ := id h
  step with close_spec hX g hp o6 (by omega) as ⟨o7, e7⟩
  refine ⟨_, rfl, ?_⟩
  simp only [e7, e6, e5, e3, e1, deref_val, consts.2.2.2.2]; rfl

omit X hX in
theorem branch_some {T : Type} (x : T) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
omit X hX in
theorem branch_none {T : Type} : core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := rfl
omit X hX in
theorem residual_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual T none = ok none := rfl
omit X hX in
theorem same_head {p p' r} {me : Usize} {b rest : Bytes} (f : Fine p) (f' : Fine p') (m : me.val < 256 ^ 4) (h : cut b 0 4734 = head r me p)
    (e : head r me p' ++ rest = b) : p'.holders = p.holders ∧ p'.helpers = p.helpers :=
  pin_sizes (head_inj f' f m m ((cut_head f' r me rest).symm.trans (e ▸ h))).2.2.2
theorem holder_loads [Wide] : holder.Loads O := fun g kid me b hb => by
  have := usize_big
  obtain ⟨n1, vl, el, role, -⟩ := consts
  show store.HolderKey.load g kid me b ⦃ _ ⦄
  unfold store.HolderKey.load
  refine spec_bind (get_head_spec hX g b hb store.HOLDER me kid) ?_
  rw [role]
  rintro (_ | p) hp
  · rw [branch_none, bind_tc_ok]
    dsimp only
    rw [residual_none]
    refine (spec_ok _).2 fun p x h k m e => ?_
    obtain ⟨⟨rest, s⟩, lt, -⟩ := holder_good.starts h
    obtain ⟨P, a, -⟩ := id h
    exact hp p P rest a k (m ▸ lt) (by rw [← m, ← s]; exact e)
  obtain ⟨⟨P, a⟩, rfl, long, hd, lt, shut, marked⟩ := hp
  have f := fine a
  have := f.sizes
  rw [branch_some, bind_tc_ok]
  dsimp only
  step with holder_len_spec f as ⟨n, en⟩
  split
  · refine (spec_ok _).2 fun p' x h _ m e => ?_
    obtain ⟨⟨rest, s⟩, -⟩ := holder_good.starts h
    obtain ⟨f', k⟩ := holder_fit h
    obtain ⟨c, d⟩ := same_head f f' lt hd (by rw [← e, Kind.stored, Kind.whole, s, m, List.append_assoc, List.append_assoc])
    have := (closed_parts (mac_length ..) e).1
    rw [Kind.whole, List.length_append, mark_length, holder_length f' k, c, d] at this
    scalar_tac
  have len : b.val.length = 18010 + 8480 * p.holders.val + 32 * p.helpers.val := by scalar_tac
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨at', ea⟩
  step as ⟨i4, e4⟩
  rw [el] at e4
  refine spec_bind (Usize.mul_spec (by rw [e4]; omega)) fun i5 e5 => ?_
  rw [e4] at e5
  step as ⟨own, eo⟩
  refine spec_bind (Usize.mul_spec (by rw [el, vl]; omega)) fun i6 e6 => ?_
  rw [el, vl] at e6
  step as ⟨pairs, ep⟩
  step as ⟨i7, e7⟩
  step with get_values_spec b i7 key.N1 (by omega) as ⟨s1, l1, w1, c1⟩
  step with get_lists_spec b at' p.holders 256#usize (by simp; omega) (by simp) as ⟨σ, l2, w2, c2⟩
  step with get_elements_spec b own key.V_LEN (by omega) as ⟨k, w3, c3⟩
  step with get_keys_spec b pairs p.holders (by omega) as ⟨u, l4, c4⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step with get_keys_spec b i9 p.helpers (by omega) as ⟨v, l5, c5⟩
  let x : key.HolderKey := ⟨me, p.kid, s1, σ, k, u, v, pinOf p⟩
  have fit : HolderFit p x := ⟨⟨lt, rfl, rfl⟩, ⟨n1 ▸ l1, w1⟩, ⟨l2, w2⟩, vl ▸ w3, l4, l5⟩
  have body : holder.whole O p x = (bytes b.val).take (b.val.length - 32) := by
    show head 1 me p ++ triples s1.val ++ lists σ.val ++ elements k.val ++ strings u.val ++ strings v.val ++ mark O p = cut (bytes b.val) 0 _
    rw [show b.val.length - 32 = b.val.length - 64 + 32 by omega, cut_add, Nat.zero_add, marked]
    refine congrArg (· ++ _) ?_
    rw [← hd, c1, c2, c3, c4, c5, n1, vl, show b.val.length - 64 = 4734 + 3 * 1280 + 33 * 256 * p.holders.val + 33 * 284 +
      32 * p.holders.val + 32 * p.helpers.val by omega, cut_add, cut_add, cut_add, cut_add, cut_add, e7,
      show at'.val = 0 + (4734 + 3 * 1280) by omega, show own.val = 0 + (4734 + 3 * 1280 + 33 * 256 * p.holders.val) by omega,
      show pairs.val = 0 + (4734 + 3 * 1280 + 33 * 256 * p.holders.val + 33 * 284) by omega,
      show i9.val = 0 + (4734 + 3 * 1280 + 33 * 256 * p.holders.val + 33 * 284 + 32 * p.holders.val) by omega]
  refine spec_bind ((makesKeys P p a).1 me s1 σ k u v) fun o ho => ?_
  split_ifs at ho with held <;> subst ho <;> simp only [branch_some, branch_none, residual_none, bind_tc_ok]
  · exact (spec_ok _).2 ⟨⟨P, a, held⟩, rfl, rfl, by rw [Kind.stored, body, ← shut, List.take_append_drop]⟩
  · refine (spec_ok _).2 fun p' x' h _ _ e => held ?_
    obtain rfl := holder_inj (holder_fit h).1 f (holder_fit h).2 fit (split_mark ((closed_parts (mac_length ..) e).2.1.symm.trans body.symm))
    obtain ⟨P', a', y⟩ := id h
    exact one_setting a' a (holder_fit h).2.names.2 fit.names.2 ▸ y
theorem helper_loads [Wide] : helper.Loads O := fun g kid me b hb => by
  have := usize_big
  obtain ⟨-, vl, el, -, role⟩ := consts
  show store.HelperKey.load g kid me b ⦃ _ ⦄
  unfold store.HelperKey.load
  refine spec_bind (get_head_spec hX g b hb store.HELPER me kid) ?_
  rw [role]
  rintro (_ | p) hp
  · rw [branch_none, bind_tc_ok]
    dsimp only
    rw [residual_none]
    refine (spec_ok _).2 fun p x h k m e => ?_
    obtain ⟨⟨rest, s⟩, lt, -⟩ := helper_good.starts h
    obtain ⟨P, a, -⟩ := id h
    exact hp p P rest a k (m ▸ lt) (by rw [← m, ← s]; exact e)
  obtain ⟨⟨P, a⟩, rfl, long, hd, lt, shut, marked⟩ := hp
  have f := fine a
  have := f.sizes
  rw [branch_some, bind_tc_ok]
  dsimp only
  step with helper_len_spec f as ⟨n, en⟩
  split
  · refine (spec_ok _).2 fun p' x h _ m e => ?_
    obtain ⟨⟨rest, s⟩, -⟩ := helper_good.starts h
    obtain ⟨f', k⟩ := helper_fit h
    obtain ⟨c, d⟩ := same_head f f' lt hd (by rw [← e, Kind.stored, Kind.whole, s, m, List.append_assoc, List.append_assoc])
    have := (closed_parts (mac_length ..) e).1
    rw [Kind.whole, List.length_append, mark_length, helper_length f' k, c, d] at this
    scalar_tac
  have len : b.val.length = 4798 + 9404 * p.holders.val + 32 * p.helpers.val := by scalar_tac
  refine spec_bind (Usize.mul_spec (by rw [el, vl]; omega)) fun i2 e2 => ?_
  rw [el, vl] at e2
  refine spec_bind (Usize.mul_spec (by rw [e2]; omega)) fun i3 e3 => ?_
  rw [e2] at e3
  step as ⟨i4, e4⟩
  step as ⟨pairs, ep⟩
  step as ⟨i5, e5⟩
  step with get_lists_spec b i5 p.holders key.V_LEN (by rw [vl]; omega) (by omega) as ⟨k, l2, w2, c2⟩
  step with get_keys_spec b pairs p.holders (by omega) as ⟨u, l4, c4⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step with get_keys_spec b i9 p.helpers (by omega) as ⟨v, l5, c5⟩
  let x : key.HelperKey := ⟨me, p.kid, k, u, v, pinOf p⟩
  have fit : HelperFit p x := ⟨⟨lt, rfl, rfl⟩, ⟨l2, vl ▸ w2⟩, l4, l5⟩
  have body : helper.whole O p x = (bytes b.val).take (b.val.length - 32) := by
    show head 2 me p ++ lists k.val ++ strings u.val ++ strings v.val ++ mark O p = cut (bytes b.val) 0 _
    rw [show b.val.length - 32 = b.val.length - 64 + 32 by omega, cut_add, Nat.zero_add, marked]
    refine congrArg (· ++ _) ?_
    rw [← hd, c2, c4, c5, vl, show b.val.length - 64 = 4734 + 33 * 284 * p.holders.val + 32 * p.holders.val + 32 * p.helpers.val by omega,
      cut_add, cut_add, cut_add, e5, show pairs.val = 0 + (4734 + 33 * 284 * p.holders.val) by omega,
      show i9.val = 0 + (4734 + 33 * 284 * p.holders.val + 32 * p.holders.val) by omega]
  refine spec_bind ((makesKeys P p a).2 me k u v) fun o ho => ?_
  split_ifs at ho with held <;> subst ho <;> simp only [branch_some, branch_none, residual_none, bind_tc_ok]
  · exact (spec_ok _).2 ⟨⟨P, a, held⟩, rfl, rfl, by rw [Kind.stored, body, ← shut, List.take_append_drop]⟩
  · refine (spec_ok _).2 fun p' x' h _ _ e => held ?_
    obtain rfl := helper_inj (helper_fit h).1 f (helper_fit h).2 fit (split_mark ((closed_parts (mac_length ..) e).2.1.symm.trans body.symm))
    obtain ⟨P', a', y⟩ := id h
    exact one_setting a' a (helper_fit h).2.names.2 fit.names.2 ▸ y
theorem played [Wide] : holder.Claim helper O ∧ helper.Claim holder O :=
  ⟨holder_good.claim helper_good (by decide) (holder_writes hX) (holder_loads hX) (helper_loads hX),
    helper_good.claim holder_good (by decide) (helper_writes hX) (helper_loads hX) (holder_loads hX)⟩
end Refine.GyreHelped.Store
