import Refine.Nunatak.Proof.Dealer.FormsBase
import Refine.Nunatak.Proof.Fill
/-! # Plans and requests as bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

/-- The numbers and names of a plan, as it is written. -/
structure Raw where (roles fresh : ℕ) (old : List (Bytes × ℕ)) (attempts : List ℕ)
def Raw.olds (l : List (Bytes × ℕ)) : Bytes := l.flatMap fun o => o.1 ++ le 4 o.2
def Raw.enc (t : Raw) : Bytes := .ofNat 256 t.roles :: .ofNat 256 t.fresh :: .ofNat 256 t.old.length ::
  (Raw.olds t.old ++ .ofNat 256 t.attempts.length :: t.attempts.map (.ofNat 256))
structure Raw.Fits (t : Raw) : Prop where
  small : t.roles < 256 ∧ t.fresh < 256 ∧ t.old.length < 256 ∧ t.attempts.length < 256
  old : ∀ o ∈ t.old, o.1.length = 64 ∧ o.2 < 2 ^ 32
  attempts : ∀ a ∈ t.attempts, a < 256
theorem ofNat_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : Fin.ofNat 256 a = Fin.ofNat 256 b) : a = b := by
  have := congrArg Fin.val h
  simp only [Fin.ofNat] at this; omega
theorem olds_length {l : List (Bytes × ℕ)} (h : ∀ o ∈ l, o.1.length = 64 ∧ o.2 < 2 ^ 32) : (Raw.olds l).length = 68 * l.length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Raw.olds, List.flatMap_cons, List.length_append, le_length, List.length_cons, (h o (by simp)).1] at *; omega
theorem olds_inj {l l' : List (Bytes × ℕ)} (h : ∀ o ∈ l, o.1.length = 64 ∧ o.2 < 2 ^ 32)
    (h' : ∀ o ∈ l', o.1.length = 64 ∧ o.2 < 2 ^ 32) (n : l.length = l'.length) (e : Raw.olds l = Raw.olds l') : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.1 n.symm).symm
  | cons o l ih =>
    obtain _ | ⟨o', l'⟩ := l'
    · cases n
    obtain ⟨a, b⟩ := h o (by simp); obtain ⟨a', b'⟩ := h' o' (by simp)
    simp only [Raw.olds, List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e₁, e⟩ := List.append_inj e (a.trans a'.symm)
    obtain ⟨e₂, e⟩ := List.append_inj e (by simp)
    have := congrArg number e₂
    rw [number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [Prod.ext e₁ this, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => h' x (List.mem_cons_of_mem _ hx))
      (by simpa using n) e]
theorem Raw.enc_length {t : Raw} (h : t.Fits) : t.enc.length = 4 + 68 * t.old.length + t.attempts.length := by
  simp only [Raw.enc, List.length_cons, List.length_append, olds_length h.old, List.length_map]; omega
theorem Raw.enc_inj {t t' : Raw} {y y' : Bytes} (h : t.Fits) (h' : t'.Fits) (e : t.enc ++ y = t'.enc ++ y') : t = t' ∧ y = y' := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.small; obtain ⟨b₁, b₂, b₃, b₄⟩ := h'.small
  simp only [Raw.enc, List.cons_append, List.append_assoc, List.cons.injEq] at e
  obtain ⟨e₁, e₂, e₃, e⟩ := e
  have n := ofNat_inj a₃ b₃ e₃
  obtain ⟨e₄, e⟩ := List.append_inj e (by rw [olds_length h.old, olds_length h'.old, n])
  obtain ⟨e₅, e⟩ := List.cons.inj e
  obtain ⟨e₆, e⟩ := List.append_inj e (by simpa using ofNat_inj a₄ b₄ e₅)
  have e₇ : t.attempts = t'.attempts := by
    refine List.ext_getElem (ofNat_inj a₄ b₄ e₅) fun i x x' => ofNat_inj (h.attempts _ (List.getElem_mem x))
      (h'.attempts _ (List.getElem_mem x')) ?_
    simpa [x, x'] using congrArg (·[i]?) e₆
  refine ⟨?_, e⟩
  cases t; cases t'
  simp only [Raw.mk.injEq]
  exact ⟨ofNat_inj a₁ b₁ e₁, ofNat_inj a₂ b₂ e₂, olds_inj h.old h'.old n e₄, e₇⟩

def rawOf (p : Plan) : Raw := ⟨3 * (p.roles 0).val + (p.roles 1).val, p.fresh, p.old.map fun o => (b64Bytes o.1, o.2.val), p.attempts⟩
def rawAt (r : nunatak.engine.Plan) : Raw := ⟨3 * r.roles.dealer.val + r.roles.first.val, r.fresh.val,
  r.old.val.map fun o => (bytes o.sid.val, o.number.val), nats r.attempts.val⟩
theorem planBytes_eq (p : Plan) : planBytes p = (rawOf p).enc := by
  simp [planBytes, rawOf, Raw.enc, Raw.olds, List.flatMap_map]
theorem rawOf_fits {p : Plan} (ok : p.Ok) : (rawOf p).Fits := by
  obtain ⟨a, b, c, -, d, -⟩ := ok
  have := (p.roles 0).isLt; have := (p.roles 1).isLt; have : cap = 64 := rfl
  refine ⟨⟨by simp only [rawOf]; omega, by simp only [rawOf]; omega, by simp only [rawOf, List.length_map]; omega,
    by simp only [rawOf]; omega⟩, fun o ho => ?_, fun x hx => ?_⟩
  · obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho
    exact ⟨b64Bytes_length _, o'.2.isLt.trans (by norm_num)⟩
  · have := d x hx; simp only [Plan.nonces] at this; omega
theorem IsPlan.raw {r p} (h : IsPlan r p) : rawAt r = rawOf p := by
  simp only [rawAt, rawOf, h.roles.1, h.roles.2.1, h.fresh, h.old, h.attempts]
theorem third (ρ : Roles) : (ρ 0).val ≠ (ρ 1).val ∧ (ρ 2).val = 3 - (ρ 0).val - (ρ 1).val := by
  have a : (ρ 0).val ≠ (ρ 1).val := fun e => absurd (ρ.injective (Fin.ext e)) (by decide)
  have b : (ρ 0).val ≠ (ρ 2).val := fun e => absurd (ρ.injective (Fin.ext e)) (by decide)
  have c : (ρ 1).val ≠ (ρ 2).val := fun e => absurd (ρ.injective (Fin.ext e)) (by decide)
  have := (ρ 0).isLt; have := (ρ 1).isLt; have := (ρ 2).isLt
  omega
theorem isPlan_of_raw {r p} (v : RolesOk r.roles) (h : rawAt r = rawOf p) (n : p.old.Nodup) : IsPlan r p := by
  simp only [rawAt, rawOf, Raw.mk.injEq] at h
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := v
  have := third p.roles; have := (p.roles 0).isLt; have := (p.roles 1).isLt
  exact ⟨⟨by omega, by omega, by omega⟩, b, c, d, n⟩
theorem b64Bytes_inj {a b : B64} (h : b64Bytes a = b64Bytes b) : a = b := by rw [← toB64_b64Bytes a, h, toB64_b64Bytes]
theorem b32Bytes_inj {a b : B32} (h : b32Bytes a = b32Bytes b) : a = b := by rw [← toB32_b32Bytes a, h, toB32_b32Bytes]
theorem rawOf_inj {p p' : Plan} (h : rawOf p = rawOf p') : p = p' := by
  simp only [rawOf, Raw.mk.injEq] at h
  obtain ⟨a, b, c, d⟩ := h
  have e : p.roles = p'.roles := by
    have := third p.roles; have := third p'.roles; have := (p.roles 1).isLt; have := (p'.roles 1).isLt
    refine Equiv.ext fun k => Fin.ext ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have o : p.old = p'.old := List.map_injective_iff.2 (fun x y e => by
    simp only [Prod.mk.injEq] at e; exact Prod.ext (b64Bytes_inj e.1) (Fin.ext e.2)) c
  cases p; cases p'; simp_all
theorem requestBytes_inj {tr : Bytes} {rq rq' : Request} (ok : rq.plan.Ok) (ok' : rq'.plan.Ok)
    (h : requestBytes tr rq = requestBytes tr rq') : rq = rq' := by
  simp only [requestBytes, List.append_assoc, List.append_cancel_left_eq, planBytes_eq] at h
  obtain ⟨a, b⟩ := Raw.enc_inj (rawOf_fits ok) (rawOf_fits ok') h
  obtain ⟨c, d⟩ := List.append_inj b (by simp [b32Bytes_length])
  cases rq; cases rq'
  simp only [Request.mk.injEq]
  exact ⟨rawOf_inj a, b32Bytes_inj c, b32Bytes_inj d⟩

theorem byte_cast (x : Usize) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by simp [UScalar.cast_val_eq])
theorem encode_spec (r : nunatak.engine.Plan) (h : (rawAt r).Fits) :
    nunatak.engine.Plan.encode r ⦃ y => bytes y.val = (rawAt r).enc ⦄ := by
  obtain ⟨a₁, -, a₃, a₄⟩ := h.small
  simp only [rawAt, List.length_map, nats_length] at a₁ a₃ a₄
  have := usize_big
  unfold nunatak.engine.Plan.encode nunatak.Roles.byte nunatak.engine.Plan.encode_loop0 nunatak.engine.Plan.encode_loop1
  simp only [bind_assoc, Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine WP.spec_bind (index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.engine.Plan.encode_loop0.body r.old y.1 y.2)
    (fun k o => o.val.length = 3 + 68 * k ∧ bytes o.val = .ofNat 256 j.val :: .ofNat 256 r.fresh.val ::
      .ofNat 256 r.old.val.length :: Raw.olds ((r.old.val.take k).map fun o => (bytes o.sid.val, o.number.val)))
    (fun o => o.val.length = 3 + 68 * r.old.val.length ∧ bytes o.val = .ofNat 256 j.val :: .ofNat 256 r.fresh.val ::
      .ofNat 256 r.old.val.length :: Raw.olds (r.old.val.map fun o => (bytes o.sid.val, o.number.val))) _ _ _ (by simp)
    ?_ ?_ ?_) fun o ⟨lo, ho⟩ => ?_
  · simp [alloc.slice.Slice.into_vec, Array.make, byte_cast, Raw.olds]
  · rintro k it it' o hk en ⟨lo, ho⟩
    have hk : k.val < r.old.val.length := by simpa using hk
    simp only [nunatak.engine.Plan.encode_loop0.body, en, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨o₁, h₁⟩
    step as ⟨x', hx'⟩
    refine WP.spec_bind (extend_spec _ _ (by simp [h₁, lo]; omega)) fun o₂ h₂ => (WP.spec_ok _).2 ?_
    refine ⟨_, rfl, by simp [h₂, h₁, lo]; omega, ?_⟩
    rw [h₂, h₁, bytes_append, bytes_append, ho, List.take_succ_eq_append_getElem hk, Array.val_to_slice, Array.val_to_slice,
      u32_to_le, hx, hx']
    simp only [Raw.olds, List.map_append, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, List.cons_append]
  · rintro it it' o en ho
    simp only [nunatak.engine.Plan.encode_loop0.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
  step as ⟨o₁, h₁⟩
  refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.engine.Plan.encode_loop1.body r.attempts y.1 y.2)
    (fun k o => bytes o.val = bytes o₁.val ++ (nats (r.attempts.val.take k)).map (.ofNat 256)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro k it it' o' hk en ho'
    have hk : k.val < r.attempts.val.length := by simpa using hk
    have l := congrArg List.length ho'
    simp only [bytes_length, List.length_append, List.length_map, nats_length, List.length_take, h₁, List.length_singleton] at l
    simp only [nunatak.engine.Plan.encode_loop1.body, en, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨o₂, h₂⟩
    refine ⟨_, rfl, ?_⟩
    rw [h₂, bytes_append, ho', List.take_succ_eq_append_getElem hk, hx]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, bytes_cons, bytes_nil, byte_cast, List.append_assoc]
  · rintro it it' o' en ho'
    simp only [nunatak.engine.Plan.encode_loop1.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', h₁, bytes_append, ho, hj, hi]
    simp [Raw.enc, rawAt, byte_cast]
theorem request_spec (tr : Arr 64#usize) (r n₁ n₂) (rq : Request) (h : IsPlan r rq.plan) (ok : rq.plan.Ok)
    (h₁ : bytes n₁.val = b32Bytes rq.n₁) (h₂ : bytes n₂.val = b32Bytes rq.n₂) :
    nunatak.engine.request tr r n₁ n₂ ⦃ y => bytes y.val = requestBytes (bytes tr.val) rq ⦄ := by
  have f := rawOf_fits ok
  have := usize_big
  unfold nunatak.engine.request
  simp only [to_vec_eq, Std.lift, bind_tc_ok]
  refine WP.spec_bind (extend_spec _ _ ?_) fun o₁ e₁ => ?_
  · simp [Array.make]; omega
  have l₁ : o₁.val.length = 79 := by rw [e₁]; simp [Array.make]
  step with encode_spec r (h.raw ▸ f) as ⟨v, hv⟩
  have lv := congrArg List.length hv
  rw [h.raw, Raw.enc_length f, bytes_length] at lv
  have := f.small
  refine WP.spec_bind (extend_spec _ _ (by simp; omega)) fun o₂ e₂ => ?_
  refine WP.spec_bind (extend_spec _ _ (by simp [e₂]; omega)) fun o₃ e₃ => ?_
  refine WP.spec_mono (extend_spec _ _ (by simp [e₃, e₂]; omega)) fun o₄ e₄ => ?_
  simp only [e₄, e₃, e₂, e₁, bytes_append, deref_val, Array.val_to_slice, hv, h.raw, h₁, h₂, requestBytes, planBytes_eq]
  rfl

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem old_nonce_spec (x : Slice U8) (a : Usize) (h : a.val + 68 ≤ x.val.length) :
    nunatak.engine.old_nonce x a ⦃ o => bytes o.sid.val ++ le 4 o.number.val = ((bytes x.val).drop a.val).take 68 ⦄ := by
  unfold nunatak.engine.old_nonce
  step as ⟨s, back, es, eb⟩
  step as ⟨i, hi⟩
  step as ⟨s₁, e₁, l₁⟩
  step as ⟨s₂, e₂⟩
  step as ⟨n, hn⟩
  step as ⟨b₀, c₀⟩
  step as ⟨i₁, d₁⟩
  step as ⟨b₁, c₁⟩
  step as ⟨i₂, d₂⟩
  step as ⟨b₂, c₂⟩
  step as ⟨i₃, d₃⟩
  step as ⟨b₃, c₃⟩
  simp only [Std.lift, bind_tc_ok]
  refine (WP.spec_ok _).2 ?_
  have q : bytes [b₀, b₁, b₂, b₃] = ((bytes x.val).drop (a.val + 64)).take 4 := by
    rw [← bytes_drop, ← bytes_take, bytes_inj]
    refine List.ext_getElem (by simp; omega) fun j p p' => ?_
    have : j < 4 := p
    simp only [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp [c₀, c₁, c₂, c₃, hn, d₁, d₂, d₃]
  have w : le 4 (number (bytes [b₀, b₁, b₂, b₃])) = bytes [b₀, b₁, b₂, b₃] := le_number _
  rw [eb, Array.from_slice_val _ _ (by rw [e₂]; scalar_tac), e₂, e₁, u32_from_le]
  simp only [Array.make, Array.from_val]
  rw [w, q, show (68 : ℕ) = 64 + 4 from rfl, List.take_add, List.drop_drop, List.slice, hi, bytes_take, bytes_drop]
  simp
theorem old_nonces_spec (x : Slice U8) (a n : Usize) (h : a.val + 68 * n.val ≤ x.val.length) :
    nunatak.engine.old_nonces x a n ⦃ v => v.val.length = n.val ∧
      Raw.olds (v.val.map fun o => (bytes o.sid.val, o.number.val)) = ((bytes x.val).drop a.val).take (68 * n.val) ⦄ := by
  unfold nunatak.engine.old_nonces nunatak.engine.old_nonces_loop
  refine index_loop (fun y : Span × alloc.vec.Vec nunatak.engine.OldNonce => nunatak.engine.old_nonces_loop.body x a y.1 y.2)
    (fun k v => v.val.length = k ∧
      Raw.olds (v.val.map fun o => (bytes o.sid.val, o.number.val)) = ((bytes x.val).drop a.val).take (68 * k)) _ _ _ _
    (by simp) (by simp [Raw.olds]) ?_ ?_
  · rintro k it it' v hk en ⟨l, hv⟩
    simp only [nunatak.engine.old_nonces_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with old_nonce_spec x j (by omega) as ⟨o, ho⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], ?_⟩
    rw [hv', List.map_append, mul_add, List.take_add, List.drop_drop, ← hv, ← hi, ← hj, ← ho]
    simp [Raw.olds]
  · rintro it it' v en hv
    simp only [nunatak.engine.old_nonces_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩
theorem nonce_places_spec (x : Slice U8) (a n : Usize) (h : a.val + n.val ≤ x.val.length) :
    nunatak.engine.nonce_places x a n ⦃ v => nats v.val = (((bytes x.val).drop a.val).take n.val).map Fin.val ⦄ := by
  unfold nunatak.engine.nonce_places nunatak.engine.nonce_places_loop
  refine index_loop (fun y : Span × alloc.vec.Vec Usize => nunatak.engine.nonce_places_loop.body x a y.1 y.2)
    (fun k v => nats v.val = (((bytes x.val).drop a.val).take k).map Fin.val) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro k it it' v hk en hv
    have l := congrArg List.length hv
    simp only [nats_length, List.length_map, List.length_take] at l
    simp only [nunatak.engine.nonce_places_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', nats_append, hv, List.take_succ_eq_append_getElem (by simp; omega), List.map_append]
    simp [nats, bytes, hc, hb, hi]
  · rintro it it' v en hv
    simp only [nunatak.engine.nonce_places_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩
theorem from_byte_spec (b : U8) : nunatak.Roles.from_byte b ⦃ o => match o with
    | some r => RolesOk r ∧ 3 * r.dealer.val + r.first.val = b.val
    | none => ∀ ρ : Roles, 3 * (ρ 0).val + (ρ 1).val ≠ b.val ⦄ := by
  unfold nunatak.Roles.from_byte nunatak.Roles.new
  step as ⟨i, hi⟩
  step as ⟨d, hd⟩
  step as ⟨i', hi'⟩
  step as ⟨f, hf⟩
  have e : i.val = b.val ∧ i'.val = b.val := by rw [hi, hi']; scalar_tac
  have no (c : ¬ (d.val < 3 ∧ d.val ≠ f.val)) (ρ : Roles) : 3 * (ρ 0).val + (ρ 1).val ≠ b.val := by
    intro q
    have := third ρ; have := (ρ 0).isLt; have := (ρ 1).isLt
    have : d.val = (ρ 0).val ∧ f.val = (ρ 1).val := by rw [hd, hf, e.1, e.2, ← q]; constructor <;> omega
    omega
  by_cases c₁ : d.val < 3
  swap
  · rw [if_neg (by scalar_tac)]; exact (WP.spec_ok _).2 (no fun x => c₁ x.1)
  rw [if_pos (by scalar_tac)]
  by_cases c₂ : d.val = f.val
  · rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, c₂])]; exact (WP.spec_ok _).2 (no fun x => x.2 c₂)
  rw [if_pos (by simp [bne_iff_ne, UScalar.eq_equiv, c₂])]
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have v : RolesOk ⟨d, f, w⟩ := by
    simp only [RolesOk]; omega
  step with roles_valid _ as ⟨t, ht⟩
  rw [if_pos (ht.2 v)]
  exact (WP.spec_ok _).2 ⟨v, by simp only; omega⟩
/-- What valid tests, in the terms of the model. -/
def PlanTakes : Prop := ∀ r, nunatak.engine.Plan.valid r ⦃ b => b = true ↔ ∃ p, IsPlan r p ∧ p.Ok ⦄
theorem get_eq (x : Slice U8) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) x i = ok x.val[i.val]? := rfl
theorem Raw.head {t : Raw} {y : Bytes} (f : t.Fits) (h : t.enc <+: y) : 4 + 68 * t.old.length + t.attempts.length ≤ y.length ∧
    (y.getD 0 0).val = t.roles ∧ (y.getD 2 0).val = t.old.length ∧ (y.getD (3 + 68 * t.old.length) 0).val = t.attempts.length := by
  obtain ⟨a₁, -, a₃, a₄⟩ := f.small
  have l := h.length_le
  rw [Raw.enc_length f] at l
  obtain ⟨z, rfl⟩ := h
  refine ⟨l, Nat.mod_eq_of_lt a₁, Nat.mod_eq_of_lt a₃, ?_⟩
  rw [← olds_length f.old, add_comm 3]
  simp only [Raw.enc, List.cons_append, List.getD_cons_succ, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact Nat.mod_eq_of_lt a₄
theorem decode_spec (V : PlanTakes) (x : Slice U8) (a : Usize) (hx : x.val.length < 2 ^ 30) (ha : a.val ≤ x.val.length) :
    nunatak.engine.Plan.decode x a ⦃ o => match o with
      | some (r, e) => ∃ p, IsPlan r p ∧ p.Ok ∧ planBytes p <+: (bytes x.val).drop a.val ∧ e.val = a.val + (planBytes p).length
      | none => ∀ p : Plan, p.Ok → p.old.Nodup → ¬ planBytes p <+: (bytes x.val).drop a.val ⦄ := by
  have := usize_big
  have at' (j : ℕ) (h : a.val + j < x.val.length) : (((bytes x.val).drop a.val).getD j 0).val = (x.val[a.val + j]).val := by
    simp [List.getD_eq_getElem?_getD, bytes, h]
  have head (p : Plan) (ok : p.Ok) (h : planBytes p <+: (bytes x.val).drop a.val) :=
    Raw.head (rawOf_fits ok) (planBytes_eq p ▸ h)
  simp only [List.length_drop, bytes_length] at head
  have short (h : x.val.length ≤ a.val + 2) (p : Plan) (ok : p.Ok) : ¬ planBytes p <+: (bytes x.val).drop a.val :=
    fun q => by have := (head p ok q).1; omega
  unfold nunatak.engine.Plan.decode
  simp only [get_eq, bind_tc_ok]
  by_cases c₀ : a.val < x.val.length
  swap
  · rw [List.getElem?_eq_none (by omega)]
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    exact fun p ok _ => short (by omega) p ok
  rw [List.getElem?_eq_getElem c₀]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine WP.spec_bind (from_byte_spec _) fun o ho => ?_
  obtain _ | ρ := o
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    exact fun p ok _ q => ho p.roles (by have := (head p ok q).2.1.symm.trans (at' 0 c₀); exact this)
  simp only [bind_tc_ok]
  step as ⟨i₁, h₁⟩
  by_cases c₁ : i₁.val < x.val.length
  swap
  · rw [List.getElem?_eq_none (by omega)]
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    exact fun p ok _ => short (by omega) p ok
  rw [List.getElem?_eq_getElem c₁]
  simp only [bind_tc_ok]
  step as ⟨fresh, hf⟩
  step as ⟨i₂, h₂⟩
  by_cases c₂ : i₂.val < x.val.length
  swap
  · rw [List.getElem?_eq_none (by omega)]
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    exact fun p ok _ => short (by omega) p ok
  rw [List.getElem?_eq_getElem c₂]
  simp only [bind_tc_ok]
  step as ⟨olds, hn⟩
  have ef : fresh.val = (x.val[a.val + 1]'(by omega)).val := by rw [hf]; simp [h₁]
  have en : olds.val = (x.val[a.val + 2]'(by omega)).val := by rw [hn]; simp [h₂]
  have bn : olds.val < 256 := by rw [en]; scalar_tac
  have same (p : Plan) (ok : p.Ok) (q : planBytes p <+: (bytes x.val).drop a.val) : (rawOf p).old.length = olds.val :=
    (head p ok q).2.2.1.symm.trans ((at' 2 (by omega)).trans en.symm)
  step as ⟨first, h₃⟩
  step as ⟨i₃, h₄⟩
  step as ⟨i₄, h₅⟩
  step as ⟨i₅, h₆⟩
  by_cases c₃ : x.val.length < i₅.val
  · rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).2 fun p ok _ q => by have := (head p ok q).1; have := same p ok q; omega
  rw [if_neg (by scalar_tac)]
  step with old_nonces_spec x first olds (by omega) as ⟨old, lo, eo⟩
  step as ⟨i₆, h₇⟩
  step as ⟨place, h₈⟩
  step as ⟨b, hb⟩
  step as ⟨count, hc⟩
  have ec : count.val = (x.val[a.val + (3 + 68 * olds.val)]'(by omega)).val := by
    rw [hc, hb]; simp only [show place.val = a.val + (3 + 68 * olds.val) by omega]; scalar_tac
  have bc : count.val < 256 := by rw [ec]; scalar_tac
  step as ⟨i₉, h₉⟩
  step as ⟨i₁₀, h₁₀⟩
  by_cases c₄ : x.val.length < i₁₀.val
  · rw [if_pos (by scalar_tac)]
    refine (WP.spec_ok _).2 fun p ok _ q => ?_
    obtain ⟨u, -, -, v⟩ := head p ok q
    rw [same p ok q] at u v
    rw [at' _ (by omega), ← ec] at v
    omega
  rw [if_neg (by scalar_tac)]
  step as ⟨i₁₁, h₁₁⟩
  step with nonce_places_spec x i₁₁ count (by omega) as ⟨att, ea⟩
  have la : att.val.length = count.val := by
    have := congrArg List.length ea; simp at this; omega
  have fits : (rawAt ⟨ρ, fresh, old, att⟩).Fits := by
    refine ⟨⟨?_, ?_, by simpa [rawAt, lo], by simpa [rawAt, la]⟩, fun o ho => ?_, fun c hc => ?_⟩
    · simp only [rawAt, ho.2]; scalar_tac
    · simp only [rawAt, ef]; scalar_tac
    · obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho; exact ⟨by simp, by scalar_tac⟩
    · simp only [rawAt, ea] at hc; obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc; exact c'.isLt
  have pre : (rawAt ⟨ρ, fresh, old, att⟩).enc <+: (bytes x.val).drop a.val := by
    have one (j : ℕ) (h : j < x.val.length) : (bytes x.val).drop j = .ofNat 256 (x.val[j]).val :: (bytes x.val).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]
      congr 1
      exact Fin.ext (by simp only [bytes, List.getElem_map, byte_val, Fin.ofNat]; scalar_tac)
    refine ⟨(bytes x.val).drop (i₁₁.val + count.val), ?_⟩
    have w : (bytes x.val).drop (a.val + 3) = ((bytes x.val).drop (a.val + 3)).take (68 * olds.val) ++ .ofNat 256 count.val ::
        (((bytes x.val).drop i₁₁.val).take count.val ++ (bytes x.val).drop (i₁₁.val + count.val)) := by
      have split (j n : ℕ) : ((bytes x.val).drop j).take n ++ (bytes x.val).drop (j + n) = (bytes x.val).drop j := by
        rw [← List.drop_drop, List.take_append_drop]
      rw [split, ec, show i₁₁.val = a.val + (3 + 68 * olds.val) + 1 by omega, ← one, ← add_assoc, split]
    have m : (nats att.val).map (Fin.ofNat 256) = ((bytes x.val).drop i₁₁.val).take count.val := by
      rw [ea, List.map_map, show (Fin.ofNat 256 ∘ Fin.val : Fin 256 → Fin 256) = id from
        funext fun c => Fin.ext (Nat.mod_eq_of_lt c.isLt), List.map_id]
    simp only [Raw.enc, rawAt, ho.2, List.length_map, lo, nats_length, la, eo, m, List.cons_append, List.append_assoc, h₃]
    rw [← w, one a.val c₀, one (a.val + 1) (by omega), one (a.val + 1 + 1) (by omega), ef, en]
  step with V ⟨ρ, fresh, old, att⟩ as ⟨v, hv⟩
  cases v
  · refine (WP.spec_ok _).2 fun p ok n q => absurd (hv.2 ⟨p, isPlan_of_raw ho.1 ?_ n, ok⟩) (by simp)
    obtain ⟨y, e⟩ := pre
    obtain ⟨y', e'⟩ := q
    exact (Raw.enc_inj fits (rawOf_fits ok) (e.trans (planBytes_eq p ▸ e').symm)).1
  obtain ⟨p, hp, ok⟩ := hv.1 rfl
  simp only [if_true]
  step as ⟨i₁₂, h₁₂⟩
  step as ⟨i₁₃, h₁₃⟩
  refine ⟨p, hp, ok, by rw [planBytes_eq, ← hp.raw]; exact pre, ?_⟩
  rw [planBytes_eq, ← hp.raw, Raw.enc_length fits]
  simp only [rawAt, List.length_map, lo, nats_length, la]; omega
theorem read_request_spec (V : PlanTakes) (tr : Arr 64#usize) (x : Slice U8) (hx : x.val.length < 2 ^ 30) :
    nunatak.engine.read_request tr x ⦃ o => match o with
      | some (r, n₁, n₂) => ∃ rq : Request, IsPlan r rq.plan ∧ rq.plan.Ok ∧ bytes n₁.val = b32Bytes rq.n₁ ∧
          bytes n₂.val = b32Bytes rq.n₂ ∧ bytes x.val = requestBytes (bytes tr.val) rq
      | none => ∀ rq : Request, rq.plan.Ok → rq.plan.old.Nodup → bytes x.val ≠ requestBytes (bytes tr.val) rq ⦄ := by
  have := usize_big
  have ll : (lab "request").length = 15 := by decide
  have parts (rq : Request) (q : bytes x.val = requestBytes (bytes tr.val) rq) : (bytes x.val).take 15 = lab "request" ∧
      ((bytes x.val).drop 15).take 64 = bytes tr.val ∧ (bytes x.val).drop 79 = planBytes rq.plan ++ (b32Bytes rq.n₁ ++ b32Bytes rq.n₂) ∧
      x.val.length = 79 + (planBytes rq.plan).length + 64 := by
    have lt : (bytes tr.val).length = 64 := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [q, requestBytes]; simp only [List.append_assoc]; exact List.take_left' ll
    · rw [q, requestBytes]; simp only [List.append_assoc]; rw [List.drop_left' ll]; exact List.take_left' lt
    · rw [q, requestBytes, List.append_assoc, List.append_assoc]; exact List.drop_left' (by simp [ll])
    · have := congrArg List.length q
      simp only [requestBytes, List.length_append, ll, lt, b32Bytes_length, bytes_length] at this; omega
  unfold nunatak.engine.read_request
  step as ⟨i, hi⟩
  by_cases c₀ : x.val.length < 79
  · rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).2 fun rq _ _ q => by have := (parts rq q).2.2.2; omega
  rw [if_neg (by scalar_tac)]
  step as ⟨s, hs⟩
  replace hs : s.val = x.val.take 15 := hs
  simp only [Std.lift, bind_tc_ok, equal_decide]
  split
  swap
  · rename_i c
    refine (WP.spec_ok _).2 fun rq _ _ q => c (decide_eq_true (bytes_injective ?_))
    rw [hs, bytes_take, (parts rq q).1]; decide
  rename_i c₁
  have e₁ : (bytes x.val).take 15 = lab "request" := by
    rw [← bytes_take, ← hs, of_decide_eq_true c₁]; decide
  step as ⟨s₂, hs₂, ls₂⟩
  have e₂ : bytes s₂.val = ((bytes x.val).drop 15).take 64 := by rw [hs₂, List.slice, bytes_take, bytes_drop]
  split
  swap
  · rename_i c
    exact (WP.spec_ok _).2 fun rq _ _ q => c (decide_eq_true (bytes_injective (by rw [e₂, (parts rq q).2.1, Array.val_to_slice])))
  rename_i c₂
  rw [of_decide_eq_true c₂, Array.val_to_slice] at e₂
  refine WP.spec_bind (decode_spec V x 79#usize hx (by simp; omega)) fun o ho => ?_
  obtain _ | ⟨r, a⟩ := o
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, WP.spec_ok]
    exact fun rq ok n q => ho rq.plan ok n ⟨_, (parts rq q).2.2.1.symm⟩
  obtain ⟨p, hp, ok, ⟨y, pre⟩, ha⟩ := ho
  simp only [show (79#usize).val = 79 from rfl] at pre ha
  have ly := congrArg List.length pre
  simp only [List.length_append, List.length_drop, bytes_length] at ly
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨i₃, h₃⟩
  by_cases c₃ : x.val.length = i₃.val
  swap
  · rw [if_pos (by simp [bne_iff_ne, UScalar.eq_equiv, c₃])]
    refine (WP.spec_ok _).2 fun rq ok' _ q => c₃ ?_
    obtain ⟨-, -, u, v⟩ := parts rq q
    rw [← pre, planBytes_eq, planBytes_eq] at u
    rw [v, h₃, ha, planBytes_eq, planBytes_eq, (Raw.enc_inj (rawOf_fits ok) (rawOf_fits ok') u).1]
  rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, c₃])]
  simp only [Array.to_slice_mut]
  step as ⟨i₄, h₄⟩
  step as ⟨s₅, h₅, l₅⟩
  step as ⟨s₆, h₆⟩
  step as ⟨i₅, h₇⟩
  step as ⟨i₆, h₈⟩
  step as ⟨s₈, h₉, l₈⟩
  step as ⟨s₉, h₁₀⟩
  have ey : y = (bytes x.val).drop a.val := by rw [ha, ← List.drop_drop, ← pre, List.drop_left]
  have n₁ : s₆.val.length = 32 := by rw [h₆]; scalar_tac
  have n₂ : s₉.val.length = 32 := by rw [h₁₀]; scalar_tac
  refine ⟨⟨p, toB32 (bytes s₆.val), toB32 (bytes s₉.val)⟩, hp, ok, ?_, ?_, ?_⟩
  · rw [Array.from_slice_val _ _ n₁, b32Bytes_toB32 (by simpa)]
  · rw [Array.from_slice_val _ _ n₂, b32Bytes_toB32 (by simpa)]
  · have z : y = bytes s₆.val ++ bytes s₉.val := by
      rw [ey, h₆, h₁₀, h₅, h₉, List.slice, List.slice, bytes_take, bytes_take, bytes_drop, bytes_drop, h₄, h₇, h₈,
        ← List.drop_drop, List.take_of_length_le (l := List.drop 32 _) (by simp; omega), Nat.add_sub_cancel_left,
        List.take_append_drop]
    rw [requestBytes, b32Bytes_toB32 (by simpa), b32Bytes_toB32 (by simpa), List.append_assoc, List.append_assoc, ← z, pre,
      ← e₁, e₂, show 79 = 15 + 64 from rfl, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

end Refine.Nunatak.Engine
