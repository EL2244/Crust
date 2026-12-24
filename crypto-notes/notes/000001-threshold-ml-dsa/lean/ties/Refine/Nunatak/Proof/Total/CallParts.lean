import Refine.Nunatak.Proof.Total.Counts
import Refine.Nunatak.Proof.Party.All
import Refine.Nunatak.Proof.Dealer.Forms
/-! # The parts of the calls of a batch -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)
open Refine.Nunatak.Engine (IsPlan planBytes requestBytes b32Bytes)

/-! ## Plans as bytes -/

def oldBytes (o : nunatak.engine.OldNonce) : Bytes := bytes o.sid.val ++ le 4 o.number.val
/-- The bytes of a plan, from the crate's value. -/
def planWire (p : nunatak.engine.Plan) : Bytes :=
  .ofNat 256 (3 * p.roles.dealer.val + p.roles.first.val) :: .ofNat 256 p.fresh.val :: .ofNat 256 p.old.val.length ::
    (p.old.val.flatMap oldBytes ++ .ofNat 256 p.attempts.val.length :: p.attempts.val.map fun a => .ofNat 256 a.val)
theorem planBytes_eq {r p} (h : IsPlan r p) : planBytes p = planWire r := by
  have a := congrArg List.length h.old
  have b := congrArg (List.flatMap fun o : Bytes × ℕ => o.1 ++ le 4 o.2) h.old
  simp only [List.length_map, List.flatMap_map] at a b
  unfold planBytes planWire
  rw [← h.roles.1, ← h.roles.2.1, ← h.fresh, ← a, ← b, ← h.attempts, nats, List.length_map, List.map_map]
  rfl
theorem PlanOk.facts {r} (h : PlanOk r) : Valid r.roles ∧ r.fresh.val ≤ 64 ∧ r.old.val.length ≤ 64 ∧
    r.attempts.val.length ≤ 64 ∧ ∀ a ∈ r.attempts.val, a.val < r.fresh.val + r.old.val.length := by
  obtain ⟨p, ⟨⟨a, b, c⟩, f, o, t⟩, k₁, k₂, k₃, -, k₄, -⟩ := h
  replace o : r.old.val.length = p.old.length := by simpa using congrArg List.length o
  have d (i j : Role) (x y : Usize) (e : x.val = p.roles i) (e' : y.val = p.roles j) (n : i ≠ j) : x ≠ y := fun z =>
    n (p.roles.injective (Fin.ext (by rw [← e, ← e', z])))
  refine ⟨⟨a ▸ Fin.isLt _, b ▸ Fin.isLt _, c ▸ Fin.isLt _, d 0 1 _ _ a b (by decide), d 0 2 _ _ a c (by decide),
    d 1 2 _ _ b c (by decide)⟩, f ▸ k₁, o ▸ k₂, by simpa [← t, nats] using k₃, fun x hx => ?_⟩
  rw [f, o]
  exact k₄ _ (t ▸ List.mem_map_of_mem hx)
theorem ofNat_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : Fin.ofNat 256 a = Fin.ofNat 256 b) : a = b := by
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat] at this
  omega
theorem le4_inj {a b : U32} (h : le 4 a.val = le 4 b.val) : a = b := by
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at h
  exact UScalar.eq_of_val_eq (by omega)
theorem olds_inj : ∀ {l l' : List nunatak.engine.OldNonce} {a a' : Bytes}, l.length = l'.length →
    l.flatMap oldBytes ++ a = l'.flatMap oldBytes ++ a' → l = l' ∧ a = a'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | o :: l, o' :: l', a, a', e, h => by
    simp only [List.flatMap_cons, oldBytes, List.append_assoc] at h
    obtain ⟨h₁, h⟩ := List.append_inj h (by simp)
    obtain ⟨h₂, h⟩ := List.append_inj h (by simp [le])
    obtain ⟨rfl, rfl⟩ := olds_inj (by simpa using e) h
    cases o; cases o'
    obtain rfl := Std.Array.ext _ _ (bytes_injective h₁)
    obtain rfl := le4_inj h₂
    exact ⟨rfl, rfl⟩
theorem planWire_inj {p p' : nunatak.engine.Plan} {a a' : Bytes} (h : PlanOk p) (h' : PlanOk p')
    (e : planWire p ++ a = planWire p' ++ a') : p = p' ∧ a = a' := by
  obtain ⟨⟨r₁, r₂, r₃, r₄, r₅, r₆⟩, f, o, t, u⟩ := h.facts
  obtain ⟨⟨s₁, s₂, s₃, s₄, s₅, s₆⟩, f', o', t', u'⟩ := h'.facts
  simp only [planWire, List.cons_append, List.cons.injEq, List.append_assoc] at e
  obtain ⟨e₁, e₂, e₃, e⟩ := e
  replace e₁ := ofNat_inj (by omega) (by omega) e₁
  replace e₂ := ofNat_inj (by omega) (by omega) e₂
  obtain ⟨e₄, e⟩ := olds_inj (ofNat_inj (by omega) (by omega) e₃) e
  obtain ⟨e₅, e⟩ := List.cons.inj e
  replace e₅ := ofNat_inj (by omega) (by omega) e₅
  obtain ⟨e₆, e⟩ := List.append_inj e (by simpa using e₅)
  have e₇ : p.attempts.val = p'.attempts.val := by
    refine List.ext_getElem e₅ fun i x y => UScalar.eq_of_val_eq (ofNat_inj ?_ ?_ ?_)
    · have := u _ (List.getElem_mem x); omega
    · have := u' _ (List.getElem_mem y); omega
    · simpa [x, y] using congrArg (·[i]?) e₆
  simp only [ne_eq, UScalar.eq_equiv] at r₄ r₅ r₆ s₄ s₅ s₆
  refine ⟨?_, e⟩
  obtain ⟨⟨d, g, k⟩, fr, ol, ats⟩ := p
  obtain ⟨⟨d', g', k'⟩, fr', ol', ats'⟩ := p'
  dsimp only at *
  obtain rfl : d = d' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : g = g' := UScalar.eq_of_val_eq (by omega)
  obtain rfl : k = k' := UScalar.eq_of_val_eq (by omega)
  obtain rfl := UScalar.eq_of_val_eq e₂
  rw [vec_ext e₄, vec_ext e₇]
theorem planWire_length {p : nunatak.engine.Plan} (h : PlanOk p) : (planWire p).length ≤ 4420 := by
  have : (p.old.val.flatMap oldBytes).length = 68 * p.old.val.length := by
    induction p.old.val with
    | nil => rfl
    | cons o l ih => simp [oldBytes, le, ih]; omega
  obtain ⟨-, -, o, t, -⟩ := h.facts
  simp only [planWire, List.length_cons, List.length_append, this, List.length_map]
  omega

theorem IsBegin.iff {r n x} : IsBegin r n x ↔ PlanOk r ∧ x = planWire r ++ n :=
  ⟨fun ⟨p, a, b, c⟩ => ⟨⟨p, a, b⟩, planBytes_eq a ▸ c⟩, fun ⟨⟨p, a, b⟩, c⟩ => ⟨p, a, b, (planBytes_eq a).symm ▸ c⟩⟩

variable [nunatak.Ext]
theorem request_spec {plan} (h : PlanOk plan) (tr) (n1 n2 : Std.Array U8 32#usize) : nunatak.engine.request tr plan n1 n2 ⦃ y =>
    IsRequest (bytes tr.val) plan (bytes n1.val) (bytes n2.val) (bytes y.val) ⦄ := by
  obtain ⟨p, a, b⟩ := h
  have e₁ := (Engine.b32Bytes_toB32 (x := bytes n1.val) (by simp)).symm
  have e₂ := (Engine.b32Bytes_toB32 (x := bytes n2.val) (by simp)).symm
  exact WP.spec_mono (Engine.forms.request tr plan n1 n2 ⟨p, _, _⟩ a b e₁ e₂) fun y hy => ⟨⟨p, _, _⟩, a, b, e₁, e₂, hy⟩
theorem begin_spec {plan} (h : PlanOk plan) (n1 : Std.Array U8 32#usize) :
    nunatak.engine.begin plan n1 ⦃ m => IsBegin plan (bytes n1.val) (bytes m.val) ⦄ := by
  have := usize_room
  have := planWire_length h
  obtain ⟨p, a, b⟩ := h
  unfold nunatak.engine.begin
  step with Engine.forms.encode plan p a b as ⟨v, hv⟩
  have : v.val.length = (planWire plan).length := by rw [← planBytes_eq a, ← hv, bytes_length]
  simp only [Std.lift, bind_tc_ok]
  step as ⟨m, hm⟩
  try (case h => simp; omega)
  exact ⟨p, a, b, by rw [hm, bytes_append, hv, Array.val_to_slice]⟩
theorem read_begin_spec (msg : Slice U8) (s : Short msg) : nunatak.engine.read_begin msg ⦃ r =>
    if h : ∃ y : nunatak.engine.Plan × Std.Array U8 32#usize, IsBegin y.1 (bytes y.2.val) (bytes msg.val) then
      r = .Ok h.choose else r = .Err .Malformed ⦄ := by
  have := usize_room
  unfold nunatak.engine.read_begin
  step with Engine.forms.decode msg 0#usize s (by simp) as ⟨o, ho⟩
  rcases o with _ | ⟨p, e⟩
  · simp only [core.option.Option.ok_or, bind_tc_ok, res_branch_err, res_back, WP.spec_ok]
    rw [dif_neg fun ⟨y, z, i, a, b⟩ => ho z a i.once ⟨_, by simpa using b.symm⟩]
    trivial
  obtain ⟨z, a₁, a₂, ⟨c, d⟩, b⟩ := ho
  have a : PlanOk p := ⟨z, a₁, a₂⟩
  have := planWire_length a
  rw [planBytes_eq a₁] at b d
  simp only [core.option.Option.ok_or, bind_tc_ok, res_branch_ok]
  replace b : e.val = (planWire p).length := by simpa using b
  replace d : planWire p ++ c = bytes msg.val := by simpa using d
  have len : msg.val.length = e.val + c.length := by rw [← bytes_length, ← d, List.length_append, b]
  step as ⟨i, hi⟩
  by_cases g : c.length = 32
  · rw [if_neg (by simp; scalar_tac)]
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    have ex : ∃ y : nunatak.engine.Plan × Std.Array U8 32#usize, IsBegin y.1 (bytes y.2.val) (bytes msg.val) :=
      ⟨(p, arr 32#usize (fix 32 c)), IsBegin.iff.2 ⟨a, by
        rw [← d]; exact congrArg _ ((ofFn_fix 32 c g).symm.trans (bytes_arr 32#usize (fix 32 c)).symm)⟩⟩
    rw [dif_pos ex]
    obtain ⟨u, v⟩ := planWire_inj a (IsBegin.iff.1 ex.choose_spec).1 (d.trans (IsBegin.iff.1 ex.choose_spec).2)
    refine congrArg _ (Prod.ext u (Std.Array.ext _ _ (bytes_injective ?_)))
    rw [← v]
    have : bytes s.val = c := by rw [hs, bytes_drop, ← d, b]; simp
    rw [← this, ← ht]
    simp [Array.from_slice, ht, hs, show msg.val.length - e.val = 32 by omega]
  · rw [if_pos (by simp; scalar_tac)]
    simp only [WP.spec_ok]
    rw [dif_neg fun ⟨y, u⟩ => g (by rw [(planWire_inj a (IsBegin.iff.1 u).1 (d.trans (IsBegin.iff.1 u).2)).2]; simp)]
    trivial

/-! ## The party's parts -/

variable {x x' : nunatak.party.Party}
theorem saw_spec (x : nunatak.party.Party) (sid : Sid64) : nunatak.party.Party.saw x sid ⦃ b => (b = true ↔ sid ∈ x.seen.val) ⦄ := by
  unfold nunatak.party.Party.saw nunatak.party.Party.saw_loop
  refine index_loop (fun y : Span × Bool => nunatak.party.Party.saw_loop.body x.seen sid y.1 y.2)
    (fun i b => b = true ↔ sid ∈ x.seen.val.take i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi en h
    have hi : i.val < x.seen.val.length := by simpa using hi
    simp only [nunatak.party.Party.saw_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    simp only [Std.lift, bind_tc_ok, equal_eq, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, ← h, ← ha, Bool.or_eq_true,
      decide_eq_true_iff, Array.val_to_slice, Array.val_to_slice, ← Std.Array.eq_iff, eq_comm (a := sid)]
  · intro it it' b en h
    simp only [nunatak.party.Party.saw_loop.body, en, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem old_roundings_spec (x : nunatak.party.Party) (plan : nunatak.engine.Plan) (h : plan.old.val.length < 2 ^ 30) :
    nunatak.party.Party.old_roundings x plan ⦃ r => match olds x plan with
      | .ok l => ∃ v, r = .Ok v ∧ v.val.val = l
      | .error e => r = .Err e ⦄ := by
  have := usize_room
  have key : nunatak.party.Party.old_roundings_loop ⟨0#usize, plan.old.len⟩ x plan.roles plan.old
      (alloc.vec.Vec.new (alloc.vec.Vec U8)) true .Malformed ⦃ v o why =>
      match (plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles) with
      | .ok l => o = true ∧ v.val = l.filterMap fun k => (x.nonces.val[k]?).map (·.rounding)
      | .error e => o = false ∧ why = e ⦄ := by
    unfold nunatak.party.Party.old_roundings_loop
    refine index_loop (fun y : Span × alloc.vec.Vec (alloc.vec.Vec U8) × Bool × Abort =>
        nunatak.party.Party.old_roundings_loop.body x plan.roles plan.old y.1 y.2.1 y.2.2.1 y.2.2.2)
      (fun i y => y.1.val.length ≤ i ∧ match ((plan.old.val.take i).map oldName).mapM (findNonce (noteIn x) plan.roles) with
        | .ok l => y.2.1 = true ∧ y.1.val = l.filterMap fun k => (x.nonces.val[k]?).map (·.rounding)
        | .error e => y.2.1 = false ∧ y.2.2 = e) _ _ _ _ (by simp) ⟨by simp, by simp [pure, Except.pure]⟩ ?_ ?_
    · rintro i it it' ⟨v, o, why⟩ hi en ⟨p1, p2⟩
      have hi : i.val < plan.old.val.length := by simpa using hi
      simp only [nunatak.party.Party.old_roundings_loop.body, en, bind_tc_ok, nunatak.party.Party.old_rounding] at p1 p2 ⊢
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.mapM_append]
      rcases g : ((plan.old.val.take i.val).map oldName).mapM (findNonce (noteIn x) plan.roles) with e | l <;>
        simp only [g] at p2
      · obtain ⟨rfl, rfl⟩ := p2
        exact (WP.spec_ok _).2 ⟨_, rfl, by simp only; omega, rfl, rfl⟩
      obtain ⟨rfl, p2⟩ := p2
      simp only [if_true]
      step as ⟨o', hon⟩
      step with find_nonce_note x o' plan.roles (noteIn x) rfl as ⟨r, hr⟩
      simp only [List.map_singleton, List.mapM_cons, List.mapM_nil, ← hon]
      rcases g' : findNonce (noteIn x) plan.roles (oldName o') with e | k <;> simp only [g'] at hr
      · subst hr
        simp only [res_branch_err, res_back, bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨_, rfl, by simp only; omega, rfl, rfl⟩
      obtain ⟨u, rfl, rfl⟩ := hr
      obtain ⟨m, hm, -⟩ := findNonce_ok g'
      have lu : u.val < x.nonces.val.length := by simpa [noteIn, marks] using (List.getElem?_eq_some_iff.1 hm).1
      simp only [res_branch_ok, bind_tc_ok]
      step as ⟨nm, hn⟩
      simp only [clone_vec core.clone.CloneU8 fun _ => rfl, bind_tc_ok]
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw]; omega, rfl, by simp [hw, p2, hn, lu]⟩
    · rintro it it' ⟨v, o, why⟩ en ⟨_, p2⟩
      simp only [nunatak.party.Party.old_roundings_loop.body, en, bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp)] at p2
  unfold nunatak.party.Party.old_roundings olds
  step with key as ⟨v, o, why, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  rcases g : (plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles) with e | l <;> simp only [g] at hv
  · obtain ⟨rfl, rfl⟩ := hv; simp [Except.map]
  · obtain ⟨rfl, hv⟩ := hv; simp [Except.map, hv]
variable {S : List Bytes}
theorem Marked'.olds (h : Marked' S x) {plan l} (e : olds x plan = .ok l) : OldOk plan l := by
  obtain ⟨K, p, N, st, T, -⟩ := h
  unfold Refine.Nunatak.olds at e
  rcases g : (plan.old.val.map oldName).mapM (findNonce (noteIn x) plan.roles) with _ | ks <;> rw [g] at e <;> cases e
  have f := mapM_ok g
  have lt : ∀ k ∈ ks, k < x.nonces.val.length := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨m, hm, -⟩ := findNonce_ok ((List.forall₂_iff_get.1 f).2 j (f.length_eq ▸ hj) hj)
    simpa [noteIn, marks] using (List.getElem?_eq_some_iff.1 hm).1
  refine ⟨?_, fun g hg => ?_⟩
  · rw [List.filterMap_length_eq_length.2 fun k hk => by simp [lt k hk], ← f.length_eq, List.length_map]
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hg
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨n, -, i, H⟩ := T.1.nonces m (List.mem_of_getElem? hm)
    exact ⟨_, H.rounding⟩
theorem Marked'.keys (h : Marked' S x) : KeysOk (keysIn x) := by
  obtain ⟨K, p, N, st, T, -⟩ := h
  have := T.1.number
  refine ⟨by show x.number.val < 3; omega, ⟨_, T.1.key.1.2.2⟩, fun J hJ d => ⟨_, (T.1.pieces ⟨J, hJ⟩ fun e => d ?_).1⟩⟩
  show J = x.number.val
  rw [this, ← e]
theorem Marked'.fresh (h : Marked' S x) {sid : Sid64} (new : bytes sid.val ∉ S) : sid ∉ x.batches.val.map (·.sid) := fun m => by
  obtain ⟨K, p, N, st, T, -, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
  obtain ⟨B, e, -⟩ := T.1.batches b hb
  exact new (List.idxOf_lt_length_iff.1 (T.2.names.2.2.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1))
theorem Marked'.frame (h : Marked' S x) (a b) : Marked' S { x with preparing := a, seen := b } := by
  obtain ⟨K, p, N, st, ⟨M, s⟩, O⟩ := h
  have e : (N.upd p ({ · with working := a.map workOf })).party p = { N.party p with working := a.map workOf } := upd_party ..
  refine ⟨K, p, N.upd p ({ · with working := a.map workOf }), st, ⟨⟨M.number, M.pieces, M.key, ?_, M.batches, M.nonces, ?_, ?_⟩,
    ?_⟩, O⟩
  · rw [e]; exact ⟨M.marks.1, M.marks.2.1, rfl⟩
  · rw [e]; exact M.attempts
  · have := M.session
    revert this
    rw [e]
    show _ → match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False
    cases x.signing <;> cases (N.party p).session <;> try exact id
    exact fun s => ⟨s.notes, s.key, s.batches, by rw [e]; exact s.steps⟩
  · rw [e]; exact ⟨s.names, s.apart, s.counts, s.nonces, s.attempts, s.session, s.live⟩
omit [nunatak.Ext] in
theorem Follows.change {O K p N st} {f : Note → Note} {rel : Unit → Unit → Prop} {r more}
    (F : Follows O K p (change p f) N st rel r x' more) : Tracks O K p x' (N.upd p f) st := by
  obtain ⟨e, N', st', Y, -, T, -⟩ := F
  obtain ⟨⟨-, rfl⟩, rfl⟩ : (Except.ok () = e ∧ N.upd p f = N') ∧ st = st' := by
    simpa only [Prod.mk.injEq] using Prog.ret.inj (show Prog.ret ((Except.ok (), N.upd p f), st) = .ret ((e, N'), st') from Y)
  exact T

theorem Marked'.named (h : Marked' S x) : (∀ m ∈ x.nonces.val, bytes m.name.sid.val ∈ S ∧ m.name.number.val < 64) ∧
    ((noteIn x).nonces.map (·.id)).Nodup := by
  obtain ⟨K, p, N, st, T, O, rfl⟩ := h
  have v := T.notes.2.1
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨k, hk, e⟩ := List.mem_map.1 (v ▸ List.mem_map_of_mem (f := fun m : nunatak.party.NonceMark => oldName m.name) hm)
    obtain ⟨y, hy, e'⟩ := List.mem_map.1 (T.named.2.1 k hk)
    have := O.1 y hy
    rwa [e', e] at this
  · have := T.2.apart.2.1
    rw [v] at this
    simpa only [noteIn, marks, List.map_map, Function.comp_def] using this
omit [nunatak.Ext] in
theorem Tracks.note {O K p N st} (T : Tracks O K p x N st) (s : (N.party p).session = none) (q : x.preparing = none) :
    N.party p = noteIn x := by
  obtain ⟨a, b, c⟩ := T.1.marks
  unfold noteIn
  rw [a, b, ← s, show (none : Option Work) = (N.party p).working by rw [← c, working, q]; rfl]

/-- Good, apart from the batch in work. -/
def Rest (S : List Bytes) (x : nunatak.party.Party) : Prop := Marked' S x ∧ x.seen.val.Nodup ∧
  ∀ s ∈ S, s ∈ x.seen.val.map fun a => bytes a.val
variable {Live : nunatak.engine.Plan → Sid64 → nunatak.engine.Signer → Prop}
theorem Rest.next (R : Rest S x) (a) : Rest S { x with preparing := a } := ⟨R.1.frame a x.seen, R.2⟩
theorem Rest.sees (R : Rest S x) (a) {v : alloc.vec.Vec Sid64} {sid} (e : v.val = x.seen.val ++ [sid]) (new : sid ∉ x.seen.val) :
    Rest S { x with preparing := a, seen := v } :=
  ⟨R.1.frame a v, by
    show v.val.Nodup
    rw [e]; exact List.nodup_append_comm.1 (List.nodup_cons.2 ⟨new, R.2.1⟩), fun s hs => by
    show s ∈ v.val.map _
    rw [e, List.map_append]; exact List.mem_append_left _ (R.2.2 s hs)⟩
theorem Rest.good (R : Rest S x) (w : Working Live S x) : Good Live x := ⟨S, R.1, R.2.1, R.2.2, w⟩
theorem Rest.idle (R : Rest S x) : Good Live (idle x) := (R.next none).good trivial
theorem Rest.length (R : Rest S x) : S.length ≤ x.seen.val.length :=
  (List.subperm_of_subset R.1.nodup R.2.2).length_le.trans_eq (List.length_map ..)
theorem Rest.unseen (R : Rest S x) {sid : Sid64} (new : sid ∉ x.seen.val) : bytes sid.val ∉ S := fun m => by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (R.2.2 _ m)
  exact new (Std.Array.ext _ _ (bytes_injective e) ▸ ha)
variable (w : Words64) (D : Defined)
include w D
theorem drop_good (R : Rest S x) (idle : x.preparing = none) (plan) :
    nunatak.party.Party.drop_plan x plan ⦃ x' => Drops x plan x' ∧ Good Live x' ∧ x'.preparing = none ⦄ := by
  obtain ⟨⟨K, p, N, st, T, O⟩, a, b⟩ := R
  obtain ⟨x', e, h₁, h₂⟩ := WP.spec_imp_exists (drop_plan_dropped x plan)
  have c := ((parties w _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).drop plan
  rw [e] at c ⊢
  obtain ⟨s, q, F⟩ := (WP.spec_ok _).1 c
  refine (WP.spec_ok _).2 ⟨⟨h₁, h₂.trans (by unfold Refine.Nunatak.idle; rw [← idle])⟩, ⟨S, ⟨K, p, _, st, F.change, O⟩,
    s.2.2.2 ▸ a, s.2.2.2 ▸ b, by simp only [Working, q, idle]⟩, q.trans idle⟩
theorem forget_good (G : Good Live x) (u : x.preparing = none ∨ ∃ a b, x.preparing = some (.Running a b)) :
    nunatak.party.Party.forget x ⦃ x' => Forgets x x' ∧ Good Live x' ⦄ := by
  by_cases c : x.signing = none ∧ x.preparing = none
  swap
  · have e : nunatak.party.Party.forget x = ok x := by
      unfold nunatak.party.Party.forget
      rcases s : x.signing with _ | _
      · obtain ⟨a, b, q⟩ := u.resolve_left fun q => c ⟨s, q⟩
        simp [q, nunatak.party.Party.batch_in_work]
      · simp
    rw [e]
    refine (WP.spec_ok _).2 ⟨⟨e, rfl, rfl, ?_⟩, G⟩
    rw [if_neg fun d => c ⟨d.1, u.resolve_right fun ⟨a, b, q⟩ => d.2 (by simp [InWork, q])⟩]
  obtain ⟨S, ⟨K, p, N, st, T, O⟩, a, b, g⟩ := G
  obtain ⟨x', e, s, q, F⟩ := WP.spec_imp_exists ((parties w _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).forget
  have T' := F.change
  have z : (N.party p).session = none := by
    have := T.1.session
    rw [c.1] at this
    rcases h : (N.party p).session with _ | _
    · rfl
    · rw [h] at this; exact this.elim
  have f : (N.upd p Note.forget).party p = (N.party p).forget := upd_party ..
  have n' := T'.note (by rw [f]; unfold Note.forget; split <;> exact z) (q.trans c.2)
  rw [e]
  refine (WP.spec_ok _).2 ⟨⟨e, s.2.2.2, q, by
    rw [if_pos ⟨c.1, by simp [InWork, c.2]⟩, ← n', f, T.note z c.2]⟩, S, ⟨K, p, _, st, T', O⟩, s.2.2.2 ▸ a, s.2.2.2 ▸ b, ?_⟩
  simp only [Working, q, c.2]
theorem out_of_turn_good (R : Rest S x) : nunatak.party.Party.out_of_turn { x with preparing := none } x.preparing
    ⦃ a x' => a = .Order ∧ Quits x x' ∧ Good Live x' ⦄ := by
  unfold nunatak.party.Party.out_of_turn nunatak.party.Party.end_batch Quits
  have i := R.idle (Live := Live)
  have d := drop_good (Live := Live) w D (R.next none) rfl
  rcases e : x.preparing with _ | _ | _ | _ | _ <;>
    simp only [core.option.Option.take, uncurry_apply_pair, nunatak.party.drops_plan, plan_of_eq, planOf, bind_tc_ok, if_true,
      Bool.false_eq_true, if_false]
  case some.Begun | some.Running => exact WP.spec_bind (d _) fun y h => (WP.spec_ok _).2 ⟨rfl, h.1, h.2.1⟩
  all_goals exact (WP.spec_ok _).2 ⟨rfl, rfl, i⟩
omit w in
theorem request_tag_returns (k sid first) : Returns (nunatak.engine.request_tag k sid first) := by
  suffices h : nunatak.engine.request_tag k sid first ⦃ _ => True ⦄ from (WP.spec_imp_exists h).imp fun _ e => e.1
  unfold nunatak.engine.request_tag
  have lab (p : Slice U8) (h : p.val.length ≤ 2 ^ 20) : nunatak.engine.label p first ⦃ _ => True ⦄ := by
    have := usize_room
    unfold nunatak.engine.label
    simp only [core.str.Str.as_bytes]
    cases first <;> step*
  have b := congrArg List.length (toStr_bytes "request" (by decide))
  simp only [bytes, List.length_map] at b
  refine WP.spec_bind (lab _ (b.trans_le (by decide))) fun l _ => ?_
  refine WP.spec_bind (D.stream k sid l.deref 0#u32) fun s ⟨f, g, _⟩ => ?_
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ g

end Refine.Nunatak
