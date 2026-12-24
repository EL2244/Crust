import Refine.Nunatak.Proof.Party.KeepLoops
import Refine.Nunatak.Proof.Party.Drop
import Refine.Nunatak.Proof.Party.Ready
/-! # A finished batch is kept -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    rcases e : f a with _ | b <;> rw [e] at h
    · cases h
    rcases e' : l.mapM f with _ | m <;> rw [e'] at h <;> cases h
    exact .cons e (mapM_ok e')
/-- The note after a batch whose old nonces stand at the places l. -/
def kept (sid : Bytes) (plan : nunatak.engine.Plan) (n : Note) (l : List ℕ) : Note := { n with
  batches := n.batches ++ [(sid, plan.roles)]
  nonces := n.nonces ++ (List.range plan.fresh.val).map fun j => ⟨(sid, j), plan.roles, false, false⟩
  attempts := n.attempts ++ plan.attempts.val.zipIdx.map fun a =>
    ⟨n.batches.length, a.2, ((List.range plan.fresh.val).map (n.nonces.length + ·) ++ l)[a.1.val]!, false⟩ }
theorem keep_eq (sid : Bytes) (plan : nunatak.engine.Plan) (n : Note) : keep sid plan n =
    ((plan.old.val.map oldName).mapM (findNonce n plan.roles)).map (kept sid plan n) := by
  unfold keep; cases (plan.old.val.map oldName).mapM (findNonce n plan.roles) <;> rfl
section Kept
variable {sid : Bytes} {plan : nunatak.engine.Plan} {n : Note} {l : List ℕ}
theorem kept_old {t : ℕ} (ht : t < n.attempts.length) (hb : n.roles t ≠ none) : (kept sid plan n l).attempts[t]! = n.attempts[t]! ∧
    (kept sid plan n l).id t = n.id t ∧ (kept sid plan n l).roles t = n.roles t := by
  have a : (kept sid plan n l).attempts[t]! = n.attempts[t]! := by
    simp only [kept, List.getElem!_eq_getElem?_getD, List.getElem?_append_left ht]
  have b : n.attempts[t]!.batch < n.batches.length := by
    by_contra c; exact hb (by rw [Note.roles, List.getElem?_eq_none (by omega)]; rfl)
  refine ⟨a, ?_, ?_⟩ <;> simp only [Note.id, Note.roles, a] <;> simp only [kept, List.getElem?_append_left b]
theorem kept_new {u : ℕ} (hu : u < plan.attempts.val.length) : (kept sid plan n l).attempts[n.attempts.length + u]? =
      some ⟨n.batches.length, u, ((List.range plan.fresh.val).map (n.nonces.length + ·) ++ l)[(plan.attempts.val[u]!).val]!, false⟩ ∧
    (kept sid plan n l).id (n.attempts.length + u) = (sid, u) ∧
    (kept sid plan n l).roles (n.attempts.length + u) = some plan.roles := by
  have a : (kept sid plan n l).attempts[n.attempts.length + u]? = some ⟨n.batches.length, u,
      ((List.range plan.fresh.val).map (n.nonces.length + ·) ++ l)[(plan.attempts.val[u]!).val]!, false⟩ := by
    simp only [kept]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hu, getElem!_pos plan.attempts.val _ hu]
    simp
  refine ⟨a, ?_, ?_⟩ <;> simp only [Note.id, Note.roles, List.getElem!_eq_getElem?_getD, a, Option.getD_some] <;> simp [kept]
theorem kept_place (h : List.Forall₂ (fun a b => findNonce n plan.roles a = .ok b) (plan.old.val.map oldName) l) {a : ℕ}
    (ha : a < plan.fresh.val + plan.old.val.length) :
    ∃ m ∈ (kept sid plan n l).nonces[((List.range plan.fresh.val).map (n.nonces.length + ·) ++ l)[a]!]?, m.roles = plan.roles ∧
      m.id = ((List.range plan.fresh.val).map (sid, ·) ++ plan.old.val.map oldName)[a]! := by
  have ll : plan.old.val.length = l.length := by simpa using h.length_eq
  simp only [List.getElem!_eq_getElem?_getD]
  by_cases c : a < plan.fresh.val
  · rw [List.getElem?_append_left (by simpa using c), List.getElem?_append_left (by simpa using c)]
    refine ⟨⟨(sid, a), plan.roles, false, false⟩, ?_, rfl, by simp [c]⟩
    simp [kept, c]
  · rw [List.getElem?_append_right (by simpa using c), List.getElem?_append_right (by simpa using c)]
    simp only [List.length_map, List.length_range]
    have := (List.forall₂_iff_get.1 h).2 (a - plan.fresh.val) (by simp; omega) (by omega)
    obtain ⟨m, hm, e₁, e₂, -⟩ := findNonce_ok this
    rw [List.getElem?_eq_getElem (by omega : a - plan.fresh.val < l.length),
      List.getElem?_eq_getElem (by simp; omega : a - plan.fresh.val < (plan.old.val.map oldName).length)]
    refine ⟨m, ?_, e₂, e₁⟩
    simp only [kept, Option.getD_some]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1).trans hm
end Kept

/-- The call on well-formed tags, in the party's own terms. -/
theorem keep_rust (x : nunatak.party.Party) (n : Note) (hm : Marked x n) (y : nunatak.engine.Prepared) (U : Fin 256 → Tag)
    (τs : List (Tag × Tag × GF)) (hv : nunatak.engine.Plan.valid y.plan = ok true)
    (e : bytes y.tags.val = (List.ofFn fun k => tagBytes (U k)).flatten ++
      (τs.map fun τ => fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1).flatten)
    (hτ : τs.length = y.plan.attempts.val.length) (hg : y.rounding.val.length = y.plan.fresh.val)
    (hw : y.masked.val.length = y.plan.attempts.val.length) (c₁ : x.nonces.val.length ≤ 2 ^ 26)
    (c₂ : x.attempts.val.length ≤ 2 ^ 26) (c₃ : x.batches.val.length ≤ 2 ^ 20) :
    nunatak.party.Party.keep x y ⦃ r x' => match (y.plan.old.val.map oldName).mapM (findNonce n y.plan.roles) with
      | .error e => r = .Err e ∧ x' = x
      | .ok l => r = .Ok () ∧ Marked x' (kept (bytes y.sid.val) y.plan n l) ∧
        { x' with batches := x.batches, nonces := x.nonces, attempts := x.attempts } = x ∧
        (∃ tags : alloc.vec.Vec RustTag, IsTags tags.val U ∧ x'.batches.val = x.batches.val ++ [⟨y.sid, y.plan.roles, tags⟩]) ∧
        x'.nonces.val = x.nonces.val ++ (List.range y.plan.fresh.val).map
          (fun j => ⟨⟨y.sid, w32 j⟩, y.plan.roles, y.rounding.val[j]!, false, false⟩) ∧
        ∃ more : List nunatak.party.AttemptMark, x'.attempts.val = x.attempts.val ++ more ∧ more.length = τs.length ∧
          ∀ u, ∀ m ∈ more[u]?, m.batch.val = x.batches.val.length ∧ m.number = w32 u ∧ m.masked = y.masked.val[u]! ∧
            ∃ τ ∈ τs[u]?, IsDealt m.tags τ ⦄ := by
  obtain ⟨-, v₁, v₂, v₃, v₄⟩ := plan_valid hv
  have := usize_room
  have := key_tags_val
  have lP : (List.ofFn fun k => tagBytes (U k)).flatten.length = 6912 := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; simp
  have lt : 6912 ≤ y.tags.val.length := by
    have := congrArg List.length e; rw [bytes_length, List.length_append, lP] at this; omega
  unfold nunatak.party.Party.keep
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  rw [if_neg (by scalar_tac)]
  step with keep_loop0_spec y.tags U _ e _ (with_capacity_val _) as ⟨o, why, tags, o₁, o₂, ht⟩
  subst o₁ o₂
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with keep_loop1_spec x y.plan.fresh v₁ c₁ as ⟨x₁, pl, e₁, hpl⟩
  subst e₁
  have lpl : pl.val.length = y.plan.fresh.val := by simpa using congrArg List.length hpl
  step with keep_loop2_spec x₁ n hm y.plan.roles y.plan.old pl v₂ (by omega) as ⟨o, why, pl', h₂⟩
  step as ⟨i4, h4⟩
  step as ⟨a, ha⟩
  rcases g : (y.plan.old.val.map oldName).mapM (findNonce n y.plan.roles) with err | l <;> simp only [g] at h₂ ⊢
  · obtain ⟨rfl, rfl⟩ := h₂
    step with keep_loop3_skip as ⟨o, w, a', v, h⟩
    cases h
    simp
  obtain ⟨rfl, rfl, h₂⟩ := h₂
  have ll : y.plan.old.val.length = l.length := by simpa using (mapM_ok g).length_eq
  have lp' : pl'.val.length = y.plan.fresh.val + l.length := by simpa [lpl] using congrArg List.length h₂
  step with keep_loop3_spec y.tags y.plan.attempts.len a .Malformed _ τs e (by rw [lP]; scalar_tac) (by simp [hτ])
    (by simpa using v₃) _ (with_capacity_val _) as ⟨o, w, a', ds, o₁, ea, hd⟩
  subst o₁
  simp only [if_true]
  rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, ea])]
  step with keep_loop4_spec x₁ y.plan.fresh y.sid y.plan.roles y.rounding v₁ hg c₁ as ⟨x₂, q₁, q₂⟩
  have ea₂ : x₂.attempts = x₁.attempts := by rw [← q₂]
  have eb₂ : x₂.batches = x₁.batches := by rw [← q₂]
  step with keep_loop5_spec x₂.attempts y.plan.attempts y.masked pl' ds x₂.batches.len v₃ hw (hd.length_eq.trans hτ)
    (fun b hb => by have := v₄ b hb; omega) (ea₂ ▸ c₂) as ⟨v, hv'⟩
  have lb₂ : x₂.batches.val.length < Usize.max := by rw [eb₂]; omega
  have copy : alloc.slice.Slice.to_vec (core.clone.CloneArray 9#usize core.clone.CloneU32) tags.deref = ok tags := by
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec _ tags.deref fun y _ => tag_clone y)
    rw [e, vec_ext (a := r) (b := tags) ((congrArg (·.val) hr.symm).trans (deref_val tags))]
  simp only [copy, bind_tc_ok]
  step as ⟨bs, hbs⟩
  rw [ea₂, eb₂] at hv'
  rw [eb₂] at hbs
  obtain ⟨m₁, m₂, m₃⟩ := marked_iff.1 hm
  refine ⟨marked_iff.2 ⟨by simp [kept, hbs, m₁], ?_, ?_⟩, by rw [← q₂], ⟨tags, ht, hbs⟩, q₁, _, hv', by simp [hτ], fun u m hu => ?_⟩
  · simp only [kept, q₁, m₂, List.map_append, List.map_map, List.append_cancel_left_eq]
    exact List.map_congr_left fun j hj => by
      simp [nonceNote, oldName, w32_val (show j ≤ 64 by have := List.mem_range.1 hj; omega)]
  · simp only [kept, hv', m₃, List.map_append, List.map_map, List.append_cancel_left_eq]
    refine List.ext_getElem (by simp) fun u h₁' h₂' => ?_
    have hu : u < y.plan.attempts.val.length := by simpa using h₁'
    have hb := v₄ _ (List.getElem_mem hu)
    have eu : y.plan.attempts.val[u]! = y.plan.attempts.val[u] := getElem!_pos y.plan.attempts.val u hu
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Function.comp, attemptNote, zero_add,
      w32_val (show u ≤ 64 by omega), eu, hm.lengths.1, hm.lengths.2.1, ← hpl, ← h₂]
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos pl'.val _ (by omega)]
    simp
  · have hu' : u < y.plan.attempts.val.length := by simpa using (List.getElem?_eq_some_iff.1 hu).1
    simp only [List.getElem?_map, List.getElem?_range hu', Option.map_some, Option.mem_def, Option.some.injEq] at hu
    subst hu
    have ld := hd.length_eq
    refine ⟨by simp, rfl, rfl, τs[u], List.getElem?_eq_getElem (by omega), ?_⟩
    rw [getElem!_pos ds.val _ (by omega)]
    exact (List.forall₂_iff_get.1 hd).2 u (by omega) (by omega)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {N : Notes} {st : MState}
  {y : nunatak.engine.Prepared} {i : Signer} {B : BatchRec} {ns : List Protocol.NonceRec}
  {rs : List (Protocol.AttemptRec etaMac)} {l : List ℕ}
theorem Sound.old {n M} (h : Sound p n M st) {sid plan l} {t : ℕ} (ht : t < n.attempts.length) :
    (kept sid plan n l).attempts[t]! = n.attempts[t]! ∧ (kept sid plan n l).id t = n.id t ∧
      (kept sid plan n l).roles t = n.roles t := by
  obtain ⟨_, _, _, _, pl⟩ := h.placed ht
  exact kept_old ht (by rw [pl.roles.1]; nofun)
theorem IsPrepared.nonce (P : IsPrepared O K p x N st y i B ns rs) {j : ℕ} (hj : j < y.plan.fresh.val) :
    ∃ k, st.nonces[N.names.nonce (bytes y.sid.val, j)]? = some k ∧ k.spent i = false ∧ k.live i = none ∧
      HasNonce O K p ⟨⟨y.sid, w32 j⟩, y.plan.roles, y.rounding.val[j]!, false, false⟩ k i := by
  have e := w32_val (hj.le.trans (plan_valid P.plan.1).2.1)
  have := P.nonces.2.2 (w32 j)
  rw [e] at this
  exact ⟨_, this _ (List.getElem?_eq_getElem (P.nonces.1 ▸ hj))⟩
theorem IsPrepared.attempt (P : IsPrepared O K p x N st y i B ns rs) {u : ℕ} (hu : u < y.plan.attempts.val.length) :
    ∃ r, rs[u]? = some r ∧ st.attempts[N.names.attempt (bytes y.sid.val, u)]? = some r ∧ r.batch = B ∧ r.message i = none ∧
      r.nonce = N.names.nonce (((List.range y.plan.fresh.val).map (bytes y.sid.val, ·) ++
        y.plan.old.val.map oldName)[(y.plan.attempts.val[u]!).val]!) ∧
      ∀ m : nunatak.party.AttemptMark, m.number = w32 u → m.masked = y.masked.val[u]! →
        IsDealt m.tags (r.tag i) → HasAttempt O K (bytes y.sid.val) m r i := by
  have e := w32_val (hu.le.trans (plan_valid P.plan.1).2.2.2.1)
  have := P.attempts.2.2 (w32 u)
  rw [e, P.nonces.1] at this
  have g := List.getElem?_eq_getElem (P.attempts.1 ▸ hu : u < rs.length)
  obtain ⟨a, b, c, d, f⟩ := this _ g
  exact ⟨_, g, a, b, c, d, fun m m₁ m₂ m₃ => f m m₁ m₂ m₃.1 m₃.2.1 m₃.2.2⟩
theorem Sound.kept (h : Sound p (N.party p) N.names st) (P : IsPrepared O K p x N st y i B ns rs)
    (hm : Marked x (N.party p)) (roles : IsRoles y.plan.roles B.roles ∧ B.roles (roleOf i) = p)
    (g : List.Forall₂ (fun a b => findNonce (N.party p) y.plan.roles a = .ok b) (y.plan.old.val.map oldName) l) :
    Sound p (kept (bytes y.sid.val) y.plan (N.party p) l) N.names st := by
  obtain ⟨-, v₁, -, v₃, v₄⟩ := plan_valid P.plan.1
  set n := N.party p
  set n' := Refine.Nunatak.kept (bytes y.sid.val) y.plan n l with hn'
  have len : n'.attempts.length = n.attempts.length + y.plan.attempts.val.length := by simp [hn', Refine.Nunatak.kept]
  have used : n.attempts.countP (·.used) ≤ n'.attempts.countP (·.used) := by simp [hn', Refine.Nunatak.kept]
  have oldsid : ∀ t < n.attempts.length, (n.id t).1 ≠ bytes y.sid.val := fun t ht e => by
    obtain ⟨_, _, _, _, pl⟩ := h.placed ht
    obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 pl.roles.1
    exact P.plan.2.1 (List.mem_map.2 ⟨b, List.mem_of_getElem? hb, by rw [← e, Note.id, hb]; rfl⟩)
  refine ⟨h.names, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun m hm => ?_, fun t a ha => ?_, fun z hz => ?_,
    fun k r hr j u a b => ?_⟩
  · simp only [hn', Refine.Nunatak.kept, List.map_append, List.map_singleton]
    exact List.nodup_append.2 ⟨h.apart.1, List.nodup_singleton _, fun a ha b hb e =>
      P.plan.2.1 (by rw [List.mem_singleton.1 hb] at e; exact e ▸ ha)⟩
  · simp only [hn', Refine.Nunatak.kept, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨h.apart.2.1, List.nodup_range.map fun a b e => (Prod.mk.inj e).2, fun a ha b hb e => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact P.plan.2.2.1 m hm (congrArg Prod.fst e)
  · rw [len, List.range_add, List.map_append, List.map_map,
      List.map_congr_left (g := n.id) fun t ht => (h.old (List.mem_range.1 ht)).2.1,
      List.map_congr_left (f := n'.id ∘ fun u => n.attempts.length + u) (g := (bytes y.sid.val, ·))
        fun u hu => (kept_new (List.mem_range.1 hu)).2.1]
    refine List.nodup_append.2 ⟨h.apart.2.2, List.nodup_range.map fun a b e => (Prod.mk.inj e).2, fun a ha b hb e => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact oldsid t (List.mem_range.1 ht) (congrArg Prod.fst e)
  · have := P.plan.2.2.2; have := hm.lengths; omega
  · have := P.plan.2.2.2; have := hm.lengths; simp [hn', Refine.Nunatak.kept]; omega
  · have := P.plan.2.2.2; have := hm.lengths; simp [hn', Refine.Nunatak.kept]; omega
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.nonces m hm
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
      obtain ⟨k, a, b, c, d⟩ := P.nonce (List.mem_range.1 hj)
      exact ⟨k, a, i, d.roles.1, d.roles.2, fun _ => ⟨b, fun _ => c⟩⟩
  · by_cases ht : t < n.attempts.length
    · obtain ⟨-, o₂, o₃⟩ := h.old (sid := bytes y.sid.val) (plan := y.plan) (l := l) ht
      obtain ⟨m, hm, r, hr, rest⟩ := h.attempts t a ((List.getElem?_append_left ht).symm.trans ha)
      exact ⟨m, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1).trans hm, r, o₂ ▸ hr, o₃ ▸ rest⟩
    · obtain ⟨u, rfl⟩ : ∃ u, t = n.attempts.length + u := ⟨t - n.attempts.length, by omega⟩
      have hu : u < y.plan.attempts.val.length := by have := (List.getElem?_eq_some_iff.1 ha).1; omega
      obtain ⟨a₁, a₂, a₃⟩ := kept_new (sid := bytes y.sid.val) (n := n) (l := l) hu
      obtain rfl := Option.some.inj (a₁.symm.trans ha)
      obtain ⟨m, hm, m₁, m₂⟩ := kept_place (sid := bytes y.sid.val) g
        (v₄ _ (by rw [getElem!_pos y.plan.attempts.val u hu]; exact List.getElem_mem _) : (y.plan.attempts.val[u]!).val < _)
      obtain ⟨r, -, r₁, rfl, r₃, r₄, -⟩ := P.attempt hu
      exact ⟨m, hm, r, a₂ ▸ r₁, m₁ ▸ a₃, m₂ ▸ r₄, m₁ ▸ roles.1, fun _ j e => signer_unique roles.2 e ▸ r₃⟩
  · obtain ⟨a, b, c, d, e⟩ := h.session z hz
    refine ⟨a, b, c, d.trans used, fun u hu t ht => ?_⟩
    obtain ⟨e₁, e₂⟩ := e u hu t ht
    obtain ⟨o₁, o₂, o₃⟩ := h.old (sid := bytes y.sid.val) (plan := y.plan) (l := l) e₁
    exact ⟨by omega, by rw [o₁, o₂, o₃]; exact e₂⟩
  · obtain ⟨z, hz, w, hw, t, ht, e⟩ := h.live k r hr j u a b
    have := ((h.session z hz).2.2.2.2 w hw t ht).1
    exact ⟨z, hz, w, hw, t, ht, by rw [(h.old this).2.1]; exact e⟩

theorem calls_keep (h : Tracks O K p x N st) (P : IsPrepared O K p x N st y i B ns rs) :
    nunatak.party.Party.keep x y ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (do let n ← liftExcept (keep (bytes y.sid.val) y.plan (← me p)); change p fun _ => n) N st
        (fun _ _ => True) r x' fun _ => True ⦄ := by
  obtain ⟨M, S⟩ := h
  have hm : Marked x (N.party p) := M.marks.1
  obtain ⟨l₁, l₂, l₃⟩ := hm.lengths
  have := P.plan.2.2.2
  refine WP.spec_mono (keep_rust x _ hm y (B.keyTag i) (rs.map fun r => (((r.tag i).1, (r.tag i).2.1, (r.tag i).2.2) : Tag × Tag × GF)) P.plan.1
    (by rw [P.tags, dealtTags, List.flatMap_def, List.map_map]; rfl) (by simpa using P.attempts.1)
    (P.nonces.2.1.trans P.nonces.1) (P.attempts.2.1.trans P.attempts.1) (by omega) (by omega) (by omega)) ?_
  rintro ⟨r, x'⟩ hr
  have run := keep_eq (bytes y.sid.val) y.plan (N.party p)
  rcases g : (y.plan.old.val.map oldName).mapM (findNonce (N.party p) y.plan.roles) with e | l <;>
    simp only [g, WP.uncurry'_pair] at hr run ⊢
  · obtain ⟨rfl, rfl⟩ := hr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, .error e, N, st, (yields_iff _ _ _ _ _ _ _).2 (by simp [run, Except.map]), rfl,
      ⟨M, S⟩, trivial⟩
  obtain ⟨rfl, mk, rest, ⟨tags, ht, eb⟩, en, more, ea, lm, hmore⟩ := hr
  have H := P.batch.2 tags ht
  have f : x' = { x with batches := x'.batches, nonces := x'.nonces, attempts := x'.attempts } := by rw [← rest]
  have back : ∀ {j : ℕ} {b}, x.batches.val[j]? = some b → x'.batches.val[j]? = some b := fun e => by
    rw [eb, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  refine ⟨by rw [f]; exact ⟨rfl, rfl, rfl, rfl⟩, by rw [f], .ok (), N.upd p fun _ => kept (bytes y.sid.val) y.plan (N.party p) l,
    st, (yields_iff _ _ _ _ _ _ _).2 (by simp [run, Except.map, Notes.upd]), trivial, ⟨?_, ?_⟩, trivial⟩
  swap
  · simpa using S.kept P hm H.roles (mapM_ok g)
  refine ⟨by rw [f]; exact M.number, by rw [f]; exact M.pieces, by rw [f]; exact M.key,
    by rw [upd_party]; exact ⟨mk, by rw [f]; exact M.marks.2⟩, fun b hb => ?_, fun m hm' => ?_, fun t m hm' => ?_, ?_⟩
  · rcases List.mem_append.1 (eb ▸ hb) with hb | hb
    · exact M.batches b hb
    · rw [List.mem_singleton.1 hb]; exact ⟨B, P.batch.1, i, H⟩
  · rcases List.mem_append.1 (en ▸ hm') with hm' | hm'
    · exact M.nonces m hm'
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm'
      have hj := List.mem_range.1 hj
      obtain ⟨k, a, -, -, d⟩ := P.nonce hj
      exact ⟨k, by simp only [oldName, w32_val (hj.le.trans (plan_valid P.plan.1).2.1)]; exact a, i, d⟩
  · rw [upd_party]
    rw [ea] at hm'
    by_cases ht' : t < x.attempts.val.length
    · obtain ⟨b, hb, w⟩ := M.attempts t m ((List.getElem?_append_left ht').symm.trans hm')
      exact ⟨b, back hb, by rw [(S.old (l₃ ▸ ht')).2.1]; exact w⟩
    · obtain ⟨u, rfl⟩ : ∃ u, t = x.attempts.val.length + u := ⟨t - x.attempts.val.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hm'
      obtain ⟨a₁, a₂, a₃, τ, hτ, a₄⟩ := hmore u m hm'
      have hu : u < y.plan.attempts.val.length := by
        have := (List.getElem?_eq_some_iff.1 hm').1; have := P.attempts.1; simp at lm; omega
      obtain ⟨r, r₀, r₁, rfl, -, -, w⟩ := P.attempt hu
      rw [List.getElem?_map, r₀] at hτ
      cases hτ
      refine ⟨⟨y.sid, y.plan.roles, tags⟩, by simp [a₁, eb], r, by rw [← l₃, (kept_new hu).2.1]; exact r₁, P.batch.1.symm,
        fun j e => ?_⟩
      rw [← signer_unique H.roles.2 e]; exact w m a₂ a₃ a₄
  · have s := M.session
    rw [upd_party, show x'.signing = x.signing by rw [f]]
    show match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False
    rcases e₁ : x.signing with _ | s₁ <;> rcases e₂ : (N.party p).session with _ | z <;> simp only [e₁, e₂] at s ⊢
    refine ⟨s.notes, by rw [f]; exact s.key, ⟨s.batches.1, fun u hu => ?_⟩, ?_⟩
    · obtain ⟨b, hb, w⟩ := s.batches.2 u hu
      exact ⟨b, back hb, w⟩
    · refine List.forall₂_iff_get.2 ⟨s.steps.length_eq, fun a b c => ?_⟩
      refine ((List.forall₂_iff_get.1 s.steps).2 a b c).imp_right fun ⟨t, ht, w⟩ => ⟨t, ht, ?_⟩
      have := ((S.session z e₂).2.2.2.2 _ (List.get_mem _ _) t ht).1
      rw [upd_party, (S.old this).2.1, show x'.public = x.public by rw [f]]
      exact w

end Refine.Nunatak
