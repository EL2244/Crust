import Refine.Nunatak.Proof.Total.CallParts
import Refine.Nunatak.Proof.Total.StoreGrow
/-! # The calls that read a party, and those that make one -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

theorem returns_of {α : Type} {f : Result α} {P : α → Prop} (h : f ⦃ r => P r ⦄) : Returns f :=
  (spec_imp_exists h).imp fun _ e => e.1
variable (x : nunatak.party.Party)
theorem ready_spec (h : Ranges x) (roles) : nunatak.party.Party.ready x roles ⦃ r => r.val =
    (List.range x.attempts.val.length).countP fun t =>
      (noteIn x).attempts[t]!.used = false ∧ (noteIn x).spent t = false ∧ (noteIn x).roles t = some roles ⦄ := by
  unfold nunatak.party.Party.ready nunatak.party.Party.ready_loop
  refine index_loop (fun y : Span × Usize => nunatak.party.Party.ready_loop.body x.batches x.nonces x.attempts roles y.1 y.2)
    (fun i s => s.val ≤ i ∧ s.val = (List.range i).countP fun t =>
      (noteIn x).attempts[t]!.used = false ∧ (noteIn x).spent t = false ∧ (noteIn x).roles t = some roles)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi en ⟨hs, hc⟩
    have hi' : i.val < x.attempts.val.length := by simpa using hi
    have lt := h _ (List.getElem_mem hi')
    have := x.attempts.property
    simp only [nunatak.party.Party.ready_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨m, hm⟩
    step as ⟨b, hb⟩
    subst ha ha1 ha2
    have M : Marked x (noteIn x) := rfl
    have e := List.getElem?_eq_getElem hi'
    have e₁ := M.attempt e
    have e₂ := (M.mark e (hm ▸ List.getElem?_eq_getElem lt.2)).1
    have e₃ := (M.id e (hb ▸ List.getElem?_eq_getElem lt.1)).2
    simp only [roles_eq, bind_tc_ok, Std.lift]
    generalize x.attempts.val[i.val] = a at e₁ ⊢
    generalize q : ((decide (¬ a.used = true) && decide (¬ m.spent = true)) && decide (b.roles = roles)) = c
    have : (UScalar.cast_fromBool .Usize c).val ≤ 1 := by rw [UScalar.cast_fromBool_val_eq]; exact Bool.toNat_le c
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hs', hc, List.range_succ, List.countP_append, List.countP_singleton, e₁, e₂, e₃, UScalar.cast_fromBool_val_eq, ← q]
    simp only [attemptNote, Option.some.injEq, Bool.not_eq_true]
    by_cases u : b.roles = roles <;> cases a.used <;> cases m.spent <;> simp [u]
  · rintro it it' s en ⟨-, hc⟩
    simp only [nunatak.party.Party.ready_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hc⟩
theorem has_ready_spec (n) : nunatak.party.Party.has_ready x n ⦃ b =>
    b = true ↔ ∃ a ∈ x.attempts.val, a.nonce.val = n.val ∧ a.used = false ⦄ := by
  unfold nunatak.party.Party.has_ready nunatak.party.Party.has_ready_loop
  refine index_loop (fun y : Span × Bool => nunatak.party.Party.has_ready_loop.body x.attempts n y.1 y.2)
    (fun i b => b = true ↔ ∃ a ∈ x.attempts.val.take i, a.nonce.val = n.val ∧ a.used = false) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < x.attempts.val.length := by simpa using hi
    have t : x.attempts.val.take (i.val + 1) = x.attempts.val.take i.val ++ [x.attempts.val[i.val]] := List.take_succ_eq_append_getElem hi'
    simp only [nunatak.party.Party.has_ready_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    split
    · rename_i e
      step as ⟨a1, ha1⟩
      refine ⟨_, rfl, ?_⟩
      simp only [t, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, Bool.or_eq_true, hs, ← ha, ha1, e]
      simp
    · rename_i e
      have e' : ¬ (x.attempts.val[i.val]).nonce.val = n.val := fun y => e (ha ▸ UScalar.eq_of_val_eq y)
      rw [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [t, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, Bool.or_false, hs, e']
      simp
  · intro it it' s en hs
    simp only [nunatak.party.Party.has_ready_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem spares_succ (roles) {i : ℕ} (h : i < x.nonces.val.length) : spares x roles (i + 1) = spares x roles i ++
    if x.nonces.val[i].roles = roles ∧ x.nonces.val[i].spent = false ∧ x.nonces.val[i].busy = false ∧
      ¬ ∃ a ∈ x.attempts.val, a.nonce.val = i ∧ a.used = false then [x.nonces.val[i].name] else [] := by
  rw [spares, List.range_succ, List.filterMap_append, List.filterMap_cons, List.getElem?_eq_getElem h, Option.bind_some]
  split_ifs <;> rfl
theorem spares_sub (roles) {k : ℕ} (h : k ≤ x.nonces.val.length) :
    (spares x roles k).Sublist ((x.nonces.val.take k).map (·.name)) := by
  induction k with
  | zero => simp [spares]
  | succ k ih =>
    rw [spares_succ x roles h, List.take_succ_eq_append_getElem h, List.map_append]
    refine (ih (by omega)).append ?_
    split_ifs <;> simp
theorem take_more {α : Type} {l s t : List α} {n : ℕ} (e : s = l.take n) (h : ¬ s.length < n) : s = (l ++ t).take n := by
  rw [e, List.length_take] at h
  rw [e, List.take_append_of_le_length (by omega)]
theorem take_all {α : Type} {l s : List α} {n : ℕ} (e : s = l.take n) (h : s.length < n) : s = l := by
  rw [e, List.length_take] at h
  rw [e, List.take_of_length_le (by omega)]
/-- The party holds the nonce under these roles, unspent and idle. -/
def Spare (roles : nunatak.Roles) (o : nunatak.engine.OldNonce) : Prop :=
  ∃ m ∈ x.nonces.val, m.name = o ∧ m.roles = roles ∧ m.spent = false ∧ m.busy = false
theorem plan_spec (roles) (asked count : Usize) (e : count = if asked.val ≤ 64 then asked else 0#usize) :
    nunatak.party.Party.plan x roles asked ⦃ r =>
    r.roles = roles ∧ nats r.attempts.val = List.range count.val ∧ r.fresh.val + r.old.val.length = count.val ∧
      (∀ o ∈ r.old.val, Spare x roles o) ∧ r.old.val = (spares x roles x.nonces.val.length).take count.val ⦄ := by
  have := usize_room
  have := most_val
  have h : count.val ≤ 64 := by rw [e]; split <;> simp [*]
  have e' : (if asked > nunatak.engine.MOST then ok 0#usize else ok asked) = ok count := by
    rw [e]; split_ifs <;> first | rfl | scalar_tac
  unfold nunatak.party.Party.plan nunatak.party.Party.plan_loop0 nunatak.party.Party.plan_loop1
  rw [e', bind_tc_ok]
  apply spec_bind (index_loop (fun y : Span × alloc.vec.Vec nunatak.engine.OldNonce => nunatak.party.Party.plan_loop0.body
    x.number x.secret x.pk x.public x.t0 x.seal x.batches x.nonces x.attempts x.preparing x.signing x.made x.seen roles count y.1 y.2)
    (fun i s => s.val.length ≤ count.val ∧ (∀ o ∈ s.val, Spare x roles o) ∧ s.val = (spares x roles i).take count.val)
    (fun s => s.val.length ≤ count.val ∧ (∀ o ∈ s.val, Spare x roles o) ∧
      s.val = (spares x roles x.nonces.val.length).take count.val) _ _ _ (by simp) (by simp [spares]) ?_ ?_)
  · rintro old ⟨ho, fr⟩
    step as ⟨f, hf⟩
    apply spec_bind (index_loop (fun y : Span × alloc.vec.Vec Usize => nunatak.party.Party.plan_loop1.body y.1 y.2)
      (fun i s => nats s.val = List.range i) (fun s => nats s.val = List.range count.val) _ _ _ (by simp) (by simp [nats]) ?_ ?_)
    · exact fun s hs => (spec_ok _).2 ⟨rfl, hs, by scalar_tac, fr⟩
    · intro i it it' s hi en hs
      have : s.val.length = i.val := by simpa [nats] using congrArg List.length hs
      simp only [nunatak.party.Party.plan_loop1.body, en, bind_tc_ok]
      step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [hs', List.range_succ, ← hs]; simp [nats]⟩
    · intro it it' s en hs
      simp only [nunatak.party.Party.plan_loop1.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · intro i it it' s hi en hs
    have hi' : i.val < x.nonces.val.length := by simpa using hi
    simp only [nunatak.party.Party.plan_loop0.body, en, bind_tc_ok]
    step as ⟨m, hm⟩
    simp only [roles_eq, bind_tc_ok]
    have sk (n : ¬ (m.roles = roles ∧ m.spent = false ∧ m.busy = false ∧
        ¬ ∃ a ∈ x.attempts.val, a.nonce.val = i.val ∧ a.used = false)) : s.val = (spares x roles (i.val + 1)).take count.val := by
      rw [spares_succ x roles hi', ← hm, if_neg n, List.append_nil]; exact hs.2.2
    split_ifs with c c₁ c₂ c₃
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, hs.2.1, sk fun y => by simp [y.2.1] at c₂⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, hs.2.1, sk fun y => by simp [y.2.2.1] at c₃⟩
    rotate_left
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, hs.2.1, sk fun y => by simp [y.1] at c₁⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, hs.2.1, by
        rw [spares_succ x roles hi']; exact take_more hs.2.2 (by scalar_tac)⟩
    step with has_ready_spec x i as ⟨b, hb⟩
    split_ifs with c₄
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, hs.2.1, sk fun y => y.2.2.2 (hb.1 c₄)⟩
    have : s.val.length < count.val := by scalar_tac
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs']; omega, fun o ho => ?_, ?_⟩
    · rcases List.mem_append.1 (hs' ▸ ho) with ho | ho
      · exact hs.2.1 o ho
      · exact ⟨m, hm ▸ List.getElem_mem hi', (List.mem_singleton.1 ho).symm, by simpa using c₁, by simpa using c₂, by simpa using c₃⟩
    · rw [spares_succ x roles hi', ← hm, if_pos ⟨by simpa using c₁, by simpa using c₂, by simpa using c₃, fun y => c₄ (hb.2 y)⟩,
        ← take_all hs.2.2 this, hs', List.take_of_length_le (by simp; omega)]
  · intro it it' s en hs
    simp only [nunatak.party.Party.plan_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem findNonce_free (d : ((noteIn x).nonces.map (·.id)).Nodup) {roles o} (h : Spare x roles o) :
    ∃ k, findNonce (noteIn x) roles (oldName o) = .ok k := by
  obtain ⟨m, hm, rfl, rfl, a, b⟩ := h
  have mem : nonceNote m ∈ (noteIn x).nonces := List.mem_map_of_mem (f := nonceNote) hm
  unfold findNonce
  split
  · rename_i e
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    have : (nonceNote m, j) ∈ (noteIn x).nonces.zipIdx.filter (·.1.id = oldName m.name) :=
      List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hj, decide_eq_true rfl⟩
    rw [List.getLast?_eq_none_iff.1 e] at this
    cases this
  · rename_i m' k e
    obtain ⟨u, v⟩ := List.mem_filter.1 (List.mem_of_getLast? e)
    obtain rfl : m' = nonceNote m := List.inj_on_of_nodup_map d
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 u)) mem (of_decide_eq_true v)
    exact ⟨k, by simp [nonceNote, a, b]⟩
theorem mapM_all {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ r, l.mapM f = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, e⟩ := h a List.mem_cons_self
    obtain ⟨r, e'⟩ := mapM_all fun c hc => h c (List.mem_cons_of_mem a hc)
    exact ⟨b :: r, by rw [List.mapM_cons, e, e']; rfl⟩
section
variable {x} [nunatak.Ext] {Now Live} (E : EngineOk Now Live) (G : Good Live x)
include G
theorem ready_total (roles) : nunatak.party.Party.ready x roles ⦃ r => r.val = (List.range x.attempts.val.length).countP fun t =>
    (noteIn x).attempts[t]!.used = false ∧ (noteIn x).spent t = false ∧ (noteIn x).roles t = some roles ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, -⟩, -⟩ := G
  exact ready_spec x (T.1.base.ranges T.2) roles
theorem plan_total (roles) (count : Usize) : nunatak.party.Party.plan x roles count ⦃ r =>
    let n := if count.val ≤ 64 then count.val else 0
    r.roles = roles ∧ r.old.val = (spares x roles x.nonces.val.length).take n ∧ r.fresh.val = n - r.old.val.length ∧
    nats r.attempts.val = List.range n ∧
      (Valid roles → 1 ≤ count.val → count.val ≤ 64 → PlanOk r ∧ ∃ l, olds x r = .ok l) ⦄ := by
  obtain ⟨S, M, -⟩ := G
  refine spec_mono (plan_spec x roles count _ rfl) fun r ⟨a, b, c, d, o⟩ =>
    ⟨a, by split_ifs at o ⊢ <;> simpa using o, by split_ifs at c ⊢ <;> scalar_tac,
      by split_ifs at b ⊢ <;> simpa using b, fun v one cap => ?_⟩
  rw [if_pos cap] at b c
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_roles v
    refine ⟨⟨ρ, r.fresh.val, r.old.val.map fun o => (Engine.toB64 (bytes o.sid.val), Engine.toCap o.number.val),
      List.range count.val⟩, ⟨a ▸ hρ, rfl, ?_, b, ?_⟩, ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨m, hm, rfl, -⟩ := d o ho
      exact Prod.ext (Engine.b64Bytes_toB64 (by simp)).symm (Nat.mod_eq_of_lt (M.named.1 m hm).2).symm
    · have sub : (r.old.val.map oldName).Sublist (x.nonces.val.map fun m => oldName m.name) := by
        have : r.old.val.Sublist _ := (o ▸ List.take_sublist _ _ : r.old.val.Sublist _).trans (spares_sub x roles le_rfl)
        rw [List.take_length] at this
        exact (this.map oldName).trans (by rw [List.map_map]; exact .refl _)
      refine List.Nodup.of_map (fun z : Engine.Sid × Fin Engine.cap => (Engine.b64Bytes z.1, z.2.val)) ?_
      rw [List.map_map, List.map_congr_left (g := oldName) fun y hy => ?_]
      · exact sub.nodup (by have := M.named.2; rwa [show (noteIn x).nonces = x.nonces.val.map nonceNote from rfl, List.map_map] at this)
      obtain ⟨m, hm, rfl, -⟩ := d y hy
      exact Prod.ext (Engine.b64Bytes_toB64 (by simp)) (Nat.mod_eq_of_lt (M.named.1 m hm).2)
    · simp only [Engine.Plan.Ok, Engine.Plan.nonces, List.length_map, List.length_range, c, List.mem_range, ne_eq,
        List.range_eq_nil, Engine.cap]
      exact ⟨by omega, by omega, cap, by omega, fun _ => id, fun _ => id⟩
  · obtain ⟨l, e⟩ := mapM_all (f := findNonce (noteIn x) r.roles) (l := r.old.val.map oldName) fun y hy => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
      exact findNonce_free x M.named.2 (a ▸ d o ho)
    exact ⟨_, by rw [olds, e]; rfl⟩
include E in
theorem awaits_total : nunatak.party.Party.awaits_reply x ⦃ r => match x.preparing with
    | some (.Running _ s) => nunatak.engine.Signer.finished s = ok !r
    | y => r = y.isSome ⦄ := by
  obtain ⟨S, -, -, -, g⟩ := G
  unfold nunatak.party.Party.awaits_reply
  unfold Working at g
  rcases e : x.preparing with _ | _ | _ | _ | _ <;> simp only [e] at g ⊢
  any_goals exact (spec_ok _).2 rfl
  obtain ⟨-, -, sid, L, -⟩ := g
  exact E.awaits _ _ _ L
end
theorem live_attempts_length (h : Ranges x) :
    nunatak.party.Party.live_attempts x ⦃ v => v.val.length = x.attempts.val.length ⦄ := by
  unfold nunatak.party.Party.live_attempts nunatak.party.Party.live_attempts_loop
  step as ⟨z, hz⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Bool => nunatak.party.Party.live_attempts_loop.body x.nonces x.attempts y.1 y.2)
    (fun _ s => s.val.length = x.attempts.val.length) _ _ _ _ (by simp) (by simp [hz]) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < x.attempts.val.length := by simpa using hi
    have := h _ (List.getElem_mem hi')
    simp only [nunatak.party.Party.live_attempts_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨m, hm⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨_, rfl, by simp [hb, hs]⟩
  · intro it it' s en hs
    simp only [nunatak.party.Party.live_attempts_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem live_batches_length (h : Ranges x) (l : Slice Bool) (hl : l.val.length = x.attempts.val.length) :
    nunatak.party.Party.live_batches x l ⦃ v => v.val.length = x.batches.val.length ⦄ := by
  unfold nunatak.party.Party.live_batches nunatak.party.Party.live_batches_loop
  step as ⟨z, hz⟩
  refine index_loop (fun y : Span × alloc.vec.Vec Bool => nunatak.party.Party.live_batches_loop.body x.attempts l y.1 y.2)
    (fun _ s => s.val.length = x.batches.val.length) _ _ _ _ (by simp) (by simp [hz]) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < x.attempts.val.length := by simpa [hl] using hi
    have := h _ (List.getElem_mem hi')
    simp only [nunatak.party.Party.live_batches_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨_, rfl, by simp [hb, hs]⟩
  · intro it it' s en hs
    simp only [nunatak.party.Party.live_batches_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem flag_mul (c : Bool) (k : Usize) : UScalar.cast_fromBool .Usize c * k ⦃ r => r.val ≤ k.val ⦄ := by
  have e : (UScalar.cast_fromBool .Usize c).val * k.val ≤ k.val := by
    rw [UScalar.cast_fromBool_val_eq]; cases c <;> simp
  step as ⟨r, hr⟩
  omega
theorem store_returns (w : Words64) (h : Ranges x) (c₀ : x.seen.val.length ≤ 2 ^ 20) (c₁ : x.batches.val.length ≤ 2 ^ 20)
    (c₂ : x.nonces.val.length ≤ 2 ^ 27) (c₃ : x.attempts.val.length ≤ 2 ^ 27) : nunatak.party.Party.store x ⦃ _ => True ⦄ := by
  have := room64 w
  have n1 : nunatak.params.NONCE_LEN.val = 1280 := by simp [global_simps]
  have n2 : nunatak.params.COMMIT_LEN.val = 1536 := by simp [global_simps]
  have n3 : nunatak.params.PK_LEN.val = 1952 := by simp [global_simps]
  have n4 : nunatak.keygen.SEAL.val = 64 := by simp [global_simps]
  have n5 : nunatak.tags.FIELD_BYTES.val = 32 := by simp [global_simps]
  have n7 : nunatak.tags.KEY_TAGS.val = 256 := by simp [global_simps]
  have n6 : nunatak.tags.TAG_BYTES ⦃ r => r.val = 27 ⦄ := by
    have : nunatak.params.TAG_ROWS.val = 9 := by simp [global_simps]
    unfold nunatak.tags.TAG_BYTES; step; omega
  unfold nunatak.party.Party.store nunatak.party.Party.store_loop0 nunatak.party.Party.store_loop1
    nunatak.party.Party.store_loop2
  iterate 13 step
  step as ⟨a, ha⟩
  have a0 : a.val ≤ 2 ^ 27 := by scalar_tac
  step with live_attempts_length x h as ⟨la, h₁⟩
  step with live_batches_length x h la.deref (by simpa using h₁) as ⟨lb, h₂⟩
  apply spec_bind (index_loop (fun y : Span × Usize => nunatak.party.Party.store_loop0.body lb y.1 y.2)
    (fun i s => s.val ≤ 2 ^ 27 + 2 ^ 13 * i) (fun s => s.val ≤ 2 ^ 34) _ _ _ (by simp) (by simpa using a0) ?_ ?_)
  · intro b hb
    apply spec_bind (index_loop (fun y : Span × Usize => nunatak.party.Party.store_loop1.body x.nonces y.1 y.2)
      (fun i s => s.val ≤ 2 ^ 34 + 2 ^ 10 * i) (fun s => s.val ≤ 2 ^ 38) _ _ _ (by simp) (by simpa using hb) ?_ ?_)
    · intro d hd
      refine index_loop (fun y : Span × Usize => nunatak.party.Party.store_loop2.body la y.1 y.2)
        (fun i s => s.val ≤ 2 ^ 38 + 2 ^ 10 * i) _ _ _ _ (by simp) (by simpa using hd) ?_ ?_
      · intro i it it' s hi en hs
        have hi' : i.val < la.val.length := by simpa using hi
        simp only [nunatak.party.Party.store_loop2.body, en, bind_tc_ok, Std.lift]
        iterate 5 step
        step with n6
        iterate 2 step
        step with flag_mul
        step
        exact ⟨_, rfl, by scalar_tac⟩
      · intro it it' s en _
        simp [nunatak.party.Party.store_loop2.body, en]
    · intro i it it' s hi en hs
      have hi' : i.val < x.nonces.val.length := by simpa using hi
      simp only [nunatak.party.Party.store_loop1.body, en, bind_tc_ok, Std.lift]
      iterate 5 step
      step with flag_mul
      step
      exact ⟨_, rfl, by scalar_tac⟩
    · intro it it' s en hs
      simp only [nunatak.party.Party.store_loop1.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by scalar_tac⟩
  · intro i it it' s hi en hs
    have hi' : i.val < lb.val.length := by simpa using hi
    simp only [nunatak.party.Party.store_loop0.body, en, bind_tc_ok, Std.lift]
    iterate 2 step
    step with n6
    iterate 2 step
    step with flag_mul
    step
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' s en hs
    simp only [nunatak.party.Party.store_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by scalar_tac⟩
theorem any_above_returns (v : Slice U32) : nunatak.party.any_above v ⦃ _ => True ⦄ := by
  unfold nunatak.party.any_above nunatak.party.any_above_loop
  refine index_loop (fun y : Span × U64 => nunatak.party.any_above_loop.body v y.1 y.2) (fun _ _ => True) _ _ _ _ (by simp)
    trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < v.val.length := by simpa using hi
    have q : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [global_simps]
    simp only [nunatak.party.any_above_loop.body, en, bind_tc_ok, Std.lift]
    iterate 3 step
    exact ⟨_, rfl⟩
  · intro it it' s en _
    simp [nunatak.party.any_above_loop.body, en]
theorem new_returns (number pair s1 s2 pk t0) : nunatak.party.Party.new number pair s1 s2 pk t0 ⦃ _ => True ⦄ := by
  have l : ∀ b, nunatak.party.Party.new_loop0 ⟨0#usize, 3#usize⟩ number s1 s2 b ⦃ _ => True ⦄ := fun b => by
    unfold nunatak.party.Party.new_loop0
    refine index_loop (fun y : Span × Bool => nunatak.party.Party.new_loop0.body number s1 s2 y.1 y.2)
      (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro i it it' s hi en _
      have hi : i.val < 3 := hi
      simp only [nunatak.party.Party.new_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, index3 _ _ hi]
      split_ifs <;> simp only [bind_tc_ok, Std.uncurry_apply_pair, spec_ok] <;> exact ⟨_, rfl, trivial⟩
    · intro it it' s en _
      simp [nunatak.party.Party.new_loop0.body, en]
  have l₁ : ∀ b, nunatak.party.Party.new_loop1 ⟨0#usize, 3#usize⟩ s1 s2 b ⦃ _ => True ⦄ := fun b => by
    unfold nunatak.party.Party.new_loop1
    refine index_loop (fun y : Span × U64 => nunatak.party.Party.new_loop1.body s1 s2 y.1 y.2)
      (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro i it it' s hi en _
      have hi : i.val < 3 := hi
      simp only [nunatak.party.Party.new_loop1.body, en, bind_tc_ok, Std.lift]
      step
      refine spec_bind (any_above_returns _) fun _ _ => ?_
      step
      exact spec_bind (any_above_returns _) fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
    · intro it it' s en _
      simp [nunatak.party.Party.new_loop1.body, en]
  unfold nunatak.party.Party.new
  refine spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> simp) fun b _ => ?_
  refine spec_bind (l b) fun _ _ => spec_bind (any_above_returns _) fun h _ => spec_bind (l₁ h) fun _ _ => ?_
  step
  step
  step
  step as ⟨o, h1, h2⟩
  rcases o with _ | key
  · simp
  · simp only [branch_some, bind_tc_ok]; split <;> simp

end Refine.Nunatak
