import Refine.Nunatak.Proof.Game.Still
import Refine.Nunatak.Proof.Game.GrowHolds
import Refine.Nunatak.Proof.Wire
/-! # The move in which a signer keeps a batch -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

theorem roleAt_pair {pair : Party → Bytes} (h : Injective pair) (ρ : Roles) (r : Role) : roleAt pair ρ (pair (ρ r)) = some r :=
  (congrArg (List.find? · (List.finRange 3)) (funext fun r' => decide_eq_decide.2 (h.eq_iff.trans ρ.injective.eq_iff))).trans
    ((by decide : ∀ r : Fin 3, (List.finRange 3).find? (fun r' => decide (r' = r)) = some r) r)
theorem signerAt_pair {pair : Party → Bytes} (h : Injective pair) (ρ : Roles) (i : Signer) :
    signerAt pair ρ (pair (ρ (roleOf i))) = some i :=
  (congrArg (List.find? · (List.finRange 2)) (funext fun i' => decide_eq_decide.2
    (h.eq_iff.trans (ρ.injective.eq_iff.trans (Fin.succ_injective _).eq_iff)))).trans
    ((by decide : ∀ r : Fin 2, (List.finRange 2).find? (fun r' => decide (r' = r)) = some r) i)
theorem filterMap_range {α : Type} {f : ℕ → Option α} {n : ℕ} (h : ∀ j < n, ∃ a, f j = some a) :
    ((List.range n).filterMap f).length = n ∧ ∀ j < n, ((List.range n).filterMap f)[j]? = f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun j hj => h j (by omega)
    obtain ⟨x, hx⟩ := h n (by omega)
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons_some hx, List.filterMap_nil]
    refine ⟨by simp [a], fun j hj => ?_⟩
    by_cases e : j < n
    · rw [List.getElem?_append_left (a.symm ▸ e), b j e]
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right a.le, a, hx]; simp
theorem mapM_words {α : Type} (f : α → List ℕ) (hf : ∀ a, (f a).length ≤ Usize.max ∧ ∀ x ∈ f a, x < 2 ^ 8) (l : List α) :
    ∃ v, l.mapM (fun a => words .U8 (f a)) = ok v ∧ v.length = l.length ∧ ∀ j : ℕ, ∀ a ∈ l[j]?, nats (v[j]!).val = f a := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨v, e, x, y⟩ := ih
    obtain ⟨w, e', z⟩ := WP.spec_imp_exists (words_spec .U8 (f a) (hf a).1 (hf a).2)
    refine ⟨w :: v, by rw [List.mapM_cons, e', e]; simp only [bind_tc_ok]; rfl, by simp [x], fun j b hb => ?_⟩
    cases j with
    | zero => obtain rfl : a = b := by simpa using hb
              simpa using z
    | succ j => simpa using y j b (by simpa using hb)
theorem vecOf_ok {α : Type} (l : List α) (h : l.length ≤ Usize.max) : ∃ v, vecOf l = ok v ∧ v.val = l :=
  ⟨.from l h, dif_pos h, by simp⟩
theorem dealtTags_length (i B rs) : (dealtTags i B rs).length = 6912 + 86 * rs.length := by
  have e (r : ARec) : (fieldBytes (r.tag i).2.2).length = 32 := length_fieldBytes _
  simp only [dealtTags, List.length_append, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    List.length_flatMap, length_tagBytes, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    List.map_const', List.sum_replicate]
  omega

variable {mac : Mac} {K : Keys} {g : State} {N : Notes} {st : MState} {x : nunatak.party.Party} {roles : Roles}
  {plan : nunatak.engine.Plan} {sid : Std.Array U8 64#usize} {i : Signer}
/-- The value that the ideal preparation hands a signer is a finished batch. -/
theorem prepared_ok (F : PairKeys K.pair) (h : Held mac K g N st (roles (roleOf i))) (hx : g.party (roles (roleOf i)) = some x)
    (e : g.names.plans[g.names.batch (bytes sid.val)]? = some (roles, plan))
    (unkept : (bytes sid.val, roles (roleOf i)) ∉ g.kept) :
    ∃ y B ns rs, prepared g.records g.names sid plan i = ok y ∧ y.sid = sid ∧ y.plan = plan ∧
      IsPrepared (g.oracles mac K) K (roles (roleOf i)) x N st y i B ns rs := by
  have room := usize_room
  have L := h.named
  have T := (h.tracks hx).2
  have new : bytes sid.val ∉ (N.party (roles (roleOf i))).batches.map (·.1) := fun y => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 y; exact unkept (e ▸ h.known.1 b hb)
  have mk : Marks x (N.party (roles (roleOf i))) := T.1.marks
  have caps : x.nonces.val.length ≤ 2 ^ 26 ∧ x.attempts.val.length ≤ 2 ^ 26 := by
    have S := T.2
    have a := (List.subperm_of_subset S.apart.2.1 (l₂ := N.names.nonces.map (·.1)) fun id hid => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hid
      obtain ⟨k, hk, -⟩ := S.nonces m hm
      exact nonce_mem S.names.2.2.2.2.1 hk).length_le
    have b := (List.subperm_of_subset S.apart.2.2 (l₂ := N.names.attempts) fun id hid => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hid
      obtain ⟨m, r, k, j, Q⟩ := S.placed (List.mem_range.1 ht)
      exact attempt_mem S.names.2.2.2.2.2 (find_iff.1 Q.find).1).length_le
    have := L.sizes; have := L.count.2; have := mk.length
    simp only [List.length_map, List.length_range, h.names.1] at a b; omega
  have mem : bytes sid.val ∈ g.names.batches := mem_of_lt (L.count.1 ▸ some_lt e)
  obtain ⟨-, l32, ρ, pl, B, b₁, b₂, b₃, b₄, b₅, b₆, -, b₈⟩ := L.batch _ mem
  obtain ⟨rfl, rfl⟩ : ρ = roles ∧ pl = plan := by simpa [e, eq_comm] using b₁
  obtain ⟨-, few, -, few', -⟩ := plan_valid b₄
  have b₀ : g.records.batches[g.names.batch (bytes sid.val)]? = some B := h.alike.batches ▸ b₂
  have hn (j) (hj : j < pl.fresh.val) : ∃ k, st.nonces[g.names.nonce (bytes sid.val, j)]? = some k ∧ k.roles = ρ := by
    obtain ⟨a, la, ea⟩ := List.getElem_of_mem (b₆ j hj)
    have ix : g.names.nonce (bytes sid.val, j) = a := by
      have m : (bytes sid.val, j) ∈ g.names.nonces.map (·.1) := List.mem_map.2 ⟨_, b₆ j hj, rfl⟩
      have u := List.getElem_idxOf (List.idxOf_lt_length_iff.2 m)
      exact (List.Nodup.getElem_inj_iff L.names.2.1 (hi := List.idxOf_lt_length_iff.2 m) (hj := by simpa using la)).1
        (by rw [u]; simp [ea])
    have := congrArg (·[a]?) L.names.2.2.2.2.1
    simp only [List.getElem?_map, List.getElem?_eq_getElem la, ea, Option.map_some] at this
    obtain ⟨k, hk, w⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨k, ix ▸ hk, w⟩
  have ha (t) (ht : t < pl.attempts.val.length) := b₈ t _ (List.getElem?_eq_getElem ht)
  obtain ⟨n₁, n₂⟩ := filterMap_range (f := fun j => st.nonces[g.names.nonce (bytes sid.val, j)]?) fun j hj => (hn j hj).imp fun _ => (·.1)
  obtain ⟨m₁, m₂⟩ := filterMap_range (f := fun j => g.records.nonces[g.names.nonce (bytes sid.val, j)]?) fun j hj => by
    obtain ⟨k, hk, -⟩ := hn j hj; exact ((forall₂_get? h.alike.nonces).2 k hk).imp fun _ => (·.1)
  obtain ⟨r₁, r₂⟩ := filterMap_range (f := fun t => st.attempts[g.names.attempt (bytes sid.val, t)]?) fun t ht =>
    (ha t ht).imp fun _ => (·.1)
  obtain ⟨s₁, s₂⟩ := filterMap_range (f := fun t => g.records.attempts[g.names.attempt (bytes sid.val, t)]?) fun t ht => by
    obtain ⟨r, hr, -⟩ := ha t ht; exact ((forall₂_get? h.alike.attempts).2 r hr).imp fun _ => (·.1)
  unfold prepared
  rw [b₀]
  dsimp only
  generalize List.filterMap (fun j => g.records.nonces[g.names.nonce (bytes sid.val, j)]?) _ = ns₀ at m₁ m₂ ⊢
  generalize List.filterMap (fun j => g.records.attempts[g.names.attempt (bytes sid.val, j)]?) _ = rs₀ at s₁ s₂ ⊢
  generalize List.filterMap (fun j => st.nonces[g.names.nonce (bytes sid.val, j)]?) _ = ns at n₁ n₂
  generalize List.filterMap (fun j => st.attempts[g.names.attempt (bytes sid.val, j)]?) _ = rs at r₁ r₂
  obtain ⟨gv, g₁, g₂, g₃⟩ := mapM_words (fun n : NRec => .ofFn fun j => (n.g j).val) (fun n => ⟨by rw [List.length_ofFn]; omega, fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact (ZMod.val_lt _).trans (by norm_num)⟩) ns₀
  obtain ⟨wv, w₁, w₂, w₃⟩ := mapM_words (fun r : ARec => .ofFn fun j => (r.maskedW1 j).val) (fun n => ⟨by rw [List.length_ofFn]; omega, fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact (ZMod.val_lt _).trans (by norm_num)⟩) rs₀
  obtain ⟨gv', g₄, g₅⟩ := vecOf_ok gv (by omega)
  obtain ⟨wv', w₄, w₅⟩ := vecOf_ok wv (by omega)
  obtain ⟨tv, t₁, t₂⟩ := WP.spec_imp_exists (vec_spec (dealtTags i B rs₀) (by rw [dealtTags_length]; omega))
  have pris := fun n => h.pristine (bytes sid.val, n) unkept
  have tags : rs₀.map (·.tag) = rs.map (·.tag) := by
    refine List.ext_getElem? fun t => ?_
    by_cases ht : t < pl.attempts.val.length
    · obtain ⟨r, hr, -⟩ := ha t ht
      obtain ⟨r₀, hr₀, z⟩ := (forall₂_get? h.alike.attempts).2 r hr
      simp only [List.getElem?_map, r₂ t ht, s₂ t ht, hr₀, Option.mem_def.1 hr, Option.map_some, z.2.2.2.2.2.2]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨⟨sid, pl, gv', wv', tv⟩, B, ns, rs, by simp only [g₁, g₄, w₁, w₄, t₁, bind_tc_ok], rfl, rfl,
    ⟨b₄, new, fun m hm z => unkept (z ▸ h.known.2 m hm), ?_, caps⟩, ⟨h.names.1 ▸ b₂, fun u hu => ⟨⟨b₃ ▸ b₅, by rw [b₃]⟩, hu, ?_, ?_⟩⟩,
    ⟨n₁, by rw [g₅]; omega, fun j k hk => ?_⟩, ⟨r₁, by rw [w₅]; omega, fun t r hr => ?_⟩, ?_⟩
  · have a : ((N.party (ρ (roleOf i))).batches.map (·.1)).length ≤ (g.names.batches.erase (bytes sid.val)).length :=
      (List.subperm_of_subset T.2.apart.1 fun b hb => by
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        refine (List.mem_erase_of_ne fun z : b'.1 = bytes sid.val => new (z ▸ hb)).2 ?_
        rw [← show _ = (N.party (ρ (roleOf i))).batches from congrArg (·.1) mk.1] at hb'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb'
        obtain ⟨B', w, -⟩ := T.1.batches y hy
        exact batch_mem L.names.2.2.2.1 (h.names.1 ▸ w)).length_le
    have b := List.length_erase_of_mem mem
    have d := List.length_pos_of_mem mem
    have := mk.length.2.2
    have := L.count.2
    simp only [List.length_map] at a; omega
  · simp only [State.oracles, oracles, b₀, Option.bind_some, signerAt_pair F.1, Option.map_some, Option.getD_some]
  · have z : ∃ B' ∈ (some B : Option BatchRec), K.pair (B.roles 0) = K.pair (B'.roles 0) := ⟨B, rfl, rfl⟩
    simp only [State.oracles, oracles, b₀, if_pos z, h.names.2, ofFn_fix 32 _ l32]
  · have lj : j.val < pl.fresh.val := n₁ ▸ some_lt hk
    rw [n₂ _ lj] at hk
    obtain ⟨k', hk', z⟩ := hn _ lj
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
    obtain ⟨k₀, hk₀, y⟩ := (forall₂_get? h.alike.nonces).2 k' hk'
    obtain ⟨u₁, u₂⟩ := (pris j.val).1 k' hk' i (by rw [z])
    refine ⟨h.names.1 ▸ hk', u₁, u₂, ⟨z ▸ b₅, by rw [z]⟩, fun J _ => ?_, ?_⟩
    · simp only [State.oracles, oracles, oldName, hk₀, Option.bind_some, y.1, roleAt_pair F.1, Option.map_some, Option.getD_some,
        y.2.1, Fin.rev_rev]
    · have := g₃ j.val k₀ ((m₂ _ lj).trans hk₀)
      rw [← y.2.2] at this
      simpa only [Rust.Below, g₅] using this
  · have lt : t.val < pl.attempts.val.length := r₁ ▸ some_lt hr
    rw [r₂ _ lt] at hr
    obtain ⟨r', hr', z₁, z₂⟩ := ha _ lt
    obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
    obtain ⟨r₀, hr₀, y₁, -, y₃, y₄, y₅, y₆, -⟩ := (forall₂_get? h.alike.attempts).2 r' hr'
    refine ⟨h.names.1 ▸ hr', z₁, (pris t.val).2 r' hr' i (by rw [z₁, b₃]), ?_, fun m e₁ e₂ e₃ e₄ e₅ => ⟨fun J _ => ?_, ?_, ?_, ?_, e₃, e₄, e₅⟩⟩
    · rw [h.names.1, n₁, z₂]; simp [lt]
    · simp only [State.oracles, oracles, e₁, hr₀, Option.bind_some, y₁, roleAt_pair F.1, Option.map_some, Option.getD_some,
        y₃, Fin.rev_rev]
    · simp only [State.oracles, oracles, e₁, hr₀, Option.bind_some, y₁, signerAt_pair F.1, Option.map_some, Option.getD_some,
        y₄, Fin.rev_rev]
    · simp only [State.oracles, oracles, e₁, hr₀, Option.bind_some, y₁, signerAt_pair F.1, Option.map_some, Option.getD_some, y₆]
      rfl
    · have := w₃ t.val r₀ ((s₂ _ lt).trans hr₀)
      rw [← y₅] at this
      simpa only [Rust.Below, e₂, w₅] using this
  · have z (l : List ARec) : dealtTags i B l = (List.ofFn fun k => tagBytes (B.keyTag i k)).flatten ++ (l.map (·.tag)).flatMap
        fun τ => fieldBytes (τ i).2.2 ++ tagBytes (τ i).1 ++ tagBytes (τ i).2.1 := by rw [List.flatMap_map]; rfl
    rw [t₂, z, z, tags]

variable {p : Party}
theorem keep_facts {sid : Bytes} {n n' : Note} (k : keep sid plan n = .ok n') : n'.session = n.session ∧
    n'.batches = n.batches ++ [(sid, plan.roles)] ∧ (∀ m ∈ n'.nonces, m ∈ n.nonces ∨ m.id.1 = sid) ∧
    ∃ more, n'.attempts = n.attempts ++ more := by
  unfold keep at k
  cases o : List.mapM (findNonce n plan.roles) (plan.old.val.map oldName) with
  | error => rw [o] at k; cases k
  | ok old =>
    rw [o] at k; cases k
    refine ⟨rfl, rfl, fun m hm => (List.mem_append.1 hm).imp id fun y => ?_, _, rfl⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 y; rfl
theorem run_forgets {α : Type} (prog : Run α) (N : Notes) : (thenForget p prog).run.run N =
    (fun r => (r.1, r.2.upd p Note.forget)) <$> prog.run.run N := by
  show (prog.run.run N >>= _) >>= _ = _
  rw [LawfulMonad.bind_assoc, ← bind_pure_comp]
  congr 1
  funext ⟨e, N'⟩
  cases e <;> rfl
theorem keep_run (sid : Bytes) (N : Notes) : (thenForget p do
      change p ({ · with working := none })
      match keep sid plan (← me p) with
      | .ok n => change p fun _ => n
      | .error e => change p (dropPlan plan); throw e : Wire.Run Unit).run.run N =
    match keep sid plan { N.party p with working := none } with
    | .ok n => pure (.ok (), N.upd p fun _ => n.forget)
    | .error e => pure (.error e, N.upd p fun n => (dropPlan plan { n with working := none }).forget) := by
  rw [run_forgets]
  show _ <$> ExceptT.run (match keep sid plan ((N.upd p ({ · with working := none })).party p) with
    | .ok n => change p fun _ => n
    | .error e => (do change p (dropPlan plan); throw e : Run Unit)) (N.upd p ({ · with working := none })) = _
  rw [upd_party]
  cases keep sid plan { N.party p with working := none } with
  | ok n =>
    refine Eq.trans (b := Prog.ret (Except.ok (), ((N.upd p ({ · with working := none })).upd p fun _ => n).upd p Note.forget)) rfl ?_
    rw [upd_upd, upd_upd]; rfl
  | error e =>
    refine Eq.trans (b := Prog.ret (Except.error e,
      ((N.upd p ({ · with working := none })).upd p (dropPlan plan)).upd p Note.forget)) rfl ?_
    rw [upd_upd, upd_upd]; rfl
theorem stays_keep [nunatak.Ext] (P : Called (g.oracles mac K) K) (F : PairKeys K.pair)
    (e : g.names.plans[g.names.batch (bytes sid.val)]? = some (roles, plan)) (unkept : (bytes sid.val, roles (roleOf i)) ∉ g.kept) :
    Stays (g.oracles mac K) K g.ground g (roles (roleOf i)) ((bytes sid.val, roles (roleOf i)) :: g.kept) (fun x => do
        let y ← prepared g.records g.names sid plan i
        let (r, x) ← nunatak.party.Party.keep { x with preparing := none } y
        let x ← (match r with | .Ok _ => ok x | .Err _ => nunatak.party.Party.drop_plan x plan)
        let x ← nunatak.party.Party.forget x
        ok (said id r, x, g.approvals (roles (roleOf i)))) (fun _ => thenForget (roles (roleOf i)) do
      change (roles (roleOf i)) ({ · with working := none })
      match keep (bytes sid.val) plan (← me (roles (roleOf i))) with
      | .ok n => change (roles (roleOf i)) fun _ => n
      | .error e => change (roles (roleOf i)) (dropPlan plan); throw e) := by
  intro x N st hx h
  have T := (h.tracks hx).2
  obtain ⟨y, B, ns, rs, ey, rfl, rfl, Q⟩ := prepared_ok F h hx e unkept
  have Q' : IsPrepared (g.oracles mac K) K (roles (roleOf i)) { x with preparing := none }
      (N.upd (roles (roleOf i)) ({ · with working := none })) st y i B ns rs :=
    ⟨by rw [upd_party]; exact Q.plan, Q.batch, Q.nonces, Q.attempts, Q.tags⟩
  obtain ⟨⟨r, x'⟩, run, -, -, o, N', s₁, Y, E, T', -⟩ :=
    WP.spec_imp_exists ((P _ ⟨0, false⟩ _ _ st (Tracks.work T none)).keep y i B ns rs Q')
  rw [yields_iff, sem_bind_ok _ _ _ (sem_me ..), sem_bind, sem_liftExcept, pure_bind, upd_party, Option.map_none] at Y
  have h₁ := h.kept_more (κ := (bytes y.sid.val, roles (roleOf i)) :: g.kept) fun _ => List.mem_cons_of_mem _
  simp only [ey, run, bind_tc_ok, keep_run]
  cases k : keep (bytes y.sid.val) y.plan { N.party (roles (roleOf i)) with working := none } with
  | ok n' =>
    simp only [k, sem_change', pure_inj] at Y
    cases Y
    cases r <;> simp only [Gives] at E
    obtain ⟨a, b, d, more, f⟩ := keep_facts k
    obtain ⟨x'', run', T''⟩ := forget_runs P T'
    rw [upd_upd, upd_upd] at T''
    refine ⟨.ok (), x'', _, Notes.upd { N with kept := _ } _ fun _ => n'.forget, by
      show (ok x' >>= fun x => nunatak.party.Party.forget x >>= _) = _
      simp only [bind_tc_ok, run']; rfl, rfl,
      h₁.after hx (Tracks.notes T'' rfl rfl rfl) rfl rfl rfl h.approvals ?_, quiet_forget (f := fun _ => n') a fun t ht => ?_⟩
    · rw [upd_party]
      refine ⟨fun z hz => ?_, fun m hm => ?_⟩
      · have := (forget_sub _).1 z hz
        rw [b] at this
        refine (List.mem_append.1 this).elim (h₁.known.1 z) fun w => ?_
        obtain rfl : z = _ := List.mem_singleton.1 w
        exact List.mem_cons_self
      · exact (d m ((forget_sub _).2.1 m hm)).elim (h₁.known.2 m) fun w => w ▸ List.mem_cons_self
    · obtain ⟨m, r, k, j, Pl⟩ := T.2.placed ht
      have z := Pl.roles.1
      simp only [Note.roles, Option.map_eq_some_iff] at z
      obtain ⟨u, hu, -⟩ := z
      have w : n'.attempts[t]! = (N.party (roles (roleOf i))).attempts[t]! := by
        simp only [f, List.getElem!_eq_getElem?_getD, List.getElem?_append_left ht]
      simp only [Note.id, w, b, List.getElem?_append_left (some_lt hu)]
  | error err =>
    simp only [k, pure_inj] at Y
    cases Y
    cases r <;> simp only [Gives] at E
    subst E
    obtain ⟨x₁, x'', run', run'', T''⟩ := drop_runs P y.plan T'
    rw [upd_upd] at T''
    exact ⟨.error _, x'', _, Notes.upd { N with kept := _ } _ fun n => (dropPlan y.plan { n with working := none }).forget, by
      show (nunatak.party.Party.drop_plan x' y.plan >>= _) = _
      simp only [run', run'', bind_tc_ok]; rfl, rfl, h₁.after hx (Tracks.notes T'' rfl rfl rfl) rfl rfl rfl h.approvals
        (by rw [upd_party]; exact h₁.known_drop y.plan), quiet_forget rfl fun _ _ => rfl⟩

end Refine.Nunatak.Code
