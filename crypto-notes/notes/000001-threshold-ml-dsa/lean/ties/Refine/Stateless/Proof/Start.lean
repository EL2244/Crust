import Refine.Stateless.Proof.StartMake
import Refine.Stateless.Proof.StartFacts
import Refine.Stateless.Proof.LinkSeal
/-! # The start of a session -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

variable [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}

/-- What the run holds of a nonce. -/
def IsHeld (s : Listing) (L : Setting) (role : adder.Role) (h : party.NonceHeld) (ν : Index) : Prop := h.nu.val = ν.val ∧
  (s.attempts → role ≠ .Dealer → Below 8 h.g.val (L.g ν)) ∧
  ∀ j : Party, j ≠ L.me → IsNonce ⟨h.y.val[j.val]!, h.dither.val[j.val]!⟩ (L.X ν j) ∧
    Below q (h.xi.val[j.val]!).val fun i => ((L.X ν j i).val : Fq)

theorem held_loop (R : Runs O) (hk : HoldsKeys K e k) {s : Listing} (hv : s.Valid) {g w1 dealt} (role : adder.Role)
    (mu : Std.Array U8 64#usize) (hmu : bytes mu.val = (setting O K s e g w1 dealt).mu) (listed : alloc.vec.Vec U32)
    (hl : nats listed.val = s.nonces) (gs : alloc.vec.Vec (alloc.vec.Vec U8))
    (hg : gs.val = [] ∧ (s.attempts → role = .Dealer) ∨
      List.Forall₂ (fun (v : alloc.vec.Vec U8) ν => Below 8 v.val (g ν)) gs.val (setting O K s e g w1 dealt).nonces)
    (v : alloc.vec.Vec party.NonceHeld) (h0 : v.val = []) :
    party.Run.start_loop0 ⟨0#usize, listed.len⟩ k.me k.kd k.seeds k.pair k.lacks k.names k.cookie k.pieces k.pk k.public k.t0
      k.key_tags k.rules mu listed gs v ⦃ r => List.Forall₂ (IsHeld s (setting O K s e g w1 dealt) role) r.val
        (setting O K s e g w1 dealt).nonces ⦄ := by
  set L := setting O K s e g w1 dealt
  have hn : L.nonces.map Fin.val = nats listed.val := hv.nonces_val.trans hl.symm
  have ln : L.nonces.length = listed.val.length := by simpa using congrArg List.length hn
  have n64 : listed.val.length ≤ 64 := by
    rw [← nats_length, hl]; exact (List.dedup_sublist _).length_le.trans (by simpa using hv.length_le)
  have := usize_big
  unfold party.Run.start_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec party.NonceHeld) => List.Forall₂ (IsHeld s L role) r.val (L.nonces.take j))
    _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < listed.val.length := by simpa using hi
    have lr : r.val.length = i.val := by rw [hr.length_eq]; simp; omega
    simp only [party.Run.start_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, eb⟩
    refine spec_bind (Pₘ := fun x => s.attempts → role ≠ .Dealer → Below 8 x.val (g (L.nonces[i.val]'(by omega)))) ?_ fun x hx => ?_
    · rcases hg with ⟨hg, hd⟩ | hg
      · rw [if_pos (by simp [eb, hg])]
        exact (spec_ok _).2 fun a c => absurd (hd a) c
      · obtain ⟨lg, hg⟩ := List.forall₂_iff_get.1 hg
        rw [if_neg (by simp [eb, ← List.length_eq_zero_iff]; omega)]
        step as ⟨y, ey⟩
        rw [vec_clone]
        exact (spec_ok _).2 fun _ _ => ey ▸ hg i.val _ _
    step as ⟨ν, eν⟩
    have eν : ν.val = (L.nonces[i.val]'(by omega)).val := by
      have := congrArg (·[i.val]?) hn
      simp only [List.getElem?_map, nats, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (ln ▸ hi), Option.map_some,
        Option.some.injEq] at this
      rw [eν, this]
    step with hold_nonce_spec R hk mu ν x as ⟨y, y1, y2, y3⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, List.take_add_one, List.getElem?_eq_getElem (ln ▸ hi)]
    rw [hmu, eν] at y3
    exact List.rel_append hr (.cons ⟨y1 ▸ eν, y2 ▸ hx, y3⟩ .nil)
  · intro it it' r en hr
    simp only [party.Run.start_loop0.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ln])] at hr⟩

/-- A run of any role after its adder a is made, before its first reply. -/
structure Started (s : link.Session) (L : Setting) (w : ℕ) (view : Std.Array U8 64#usize) (a : adder.Adder) (r : party.Run) :
    Prop where
  holding : Holding (listing s) L r ∧ r.session = s ∧ r.view = view
  adder : Fresh a w r ∧ (r.exchanges.val ≤ 6 ∧ ∃ p, IsPlan p w ∧ adder.Plan.exchanges p = ok r.exchanges) ∧
    64 * r.words.val = (if (listing s).attempts then 1536 else 1280) * (listing s).listed.length
  xi2 : (listing s).attempts → List.Forall₂ (IsXi L) r.xi2.val (listing s).listed
  empty : r.report.val = [] ∧ r.reported_until.val = 0 ∧ r.signature = none ∧ r.round.val = 0 ∧ r.done = false
  rest : r.sent.val = [none, none, none] ∧ r.other_coins.val = [] ∧ r.dealer_coins.val = [] ∧ r.dealer_tags.val = [] ∧
    r.attempts.val = [] ∧ r.passes.val = []
  plan : if (listing s).attempts then w = 1 ∨ w = 3 else w = 0 ∨ w = 2

theorem start_core (R : Runs O) (hk : HoldsKeys K e k) (s : link.Session) (hv : (listing s).Valid) {g w1 dealt}
    (role : adder.Role) (hr : role = .Dealer ∧ (listing s).D = e ∨ role = .First ∧ (listing s).E₁ = e ∨
      role = .Second ∧ (listing s).E₂ = e) (which : Usize)
    (hw : if (listing s).attempts then which.val = 1 ∨ which.val = 3 else which.val = 0 ∨ which.val = 2)
    (mu view : Std.Array U8 64#usize) (hmu : bytes mu.val = (setting O K (listing s) e g w1 dealt).mu)
    (held : Result (alloc.vec.Vec party.NonceHeld)) (hh : held ⦃ r => List.Forall₂
      (IsHeld (listing s) (setting O K (listing s) e g w1 dealt) role) r.val (setting O K (listing s) e g w1 dealt).nonces ⦄)
    (lab lab' : Std.Array U8 10#usize) {β : Type} (fin : adder.Adder × party.Run → Result β) (post : β → Prop)
    (hf : ∀ a r, r.role = role → Started s (setting O K (listing s) e g w1 dealt) which.val view a r → fin (a, r) ⦃ post ⦄) : (do
      let b3 ← link.Kind.Insts.CoreCmpPartialEqKind.eq s.kind link.Kind.Nonces
      let per ← if b3 then ok params.NONCE_LEN else ok params.COMMIT_LEN
      let i2 ← s.items.len * per
      let words ← i2 / 64#usize
      let nonces1 ← held
      let b4 ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.Dealer
      let salt ← if b4 then ok (Array.repeat 32#usize 0#u8) else do
        let b5 ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.First
        let other ← if b5 then Array.index_usize s.roles 2#usize else Array.index_usize s.roles 1#usize
        let a1 ← Array.index_usize k.pair other
        let s1 ← Std.lift (Array.to_slice lab)
        let s2 ← Std.lift (Array.to_slice view)
        oracle.derive a1 s1 s2
      let b5 ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.First
      let dealer_salt ← if b5 then ok (Array.repeat 32#usize 0#u8) else do
        let i5 ← Array.index_usize s.roles 1#usize
        let a1 ← Array.index_usize k.seeds i5
        let s1 ← Std.lift (Array.to_slice lab')
        let s2 ← Std.lift (Array.to_slice view)
        oracle.derive a1 s1 s2
      let a3 ← adder.Adder.new which role words (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8)
        (alloc.vec.Vec.new (alloc.vec.Vec U64)) (alloc.vec.Vec.new (alloc.vec.Vec U64)) (alloc.vec.Vec.new (alloc.vec.Vec U64))
      let p ← adder.plan_of which
      let i5 ← adder.Plan.exchanges p
      party.Run.make_adder ⟨s, role, k.me, s.roles, mu, view, 0#usize, i5, words, a3, Array.make 3#usize [none, none, none], false,
        nonces1, alloc.vec.Vec.new _, Array.repeat 64#usize 0#u8, salt, dealer_salt,
        (Array.repeat 4#usize 0#u64, Array.repeat 4#usize 0#u64), alloc.vec.Vec.new _, Array.repeat 64#usize 0#u8,
        (Array.repeat 4#usize 0#u64, Array.repeat 4#usize 0#u64), alloc.vec.Vec.new _, Array.repeat 32#usize 0#u8,
        alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, none⟩ k which >>= fin)
      ⦃ post ⦄ := by
  obtain ⟨li, l64, -⟩ := items_at hv
  obtain ⟨-, v1, v2, -⟩ := id hv
  have r1 : (s.roles.val[1]).val < 4 := by rw [bang]; exact v1
  have r2 : (s.roles.val[2]).val < 4 := by rw [bang]; exact v2
  have := usize_big
  have derive (a : Std.Array U8 32#usize) (l : Std.Array U8 10#usize) : oracle.derive a l.to_slice view.to_slice ⦃ _ => True ⦄ :=
    R.derive _ _ _ (by simp [Brief]) (by simp [Brief])
  simp only [kind_eq, role_eq, bind_tc_ok, Std.lift]
  refine spec_bind (Pₘ := fun per => per.val = if (listing s).attempts then 1536 else 1280) ?_ fun per ep => ?_
  · cases hc : s.kind <;> simp [listing, hc, nonce_len, commit_len]
  have : per.val ≤ 1536 := by split at ep <;> omega
  have : s.items.val.length * per.val ≤ 64 * 1536 := Nat.mul_le_mul l64 this
  step as ⟨i2, e2⟩
  step as ⟨words, ew⟩
  have ew : 64 * words.val = (if (listing s).attempts then 1536 else 1280) * (listing s).listed.length := by
    rw [vec_len_val, li, ep] at e2
    split at e2 <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> omega
  refine spec_bind hh fun nonces hn => ?_
  refine spec_bind (Pₘ := fun _ => True) ?_ fun salt _ => ?_
  · split
    · exact (spec_ok _).2 trivial
    · refine spec_bind (Pₘ := fun o => o.val < 4) ?_ fun o ho => ?_
      · split <;> (step as ⟨o, eo⟩; rw [eo]; assumption)
      step as ⟨a, _⟩
      exact derive _ _
  refine spec_bind (Pₘ := fun _ => True) ?_ fun salt' _ => ?_
  · split
    · exact (spec_ok _).2 trivial
    · step as ⟨o, eo⟩
      have : o.val < 4 := by rw [eo]; assumption
      step as ⟨a, _⟩
      exact derive _ _
  refine spec_bind (adder_new_spec R _ _ _ _ _ _ _ _ (by split at ew <;> omega)) fun a3 _ => ?_
  step as ⟨p, hp⟩
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (exchanges_spec p hp)
  rw [ex, bind_tc_ok]
  refine spec_bind (make_adder_spec R hk (s := listing s) (g := g) (w1 := w1) (dealt := dealt) ?_ which hw ?_) ?_
  · exact ⟨⟨rfl, hv, rfl, hk.me.1, hmu⟩, hr, hn⟩
  · exact ew
  rintro ⟨a, r⟩ ⟨er, ha, hxi⟩
  rw [er]
  exact hf _ _ rfl ⟨⟨⟨⟨rfl, hv, rfl, hk.me.1, hmu⟩, hr, hn⟩, rfl, rfl⟩, ⟨ha, ⟨hx, p, hp, ex⟩, ew⟩, hxi, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hw⟩

/-- A reply with no message. -/
theorem silent_spec (r : party.Run) (k : keys.Keys) (out : Std.Array (alloc.vec.Vec U8) 3#usize) :
    party.Run.encrypt_reply r k out (Array.repeat 3#usize false) ⦃ y r' => r' = { r with sent := r'.sent } ∧
      r'.sent.val = [none, none, none] ∧ y.out.val = [none, none, none] ∧ y.report.val = [] ∧ y.signature = none ∧ y.done = false ⦄ := by
  unfold party.Run.encrypt_reply party.Run.encrypt_reply_loop link.Reply.Insts.CoreDefaultDefault.default
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rw [bind_tc_ok]
  refine spec_bind (index_loop _ (fun _ (y : Std.Array (Option (alloc.vec.Vec U8)) 3#usize × link.Reply) =>
    y.1.val = [none, none, none] ∧ y.2.out.val = [none, none, none] ∧ y.2.report.val = [] ∧ y.2.signature = none ∧ y.2.done = false)
    (fun y => y.1.val = [none, none, none] ∧ y.2.out.val = [none, none, none] ∧ y.2.report.val = [] ∧ y.2.signature = none ∧
      y.2.done = false) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro l it it' ⟨a, y⟩ hl en h
    simp only [party.Run.encrypt_reply_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, eb⟩
    rw [if_neg (by rw [eb]; simp only [Array.repeat_val, List.getElem_replicate]; simp)]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨a, y⟩ en h
    simp only [party.Run.encrypt_reply_loop.body, vec_wipe, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨a, y⟩ h
  exact (spec_ok _).2 ⟨rfl, h⟩

theorem plan_which (s : link.Session) (hv : (listing s).Valid) : link.Session.adder_plan s ⦃ o => ∃ w, o = some w ∧
    if (listing s).attempts then w.val = 1 ∨ w.val = 3 else w.val = 0 ∨ w.val = 2 ⦄ := by
  have hp : s.plan.val ≤ 1 := hv.2.2.2.2.2.2.1
  refine spec_mono (adder_plan_spec s) fun o eo => ?_
  unfold adder.COMMIT_SERIAL adder.NONCE_SERIAL adder.COMMIT_GROUPS adder.NONCE_PAIRS at eo
  by_cases c : s.plan.val = 0
  · exact ⟨_, by rw [eo, if_pos c], by split <;> simp⟩
  · exact ⟨_, by rw [eo, if_neg c, if_pos (by omega)], by split <;> simp⟩

theorem invalid_spec (s : link.Session) (l : Slice link.Given) (h : ¬ (listing s).Valid) :
    party.Run.start k s l = ok (.Err .Order) := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (valid_spec s)
  unfold party.Run.start
  rw [eb, bind_tc_ok, if_neg (mt hb.1 h)]
theorem outside_spec (hk : HoldsKeys K e k) (s : link.Session) (l : Slice link.Given)
    (h : e.val ≠ (listing s).D ∧ e.val ≠ (listing s).E₁ ∧ e.val ≠ (listing s).E₂) : party.Run.start k s l = ok (.Err .Order) := by
  obtain ⟨b, eb, -⟩ := spec_imp_exists (valid_spec s)
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (role_of_spec s k.me)
  rw [hk.me.1, if_neg h.1.symm, if_neg h.2.1.symm, if_neg h.2.2.symm] at ho
  unfold party.Run.start
  rw [eb, bind_tc_ok, eo, ho]
  cases b <;> simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

omit [nunatak_stateless.Ext] in
theorem read_at {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Std.Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Std.Array.index_usize_spec a i (by simpa using h))
  rw [e, hy, bang _ _ (by simpa using h)]
omit [nunatak_stateless.Ext] in
theorem paired_eq (hk : HoldsKeys K e k) (s : link.Session) (hv : (listing s).Valid) : party.paired k s =
    ok (decide (∀ l ∈ [(listing s).D, (listing s).E₁, (listing s).E₂], K.M.lacks e l = false)) := by
  obtain ⟨v0, v1, v2, -⟩ := id hv
  have at' (i : Usize) (h : i.val < 4) : Std.Array.index_usize k.lacks i = ok (K.M.lacks e i.val) := by
    rw [read_at _ _ (by simpa using h)]; exact congrArg ok (hk.marks ⟨i.val, h⟩).1
  unfold party.paired
  simp only [read_at s.roles 0#usize (by simp), read_at s.roles 1#usize (by simp), read_at s.roles 2#usize (by simp), bind_tc_ok]
  rw [at' s.roles.val[(0#usize).val]! v0, at' s.roles.val[(1#usize).val]! v1, at' s.roles.val[(2#usize).val]! v2]
  change _ = ok (decide (∀ l ∈ [(s.roles.val[0]!).val, (s.roles.val[1]!).val, (s.roles.val[2]!).val], K.M.lacks e l = false))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, bind_tc_ok]
  change (if K.M.lacks e (s.roles.val[0]!).val = true then _ else if K.M.lacks e (s.roles.val[1]!).val = true then _ else
    ok (decide (¬ K.M.lacks e (s.roles.val[2]!).val = true))) = _
  cases K.M.lacks e (s.roles.val[0]!).val <;> cases K.M.lacks e (s.roles.val[1]!).val <;>
    cases K.M.lacks e (s.roles.val[2]!).val <;> simp
omit [nunatak_stateless.Ext] in
theorem tagged_eq (hk : HoldsKeys K e k) (s : link.Session) (hv : (listing s).Valid) (role : adder.Role)
    (hr : role = .Dealer ∧ (listing s).D = e ∨ role = .First ∧ (listing s).E₁ = e ∨ role = .Second ∧ (listing s).E₂ = e) :
    party.tagged k s role = ok (decide ((listing s).attempts → e.val ≠ (listing s).D →
      K.M.holds e (if e.val = (listing s).E₁ then (listing s).E₂ else (listing s).E₁) (listing s).D)) := by
  obtain ⟨v0, v1, v2, d1, d2, d3, -⟩ := id hv
  have set (w : Usize) (hw : w.val < 4) (n : w.val ≠ e.val) (n' : (listing s).D ≠ w.val) (n'' : (listing s).D ≠ e.val) :
      (do let a ← Std.Array.index_usize k.key_tags w
          let v ← Std.Array.index_usize a s.roles.val[0]!
          let b3 ← alloc.vec.Vec.is_empty Global v
          ok (decide (¬ b3 = true)) : Result Bool) = ok (K.M.holds e w.val (listing s).D) := by
    have t := (hk.others ⟨w.val, hw⟩ fun h => n (congrArg Fin.val h)).2.2.2 ⟨(listing s).D, v0⟩
      (fun h => n'' (congrArg Fin.val h)) fun h => n' (Fin.mk.inj h)
    rw [read_at _ _ (by simpa using hw), bind_tc_ok, read_at _ _ (show (s.roles.val[0]!).val < (4#usize).val from v0), bind_tc_ok,
      alloc.vec.Vec.is_empty, bind_tc_ok]
    change ok (decide (¬ ((k.key_tags.val[w.val]!).val[(listing s).D]!).val.isEmpty = true)) = _
    dsimp only at t
    split at t
    · rename_i c
      rw [c, decide_eq_true]
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, t.1]; omega
    · rename_i c
      rw [t, Bool.eq_false_iff.2 c]; rfl
  unfold party.tagged
  rw [role_eq, role_eq, ne_of_eq _ (kind_eq _ _)]
  simp only [read_at s.roles 0#usize (by simp), read_at s.roles 1#usize (by simp), read_at s.roles 2#usize (by simp), bind_tc_ok]
  cases hc : s.kind
  · rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [listing, hc]
  have ha : (listing s).attempts = true := by simp [listing, hc]
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [h]
  · simp only [decide_true, if_true, bind_tc_ok, Bool.not_true, Bool.false_eq_true, if_false, reduceCtorEq, decide_false]
    refine (set _ v2 (by change (listing s).E₂ ≠ _; omega) d2 (by omega)).trans ?_
    change ok (K.M.holds e (listing s).E₂ _) = _
    simp [ha, h, show e.val ≠ (listing s).D by omega]
  · simp only [decide_true, if_true, bind_tc_ok, Bool.not_true, Bool.false_eq_true, if_false, reduceCtorEq, decide_false]
    refine (set _ v1 (by change (listing s).E₁ ≠ _; omega) d1 (by omega)).trans ?_
    change ok (K.M.holds e (listing s).E₁ _) = _
    simp [ha, show e.val ≠ (listing s).D by omega, show e.val ≠ (listing s).E₁ by omega]
omit [nunatak_stateless.Ext] in
theorem role_of_eq (hk : HoldsKeys K e k) (s : link.Session)
    (h : ¬ (e.val ≠ (listing s).D ∧ e.val ≠ (listing s).E₁ ∧ e.val ≠ (listing s).E₂)) :
    ∃ role, (role = .Dealer ∧ (listing s).D = e ∨ role = .First ∧ (listing s).E₁ = e ∨
      role = .Second ∧ (listing s).E₂ = e) ∧ link.Session.role_of s k.me = ok (some role) := by
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (role_of_spec s k.me)
  rw [hk.me.1] at ho
  split_ifs at ho with c0 c1 c2
  exacts [⟨_, .inl ⟨rfl, c0⟩, by rw [eo, ho]⟩, ⟨_, .inr (.inl ⟨rfl, c1⟩), by rw [eo, ho]⟩,
    ⟨_, .inr (.inr ⟨rfl, c2⟩), by rw [eo, ho]⟩, by omega]
theorem lacking_spec (hk : HoldsKeys K e k) (s : link.Session) (l : Slice link.Given) (hv : (listing s).Valid)
    (he : e.val = (listing s).D ∨ e.val = (listing s).E₁ ∨ e.val = (listing s).E₂) (hf : ¬ K.Fits (listing s) e) :
    party.Run.start k s l = ok (.Err .Key) := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (valid_spec s)
  obtain ⟨role, hr, er⟩ := role_of_eq hk s (by omega)
  obtain ⟨_, ew, w, rfl, -⟩ := spec_imp_exists (plan_which s hv)
  unfold party.Run.start
  simp only [eb, hb.2 hv, er, ew, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_true,
    paired_eq hk s hv, tagged_eq hk s hv role hr, decide_eq_true_eq]
  split
  · rw [if_neg fun h => hf ⟨‹_›, h⟩]
  · rfl

/-- The end of Run::start: the dealer deals round 0, and the first reply is encrypted. -/
def startTail (k : keys.Keys) (role : adder.Role) (view : Std.Array U8 64#usize) (a : adder.Adder) (r : party.Run) :
    Result (core.result.Result (party.Run × link.Reply) Abort) := do
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq role adder.Role.Dealer
  let (a13, out, due1) ← if b then do
      let a14 ← adder.Adder.deal_round a view
      let (v, a15) ← adder.Adder.dealt a14
      let v1 ← party.plane_bytes v 0#usize
      massert (2#usize < 3#usize)
      let (v2, back) ← Array.index_mut_usize (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8,
        alloc.vec.Vec.new U8]) 2#usize
      let out ← Array.update (back v2) 2#usize v1
      let a16 ← Array.update (Array.repeat 3#usize false) 2#usize true
      ok (a15, out, a16)
    else ok (a, (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8] :
      Std.Array (alloc.vec.Vec U8) 3#usize), Array.repeat 3#usize false)
  let (reply, run1) ← party.Run.encrypt_reply { r with adder := a13 } k out due1
  ok (.Ok (run1, reply))

/-- Run::start for any role: it refuses, or it reaches its end with a run that has started. -/
theorem start_cases (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (s : link.Session) (l : Slice link.Given)
    (l' : List Offered) (w1 dealt) (hl : List.Forall₂ IsOffered l.val l') (post : _ → Prop)
    (h0 : ¬ (listing s).Valid ∨ (e.val ≠ (listing s).D ∧ e.val ≠ (listing s).E₁ ∧ e.val ≠ (listing s).E₂) → post (.Err .Order))
    (hK : (listing s).Valid → ¬ K.Fits (listing s) e → post (.Err .Key))
    (h1 : ∀ x, e.val = (listing s).E₁ ∨ e.val = (listing s).E₂ → starts K (listing s) e l' = .error x → post (.Err x))
    (h2 : ∀ g w view a r, K.Fits (listing s) e → (r.role ≠ .Dealer → starts K (listing s) e l' = .ok g) →
      Started s (setting O K (listing s) e g w1 dealt) w view a r → startTail k r.role view a r ⦃ post ⦄) :
    party.Run.start k s l ⦃ post ⦄ := by
  by_cases out : e.val ≠ (listing s).D ∧ e.val ≠ (listing s).E₁ ∧ e.val ≠ (listing s).E₂
  · rw [outside_spec hk s l out]; exact (spec_ok _).2 (h0 (.inr out))
  by_cases bad : (listing s).Valid ∧ ¬ K.Fits (listing s) e
  · rw [lacking_spec hk s l bad.1 (by omega) bad.2]; exact (spec_ok _).2 (hK bad.1 bad.2)
  unfold party.Run.start
  step as ⟨b, eb⟩
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (h0 (.inl fun h => c (eb.2 h)))
  have hv : (listing s).Valid := eb.1 ‹_›
  have hf : K.Fits (listing s) e := not_not.1 fun h => bad ⟨hv, h⟩
  obtain ⟨role, hr, er⟩ := role_of_eq hk s out
  obtain ⟨_, ew, w, rfl, hw⟩ := spec_imp_exists (plan_which s hv)
  simp only [er, ew, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, keys.Keys.tr,
    paired_eq hk s hv, tagged_eq hk s hv role hr, decide_eq_true_eq]
  rw [if_pos hf.1, if_pos hf.2]
  step with Sign.mu_key hk.key.1 as ⟨mu, hmu⟩
  rw [deref_val] at hmu
  refine spec_bind (first_view_spec R s k.kd mu (by have := (items_at hv).2.1; omega)) fun view _ => ?_
  step as ⟨listed, el⟩
  rw [kind_eq, bind_tc_ok]
  split
  · rename_i c
    have ha : (listing s).attempts = true := by simp [listing, of_decide_eq_true c]
    rw [role_ne, bind_tc_ok]
    split
    · rename_i nd
      have nd : role ≠ .Dealer := by simpa using nd
      have he : e.val = (listing s).E₁ ∨ e.val = (listing s).E₂ := by
        rcases hr with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
        exacts [absurd h nd, .inl h.symm, .inr h.symm]
      have es : starts K (listing s) e l' = (K.Z.needed (bytes mu.val) (listing s) e l').map fun _ (ν : Index) =>
          (Seals.rounding l' ν).getD 0 := by rw [starts, if_neg (not_not.2 hv), if_neg (not_not.2 hf), if_pos ha, hmu]; rfl
      refine spec_bind (needed_spec R hm hk s mu l hl hv he) fun r2 g2 => ?_
      cases hn : K.Z.needed (bytes mu.val) (listing s) e l' with
      | error x =>
        cases r2 <;> simp only [hn, Gives] at g2
        subst g2
        simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using
          h1 _ he (by rw [es, hn]; rfl)
      | ok gl =>
        cases r2 <;> simp only [hn, Gives] at g2
        rename_i gs
        simp only [bind_tc_ok]
        refine start_core R hk s hv (g := fun ν => (Seals.rounding l' ν).getD 0) (w1 := w1) (dealt := dealt) role hr w hw mu view
          hmu _ (held_loop R hk hv role mu hmu listed el gs (.inr ?_) (.with_capacity _ listed.len) rfl) _ _ _ _
          fun a r e1 h => ?_
        · rw [← hv.nonces_val, List.forall₂_map_right_iff] at g2
          exact g2.imp fun v ν ⟨γ, e1, e2⟩ => by simpa only [e1, Option.getD_some] using e2
        · exact e1 ▸ h2 _ _ view a r hf (fun _ => by rw [es, hn]; rfl) h
    · rename_i nd
      have nd : role = .Dealer := by simpa using nd
      refine start_core R hk s hv (g := 0) (w1 := w1) (dealt := dealt) role hr w hw mu view hmu _
        (held_loop R hk hv role mu hmu listed el (.with_capacity _ listed.len) (.inl ⟨rfl, fun _ => nd⟩)
          (.with_capacity _ listed.len) rfl) _ _ _ _ fun a r e1 h => ?_
      exact e1 ▸ h2 _ _ view a r hf (fun c => absurd (e1.trans nd) c) h
  · rename_i c
    have ha : ¬ (listing s).attempts = true := by unfold listing; cases hc : s.kind <;> simp_all
    refine start_core R hk s hv (g := 0) (w1 := w1) (dealt := dealt) role hr w hw mu view hmu _
      (held_loop R hk hv role mu hmu listed el (.with_capacity _ listed.len) (.inl ⟨rfl, fun a => absurd a ha⟩)
        (.with_capacity _ listed.len) rfl) _ _ _ _ fun a r e1 h => ?_
    exact e1 ▸ h2 _ _ view a r hf (fun _ => by rw [starts, if_neg (not_not.2 hv), if_neg (not_not.2 hf), if_neg ha]) h

theorem start_spec (R : Runs O) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) (s : link.Session) (l : Slice link.Given)
    (l' : List Offered) (w1 dealt) (he : e.val = (listing s).E₁ ∨ e.val = (listing s).E₂) (hl : List.Forall₂ IsOffered l.val l') :
    party.Run.start k s l ⦃ r => Gives r (starts K (listing s) e l') fun y g =>
      Begun (listing s) (setting O K (listing s) e g w1 dealt) y.1 ∧ y.1.session = s ∧ y.1.report.val = [] ∧
      y.1.reported_until.val = 0 ∧ y.1.signature = none ∧ y.1.round.val = 0 ∧ y.1.done = false ∧
      y.2.out.val = [none, none, none] ∧ y.2.report.val = [] ∧ y.2.signature = none ∧ y.2.done = false ⦄ := by
  refine start_cases R hm hk s l l' w1 dealt hl _ (fun h => ?_) (fun v f => by rw [starts, if_neg (not_not.2 v), if_pos f]; rfl)
    (fun x _ h => by rw [h]; rfl) fun g w view a r _ hg h => ?_
  · rw [starts, if_pos (h.resolve_right (by omega))]; rfl
  obtain ⟨⟨h1, h2, -⟩, -, h3, h4, -⟩ := h
  obtain ⟨-, -, -, v3, v4, -⟩ := h1.session.2.1
  have hr : r.role = .First ∧ (listing s).E₁ = e ∨ r.role = .Second ∧ (listing s).E₂ = e :=
    h1.role.resolve_left fun h => by have : (listing s).D = e.val := h.2; omega
  have nd : r.role ≠ .Dealer := by rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  simp only [startTail, role_eq, nd, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, Std.uncurry_apply_pair]
  step with silent_spec as ⟨y, r', er', _, y1, y2, y3, y4⟩
  rw [er', hg nd]
  exact ⟨⟨h1.session, hr, h1.nonces.imp fun _ _ h => ⟨h.1, fun a => h.2.1 a nd, h.2.2⟩, h3⟩, h2, h4.1, h4.2.1, h4.2.2.1,
    h4.2.2.2.1, h4.2.2.2.2, y1, y2, y3, y4⟩

omit [nunatak_stateless.Ext] in
/-- The field roundings of Steps. -/
theorem roundings_field (s : Listing) (L : Setting) (r : party.Run) (h : Slice U32) (g : Item → Vec 5 (ZMod 8)) (hb : Begun s L r)
    (h0 : r.report.val = []) (hh : nats h.val = (s.listed.flatMap fun i => .ofFn fun j => (g i j).val)) :
    party.Run.record_roundings r h ⦃ r' => r' = { r with report := r'.report } ∧
      List.Forall₂ IsTold r'.report.val (s.listed.map fun i => .rounding i.1 (g i)) ⦄ := by
  obtain ⟨rfl, hv, -⟩ := hb.session
  exact roundings_spec r h g hv h0 hh

end Refine.Stateless
