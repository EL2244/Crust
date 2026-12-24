import Refine.Nunatak.Proof.Party.Mid
import Refine.Nunatak.Proof.Party.Plan
import Refine.Nunatak.Proof.Party.Maker
import Common.Tools.Encoding
/-! # A failed batch, an approval and a new party -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {N N' : Notes} {st : MState} {n : Note} {M : Names}

/-- The relation is kept when the marks move together and the session stays. -/
theorem Mirrors.move (h : Mirrors O K p x N st) (l : Like x x') (e : x'.signing = x.signing) (m : Marks x' (N'.party p))
    (names : N'.names = N.names) (link : N'.link = N.link) (s : (N'.party p).session = (N.party p).session) :
    Mirrors O K p x' N' st := by
  rcases g : x.signing with _ | y
  · exact (h.base.keep l m names link (Keeps.refl st none)).mirrors (e.trans g) (s.trans (h.noSession g))
  obtain ⟨z, mid⟩ := h.mid g
  have l' : Like { x with signing := none } { x' with signing := none } := ⟨by rw [← l.fixed], l.nonces, l.attempts⟩
  have := (mid.keep (y' := y) (z' := z) l' m names link (Keeps.refl st none) (s.trans mid.note) rfl ⟨rfl, rfl, rfl⟩
    mid.session.notes.2.2.2.1 (by
      have := mid.session.steps
      refine List.forall₂_iff_get.2 ⟨this.length_eq, fun a b c => ?_⟩
      exact StepRel.keep ((List.forall₂_iff_get.1 this).2 a b c) l'.fields.2.2.2.1 (id_of_marks h.base.marks m l) names
        (Keeps.refl st none) fun _ _ => nofun)).mirrors
  rwa [← g, ← e] at this

/-- Nonces may be marked spent. -/
theorem Sound.spend (h : Sound p n M st) (g : NonceNote → NonceNote)
    (hg : ∀ m, g m = m ∨ (g m).id = m.id ∧ (g m).roles = m.roles ∧ (g m).spent = true) :
    Sound p { n with nonces := n.nonces.map g } M st := by
  have same (m) : (g m).id = m.id ∧ (g m).roles = m.roles := (hg m).elim (fun e => by rw [e]; exact ⟨rfl, rfl⟩) fun e => ⟨e.1, e.2.1⟩
  refine ⟨h.names, ⟨h.apart.1, ?_, h.apart.2.2⟩, ⟨h.counts.1, by simpa using h.counts.2.1, h.counts.2.2⟩,
    fun m' hm => ?_, fun t a ha => ?_, h.session, h.live⟩
  · have := h.apart.2.1
    simp only [List.map_map]
    rwa [show (·.id) ∘ g = (·.id) from funext fun m => (same m).1]
  · obtain ⟨m, hm₀, rfl⟩ := List.mem_map.1 hm
    obtain ⟨r, hr, i, a, b, c⟩ := h.nonces m hm₀
    rcases hg m with e | ⟨e₁, e₂, e₃⟩
    · rw [e]; exact ⟨r, hr, i, a, b, c⟩
    · exact ⟨r, e₁ ▸ hr, i, e₂ ▸ a, b, fun s => by rw [e₃] at s; cases s⟩
  · obtain ⟨m, hm, r, hr, a₁, a₂, a₃, a₄⟩ := h.attempts t a ha
    exact ⟨g m, by simp only [List.getElem?_map, Option.mem_def.1 hm]; rfl, r, hr, (same m).2 ▸ a₁, (same m).1 ▸ a₂,
      (same m).2 ▸ a₃, a₄⟩
theorem Sound.dropPlan (h : Sound p n M st) (plan : nunatak.engine.Plan) : Sound p (dropPlan plan n) M st :=
  h.spend _ fun m => by split; exacts [.inr ⟨rfl, rfl, rfl⟩, .inl rfl]
/-- The nonces of these roles are spent. -/
theorem Tracks.spendRoles (h : Tracks O K p x N st) {roles : nunatak.Roles} (e : x'.nonces.val = x.nonces.val.map fun m =>
      if m.roles = roles then { m with spent := true } else m) (rest : { x' with nonces := x.nonces } = x) :
    Tracks O K p x' (N.upd p fun n => { n with
      nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }) st ∧ Same x x' := by
  have l : Like x x' := by
    refine ⟨by rw [← rest], ?_, by rw [← rest]⟩
    rw [e, List.map_map]
    exact List.map_congr_left fun m _ => by simp only [Function.comp]; split <;> rfl
  refine ⟨⟨h.1.move l (by rw [← rest]) ⟨?_, ?_, ?_⟩ rfl rfl (by simp), ?_⟩, l.same.1⟩
  · obtain ⟨a, b, c⟩ := marked_iff.1 h.1.marks.1
    rw [upd_party]
    refine marked_iff.2 ⟨by rw [← rest] at a; exact a, ?_, by rw [← rest] at c; exact c⟩
    simp only [b, e, List.map_map]
    exact List.map_congr_left fun m _ => by by_cases c : m.roles = roles <;> simp [nonceNote, c]
  · rw [upd_party, show x'.made = x.made by rw [← rest]]; exact h.1.marks.2.1
  · rw [upd_party, show working x' = working x by rw [← rest]; rfl]; exact h.1.marks.2.2
  · rw [upd_party]
    exact h.2.spend _ fun m => by split; exacts [.inr ⟨rfl, rfl, rfl⟩, .inl rfl]
/-- The batch in work changes. -/
theorem Tracks.work (h : Tracks O K p x N st) (w : Option nunatak.party.Preparing) :
    Tracks O K p { x with preparing := w } (N.upd p ({ · with working := w.map workOf })) st := by
  obtain ⟨M, S⟩ := h
  have id' (t) : ((N.upd p ({ · with working := w.map workOf })).party p).id t = (N.party p).id t := by rw [upd_party]; rfl
  refine ⟨⟨M.number, M.pieces, M.key, by rw [upd_party]; exact ⟨M.marks.1, M.marks.2.1, rfl⟩, M.batches, M.nonces,
    by simpa only [id', upd_names, upd_link] using M.attempts, ?_⟩, ?_⟩
  · have := M.session
    revert this
    rw [upd_party]
    show _ → match x.signing, (N.party p).session with | some y, some z => _ | none, none => True | _, _ => False
    cases x.signing <;> cases (N.party p).session <;> try exact id
    exact fun s => ⟨s.notes, s.key, s.batches, by simpa only [id', upd_names, upd_link] using s.steps⟩
  · rw [upd_party]; exact ⟨S.names, S.apart, S.counts, S.nonces, S.attempts, S.session, S.live⟩
/-- The old nonces of a plan are dropped. -/
theorem Tracks.dropPlan (h : Tracks O K p x N st) {plan : nunatak.engine.Plan}
    (e : x'.nonces.val = x.nonces.val.map (dropped plan.old.val plan.roles)) (rest : { x' with nonces := x.nonces } = x) :
    Tracks O K p x' (N.upd p (dropPlan plan)) st ∧ Same x x' := by
  have l : Like x x' := by
    refine ⟨by rw [← rest], ?_, by rw [← rest]⟩
    rw [e, List.map_map]
    exact List.map_congr_left fun m _ => by simp only [Function.comp, dropped]; split <;> rfl
  refine ⟨⟨h.1.move l (by rw [← rest]) ⟨?_, ?_, ?_⟩ rfl rfl (by simp [Wire.dropPlan]), by simpa using h.2.dropPlan plan⟩,
    l.same.1⟩
  · rw [upd_party]; exact Marked.dropPlan h.1.marks.1 e (by rw [← rest]) (by rw [← rest])
  · rw [upd_party, show x'.made = x.made by rw [← rest]]; exact h.1.marks.2.1
  · rw [upd_party, show working x' = working x by rw [← rest]; rfl]; exact h.1.marks.2.2
theorem calls_drop (h : Tracks O K p x N st) (plan : nunatak.engine.Plan) :
    nunatak.party.Party.drop_plan x plan ⦃ x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (change p (dropPlan plan)) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄ := by
  refine WP.spec_mono (drop_plan_dropped x plan) fun x' ⟨a, b⟩ => ?_
  obtain ⟨t, s⟩ := h.dropPlan a b
  exact ⟨s, by rw [← b], .ok (), _, st, rfl, trivial, t, trivial⟩

theorem calls_approve (hp : x.number.val = p) (roles : nunatak.Roles) (ctx msg : Slice U8) (h : msg.val.length < 2 ^ 29) :
    nunatak.party.Party.approve x roles ctx msg ⦃ r => Gives r
    (if Valid roles ∧ roles.second.val = p ∧ ctx.val.length ≤ 255 then .ok (formatted (bytes ctx.val) (bytes msg.val)) else .error .Malformed)
    fun y z => bytes y.formatted.val = z ∧ y.roles = roles ∧ y.tr = x.public.tr ∧ y.released = false ∧ y.maker.pair = x.secret.pair ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.approve
  rw [valid_eq, bind_tc_ok]
  by_cases v : Valid roles
  swap
  · simp [v, Gives]
  simp only [v, decide_true, if_true, true_and]
  by_cases s : roles.second = x.number
  swap
  · rw [if_pos (bne_iff_ne.2 s), if_neg fun c => s (UScalar.eq_of_val_eq (c.1.trans hp.symm))]
    simp [Gives]
  simp only [s, bne_self_eq_false, Bool.false_eq_true, if_false, hp, true_and]
  step as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨v, rfl, hv⟩ := hr
    simp [Gives, hv, maker_eq]
  · simp [hr, Gives]
theorem new_loop (number : Usize) (s1 s2 : Std.Array (alloc.vec.Vec U32) 3#usize)
    (h : ∀ J < 3, J ≠ number.val → (s1.val[J]!).val.length = 1280 ∧ (s2.val[J]!).val.length = 1536) :
    nunatak.party.Party.new_loop0 ⟨0#usize, 3#usize⟩ number s1 s2 true ⦃ r => r = true ⦄ := by
  unfold nunatak.party.Party.new_loop0
  refine WP.spec_mono (all_loop _ (fun _ => True) _ _ true (by simp) ?_ ?_) fun r hr => hr.2 ⟨rfl, fun _ _ _ => trivial⟩
  · intro i it it' y _ hi en
    have hi : i.val < 3 := hi
    simp only [nunatak.party.Party.new_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, index3 _ _ hi]
    by_cases c : i = number
    · simp [c]
    · obtain ⟨a, b⟩ := h i.val hi fun e => c (UScalar.eq_of_val_eq e)
      have n1 : (s1.val[i.val]!).len = nunatak.params.NONCE_LEN := by rw [UScalar.eq_equiv, nonce_len]; simpa using a
      have n2 : (s2.val[i.val]!).len = nunatak.params.COMMIT_LEN := by rw [UScalar.eq_equiv, commit_len]; simpa using b
      simp only [c, if_false, n1, n2, if_true]; simp
  · intro it it' y en
    simp [nunatak.party.Party.new_loop0.body, en]
theorem any_above_spec (v : Slice U32) : nunatak.party.any_above v ⦃ r => r.val = 0 ↔ ∀ y ∈ v.val, y.val < q ⦄ := by
  have hq : mldsa.ring.Q.val = 8380417 := by simp [global_simps]
  unfold nunatak.party.any_above nunatak.party.any_above_loop
  refine index_loop (fun y : Span × U64 => nunatak.party.any_above_loop.body v y.1 y.2)
    (fun i h => h.val = 0 ↔ ∀ y ∈ v.val.take i, y.val < q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' h hi en hh
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nunatak.party.any_above_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = 8380417 := by rw [ha]; simp [hq]
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    step as ⟨c, hc⟩
    have ec : c.val = y.val := by rw [hc]; simp
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨f, hf⟩
    have ed : d.val = (b.val + (2 ^ 64 - c.val)) % 2 ^ 64 := by
      rw [hd, core.num.U64.wrapping_sub_val_eq]; simp only [UScalar.size]; rfl
    have ee : e.val = 0 ↔ y.val < q := by
      have := y.hBounds
      rw [he, Nat.shiftRight_eq_div_pow, ed, ec, hb, ea, show q = 8380417 from rfl]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    refine ⟨_, rfl, ?_⟩
    rw [hf, UScalar.val_or, Nat.or_eq_zero_iff, hh, ee, List.take_succ_eq_append_getElem hi, ← hy, List.forall_mem_append,
      List.forall_mem_singleton]
  · intro it it' h en hh
    simp only [nunatak.party.any_above_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hh⟩
theorem new_loop1 (s1 s2 : Std.Array (alloc.vec.Vec U32) 3#usize) (h : U64) :
    nunatak.party.Party.new_loop1 ⟨0#usize, 3#usize⟩ s1 s2 h ⦃ r =>
      r.val = 0 ↔ h.val = 0 ∧ ∀ J < 3, ∀ y ∈ (s1.val[J]!).val ++ (s2.val[J]!).val, y.val < q ⦄ := by
  unfold nunatak.party.Party.new_loop1
  refine index_loop (fun y : Span × U64 => nunatak.party.Party.new_loop1.body s1 s2 y.1 y.2)
    (fun i r => r.val = 0 ↔ h.val = 0 ∧ ∀ J < i, ∀ y ∈ (s1.val[J]!).val ++ (s2.val[J]!).val, y.val < q) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < 3 := hi
    simp only [nunatak.party.Party.new_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    rw [index3 s1 i hi, bind_tc_ok]
    step with any_above_spec as ⟨a, ha⟩
    rw [index3 s2 i hi, bind_tc_ok]
    step with any_above_spec as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    refine ⟨_, rfl, ?_⟩
    rw [hd, UScalar.val_or, Nat.or_eq_zero_iff, hr, hc, UScalar.val_or, Nat.or_eq_zero_iff, ha, hb, Nat.forall_lt_succ_right,
      deref_val, deref_val, ← List.forall_mem_append, and_assoc]
  · intro it it' r en hr
    simp only [nunatak.party.Party.new_loop1.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hr⟩
theorem Below.lt {n : ℕ} {l : List U32} {v : Fin n → ZMod q} (h : Below q l v) : ∀ y ∈ l, y.val < q := fun y hy => by
  obtain ⟨a, b⟩ := below_iff.1 h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [← getElem!_pos l j hj, b ⟨j, a ▸ hj⟩]; exact ZMod.val_lt _
theorem from_share_eq (s : nunatak.keygen.Share) : nunatak.party.Party.from_share s = (do
    let o ← nunatak.party.Party.new s.party s.keys s.s1 s.s2 s.pk s.t0
    ok (o.map fun y => { y with secret := { y.secret with salts := s.salts }, «seal» := s.seal })) := by
  have c (a : Std.Array (alloc.vec.Vec U32) 3#usize) :
      core.array.CloneArray.clone (core.clone.CloneallocvecVec core.clone.CloneU32) a = ok a := by
    obtain ⟨b, e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneallocvecVec core.clone.CloneU32) a
      fun y _ => clone_vec _ (fun _ => rfl) y)
    exact e
  unfold nunatak.party.Party.from_share
  rw [c, c]
  simp only [bind_tc_ok, clone_vec core.clone.CloneU8 fun _ => rfl, clone_vec core.clone.CloneU32 fun _ => rfl]
  congr 1; funext o
  cases o <;> simp
theorem begins [nunatak.Ext] (O : Oracles) (K : Keys) (p : Party) : Begins O K p := by
  refine ⟨fun number pair s1 s2 pk t0 N st hn hs hpk ht hA hN hM hst => ?_, from_share_eq⟩
  have lp : pk.val.length = 1952 := by simpa [PK.length_encode] using congrArg List.length hpk
  have lt : t0.val.length = 1536 := ht.length
  have rho : (Fips204.pkDecode Fips204.ml65 (bytes pk.val)).1 = .ofFn K.a.1 := by
    rw [hpk]; simp [Fips204.pkDecode, Fips204.part, PK.encode_form, PK.of]
  unfold nunatak.party.Party.new
  dsimp only
  have n1 : pk.len = nunatak.params.PK_LEN := by rw [UScalar.eq_equiv]; simp [lp, global_simps]
  have n2 : t0.len = nunatak.params.COMMIT_LEN := by rw [UScalar.eq_equiv, commit_len]; simpa using lt
  rw [if_pos (show number < 3#usize by have := p.isLt; scalar_tac)]
  simp only [n1, n2, if_true, decide_true, bind_tc_ok]
  step with new_loop number s1 s2 (fun J hJ c =>
    have := (hs ⟨J, hJ⟩ fun e => c (by rw [hn, ← e])).1; ⟨this.1.length, this.2.length⟩) as ⟨b, hb⟩
  subst hb
  step with any_above_spec as ⟨high, e₀⟩
  step with new_loop1 as ⟨high₁, e₁⟩
  step as ⟨low, e₂⟩
  have e : low = true ↔ ∀ v ∈ (s1.val[p.val]!).val ++ (s2.val[p.val]!).val, v.val < q := by
    rw [e₂, decide_eq_true_iff, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, e₁, e₀, deref_val]
    refine ⟨fun g => g.2 _ p.isLt, fun g => ⟨Below.lt ht, fun J hJ => ?_⟩⟩
    by_cases c : (⟨J, hJ⟩ : Party) = p
    · rw [← c] at g; exact g
    · exact List.forall_mem_append.2 ⟨Below.lt (hs _ c).1.1, Below.lt (hs _ c).1.2⟩
  step
  step
  step as ⟨o, ho1, ho2⟩
  simp only [deref_val, Mldsa.par, rho] at ho1 ho2
  rcases o with _ | key
  · simp at ho1 ⊢
    simp [ho1 lp]
  obtain ⟨k1, k2⟩ := ho2 key rfl
  simp only [branch_some, bind_tc_ok, Bool.true_and, ← e]
  cases low
  · simp
  simp only [if_true, WP.spec_ok]
  refine ⟨by simpa using (ho1.1 rfl).2, ?_⟩
  rintro _ ⟨⟩
  refine ⟨⟨⟨hn, hs, ⟨⟨k1, hpk ▸ k2, ?_⟩, ht⟩, by simp [marks, working, hN], by simp, by simp, by simp, by simp [hN]⟩, ?_⟩, rfl, rfl, rfl⟩
  · obtain ⟨A, hA', m⟩ := k2.2.1
    revert A
    rw [k1]
    intro A hA' m
    refine ⟨A, m, ?_⟩
    rw [hA, Mldsa.expandA_total hA']
    simp only [Mldsa.par, rho]
  · rw [hN, hM, hst]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

end Refine.Nunatak
