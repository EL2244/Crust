import Refine.GraupelReshare.Proof.NewRun
/-! # The first message of a run -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Greet
open RunProof Decode NewRun
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
/-- The capsule to participant k, and its secret. -/
def sealed (q : Request C.L) (me : Number) (fresh : Seed) (tid : Digest) (k : Number) : Capsule × Key :=
  C.M.encaps (C.ek (q.seat k)) (C.F.prf (C.coin c g me) (.capsule me fresh k tid))
theorem run_sends (q : Request C.L) (me : Number) (fresh s : Seed) (tid : Digest) : ∀ (n : ℕ) (ι : Fin n → Number)
    (p : Fin n → Prop) (sent : ℕ → Number → Option (Capsule × Key)),
    C.run c { g with sent := sent } (whenever p fun i => Reshare.keys (.send r me fresh (ι i) tid (q.seat (ι i)))) s =
      (fun i => if p i then some (sealed C c g q me fresh tid (ι i)).1 else none,
        { g with sent := fun r' k => if r' = r ∧ ∃ i, p i ∧ ι i = k then some (sealed C c g q me fresh tid k) else sent r' k })
  | 0, ι, p, sent => by
    simp only [whenever, each, run_pure]
    refine Prod.ext (funext (·.elim0)) ?_
    simp
  | n + 1, ι, p, sent => by
    have ih := run_sends q me fresh s tid n (fun i => ι i.succ) (fun i => p i.succ)
    unfold whenever at ih ⊢
    rw [Common.each_succ, run_bind, run_bind]
    by_cases h : p 0
    · have e : C.run c { g with sent := sent } (some <$> Reshare.keys (.send r me fresh (ι 0) tid (q.seat (ι 0)))) s =
          (some (sealed C c g q me fresh tid (ι 0)).1,
            { g with sent := put sent r (ι 0) (some (sealed C c g q me fresh tid (ι 0))) }) := by
        rw [run_map, run_keys]; rfl
      rw [if_pos h, e]
      dsimp only
      rw [ih, run_pure]
      refine Prod.ext (funext (Fin.cases (by simp [h]) fun _ => rfl)) ?_
      dsimp only
      congr 1
      funext r' k
      by_cases h1 : r' = r
      · subst h1
        by_cases h2 : ι 0 = k
        · subst h2; simp [put, Fin.exists_fin_succ, h]
        · simp [put, Fin.exists_fin_succ, h2, Ne.symm h2]
      · simp [put, h1]
    · simp only [if_neg h, run_pure]
      rw [ih]
      refine Prod.ext (funext (Fin.cases (by simp [h]) fun _ => rfl)) ?_
      simp [Fin.exists_fin_succ, h]
/-- The key store after round 1. -/
def after (q : Request C.L) (me : Number) (fresh : Seed) (tid : Digest) : Reshare.Ring C.M.kem :=
  { g with sent := fun r' k => if r' = r ∧ q.Keyed me k then some (sealed C c g q me fresh tid k) else g.sent r' k }
theorem run_greet (q : Request C.L) (me : Number) (s : Seed) : let tid := C.F.hash (.inr (q.task c.names))
    let nonce := C.F.prf (C.coin c g me) (.draw me s .nonce tid)
    C.run c g (greet c r q me) s = ((.greeting nonce fun k => if q.Keyed me k then some (sealed C c g q me s tid k).1 else none,
      c.put r (.greeted ⟨q, me, s⟩ tid nonce)), after C c g r q me s tid) := by
  intro tid nonce
  have := run_sends C c g r q me s s tid 256 id (q.Keyed me) g.sent
  simp only [id, exists_eq_right] at this
  unfold greet
  rw [run_bind, run_seed]; dsimp only
  rw [run_bind, run_digest]; dsimp only
  rw [run_bind, run_keys, run_bind, run_pure]
  show ((Reply.greeting nonce (C.run c g _ s).1, _), (C.run c g _ s).2) = _
  rw [this]; rfl

variable (x : graupel_reshare.Run) (o : Role C.L)
theorem key_of_seats {y : graupel_reshare.Committee} {a : C.L.Place} (h : Seats C.ek y a) {j : Party} (hj : j.val < C.L.n a) :
    ∃ hl : j.val < y.keys.val.length, Are y.keys.val[j.val].val (C.ek (a, j)) := by
  have hl : y.keys.val.length = C.L.n a := (seats_keys C h).1
  refine ⟨by omega, ?_⟩
  have := congrArg (·[j.val]?) h.2.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.val < y.keys.val.length by omega), List.getElem?_range hj,
    Option.map_some, Option.some.injEq, Fin.ofNat_val_eq_self] at this
  exact this
theorem kem_key_spec (y : graupel_reshare.Task) (q : Request C.L) (n : Usize) (k : Number) (ho : Seats C.ek y.old q.old)
    (hn : Seats C.ek y.new q.new) (hs : bytes y.signers.val = numbers q.signers) (ha : q.Admits) (hk : k ∈ members q)
    (hp : n.val = place (members q) k) :
    graupel_reshare.Task.kem_key y n ⦃ v => Are v.val (C.ek (q.seat k)) ∧ C.M.valid (C.ek (q.seat k)) ⦄ := by
  have hl : y.signers.val.length = #q.signers := by rw [← bytes_length, hs, numbers_length]
  unfold graupel_reshare.Task.kem_key
  rcases number_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj := old_mem.1 hk
    rw [place_old hj] at hp
    obtain ⟨h1, h2⟩ := signer_at hs hj
    obtain ⟨h3, h4⟩ := key_of_seats C ho (ha.1 j hj)
    have e : q.seat (oldNo j) = (q.old, j) := by rw [Request.seat, old_party, if_pos (by rw [old_val]; exact j.2)]
    simp only [← hp] at h1 h2
    rw [if_pos (by scalar_tac), e]
    step as ⟨a, ha'⟩
    step as ⟨b, hb⟩
    have hb' : b.val = j.val + 1 := by rw [hb, ha']; scalar_tac
    step as ⟨i, hi⟩
    have hi' : i.val = j.val := by omega
    step as ⟨v, hv⟩
    simp only [hi'] at hv
    exact ⟨by rw [hv]; simpa [alloc.vec.Vec.deref] using h4, C.valid _ (ha.1 j hj)⟩
  · have hj := new_mem.1 hk
    rw [place_new hj] at hp
    obtain ⟨h3, h4⟩ := key_of_seats C hn hj
    have e : q.seat (newNo j) = (q.new, j) := by rw [Request.seat, new_party, if_neg (by rw [new_val]; omega)]
    rw [if_neg (by scalar_tac), e]
    step as ⟨i, hi⟩
    have hi' : i.val = j.val := by scalar_tac
    step as ⟨v, hv⟩
    simp only [hi'] at hv
    exact ⟨by rw [hv]; simpa [alloc.vec.Vec.deref] using h4, C.valid _ hj⟩
theorem capsule_coins_spec (word : Slice U8) (view : Str 64#usize) (n : Usize) (k : Number) (hx : C.HoldsRun c g x o)
    (hw : bytes word.val = ascii "capsule") (hn : Counts n k) : @graupel_reshare.Run.coins C.X x word n view 32#usize ⦃ v =>
      Are v.val.val (C.F.prf (C.coin c g o.me) (.capsule o.me o.fresh k (dig view))) ⦄ := by
  obtain ⟨hp, hm⟩ := numbers_at C c g x o hx (me_mem C c g x o hx)
  have hpl := place_me C c g x o hx
  unfold graupel_reshare.Run.coins
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vec_full, full_index]
  step as ⟨i, hi⟩
  refine C.prfs.capsule _ _ _ _ _ _ _ _ _ k (show Are x.lasting.val.slice.val _ from hx.2.2.2.2.2.2.2.2.1) ?_
    (by simpa using hx.2.2.2.2.2.2.2.2.2.1) hw hn
  show i.val = o.me.val + 1
  rw [hi, ← hm, getElem!_pos _ _ (hpl ▸ hp)]; simp only [hpl]
theorem fixed_of_are {n : ℕ} {l : List U8} {v : Fin n → Fin 256} (h : Are l v) : fixed n l = v := by
  have hl : l.length = n := by rw [← bytes_length, h, List.length_ofFn]
  exact List.ofFn_injective ((ofFn_fixed n l hl).trans h)

theorem greet_spec (hx : C.HoldsRun c g x o) (T : Finset Number) (hT : ∀ j, j ∈ T ↔ o.q.Keyed o.me j) (L : List (Capsule × Key))
    (hL : L = T.sort.map (sealed C c g o.q o.me o.fresh (dig x.task.id))) :
    @graupel_reshare.Run.greet C.X x ⦃ m sent secrets =>
      bytes m.val = List.ofFn (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .nonce (dig x.task.id))) ++ row (L.map (·.1)) ∧
      bytes sent.val = row (L.map (·.1)) ∧ bytes secrets.val.val = row (L.map (·.2)) ⦄ := by
  have := usize_big
  have hme := me_mem C c g x o hx
  have hTc : #T ≤ 256 := by simpa using T.card_le_univ
  have hLl : L.length = #T := by simp [hL]
  have hnonce : graupel_reshare.NONCE = 64#usize := by unfold graupel_reshare.NONCE; rfl
  unfold graupel_reshare.Run.greet
  simp only [lift, bind_tc_ok, hnonce, Residues.zz_get, Residues.zz_new]
  step with coins_spec C c g x o (Array.make 5#usize [110#u8, 111#u8, 110#u8, 99#u8, 101#u8]).to_slice x.task.id 64#usize .nonce hx
    (by rw [to_slice_val]; decide) (by simp [drawBytes]) as ⟨z, hz⟩
  step as ⟨msg, hmsg⟩
  step with keyed_spec C x.task x.place o.q o.me hx.2.1 hx.2.2.1 hme (place_me C c g x o hx) as ⟨keyed, hkeyed⟩
  rw [show ({j | o.q.Keyed o.me j} : Finset Number) = T from Finset.ext fun j => by simp [hT]] at hkeyed
  have hkl : keyed.val.length = #T := by rw [← nats_length, hkeyed]; simp
  step as ⟨cap, hcap⟩
  have loop : @graupel_reshare.Run.greet_loop C.X ⟨0#usize, keyed.len⟩ x.task.id x.task.old x.task.new x.task.signers x.place
      x.numbers x.lasting x.fresh x.keys x.id keyed (alloc.vec.Vec.new U8) ⟨alloc.vec.Vec.with_capacity U8 cap⟩ ⦃ sent secrets =>
      bytes sent.val = row (L.map (·.1)) ∧ bytes secrets.val.val = row (L.map (·.2)) ⦄ := by
    unfold graupel_reshare.Run.greet_loop
    refine index_loop _ (fun m (s : alloc.vec.Vec U8 × zeroize.Zeroizing (alloc.vec.Vec U8)) =>
      bytes s.1.val = row ((L.take m).map (·.1)) ∧ bytes s.2.val.val = row ((L.take m).map (·.2))) _ _ _ _ (Nat.zero_le _)
      ⟨rfl, rfl⟩ ?_ ?_
    · rintro m it it' ⟨a, b⟩ hm hit ⟨ha, hb⟩
      dsimp only at ha hb
      obtain ⟨k, hk, ek⟩ := exists_place (S := T) (k := m.val) (by scalar_tac)
      have hK : o.q.Keyed o.me k := (hT k).1 hk
      have hkm : k ∈ members o.q := mem_members.2 (hK.2.symm.imp_left And.left)
      have hm' : m.val < keyed.val.length := by scalar_tac
      have e1 : keyed.val[m.val].val = place (members o.q) k := by
        have := congrArg (·[m.val]?) hkeyed
        have e0 : T.sort[m.val]? = some k := ek ▸ sort_place hk
        simpa only [nats, List.getElem?_map, List.getElem?_eq_getElem hm', e0, Option.map_some, Option.some.injEq] using this
      have e2 : L[m.val]? = some (sealed C c g o.q o.me o.fresh (dig x.task.id) k) := by
        simp only [hL, List.getElem?_map]; rw [← ek, sort_place hk]; rfl
      obtain ⟨hp, hnum⟩ := numbers_at C c g x o hx hkm
      have hal : a.val.length ≤ 1568 * 256 := by
        rw [← bytes_length, ha, row_length, List.length_map, List.length_take]; omega
      have hbl : b.val.val.length ≤ 32 * 256 := by
        rw [← bytes_length, hb, row_length, List.length_map, List.length_take]; omega
      simp only [graupel_reshare.Run.greet_loop.body, hit, bind_tc_ok, lift, Residues.zz_get, Residues.zz_new, Residues.zz_mut,
        full_index, Array.to_slice_mut]
      step as ⟨i1, h1⟩
      have h1' : i1.val = place (members o.q) k := by rw [h1, e1]
      step as ⟨i2, h2⟩
      have h2' : Counts i2 k := by show i2.val = _; rw [h2, ← hnum, getElem!_pos x.numbers.val _ hp]; simp only [h1']
      step with capsule_coins_spec C c g x o (Array.make 7#usize [99#u8, 97#u8, 112#u8, 115#u8, 117#u8, 108#u8, 101#u8]).to_slice
        x.task.id i2 k hx (by rw [to_slice_val]; decide) h2' as ⟨z3, hz3⟩
      have hzl : z3.val.val.length = 32 := by rw [← bytes_length, hz3, List.length_ofFn]
      have : (Array.repeat 32#usize 0#u8).to_slice.length = z3.val.deref.length := by simp [alloc.vec.Vec.deref, hzl]
      step as ⟨s3, hs3⟩
      step as ⟨i3, h3⟩
      step with kem_key_spec C x.task o.q i3 k hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hkm (by rw [h3, e1]) as ⟨s4, h4, h4v⟩
      unfold graupel_reshare.ext.encapsulate
      apply WP.spec_bind (C.kems.encapsulate s4 _ _ h4 h4v)
      rintro _ ⟨ct, sec, rfl, hct, hsec⟩
      have hr : fixed 32 ((Array.repeat 32#usize 0#u8).from_slice s3).val =
          C.F.prf (C.coin c g o.me) (.capsule o.me o.fresh k (dig x.task.id)) := by
        refine fixed_of_are ?_
        rw [Array.from_slice_val _ _ (by rw [hs3]; simpa [alloc.vec.Vec.deref] using hzl), hs3]
        simpa [alloc.vec.Vec.deref] using hz3
      rw [hr] at hct hsec
      have hcl : ct.val.length = 1568 := by rw [← bytes_length, hct, List.length_ofFn]
      rw [show ∀ w, core.option.Option.expect (some (ct, sec)) w = .ok (ct, sec) from fun _ => rfl, bind_tc_ok]
      have : ct.deref.val.length = 1568 := by simpa [alloc.vec.Vec.deref] using hcl
      step as ⟨a', ha'⟩
      step as ⟨b', hb'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [ha', bytes_append, ha, List.take_add_one, e2, List.map_append, row_append]
        simp only [alloc.vec.Vec.deref, Slice.from_val, Option.toList_some, List.map_cons, List.map_nil, row_single]
        rw [hct]; rfl
      · show bytes b'.val = _
        rw [hb', bytes_append, hb, List.take_add_one, e2, List.map_append, row_append]
        simp only [to_slice_val, Option.toList_some, List.map_cons, List.map_nil, row_single]
        rw [hsec]; rfl
    · rintro it it' ⟨a, b⟩ hit ⟨ha, hb⟩
      simp only [graupel_reshare.Run.greet_loop.body, hit, bind_tc_ok]
      rw [List.take_of_length_le (by scalar_tac)] at ha hb
      exact ⟨_, rfl, ha, hb⟩
  step with loop as ⟨sent, secrets, hs1, hs2⟩
  have hsl : sent.val.length ≤ 1568 * 256 := by rw [← bytes_length, hs1, row_length, List.length_map, hLl]; omega
  have hml : msg.val.length = 64 := by
    rw [hmsg, ← bytes_length]; simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hz]; simp [drawBytes]
  have : sent.deref.val.length = sent.val.length := by simp [alloc.vec.Vec.deref]
  step as ⟨m, hm⟩
  refine ⟨?_, hs1, hs2⟩
  rw [hm, bytes_append, hmsg]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [hz, hs1]; rfl
end Greet
end Refine.GraupelReshare
