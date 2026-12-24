import Refine.Gyre.Proof.EarlyTest
/-! # The test of a member: its points and the start of its program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine Classical
variable [X : gyre.Ext] {O : Party.Oracles}

theorem WorkAt.mono {t : task.Task} {τ : ℕ → Fq} {A A' : work.Work → Plan Fq → Prop} (h : ∀ w K, A w K → A' w K) :
    ∀ {n w P}, WorkAt t τ A n w P → WorkAt t τ A' n w P
  | 0, _, _, hw => hw
  | n + 1, _, _, ⟨v, k, e, l, hw⟩ => ⟨v, k, e, l, spec_mono hw fun ⟨_, _⟩ ⟨h1, h2⟩ => ⟨h1, fun o u ho hu =>
    spec_mono (h2 o u ho hu) fun _ h3 => spec_mono h3 fun _ h3 => spec_mono h3 fun _ h3 => spec_mono h3 fun _ h3 => by
      split_ifs at h3 ⊢
      · exact WorkAt.mono h h3
      · obtain ⟨cs, K, a, b, c, d, e⟩ := h3; exact ⟨cs, K, a, b, c, d, h _ _ e⟩⟩⟩
omit X in
theorem suite_eq {x : task.Task} {m : Party.Task} (h : TaskIs x m) : m.suite = suite x.form := by
  have := h.wide
  unfold Party.Task.suite
  cases e : x.form <;> cases e' : m.wide <;> simp_all [suite]
omit X in
theorem values_le_rows (m : Party.Task) (hk : m.kind ≠ .sign) (hf : m.who.f < m.who.T) (k d : ℕ) (hd : m.who.T ≤ d) :
    m.values ≤ m.rows k * (d - m.who.f) := by
  unfold Party.Task.rows
  rw [if_neg hk]
  refine (le_smul_ceilDiv (a := m.who.T - m.who.f) (by omega)).trans ?_
  rw [smul_eq_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
omit X in
theorem LinksIs.weak {l : links.Links} {y : Party.Member} {r : Party.Run} {p : Bool} (h : LinksIs O l y r p) : LinksIs O l y r false :=
  { h with pad := nofun }

/-- The member begins its program on the extracted values. -/
theorem begin_spec (hw : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hB : Base O keyed x y)
    (hJ : Joined x y) (hS : Secrets x y) (hbl : Blank x) {D : List ℕ} {got : List Bytes} {V : Bytes}
    (hl : LinksIs O x.links y ⟨D, got, V, .stop, false, 0, .none⟩ true) (hv : bytes x.view.val = V) (hT : y.task.who.T ≤ D.length)
    (fresh : field.Shares) (τ : ℕ → Fq) (n : ℕ) (hf : Streams fresh n τ) (hn : n = y.task.rows y.batch.listed.length * (D.length - y.task.who.f))
    (a : Usize) (ha : a.val = if x.task.kind matches .Sign then y.task.fit n else 0) (hfit : y.task.kind = .sign → y.task.fit n ≠ 0)
    (q : links.Request) (req : Party.Request) (hq : RequestIs q req) (hok : ReqOk D y.batch.f req) (me : Option Party.Identity) :
    member.Member.begin x fresh a q ⦃ o x' => Says O keyed x
      (y.enter O E Ends me req ⟨D, got, V, .stop, false, 0, .none⟩ (y.task.program H E n y.s1 τ)) o x' ⦄ := by
  have hV := hB.valid
  have v1 := hV.1.1; have v2 := hV.1.2.1
  have hkind := hB.task.kind
  unfold member.Member.begin
  refine spec_bind (work_kind_eq _ _) fun c ec => ?_
  split <;> rename_i hc
  · have hk := ec.1 hc
    rw [hk] at hkind
    obtain ⟨tg, htg⟩ := Option.isSome_iff_exists.1 (hV.2.1.2 hkind)
    have hval := values_le_rows y.task (by rw [hkind]; nofun) (by omega) y.batch.listed.length _ hT
    simp only [Party.Task.values, hkind, kind, htg, Option.elim_some] at hval
    have hP : y.task.program H E n y.s1 τ = .echo (.lock (.echo (.tell (tg.all.flatMap (Party.gift tg.f y.s1 τ)) .stop))) := by
      simp only [Party.Task.program, hkind, htg, kind]
    rw [hP]
    let r : Party.Run := ⟨D, got, V, .echo (.lock (.echo (.tell (tg.all.flatMap (Party.gift tg.f y.s1 τ)) .stop))), false, 0, .none⟩
    have hl' : LinksIs O x.links y r false := { hl with pad := nofun }
    have ht : Talks O { x with stage := .EchoedView, fresh := fresh } y r false := { talks_mk hB hJ hl' hv with }
    refine spec_mono (echo_spec hA ht message.ON_VIEW) fun ⟨o, x'⟩ ⟨st, h1, h2, h3⟩ => ?_
    have e1 : message.ON_VIEW.val = 1 := by unfold message.ON_VIEW; rfl
    rw [e1] at h1 h2
    subst h3
    refine ⟨rfl, rfl, h2, { hB with stated := congrArg some h1, earlier := hB.stated }, { hJ with }, hT, hS, ⟨rfl, { hl' with }, .inl ⟨hk, _, ?_, rfl⟩⟩, hv⟩
    unfold Next
    simp only [hk]
    exact ⟨tg, htg, τ, n, ⟨by omega, hbl.2.2.2.2⟩, hf, rfl⟩
  have hk : x.task.kind ≠ .Reshare := fun e => hc (ec.2 e)
  refine spec_bind (task_check_values_spec x.task) fun z ez => ?_
  obtain rfl : z = 2944#usize := UScalar.eq_of_val_eq (by rw [ez]; cases e : x.task.kind <;> first | rfl | exact absurd e hk)
  have key : 2944 ≤ n ∧ ∃ i, work.Work.new x.task a fresh.deref 2944#usize ⦃ w =>
      WorkAt x.task τ (Ending x y) (i + 1) w (y.task.program H E n y.s1 τ) ⦄ := by
    cases e : x.task.kind with
    | Reshare => exact absurd e hk
    | Keygen =>
      rw [e] at hkind ha
      have hval := values_le_rows y.task (by rw [hkind]; nofun) (by omega) y.batch.listed.length _ hT
      simp only [Party.Task.values, hkind, kind] at hval
      obtain rfl : a = 0#usize := UScalar.eq_of_val_eq ha
      have ht : x.task.target = none := by
        have := hV.2.1; rw [hB.task.target, hkind] at this
        cases e : x.task.target with
        | none => rfl
        | some _ => rw [e] at this; exact absurd (this.1 rfl) nofun
      refine ⟨by omega, 1, spec_mono (work_keygen x.task e ht _ τ n (by rw [deref_val]; exact hf) (by omega)) fun w h => ?_⟩
      simp only [Party.Task.program, hkind, kind]
      exact h.mono fun w K h => by unfold Ending; simp only [e]; exact h
    | Sign =>
      rw [e] at hkind ha
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hV.2.2.2.1.2 (by rw [hkind]; nofun))
      have hsh := hB.task.sharing
      rw [hs] at hsh
      obtain ⟨s', hs', hr⟩ : ∃ s', x.task.sharing = some s' ∧ SharingIs s' s := by
        generalize x.task.sharing = o at hsh; cases hsh with | some h => exact ⟨_, rfl, h⟩
      have hfit := hfit hkind
      have hat := (hV.2.2.2.2.2.2 hkind).2.1
      replace ha : a.val = y.task.fit n := ha
      have b1 : y.task.fit n ≤ y.task.attempts := min_le_left ..
      have b2 : y.task.fit n * y.task.suite.len ≤ n - 2944 := (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
      have b3 : n - 2944 ≠ 0 := fun c => hfit (by simp [Party.Task.fit, c])
      refine ⟨by omega, 9, spec_mono (work_sign x.task e s' hs' s.rho s.t hr.1 y.s1 (y.task.atOnce - 1) a (by omega) _ τ n
        (by rw [deref_val]; exact hf) (by rw [ha, ← suite_eq hB.task]; omega)) fun w h => ?_⟩
      simp only [Party.Task.program, hkind, kind, hs, suite_eq hB.task, ← ha]
      exact h.mono fun w K h => by unfold Ending; simp only [e]; exact ⟨s, hs, a.val, by omega, h⟩
  obtain ⟨hn2, i, hnew⟩ := key
  have lf : fresh.val.length = n := by simpa using Holds.length hf
  refine spec_bind hnew fun w ⟨v, k, hP, hvl, hask⟩ => ?_
  step as ⟨s1, es1⟩
  step as ⟨fr, efr⟩
  refine spec_bind hask fun ⟨loc, w'⟩ ⟨hloc, htake⟩ => ?_
  rw [hP]
  let r : Party.Run := ⟨D, got, V, .sum v k, false, 0, .none⟩
  have hl' : LinksIs O x.links y r true := { hl with }
  have ht : Talks O { x with stage := .Products, fresh := fr, work := some w', «local» := loc } y r true := { talks_mk hB hJ hl' hv with }
  refine spec_bind (parts_spec hw hA ht hB.last v hloc (by omega) q req hq hok) fun o eo => ?_
  refine (spec_ok _).2 ⟨rfl, rfl, eo, { hB with }, { hJ with }, hT, hS, ⟨rfl, { hl' with }, hbl, τ, i, w', v, k, rfl, ?_, rfl, hvl, hloc, htake⟩, hv⟩
  have := Holds.take hf 2944
  rw [← List.map_take, List.take_range, min_eq_left hn2] at this
  show Holds fr.val _
  rw [show fr.val = s1.val by rw [efr]; rfl, es1]; simpa [List.slice] using this

theorem points_from_spec (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y) (k : Usize)
    (hk : k.val < x.received.val.length) (i : U32) (hi : i.val ∈ y.batch.listed) (hn : i.val ≠ y.me) (hd p : Slice U8)
    (hf : y.batch.Fits O i.val y.me (bytes hd.val) (bytes p.val)) :
    member.Member.points_from x k i hd p ⦃ r => Option.Rel (fun v w => Holds v.val w ∧ w.length = y.batch.len) r
      (y.batch.receive O i.val y.me (bytes hd.val) (bytes p.val) ((seeds x.received).getD k.val [])) ⦄ := by
  unfold member.Member.points_from
  have lp : 1664 ≤ p.val.length := by
    have := hf.2.2.1
    rw [bytes_length, Party.Batch.parcelLen, if_neg hn] at this
    split at this <;> simp only [Party.parcelHead] at this <;> omega
  step as ⟨a, ea⟩
  have eg : (seeds x.received).getD k.val [] = bytes a.val := by simp [seeds, ea, List.getD_eq_getElem?_getD, hk]
  step as ⟨nm, en⟩
  refine spec_bind (seal_bytes_spec hA) fun n en' => ?_
  step as ⟨d, ed⟩
  step as ⟨c, ec⟩
  rw [h.shape.sid, h.me] at en
  rw [en'] at ed
  rw [eg]
  split <;> rename_i hc
  · step as ⟨a', ea'⟩
    obtain rfl : a' = a := by rw [ea', ea]
    rw [← h.me] at hf en hn ⊢
    exact receive_spec _ _ h.shape h.sane i x.links.me hi (h.me ▸ h.mine) (fun e => hn (by rw [e])) hd p a' hf
      (by rw [← en, ← ed, show nm = d from of_decide_eq_true (ec ▸ hc)]) hA
  · rw [spec_ok, Party.Batch.receive, if_neg fun e => hc (by rw [ec, decide_eq_true (array_bytes.1 (en.trans (e.1.trans ed.symm)))])]
    exact .none
omit X in
theorem mapM_filterMap {α β : Type} (f : α → Option β) (l : List α) :
    l.mapM f = if (l.filterMap f).length = l.length then some (l.filterMap f) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := List.length_filterMap_le f l
    rw [List.mapM_cons, ih]
    cases e : f a with
    | none => rw [List.filterMap_cons_none e]; exact (if_neg (by simp; omega)).symm
    | some b => rw [List.filterMap_cons_some e]; by_cases c : (l.filterMap f).length = l.length <;> simp [c]
/-- The member's points from dealer number `k`, if they pass. -/
def pointAt (O : Party.Oracles) (y : Party.Member) (own : List Fq) (got : List Bytes) (D : List ℕ) (b : Bytes) (k : ℕ) : Option (List Fq) :=
  if D.getD k 0 = y.me then some own else
    y.batch.receive O (D.getD k 0) y.me ((y.signedHeader D b k).take y.batch.headerLen) (y.parcel D b k) (got.getD k [])
theorem test_points_loop_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y)
    (o1 : Option deal.Dealing) (dealers : Slice U32) (body : Slice U8) (hF : Formed O y (bytes body.val) (nats dealers.val))
    (hg : dealers.val.length ≤ x.received.val.length) (size : Usize) (hs : size.val = y.batch.headerLen)
    (st : alloc.vec.Vec Usize) (hst : Starts y (nats dealers.val) st) (dl : deal.Dealing) {own : List Fq} (ho : Holds dl.own.val own)
    (hol : own.length = y.batch.len) (hk : seeds dl.links = y.batch.listed.map (y.made O))
    (made : alloc.vec.Vec (Array U8 32#usize)) (hm : made.val = []) :
    member.Member.test_points_loop ⟨0#usize, dealers.len⟩ x.task x.task_name x.stage x.seen x.batch_seed x.hedge_seed x.calls x.hedge x.seed x.spare_seed x.link x.hello
      x.shape o1 x.received x.missing x.waiting x.links.me x.links.members x.links.session x.links.pad x.links.sending
      x.links.checking x.view x.stated x.earlier x.folds x.fresh x.work x.check x.local x.ready x.key x.key_hat
      x.approved x.first x.mu x.challenges x.doubts x.rho x.stored x.certificate x.last x.failed dealers body dealers.len size st dl
      (alloc.vec.Vec.new field.Shares) made ⦃ r => r.1 = x.shape ∧
        List.Forall₂ (fun a b => Holds a.val b ∧ b.length = y.batch.len) r.2.1.val ((List.range dealers.val.length).filterMap
          (pointAt O y own (seeds x.received) (nats dealers.val) (bytes body.val))) ∧ r.2.2.val.length = dealers.val.length ∧
        ∀ k < dealers.val.length, bytes r.2.2.val[k]!.val = y.made O ((nats dealers.val).getD k 0) ⦄ := by
  unfold member.Member.test_points_loop
  have hmax := links_max hw
  have hh := h.sane.headerLen
  have sb := @sig_bytes_val X
  have lD : (nats dealers.val).length = dealers.val.length := by simp
  have few := hF.few h.sane
  have stop := hF.stop
  rw [bytes_length] at stop
  refine index_loop _ (fun n (s : alloc.vec.Vec field.Shares × alloc.vec.Vec (Array U8 32#usize)) =>
    List.Forall₂ (fun a b => Holds a.val b ∧ b.length = y.batch.len) s.1.val ((List.range n).filterMap
      (pointAt O y own (seeds x.received) (nats dealers.val) (bytes body.val))) ∧ s.1.val.length ≤ n ∧ s.2.val.length = n ∧
    ∀ k < n, bytes s.2.val[k]!.val = y.made O ((nats dealers.val).getD k 0)) _ _ _ _ (by simp) (by simp [hm]) ?_ ?_
  · rintro k it it' ⟨pts, md⟩ hk' e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < dealers.val.length := by simpa using hk'
    dsimp only at h1 h2 h3 h4
    simp only [member.Member.test_points_loop.body, e, bind_tc_ok]
    have b0 := header_within y (nats dealers.val) (k := k.val) (by omega)
    have b1 := Nat.mul_le_mul (show k.val ≤ 128 by omega) (show y.batch.headerLen + 4627 ≤ 21012 by omega)
    have b2 : (k.val + 1) * (y.batch.headerLen + 4627) = k.val * (y.batch.headerLen + 4627) + (y.batch.headerLen + 4627) := by ring
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
    have e5' : i5.val = y.batch.headerLen + 4627 := by omega
    rw [← e5'] at b1
    step as ⟨i6, e6⟩; step as ⟨z, ez⟩; step as ⟨i, ei⟩
    have ez' : z.val = 1 + (nats dealers.val).length + k.val * (y.batch.headerLen + 4627) := by rw [ez, e6, e5', e4]; simp
    have ed : (nats dealers.val).getD k.val 0 = i.val := by rw [ei]; exact nats_getD hk'
    have hi : i.val ∈ y.batch.listed := ed ▸ hF.listed _ (getD_mem (by omega))
    refine spec_bind (place_spec _ i (by rw [deref_val, h.shape.listed]; exact h.sane.nodup)) fun p ep => ?_
    rw [deref_val, h.shape.listed] at ep
    have lp : p.val < dl.links.val.length := by
      have := congrArg List.length hk
      simp only [seeds, List.length_map] at this
      rw [ep, this]; exact List.idxOf_lt_length_iff.2 hi
    step as ⟨key, ekey⟩
    have ek : bytes key.val = y.made O i.val := by
      have := congrArg (·[p.val]?) hk
      simp only [seeds, List.getElem?_map, List.getElem?_eq_getElem lp, Option.map_some] at this
      rw [show y.batch.listed[p.val]? = some i.val by rw [ep]; exact List.getElem?_idxOf hi] at this
      rw [ekey]; exact Option.some.inj this
    step as ⟨md', emd⟩
    have m1 : md'.val.length = k.val + 1 := by simp [emd, h3]
    have m2 : ∀ j < k.val + 1, bytes md'.val[j]!.val = y.made O ((nats dealers.val).getD j 0) := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [← h4 j c, emd, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega), List.getElem_append_left]
      · rw [ed, ← ek, emd, getElem!_pos _ _ (by simp; omega)]; simp [← h3]
    step as ⟨j, ej⟩
    obtain rfl : j = i := by rw [ej, ei]
    rw [List.range_succ, List.filterMap_append]
    split <;> rename_i c
    · step as ⟨s, es⟩
      step as ⟨pts', ep'⟩
      refine ⟨_, rfl, ?_, by simp [ep']; omega, m1, m2⟩
      rw [ep', List.filterMap_cons_some (b := own) (by rw [pointAt, ed, if_pos (by rw [c, h.me])])]
      exact List.rel_append h1 (.cons ⟨es ▸ ho, hol⟩ .nil)
    have c' : j.val ≠ y.me := fun e => c (UScalar.eq_of_val_eq (by rw [e, h.me]))
    have l1 := hst.1
    step as ⟨j', ej'⟩
    obtain rfl : j' = j := by rw [ej', ej]
    step as ⟨w, ew⟩; step as ⟨hd, ehd, lhd⟩
    step as ⟨a, ea⟩; step as ⟨k1, ek1⟩; step as ⟨a1, ea1⟩
    have ea' : a.val = y.parcelAt (nats dealers.val) k.val := by rw [ea]; exact hst.2 _ _
    have ea1' : a1.val = y.parcelAt (nats dealers.val) (k.val + 1) := by rw [ea1, ← ek1]; exact hst.2 _ _
    have n1 := parcelAt_mono y (nats dealers.val) (k := k.val) (n := k.val + 1) (by omega) (by omega)
    have n2 := parcelAt_mono y (nats dealers.val) (k := k.val + 1) (n := (nats dealers.val).length) (by omega) le_rfl
    step as ⟨pc, epc, lpc⟩
    have e1 : bytes hd.val = (y.signedHeader (nats dealers.val) (bytes body.val) k.val).take y.batch.headerLen := by
      rw [ehd, ew, cut_slice, ez', hs, Party.Member.signedHeader, cut_take _ _ _ _ (Nat.le_add_right ..)]
    have e2 : bytes pc.val = y.parcel (nats dealers.val) (bytes body.val) k.val := by rw [epc, ea', ea1', parcel_slice (by omega)]
    refine spec_bind (points_from_spec hA (y := y) { h with } k (by show k.val < x.received.val.length; omega) j' hi c' hd pc
      (by rw [e1, e2, ← ed]; exact hF.fits _ (by omega) (ed ▸ c'))) fun o ho' => ?_
    have ep : pointAt O y own (seeds x.received) (nats dealers.val) (bytes body.val) k.val =
        y.batch.receive O j'.val y.me (bytes hd.val) (bytes pc.val) ((seeds x.received).getD k.val []) := by
      rw [pointAt, ed, if_neg c', e1, e2]
    change Option.Rel _ o (y.batch.receive O j'.val y.me (bytes hd.val) (bytes pc.val) ((seeds x.received).getD k.val [])) at ho'
    rw [← ep] at ho'
    generalize hp : pointAt O y own (seeds x.received) (nats dealers.val) (bytes body.val) k.val = u at ho'
    cases ho' with
    | none => exact (spec_ok _).2 ⟨_, rfl, by rw [List.filterMap_cons_none hp]; simpa using h1, by simp; omega, m1, m2⟩
    | some hv =>
      step as ⟨pts', ep'⟩
      refine ⟨_, rfl, ?_, by simp [ep']; omega, m1, m2⟩
      rw [ep', List.filterMap_cons_some hp]
      exact List.rel_append h1 (.cons hv .nil)
  · rintro it it' ⟨pts, md⟩ e ⟨h1, -, h3, h4⟩
    simp only [member.Member.test_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h3, h4⟩
/-- The member tests its points, and begins its program or complains. -/
theorem test_points_spec (hw : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hB : Base O keyed x y)
    (hJ : Joined x y) (hS : Secrets x y) (hbl : Blank x) {header : Bytes} {own : List Fq} (hd : Deals O x y header own)
    (dealers : Slice U32) (body : Slice U8) (hb : body.val.length < 2 ^ 32) (hF : Formed O y (bytes body.val) (nats dealers.val))
    (hg : dealers.val.length ≤ x.received.val.length) (q : links.Request) (req : Party.Request) (hq : RequestIs q req)
    (hok : ReqOk (nats dealers.val) y.batch.f req) (me : Option Party.Identity) :
    member.Member.test_points x dealers body q ⦃ o x' => Says O keyed x
      (y.begin O H E Ends me own (seeds x.received) x.failed (nats dealers.val) (bytes body.val) req) o x' ⦄ := by
  have h := sees_of hB hJ
  have hmax := links_max hw
  have hh := h.sane.headerLen
  have lD : (nats dealers.val).length = dealers.val.length := by simp
  have few := hF.few h.sane
  have v1 := hB.valid.1.1; have v2 := hB.valid.1.2.1
  have cnt := hF.count
  obtain ⟨dl, hdl, -, ho, hol, hk⟩ := hd
  unfold member.Member.test_points
  refine spec_bind (header_len_spec _ _ h.shape h.sane) fun size hs => ?_
  refine spec_bind (parcels_spec hw hA h dealers hF.listed (by omega)) fun st hst => ?_
  simp only [hdl, core.option.Option.take]
  refine spec_bind (test_points_loop_spec hw hA h none dealers body hF hg size hs st hst dl ho hol hk _ rfl) ?_
  rintro ⟨s, pts, md⟩ ⟨rfl, h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  let V := y.task.firstView O E y.batch (nats dealers.val).length (bytes body.val)
  let r : Party.Run := ⟨nats dealers.val, seeds x.received, V, .stop, false, 0, .none⟩
  refine spec_bind (links_new_spec hA y r x.shape.session x.links.me dealers md.deref x.received.deref h.shape.sid h.me rfl
    ⟨by simp [r, h2], fun k hk => by rw [deref_val]; exact h3 k (lD ▸ hk)⟩
    ⟨by simpa [r] using hg, fun k hk => by
      have : k < x.received.val.length := by simp [r] at hk; omega
      simp [r, seeds, List.getD_eq_getElem?_getD, this]⟩
    (by simpa [r, seeds] using hg) (parties_some hF.parse).2.1 hF.listed hF.mine (by simp [r]; omega)) fun l hl => ?_
  refine spec_bind (wipe_keys md) fun _ _ => spec_bind (wipe_keys x.received) fun g _ => ?_
  have e0 := parties_count hF.parse
  refine spec_bind (task_first_view_spec x.task y.task hB.task x.shape.session y.batch h.shape.sid body size hs (by omega) (by omega)
    (by
      have a := parcelAt_mono y (nats dealers.val) (Nat.zero_le _) le_rfl
      rw [parcelAt_zero] at a
      rw [e0, ← bytes_length body.val]; exact a.trans hF.stop.le) hA) fun a ea => ?_
  rw [e0] at ea
  have stop : member.Member.complain { x with dealing := none, received := g, links := l, view := a } ⦃ o x' =>
      Says O keyed x (y.enter O E Ends me req r .stop) o x' ⦄ :=
    spec_mono (complain_spec _) fun ⟨o, x'⟩ ⟨e1, e2⟩ => by
      subst e2
      exact ⟨rfl, rfl, e1, { hB with me := ⟨hl.me, hB.me.2⟩ }, { hJ with }, cnt, hS, ⟨rfl, { hl with pad := nofun }, rfl⟩, ea⟩
  have lp := h1.length_eq
  show _ ⦃ o x' => Says O keyed x (y.enter O E Ends me req r (((List.range (nats dealers.val).length).mapM
    (pointAt O y own (seeds x.received) (nats dealers.val) (bytes body.val))).elim .stop fun v => if x.failed then .stop else
      y.task.program H E ((y.batch.len - 16) * ((nats dealers.val).length - y.batch.f)) y.s1 (Party.tape (nats dealers.val) v y.batch.f))) o x' ⦄
  rw [mapM_filterMap, lD, List.length_range, ← lp]
  have le : pts.val.length ≤ dealers.val.length := lp ▸ (List.length_filterMap_le ..).trans (by simp)
  split <;> rename_i c1
  · rw [if_neg (show ¬ pts.val.length = dealers.val.length by scalar_tac)]; exact stop
  rw [if_pos (show pts.val.length = dealers.val.length by scalar_tac), Option.elim_some]
  split <;> rename_i c2
  · exact stop
  have ll := h.shape.length
  have cn := hJ.count
  have fl := h.sane.few
  refine spec_bind (task_attempts_with_spec x.task y.task hB.task hB.valid _ dealers.len (fun _ => by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)) fun n en => ?_
  have sl := h.sane.len
  refine spec_bind (extract_spec dealers _ rfl few (fun i hi => lt_of_le_of_lt (h.sane.range i (hF.listed i hi)).2 (by decide))
    pts.deref _ (by rw [deref_val]; exact h1.imp fun _ _ e => e.1) (by rw [← lp]; scalar_tac) x.shape.f x.shape.len
    (by rw [h.shape.f, hJ.f]; omega) (fun w hw => ?_) (by rw [h.shape.len]; omega) (by rw [h.shape.len]; omega)) fun fr hfr => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    rw [h.shape.len]; exact (List.forall₂_iff_get.1 h1).2 i (by omega) hi |>.2
  rw [h.shape.len, h.shape.f, lD] at hfr
  have en2 : (y.batch.len - 16) * (dealers.val.length - y.batch.f) =
      y.task.rows y.batch.listed.length * ((nats dealers.val).length - y.task.who.f) := by rw [hJ.len, hJ.f, lD]; simp
  exact begin_spec hw hA (x := { x with dealing := none, received := g, links := l, view := a }) { hB with me := ⟨hl.me, hB.me.2⟩ }
    { hJ with } hS hbl hl ea cnt fr _ _ hfr en2 n (by rw [en, en2, lD]; cases x.task.kind <;> simp [ll]) (lD ▸ hF.fit) q req hq hok me
end Refine.Gyre
