import Refine.Freshet.Proof.Prepare.Checks.Relay
import Refine.Freshet.Proof.Prepare.Deal
/-! # The coordinator: dealings and parcels -/
noncomputable section
namespace Refine.Freshet.Prepare.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (byteList)
open Refine.RangeKeys (Wide Gives Moves A32 A64 Strings vidx sidx srange sfrom vrange vto vfrom vmut vget sget vempty vpush get_last
  vfill new_val vext dext aext alen bytes_zeros' uadd umul less more times yes no party_loop upto_succ one_yes one_no upto_get owned_get
  owned_out owned_length owned_snoc bytes_eq_nil upto_eq flat_loop list_loop flatMap_const flatMap_ite bytes_cut bytes_get byte_one
  small_cast8 digest_at_spec digest_from_spec)
open Refine.RangeKeys.Spec (cut zeros packedLen keyIn Fault)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem ite_spec {α : Type} {c : Prop} [Decidable c] {t e : Result α} {P : α → Prop} (h : c → t ⦃ P ⦄) (h' : ¬ c → e ⦃ P ⦄) :
    (if c then t else e) ⦃ P ⦄ := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem stop {p : Prop} (h : ¬ p) : (ok false : Result Bool) ⦃ r => r = true ↔ p ⦄ := (spec_ok _).2 ⟨nofun, fun c => (h c).elim⟩
theorem set_get {α : Type} [Inhabited α] (l : List α) {i : ℕ} (j : ℕ) (a : α) (h : i < l.length) :
    (l.set i a)[j]! = if j = i then a else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem header_le (g : Group) : 128 + 64 * g.s.n ≤ g.headerLen := by
  unfold Group.headerLen Group.scoresAt Group.rootsAt; omega
theorem front_ge (g : Group) (sh : Shape) : g.headerLen + 7219 ≤ sh.frontLen g := Nat.le_add_right ..
theorem parcel_size {sh : Shape} (h : sh.Fits g) (hs : g.s.Ok) (i l : ℕ) : 1568 ≤ sh.parcelLen g i l ∧ sh.parcelLen g i l < 2 ^ 27 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a, b, -⟩ := h.sizes hs
  unfold Shape.parcelLen packedLen
  split <;> omega
theorem put_ok {y : Checking} (h : y.Ok g) {k : ℕ} (hk : k < g.s.n) {a b : Bytes}
    (hab : a ≠ [] → a.length = y.shape.frontLen g ∧ b.length = y.shape.listedAt g (y.shape.lots g)) :
    Checking.Ok g { y with fronts := y.fronts.set k a, backs := y.backs.set k b } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, by simpa using h5, by simpa using h6, h7, fun j => ?_⟩
  dsimp only
  rw [set_get _ _ _ (by omega), set_get _ _ _ (by omega)]
  split
  exacts [hab, h8 j]
theorem mark_ok {y : Checking} (h : y.Ok g) (k : ℕ) : Checking.Ok g { y with out := y.out.set k true } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, ⟨h6.1, by simpa using h6.2⟩, h7, h8⟩

variable {x : coordinator.Checking}
theorem lens (hx : (checkingOf x).Ok g) : x.lives.val.length = 64 * g.s.n ∧ x.keys.val.length = g.s.n ∧
    x.fronts.val.length = g.s.n ∧ x.backs.val.length = g.s.n ∧ x.out.val.length = g.s.n := by
  obtain ⟨-, h2, h3, -, h5, h6, -⟩ := hx
  simpa [checkingOf] using And.intro h2 (And.intro h3 (And.intro h5 h6))
theorem key_len (hx : (checkingOf x).Ok g) {l : ℕ} (hl : l ∈ g.s.parties) (h : (checkingOf x).Joined l) :
    (x.keys.val[l - 1]!).val.length = 64 * g.s.n := by
  have := mem_parties.1 hl
  rw [← bytes_length, ← owned_get]
  exact (hx.2.2.2.1 _ (Refine.RangeKeys.get_mem (by rw [hx.2.2.1]; omega))).resolve_left h
theorem front_len (hx : (checkingOf x).Ok g) {k : ℕ} (h : (x.fronts.val[k]!).val ≠ []) :
    (x.fronts.val[k]!).val.length = (shapeOf x.shape).frontLen g := by
  rw [← bytes_length, ← owned_get]
  exact (hx.2.2.2.2.2.2.2 k (by rw [checkingOf, owned_get]; exact fun c => h (bytes_eq_nil.1 c))).1
theorem front_nil (k : ℕ) : (checkingOf x).fronts[k]! = [] ↔ (x.fronts.val[k]!).val = [] := by
  rw [checkingOf, owned_get, bytes_eq_nil]

theorem joined_spec (hx : (checkingOf x).Ok g) (l : Usize) (hl : l.val ∈ g.s.parties) :
    x.joined l ⦃ r => r = true ↔ (checkingOf x).Joined l.val ⦄ := by
  have := mem_parties.1 hl
  have := lens hx
  obtain ⟨j, ej, hj⟩ := less l (k := l.val - 1) (by omega)
  unfold coordinator.Checking.joined Checking.Joined
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  simp only [ej, bind_tc_ok, vget x.keys hj (by omega), vempty]
  exact (spec_ok _).2 (by rw [checkingOf, owned_get, Ne, bytes_eq_nil]; simp)
theorem front_spec (hx : (checkingOf x).Ok g) (i : Usize) (hi : i.val ∈ g.s.parties) :
    x.front i ⦃ r => bytes r.val = (checkingOf x).fronts[i.val - 1]! ⦄ := by
  have := mem_parties.1 hi
  have := lens hx
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  unfold coordinator.Checking.front
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  simp only [ej, bind_tc_ok, vget x.fronts hj (by omega)]
  exact (spec_ok _).2 (by rw [checkingOf, owned_get, deref_val])
theorem leave_out_spec (hx : (checkingOf x).Ok g) (i : Usize) (hi : i.val ∈ g.s.parties) :
    x.leave_out i ⦃ y => checkingOf y = (checkingOf x).leaveOut i.val ∧ (checkingOf y).Ok g ⦄ := by
  have := mem_parties.1 hi
  have := lens hx
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  unfold coordinator.Checking.leave_out
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  simp only [ej, bind_tc_ok]
  apply spec_bind (vmut x.fronts j (by omega))
  rintro ⟨_, f⟩ ⟨-, hf⟩
  apply spec_bind (vmut x.backs j (by omega))
  rintro ⟨_, b⟩ ⟨-, hb⟩
  apply spec_bind (vmut x.out j (by omega))
  rintro ⟨_, o⟩ ⟨-, ho⟩
  have e : checkingOf { x with fronts := f (alloc.vec.Vec.new U8), backs := b (alloc.vec.Vec.new U8), out := o true } =
      (checkingOf x).leaveOut i.val := by
    simp only [checkingOf, Checking.leaveOut, hf, hb, ho, hj, owned, List.map_set]; rfl
  exact (spec_ok _).2 ⟨e, e ▸ mark_ok (put_ok hx (by omega) fun c => (c rfl).elim) _⟩

theorem take_spec [X : Ext] (U : At X O grp g) (hx : (checkingOf x).Ok g) (began : (checkingOf x).Began g O)
    (i : Usize) (a b : Slice U8) :
    x.take grp i a b ⦃ r y => (r, checkingOf y) = (checkingOf x).take O g i.val (bytes a.val) (bytes b.val) ∧ (checkingOf y).Ok g ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have big := usize_big
  have hf : (shapeOf x.shape).Fits g := hx.1
  have := lens hx
  generalize hS : Checking.take O g _ _ _ _ = S
  unfold Checking.take at hS
  let y := checkingOf x
  let C : Prop := i.val ∈ g.s.parties ∧ y.Joined i.val ∧ (y.fronts[i.val - 1]! = [] ∧ y.out[i.val - 1]! = false) ∧ (bytes a.val).length = y.shape.frontLen g ∧
    (bytes b.val).length = y.shape.listedAt g (y.shape.lots g) ∧ cut (bytes a.val) 64 64 = backDig O (bytes b.val) ∧
    Sealed O g y.sid i.val (cut y.lives (64 * (i.val - 1)) 64) (bytes a.val)
  unfold coordinator.Checking.take
  rw [began_on U hx began, bind_tc_ok, if_pos rfl]
  refine spec_bind (Pₘ := fun p : coordinator.Checking × Bool => p.1 = x ∧ (p.2 = true ↔ C)) ?_ ?_
  · have halt : ∀ {p : Prop}, ¬ p → (ok (x, false) : Result (coordinator.Checking × Bool)) ⦃ r => r.1 = x ∧ (r.2 = true ↔ p) ⦄ :=
      fun h => (spec_ok _).2 ⟨rfl, nofun, fun c => (h c).elim⟩
    refine ite_spec (fun i1 => ?_) fun c => halt fun d => c (by have := mem_parties.1 d.1; scalar_tac)
    refine ite_spec (fun i2 => ?_) fun c => halt fun d => c (by have := mem_parties.1 d.1; scalar_tac)
    have hi : i.val ∈ g.s.parties := mem_parties.2 ⟨by scalar_tac, by scalar_tac⟩
    have := mem_parties.1 hi
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    obtain ⟨p, ep, hp⟩ := times 64#usize 64 j (by omega)
    obtain ⟨p', ep', hp'⟩ := times 64#usize 64 i (by omega)
    apply spec_bind (joined_spec hx i hi)
    intro t ht
    refine ite_spec (fun c1 => ?_) fun c => halt fun d => c (ht.2 d.2.1)
    simp only [ej, ep, ep', bind_tc_ok, vget x.fronts hj (by omega), vempty, decide_eq_true_eq]
    refine spec_bind ?_ fun t ht => (spec_ok _).2 ⟨rfl, ht⟩
    refine ite_spec (fun c2 => ?_) fun c => stop fun d => c ((front_nil _).1 d.2.2.1.1)
    simp only [vget x.out hj (by omega), bind_tc_ok]
    refine ite_spec (fun c => stop fun d => Bool.false_ne_true (d.2.2.1.2.symm.trans c)) fun c0 => ?_
    apply spec_bind (front_len_spec U.wide U.group hf)
    intro m hm
    refine ite_spec (fun c3 => ?_) fun c => stop fun d => c (by
      have : a.val.length = (shapeOf x.shape).frontLen g := by simpa [y, checkingOf] using d.2.2.2.1
      scalar_tac)
    have la : a.val.length = (shapeOf x.shape).frontLen g := by scalar_tac
    apply spec_bind (lots_spec U.wide U.group hf)
    intro n hn'
    apply spec_bind (listed_at_spec U.wide U.group hf n hn'.le (by rw [hn', Shape.lots]; omega))
    intro z hz
    rw [hn'] at hz
    refine ite_spec (fun c4 => ?_) fun c => stop fun d => c (by
      have : b.val.length = (shapeOf x.shape).listedAt g ((shapeOf x.shape).lots g) := by simpa [y, checkingOf] using d.2.2.2.2.1
      scalar_tac)
    have lb : b.val.length = (shapeOf x.shape).listedAt g ((shapeOf x.shape).lots g) := by scalar_tac
    have := front_ge g (shapeOf x.shape)
    apply spec_bind (label_back_spec U.runs U.wide b)
    intro d hd
    apply spec_bind (digest_at_spec a 64#usize d (by scalar_tac))
    intro u hu
    rw [hd] at hu
    refine ite_spec (fun c5 => ?_) fun c => stop fun d => c (hu.2 d.2.2.2.2.2.1)
    apply spec_bind (vrange x.lives p p' 64 (by omega) (by omega))
    rintro s ⟨hs, -⟩
    refine spec_mono (sealed_spec U x.sid i s a (by omega)) fun r hr => hr.trans ?_
    rw [hs, bytes_cut, hp, hj]
    exact ⟨fun c => ⟨hi, ht.1 c1, ⟨(front_nil _).2 c2, Bool.eq_false_iff.2 c0⟩, by rw [bytes_length]; exact la, by rw [bytes_length]; exact lb, hu.1 c5, c⟩,
      fun c => c.2.2.2.2.2.2⟩
  rintro ⟨x', good⟩ ⟨e, hg⟩
  dsimp only at e hg
  subst x'
  simp only [uncurry_apply_pair]
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨(no hS fun d => c (hg.2 d)), hx⟩
  have hc := hg.1 c
  replace hS := yes hS hc
  have := mem_parties.1 hc.1
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  simp only [ej, bind_tc_ok]
  apply spec_bind (to_vec_spec a)
  intro v hv
  apply spec_bind (vmut x.fronts j (by omega))
  rintro ⟨_, f⟩ ⟨-, hf⟩
  apply spec_bind (to_vec_spec b)
  intro v' hv'
  apply spec_bind (vmut x.backs j (by omega))
  rintro ⟨_, f'⟩ ⟨-, hf'⟩
  have e : checkingOf { x with fronts := f v, backs := f' v' } =
      { y with fronts := y.fronts.set (i.val - 1) (bytes a.val), backs := y.backs.set (i.val - 1) (bytes b.val) } := by
    simp only [y, checkingOf, hf, hf', hj, owned, List.map_set, hv, hv']
  exact (spec_ok _).2 ⟨by rw [hS]; exact congrArg _ e, e ▸ put_ok hx (by omega) fun _ => ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩⟩

theorem fits_spec [X : Ext] (U : At X O grp g) (hx : (checkingOf x).Ok g) (began : (checkingOf x).Began g O)
    (i l : Usize) (pc : Slice U8) :
    x.fits grp i l pc ⦃ r => r = true ↔ (checkingOf x).Fits O g i.val l.val (bytes pc.val) ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have big := usize_big
  have hf : (shapeOf x.shape).Fits g := hx.1
  have := lens hx
  unfold coordinator.Checking.fits
  rw [began_on U hx began, bind_tc_ok, if_pos rfl]
  refine ite_spec (fun c => stop fun d => by have := mem_parties.1 d.1; scalar_tac) fun i1 => ?_
  refine ite_spec (fun c => stop fun d => by have := mem_parties.1 d.1; scalar_tac) fun i2 => ?_
  refine ite_spec (fun c => stop fun d => by have := mem_parties.1 d.2.1; scalar_tac) fun l1 => ?_
  refine ite_spec (fun c => stop fun d => by have := mem_parties.1 d.2.1; scalar_tac) fun l2 => ?_
  refine ite_spec (fun c => stop fun d => d.2.2.1 (congrArg _ c)) fun ne => ?_
  have hi : i.val ∈ g.s.parties := mem_parties.2 ⟨by scalar_tac, by scalar_tac⟩
  have hl : l.val ∈ g.s.parties := mem_parties.2 ⟨by scalar_tac, by scalar_tac⟩
  have := mem_parties.1 hi
  have := mem_parties.1 hl
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨p, ep, hp⟩ := times 64#usize 64 j (by omega)
  obtain ⟨p', ep', hp'⟩ := times 64#usize 64 i (by omega)
  simp only [ej, em, ep, ep', bind_tc_ok, vget x.fronts hj (by omega), vget x.keys hm (by omega), vempty, decide_eq_true_eq]
  refine ite_spec (fun c => stop fun d => d.2.2.2.1 ((front_nil _).2 c)) fun c1 => ?_
  apply spec_bind (joined_spec hx l hl)
  intro t ht
  refine ite_spec (fun c2 => ?_) fun c => stop fun d => c (ht.2 d.2.2.2.2.1)
  apply spec_bind (parcel_len_spec U.wide U.group hf i l hi hl)
  intro n hn'
  refine ite_spec (fun c3 => ?_) fun c => stop fun d => c (by
    have : pc.val.length = (shapeOf x.shape).parcelLen g i.val l.val := by simpa [checkingOf] using d.2.2.2.2.2.1
    scalar_tac)
  have lp : pc.val.length = (shapeOf x.shape).parcelLen g i.val l.val := by scalar_tac
  have := key_len hx hl (ht.1 c2)
  have := front_len hx c1
  have := front_ge g (shapeOf x.shape)
  have := header_le g
  have := parcel_size hf U.group.setting.ok i.val l.val
  apply spec_bind (vrange _ p p' 64 (by omega) (by omega))
  rintro s ⟨hs, ls⟩
  refine spec_mono (named_spec U.runs U.wide _ l s pc (by omega) (by rw [deref_val]; omega) (by rw [Short]; omega)
    (by rw [Short]; omega)) fun r hr => hr.trans ?_
  rw [hs, bytes_cut, hp, hj, deref_val, ← owned_get, ← owned_get]
  exact ⟨fun c => ⟨hi, hl, fun e => ne (UScalar.eq_of_val_eq e), fun e => c1 ((front_nil _).1 e), ht.1 c2,
    by rw [bytes_length]; exact lp, c⟩, fun c => c.2.2.2.2.2.2⟩

theorem convicts_spec [X : Ext] (U : At X O grp g) (hx : (checkingOf x).Ok g) (began : (checkingOf x).Began g O)
    (i l : Usize) (seed : A64) (pc : Slice U8)
    (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) (c1 : (x.fronts.val[i.val - 1]!).val ≠ []) (c2 : (checkingOf x).Joined l.val) :
    x.convicts grp i l seed pc ⦃ b => b = true ↔ (checkingOf x).Convicts O g i.val l.val (bytes seed.val) (bytes pc.val) ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have big := usize_big
  have hf : (shapeOf x.shape).Fits g := hx.1
  have := lens hx
  have := mem_parties.1 hi
  have := mem_parties.1 hl
  have := key_len hx hl c2
  have := front_len hx c1
  have := front_ge g (shapeOf x.shape)
  have := parcel_size hf U.group.setting.ok i.val l.val
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨p, ep, hp⟩ := times 64#usize 64 j (by omega)
  unfold coordinator.Checking.convicts
  simp only [ej, em, ep, bind_tc_ok, vget x.fronts hj (by omega), vget x.keys hm (by omega)]
  apply spec_bind (header_len_spec U.group)
  intro n hn
  apply spec_bind (vto _ n (by omega))
  rintro hd' ⟨hh, lh⟩
  apply spec_bind (U.runs.kemKey seed)
  rintro k ⟨hk, -⟩
  apply spec_bind (label_key_spec U.runs U.wide _)
  intro d hd
  apply spec_bind (digest_at_spec _ p d (by rw [deref_val]; omega))
  intro t ht
  rw [hd, deref_val, deref_val, hk, hp, hj, ← owned_get] at ht
  refine ite_spec (fun c3 => ?_) fun c => stop fun d => c (ht.2 d.1)
  apply spec_bind (fits_spec U hx began i l pc)
  intro u hu
  refine ite_spec (fun c4 => ?_) fun c => stop fun d => c (hu.2 d.2.1)
  have lp : pc.val.length = (shapeOf x.shape).parcelLen g i.val l.val := by simpa [checkingOf] using (hu.1 c4).2.2.2.2.2.1
  apply spec_bind (receive_spec U hf x.sid i l hd' pc seed hi hl (by omega) (by omega))
  intro r hr
  rw [hh, bytes_take, hn, ← owned_get] at hr
  refine spec_mono (core.result.Result.is_err_spec r) fun z hz => ?_
  rcases r with v | e
  · exact ⟨fun c => by simp [hz] at c, fun c => absurd (congrArg Except.toBool hr.1) c.2.2⟩
  · exact ⟨fun _ => ⟨ht.1 c3, hu.1 c4, fun c => by
      have := (congrArg Except.toBool hr).symm.trans c; simp [Except.toBool] at this⟩, fun _ => by simp [hz]⟩

end Refine.Freshet.Prepare.Check
