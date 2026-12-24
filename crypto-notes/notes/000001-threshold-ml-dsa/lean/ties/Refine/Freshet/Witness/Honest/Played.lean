import Refine.Freshet.Witness.Honest.Voted
import Refine.Freshet.Proof.Prepare.All
/-! # The honest run, carried to the crate call by call -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide Gives sentTo)
open Refine.RangeKeys.Spec (pack)
open freshet.prepare
variable {X : Ext} {O : Oracles} {grp : shape.Group} {g : Group} {u : Inputs} {v : View}

theorem tags_short {R : Run} (h : R.Fair) (G : R.Greets) (d : Bytes) {l : ℕ} (hl : l ∈ R.S) : (R.tags d l).length < 2 ^ 61 := by
  have := G.hold d l hl
  have n := h.ok.2
  unfold Links.hold at this
  split at this
  · cases this
  · omega
theorem nats_inj {ty : UScalarTy} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h

theorem mem_owned {l : List (alloc.vec.Vec U8)} {x} (h : x ∈ l) : bytes x.val ∈ owned l := List.mem_map_of_mem h

theorem played [Lock] (U : On X O grp g) (h : (runOf O g u).Vouches) (hv : v.Fair g u) {given : Prop → Prop → Prop} {A : Prop}
    (join : ∀ c r : Prop, (c → r) → (A → c) → given c r) (hA : A → Calm O g u v) :
    @Played O g u v _ X given grp (runOf O g u).ended := by
  have vote := fun T t x k => voted (T := T) (t := t) (x := x) (k := k) ⟨U.wide, U.runs, U.group.setting⟩ h.toDeals hv join hA
  set R := runOf O g u with hR
  obtain ⟨G, I, V, L, C, S, W, P, T, H, -⟩ := facts h.toDeals
  have K := cards h T
  have fair := h.toFair
  have ok : g.s.Ok := fair.ok
  obtain ⟨s1, s2, s3, s4, s5⟩ := fair.sizes
  have big := usize_big
  have ne : u.S ≠ [] := List.ne_nil_of_length_pos (show 0 < R.S.length by omega)
  have mem : ∀ l ∈ u.S, l ∈ g.s.parties := fun l hl => rising_mem fair.rising hl
  have w : ∀ l ∈ u.S, (word l).val = l := fun l hl => word_val (by have : l ≤ R.g.s.n := (fair.rising.2 l hl).2; omega)
  have D := Prepare.dealings O g grp U
  have E := Prepare.decisions O g grp U
  have Ck := Prepare.checks O g grp U.at
  have J := Prepare.judges O g grp U.at
  have Tb := Prepare.tabulates O g grp U.at
  have nil : Slice U8 := (alloc.vec.Vec.new U8).deref
  have own {y : ℕ → alloc.vec.Vec U8} {z : ℕ → Bytes} (e : ∀ l ∈ u.S, bytes (y l).val = z l) :
      owned (texts g u fun l => bytes (y l).val).val = R.all z := texts_owned ok e fun l _ => vec_fits _
  unfold Played
  dsimp only
  -- Hello and Join
  refine each_of ne (fun l hl => value_of ((D (u.seed l 1) (u.lasting l) nil).1 (word l))
    (by rw [w l hl]; exact (G.hello l hl).trans (if_pos (h.once l hl)))) (fun _ _ _ c => c.2) fun x₁ h₁ => ?_
  simp only [Prod.mk.injEq] at h₁
  refine val_of (Ck.1 _).1 fun ls b₁ => ⟨trivial, ?_⟩
  replace b₁ : bytes ls.deref.val = R.lives := by rw [deref_val, b₁, own fun l hl => (h₁ l hl).1.2]; rfl
  refine each_of ne (fun l hl => value_of ((D (u.seed l 2) (u.lasting l) ls.deref).2.1 (x₁ l).1 u.sh fun _ => (h₁ l hl).2)
    (by rw [(h₁ l hl).1.1, b₁]; exact G.join l hl)) (fun _ _ _ c => c.2) fun x₂ h₂ => ?_
  simp only [Prod.mk.injEq] at h₂
  refine val_of (value_of (b := (R.opened, R.all R.invite)) ((Ck.1 _).2.2 u.sh ls.deref U.fit) (by
    rw [b₁, texts_owned ok (y := fun l => R.joinKeys l ++ R.joinSig l) (fun l hl => by rw [(h₂ l hl).1.2.1, (h₂ l hl).1.2.2]; rfl)
      fun l hl => by
        have a : (u.sign l (R.joinBody l)).length = 3309 := (h.join l hl).1
        rw [(h₂ l hl).1.2.1, (h₂ l hl).1.2.2, List.length_append, G.joinKeys l hl, a]; omega]
    exact I.opens)) fun c₂ ⟨b₂, o₂⟩ => ⟨o₂, ?_⟩
  simp only [Prod.mk.injEq] at b₂
  -- Deal
  refine each_of ne (fun l hl => value_of ((D (u.seed l 3) (u.lasting l) (sentTo c₂.2 l)).2.2.2.1 (x₂ l).1 fun _ => (h₂ l hl).2).1
    (by rw [(h₂ l hl).1.1, bytes_sentTo, b₂.2, show (R.all R.invite)[l - 1]! = R.invite l from on_mem fair.rising _ _ hl]
        exact I.draw l hl)) (fun _ _ _ c => ⟨c.2, c.1⟩) fun d hd => ?_
  refine each_of ne (fun l hl => value_of ((D (u.seed l 3) (u.lasting l) nil).2.2.2.2.1 (d l) fun _ => (hd l hl).2)
    (by rw [(hd l hl).1]; exact (I.seal l hl).trans (if_pos (h.sealed l hl)))) (fun _ _ _ c => c.2) fun x₃ h₃ => ?_
  simp only [Prod.mk.injEq] at h₃
  have fr : ∀ i ∈ u.S, bytes (x₃ i).2.front.deref.val = R.front i ∧ bytes (x₃ i).2.back.deref.val = (R.dealing i).back ∧
      ∀ l ∈ u.S, bytes (sentTo (x₃ i).2.parcels l).val = R.parcel i l := fun i hi =>
    ⟨deref_val _ ▸ congrArg Deal.front (h₃ i hi).1.2, deref_val _ ▸ congrArg Deal.back (h₃ i hi).1.2, fun l hl => by
      rw [bytes_sentTo, show owned (x₃ i).2.parcels.val = _ from congrArg Deal.parcels (h₃ i hi).1.2]; exact parties_at _ (mem l hl)⟩
  refine val_of (fold_pure (a := checkingOf) (f := fun c i => (c.take O g i (R.front i) (R.dealing i).back).2)
    (I := fun c => (checkingOf c).Ok g ∧ (checkingOf c).Began g O) (fun i hi x hx =>
    snd_spec (spec_mono ((Ck.2 x hx.1).1 hx.2 (word i) (x₃ i).2.front.deref (x₃ i).2.back.deref).1 fun ⟨r, y⟩ ⟨e, hy⟩ =>
      ⟨by rw [w i hi, (fr i hi).1, (fr i hi).2.1] at e; exact congrArg Prod.snd e, hy,
        (show checkingOf y = _ from congrArg Prod.snd e) ▸ Began.take hx.2 ..⟩)) ⟨o₂, b₂.1 ▸ rfl⟩) fun c₃ ⟨b₃, o₃, g₃⟩ => ⟨o₃, ?_, ?_⟩
  · intro i hi l hl n
    obtain ⟨r, e, c⟩ := spec_imp_exists (((Ck.2 c₃ o₃).1 g₃ (word i) (sentTo (x₃ i).2.parcels l) nil).2.1 (word l))
    rw [w i hi, w l hl, (fr i hi).2.2 l hl, b₃, b₂.1] at c
    rw [e, c.2 (C.takes ▸ C.fits i hi l hl n)]
  replace b₃ : checkingOf c₃ = R.checking := by rw [b₃, b₂.1]; exact C.takes
  -- Check
  refine each_of ne (P := fun l y => (checkedOf y.1, bytes y.2.val) = (R.checked l, R.verdicts) ∧ CheckedGood g y.1) (fun l hl =>
    spec_bind (fold_ok (a := dealtOf) (I := DealtGood g) (z := R.taken R.S l)
      (f := fun x i => Prod.snd <$> x.take O g i (R.front i) (R.parcel i l)) (fun i hi x z hx e => ?_) (h₃ l hl).2
      (by rw [(h₃ l hl).1.1]; exact C.receives l hl)) fun y ⟨e, hy⟩ =>
        spec_mono ((D (u.seed l 3) (u.lasting l) nil).2.2.2.2.2.2 y hy) fun ⟨a, r⟩ ⟨c, ha⟩ => ⟨c.trans (e ▸ C.check l), ha⟩)
    (fun _ _ _ c => ⟨c.2, congrArg Prod.snd c.1⟩) fun x₄ h₄ => ?_
  · refine spec_bind ((Ck.2 c₃ o₃).2.1 (word i) (by rw [w i hi]; exact mem i hi)).2.1 fun a ha => ?_
    rw [w i hi, b₃, show R.checking.fronts[i - 1]! = R.front i from on_mem fair.rising _ _ hi] at ha
    obtain ⟨w', e1, e2⟩ : ∃ w', (dealtOf x).take O g i (R.front i) (R.parcel i l) = .ok w' ∧ w'.2 = z := by
      revert e; cases (dealtOf x).take O g i (R.front i) (R.parcel i l) <;> intro e <;> cases e; exact ⟨_, rfl, rfl⟩
    exact snd_spec (spec_mono (step_of (b := w'.1) (z := w'.2) ((D (u.seed l 3) (u.lasting l) a).2.2.2.2.2.1 x (word i)
      (sentTo (x₃ i).2.parcels l) fun _ => hx) (by rw [w i hi, ha, (fr i hi).2.2 l hl, e1])) fun _ c => ⟨c.2.1.trans e2, c.2.2⟩)
  simp only [Prod.mk.injEq] at h₄
  refine val_of (P := fun y => (countedOf y.1, bytes y.2.val) = (R.counted, R.dealReq) ∧ (countedOf y.1).Ok g)
    (spec_bind (fold_pure (a := checkingOf) (f := fun c l => c.judge O g l R.verdicts)
      (I := fun c => (checkingOf c).Ok g ∧ (checkingOf c).Began g O) (fun l hl x hx =>
      spec_mono ((Ck.2 x hx.1).1 hx.2 (word l) (x₄ l).2.deref nil).2.2 fun y c => by
        rw [w l hl, deref_val, (h₄ l hl).1.2] at c; exact ⟨c.1, c.2, c.1 ▸ Began.judge hx.2 ..⟩) ⟨o₃, g₃⟩)
      fun c ⟨e, hc⟩ => value_of ((Ck.2 c hc.1).2.2 u.salt hc.2) (by rw [e, b₃, foldl_same _ C.judge]; exact C.count))
    fun c₅ ⟨b₅, o₅⟩ => ⟨o₅, ?_⟩
  simp only [Prod.mk.injEq] at b₅
  -- The deal and the spares
  have q₅ : bytes c₅.2.deref.val = R.dealReq := deref_val c₅.2 ▸ b₅.2
  refine each_of ne (fun l hl => value_of ((E c₅.2.deref (short_of q₅ (by
      rw [Run.dealReq, List.length_append, fair.salt, Refine.Nilas.byteList, List.length_map]; omega))).1 (x₄ l).1 fun _ => (h₄ l hl).2)
    (by rw [(h₄ l hl).1.1, q₅]; exact C.echo l hl)) (fun _ _ _ c => c.2) fun x₅ h₅ => ?_
  simp only [Prod.mk.injEq] at h₅
  have tags {y : ℕ → alloc.vec.Vec U8} {dg : Bytes} (e : ∀ l ∈ u.S, bytes (y l).val = (R.links l).echo O dg) :
      coordinator.relay grp (texts g u fun l => bytes (y l).val) ⦃ t => ∀ l, bytes (sentTo t l).val = R.tags dg l ⦄ :=
    spec_mono (Ck.1 _).2.1 fun t c l => by rw [bytes_sentTo, c, own e]; rfl
  refine val_of (tags fun l hl => (h₅ l hl).1.2) fun t₅ e₅ => ⟨trivial, ?_⟩
  refine each_of ne (fun l hl => value_of ((E (sentTo t₅ l) (short_of (e₅ l) (tags_short fair G _ hl))).2.1 (x₅ l).1
    fun _ => (h₅ l hl).2) (by rw [(h₅ l hl).1.1, e₅]; exact S.spares l hl)) (fun _ _ _ c => ⟨c.2, congrArg Prod.fst c.1⟩) fun x₆ h₆ => ?_
  simp only [Prod.mk.injEq] at h₆
  refine val_of (value_of (b := R.judging) ((J.1 c₅.1 _ (u.seed 0 6) o₅).2
    (show (countedOf c₅.1).dealt.Began g O from b₅.1 ▸ rfl)) (by rw [b₅.1, own fun l hl => (h₆ l hl).1.2.1]; exact S.opens))
    fun j ⟨b₆, o₆⟩ => ⟨⟨o₆, b₆⟩, ?_⟩
  have dl : nats j.counted.dealers.val = R.S := congrArg (·.counted.dealers) b₆
  have g₆ : (judgingOf j).counted.dealt.Began g O := b₆ ▸ rfl
  have ll : j.counted.dealers.val.length = R.S.length := by rw [← dl, nats_length]
  refine val_of (P := fun es => es.map examinedOf = R.examined ∧ ∀ z ∈ es, z.deal = j.counted.deal) (spec_bind (J.2 j o₆).1 fun n hn => by
    rw [hn, ll, ← examined_eq S]
    exact map_keeps fun k hk => by
      have hk := List.mem_range.1 hk
      have := (J.2 j o₆).2.1 (word k) g₆ (by rw [word_val (by omega), ll]; exact hk)
      rwa [word_val (by omega), b₆] at this) fun es ⟨e₆, d₆⟩ => ⟨e₆, ?_, ?_⟩
  all_goals
    have ev : (vector es).val = es := vector_val (by
      rw [← List.length_map examinedOf, e₆, Run.examined, List.length_map]; omega)
    have fit : Matches j (vector es).val := ⟨nats_inj (by
      rw [dl, ev, nats, List.map_map]
      exact (List.map_map (f := examinedOf) (g := Examined.dealer)).symm.trans
        ((congrArg (List.map Examined.dealer) e₆).trans ((List.map_map ..).trans (List.map_id _)))), ev.symm ▸ d₆⟩
  · refine ⟨?_, fun l hl => ⟨?_, fun Z sub => ?_⟩⟩
    · obtain ⟨r, e, c⟩ := spec_imp_exists ((Prepare.exposes O g grp U.at j o₆ g₆).1 (vector es).deref (by rwa [deref_val]))
      have many : 2 * g.s.f ≤ R.S.length := by
        have a : g.s.t ≤ R.S.length := fair.quorum
        have b : 4 ≤ g.s.n := fair.ok.1
        unfold Setting.t Setting.f at a; unfold Setting.f; omega
      rw [deref_val, ev, e₆, b₆, Judging.short, List.filter_eq_nil_iff.2 fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact fun d => (of_decide_eq_true d).2 many] at c
      rw [e, alloc.vec.Vec.ext r (.new U8) (List.map_eq_nil_iff.1 (c.trans (ite_self _)))]
    swap
    · obtain ⟨y, ey, -⟩ := W l hl _ sub
      have bz : Refine.Nilas.byteList (nats Z.val) = bytes Z.val := by
        rw [Refine.Nilas.byteList, nats, List.map_map]
        exact List.map_congr_left fun c _ => Fin.ext (Nat.mod_eq_of_lt (by scalar_tac))
      have : (nats Z.val).length ≤ R.g.s.n := sub.length_le.trans s4
      rw [bz] at ey
      exact val_of (value_of ((E Z (by rw [nats_length] at this; unfold Short; omega)).2.2.1 (x₆ l).1 fun _ => (h₆ l hl).2).1
        (by rw [(h₆ l hl).1.1]; exact ey)) fun r c => ⟨c.1 ▸ ey, trivial⟩
    obtain ⟨r, e, c⟩ := spec_imp_exists (((J.2 j o₆).2.2.1 (vector es).deref).2.1 (word l) (by rw [w l hl]; exact mem l hl))
    rw [deref_val, ev, e₆, disputes, List.filter_eq_nil_iff.2 fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp] at c
    rw [e, alloc.vec.Vec.ext r (.new U8) (List.map_eq_nil_iff.1 c)]
  -- The plan
  refine val_of (value_of (b := (R.planned, R.planReq)) ((J.2 j o₆).2.2.2 (vector es) (u.seed 0 7) g₆ fit)
    (by rw [b₆, ev, e₆]; exact P.plan)) fun p ⟨b₇, o₇⟩ => ⟨o₇, ?_⟩
  simp only [Prod.mk.injEq] at b₇
  have q₇ : bytes p.2.deref.val = R.planReq := deref_val p.2 ▸ b₇.2
  refine each_of ne (fun l hl => value_of ((E p.2.deref (short_of q₇ (P.short.trans (by norm_num)))).2.2.1 (x₆ l).1
    fun _ => (h₆ l hl).2).2 (by rw [(h₆ l hl).1.1, q₇]; exact P.echo l hl)) (fun _ _ _ c => c.2) fun x₇ h₇ => ?_
  simp only [Prod.mk.injEq] at h₇
  refine val_of (tags fun l hl => (h₇ l hl).1.2) fun t₇ e₇ => ⟨trivial, ?_⟩
  refine each_of ne (fun l hl => value_of ((E (sentTo t₇ l) (short_of (e₇ l) (tags_short fair G _ hl))).2.2.2.1 (x₇ l).1
    fun _ => (h₇ l hl).2) (by rw [(h₇ l hl).1.1, e₇]; exact P.opens l hl)) (fun _ _ _ c => c.2) fun x₈ h₈ => ?_
  simp only [Prod.mk.injEq] at h₈
  -- The table
  refine val_of (value_of (b := R.tabling) ((Tb _).1 p.1 (u.seed 0 8) o₇
    (show (coPlannedOf p.1).counted.dealt.Began g O from b₇.1 ▸ rfl)) (by rw [b₇.1, own fun l hl => (h₈ l hl).1.2]; exact P.tabling))
    fun t ⟨b₈, o₈⟩ => ⟨⟨o₈, b₈⟩, ?_⟩
  have g₈ : (tablingOf t).planned.counted.dealt.Began g O := b₈ ▸ rfl
  have few : R.supply < 2 ^ 20 := by have := L.supply.1; have := L.sizes.2.1; omega
  refine val_of (P := fun es => owned es = (List.range R.supply).map fun v => (R.entry v).bytes)
    (spec_bind ((Tb (texts g u fun _ => [])).2.1 t o₈).1 fun n hn => by
      rw [hn, b₈, show R.tabling.nonces g = R.supply from T.nonces]
      exact map_spec fun v hv => by
        have hv := List.mem_range.1 hv
        have := ((Tb (texts g u fun _ => [])).2.1 t o₈).2.2.1 (word v) u.shifts g₈
          (by rw [word_val (by omega), b₈]; exact hv.trans_eq T.nonces.symm) fair.shifts
        rw [word_val (by omega), b₈] at this
        exact spec_mono this fun r c => c.trans (T.entry v hv).1) fun en e₈ => ⟨trivial, ?_⟩
  have ev : (vector en).deref.val = en := by
    rw [deref_val, vector_val (by rw [← List.length_map fun s : alloc.vec.Vec U8 => bytes s.val, ← owned, e₈]; simp; omega)]
  refine val_of (value_of (b := (R.table, R.lastReq)) (((Tb (vector en).deref).2.1 t o₈).2.2.2 g₈ fun x hx => by
      obtain ⟨v, hv, c⟩ := List.mem_map.1 (e₈ ▸ mem_owned (ev ▸ hx))
      rw [← bytes_length, ← c, (T.entry v (List.mem_range.1 hv)).2]; norm_num)
    (by rw [b₈, ev, e₈]; exact T.close)) fun tb ⟨b₉, o₉⟩ => ⟨⟨o₉, congrArg Prod.fst b₉⟩, ?_⟩
  simp only [Prod.mk.injEq] at b₉
  -- Vouch, load and the card
  have col : ∀ l ∈ u.S, owned (texts g u fun i => bytes (sentTo (x₆ i).2.2 l).val).val = R.all (R.covered · l) := fun l hl =>
    texts_owned ok (fun i hi => by rw [bytes_sentTo, (h₆ i hi).1.2.2]; exact parties_at _ (mem l hl)) fun i _ => by
      rw [bytes_length]; scalar_tac
  refine each_of ne (fun l hl => value_of ((Prepare.vouches O g grp U tb.2.deref).1 (x₈ l).1 _ (u.seed l 9) (u.lasting l)
      (fun _ => (h₈ l hl).2) fun c hc => by
        obtain ⟨i, -, e⟩ := List.mem_map.1 (col l hl ▸ mem_owned hc)
        refine short_of e.symm ?_
        split
        · exact (H.short i l).trans (by norm_num)
        · simp)
    (by rw [(h₈ l hl).1.1, deref_val, b₉.2, col l hl]; exact H.vouch l hl)) (fun _ _ _ c => ⟨c.2, c.1⟩) fun y hy => ?_
  have ty : ∀ l ∈ u.S, tableOf (y l).table = R.table := fun l hl => congrArg Finished.table (hy l hl).1
  refine each_of ne (P := fun l a => HoldingGood R.table a ∧ load R.table (R.done l).holding = .ok (holdingOf a)) (fun l hl => ?_)
    (fun _ _ _ c => c) fun held hh => ?_
  · obtain ⟨z, hz⟩ := H.load l hl
    refine spec_mono (value_of (((Refine.Freshet.votes O).2.2 (y l).table U.wide U.runs (hy l hl).2).1 (y l).holding)
      (by rw [ty l hl, show bytes (y l).holding.val.val = _ from congrArg Finished.holding (hy l hl).1]; exact hz)) fun a c => ?_
    exact ⟨ty l hl ▸ c.2, c.1 ▸ hz⟩
  refine val_of (value_of (b := R.card) ((Tb _).2.2 tb.1 u.count o₉) (by
    rw [b₉.1, texts_owned ok (y := fun l => R.sign l R.body)
      (fun l hl => by rw [show bytes (y l).body.val = R.body from congrArg Finished.body (hy l hl).1]; rfl) fun l hl => by
        have a : (u.sign l R.body).length = 3309 := (h.vouch l hl).1
        rw [show bytes (y l).body.val = R.body from congrArg Finished.body (hy l hl).1, a]; omega]
    exact K.card)) fun k ⟨bk, _⟩ => ⟨bk, ?_⟩
  have qk : bytes k.deref.val = R.card := deref_val k ▸ bk
  exact val_of (value_of (b := ⟨R.table.tab, R.terms⟩) (((Refine.Freshet.cards O g.s grp.setting ⟨U.wide, U.runs, U.group.setting⟩).1 k.deref
    (short_of qk (K.check.2.trans (by norm_num)))).2 grp.members u.count (U.group.members ▸ U.fit)) (by rw [qk, U.group.members]; exact K.check.1))
    fun c ⟨ec, hc⟩ => ⟨⟨hc, ec⟩, vote _ _ _ _ ⟨o₉, b₉.1⟩ (fun l hl => ⟨(hy l hl).2, ty l hl⟩) hh ⟨hc, ec⟩⟩

theorem codeRuns : CodeRuns := fun _ _ _ _ _ _ U hs hf hv => ran hs hf (A := False) (fun _ _ h _ => h) False.elim fun h =>
  ⟨good h, played U h hv (A := False) (fun _ _ h _ => h) False.elim⟩

end Refine.Freshet.Prepare.Honest
