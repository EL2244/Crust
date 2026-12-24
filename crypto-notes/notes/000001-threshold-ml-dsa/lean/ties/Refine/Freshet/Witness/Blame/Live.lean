import Refine.Freshet.Witness.Blame.Later
import Refine.Freshet.Witness.Honest.Live
/-! # The run with two cheaters, on the crate's calls -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result freshet freshet.prepare
open Refine.RangeKeys (sentTo pack_length)
open Fips204.Keccak (cshake256)
variable {X : Ext} {O : Oracles} {grp : shape.Group} {g : Group} {u : Inputs} {out : Deal}

theorem text_val {x : Bytes} (h : x.length ≤ Usize.max) : bytes (vector (unbytes x)).deref.val = x := by
  rw [deref_val, vector_val (by rwa [unbytes_length]), bytes_unbytes]

theorem blamed (U : On X O grp g) (h : Seven (runOf O g u)) (F : Forged (runOf O g u) out) :
    @Blamed O g X grp u out (answer (runOf O g u) 6) (shows (runOf O g u)) := by
  set R := runOf O g u with hR
  have fair := h.toFair
  have G := greets fair
  have I := h.invites
  have ok : g.s.Ok := fair.ok
  have big := usize_big
  have all : u.S = [1, 2, 3, 4, 5, 6, 7] := h.all
  have ne : u.S ≠ [] := by rw [all]; decide
  have ne5 : ({ u with S := five } : Inputs).S ≠ [] := List.cons_ne_nil _ _
  have w : ∀ l ∈ u.S, (word l).val = l := fun l hl => word_val (by have : l ≤ R.g.s.n := (fair.rising.2 l hl).2; have := fair.ok.2; omega)
  have w5 : ∀ l ∈ five, (word l).val = l := fun l hl => w l (h.honest hl).1
  have w6 : (word 6).val = 6 := word_val (by omega)
  have p6 : 6 ∈ g.s.parties := (h.mem (by omega) (by omega)).2
  have D := Prepare.dealings O g grp U
  have E := Prepare.decisions O g grp U
  have Ck := Prepare.checks O g grp U.at
  have J := Prepare.judges O g grp U.at
  have nil : Slice U8 := (alloc.vec.Vec.new U8).deref
  unfold Blamed
  dsimp only
  refine each_of ne (fun l hl => value_of ((D (u.seed l 1) (u.lasting l) nil).1 (word l))
    (by rw [w l hl]; exact (G.hello l hl).trans (if_pos (h.once l hl)))) (fun _ _ _ _ => trivial) fun x₁ h₁ => ?_
  simp only [Prod.mk.injEq] at h₁
  refine val_of (Ck.1 _).1 fun ls b₁ => ⟨trivial, ?_⟩
  replace b₁ : bytes ls.deref.val = R.lives := by
    rw [deref_val, b₁, texts_owned ok (fun l hl => (h₁ l hl).1.2) fun l _ => vec_fits _]; rfl
  refine each_of ne (fun l hl => value_of ((D (u.seed l 2) (u.lasting l) ls.deref).2.1 (x₁ l).1 u.sh fun _ => (h₁ l hl).2)
    (by rw [(h₁ l hl).1.1, b₁]; exact G.join l hl)) (fun _ _ _ _ => trivial) fun x₂ h₂ => ?_
  simp only [Prod.mk.injEq] at h₂
  refine val_of (value_of (b := (R.opened, R.all R.invite)) ((Ck.1 _).2.2 u.sh ls.deref U.fit) (by
    rw [b₁, texts_owned ok (y := fun l => R.joinKeys l ++ R.joinSig l) (fun l hl => by rw [(h₂ l hl).1.2.1, (h₂ l hl).1.2.2]; rfl)
      fun l hl => by
        have a : (u.sign l (R.joinBody l)).length = 3309 := (h.join l hl).1
        have := fair.ok.2
        rw [(h₂ l hl).1.2.1, (h₂ l hl).1.2.2, List.length_append, G.joinKeys l hl, a]; omega]
    exact I.opens)) fun c₂ ⟨b₂, o₂⟩ => ⟨trivial, ?_⟩
  simp only [Prod.mk.injEq] at b₂
  refine each_of ne (fun l hl => value_of (b := (R.taken [l] l, R.deal l))
    ((D (u.seed l 3) (u.lasting l) (sentTo c₂.2 l)).2.2.2.1 (x₂ l).1 fun _ => (h₂ l hl).2).2 (by
      rw [(h₂ l hl).1.1, bytes_sentTo, b₂.2, show (R.all R.invite)[l - 1]! = R.invite l from on_mem fair.rising _ _ hl, Joined.deal,
        show (R.joined l).draw O g _ (bytes (u.seed l 3).val) (bytes (u.lasting l).val) = _ from I.draw l hl]
      exact (I.seal l hl).trans (if_pos (h.sealed l hl)))) (fun _ _ _ _ => trivial) fun x₃ h₃ => ?_
  simp only [Prod.mk.injEq] at h₃
  have m1 : 1 ∈ u.S := by rw [all]; decide
  have m7 : 7 ∈ u.S := by rw [all]; decide
  have dl : ∀ i ∈ u.S, (if i = 7 then out else dealOf (x₃ i).2) = deals R out i := fun i hi => if_congr Iff.rfl rfl (h₃ i hi).1.2
  have fit : ∀ i ∈ u.S, (R.deal i).front.length ≤ Usize.max ∧ (R.deal i).back.length ≤ Usize.max ∧
      ∀ l, (R.deal i).parcels[l - 1]!.length ≤ Usize.max := fun i hi => by
    rw [← (h₃ i hi).1.2]
    exact ⟨vec_fits _, vec_fits _, fun l => by rw [dealOf, ← bytes_sentTo, bytes_length]; scalar_tac⟩
  have fits : ∀ i ∈ u.S, (deals R out i).front.length ≤ Usize.max ∧ (deals R out i).back.length ≤ Usize.max := fun i hi => by
    unfold deals
    split
    · rw [F.length, F.back.1, ← (Greet.front_facts h.toDeals I (values fair) m1).length]
      exact ⟨(fit 1 m1).1, (fit 7 m7).2.1⟩
    · exact ⟨(fit i hi).1, (fit i hi).2.1⟩
  refine val_of (fold_pure (a := checkingOf) (f := fun c i => (c.take O g i (deals R out i).front (deals R out i).back).2)
    (I := fun c => (checkingOf c).Ok g ∧ (checkingOf c).Began g O) (fun i hi x hx =>
    snd_spec (spec_mono ((Ck.2 x hx.1).1 hx.2 (word i) _ _).1 fun ⟨r, y⟩ ⟨e, hy⟩ =>
      ⟨by rw [w i hi, dl i hi, text_val (fits i hi).1, text_val (fits i hi).2] at e; exact congrArg Prod.snd e, hy,
        (show checkingOf y = _ from congrArg Prod.snd e) ▸ Began.take hx.2 ..⟩)) ⟨o₂, b₂.1 ▸ rfl⟩)
    fun c₃ ⟨b₃, o₃, g₃⟩ => ⟨trivial, ?_⟩
  replace b₃ : checkingOf c₃ = kept R out := by rw [b₃, b₂.1]; rfl
  refine each_of ne5 (P := fun l x => dealtOf x = holds R out l ∧ DealtGood g x) (fun l hl =>
    fold_ok (a := dealtOf) (I := DealtGood g)
      (f := fun x i => Prod.snd <$> x.take O g i (kept R out).fronts[i - 1]! (deals R out i).parcels[l - 1]!) (fun i hi x z hx e => ?_)
      (h₃ l (h.honest hl).1).2 (by rw [(h₃ l (h.honest hl).1).1.1]; exact takes_all h F hl))
    (fun l hl x c => ⟨_, _, rfl, by rw [b₃, c.1]; exact facing_holds h F hl⟩) fun x hx => ?_
  · have mi : i ∈ u.S ∧ (deals R out i).parcels[l - 1]!.length ≤ Usize.max := by
      rcases List.mem_append.1 hi with a | a
      · exact ⟨(h.honest a).1, by rw [deals, if_neg (h.honest a).2.2.2]; exact (fit i (h.honest a).1).2.2 l⟩
      · split at a
        · have := (Check.parcel_size fair.fits ok 7 1).2
          rw [List.mem_singleton.1 a, ‹l = 1›]
          exact ⟨m7, F.parcel.trans_le (by omega)⟩
        · cases a
    refine spec_bind ((Ck.2 c₃ o₃).2.1 (word i) (by rw [w i mi.1]; exact rising_mem fair.rising mi.1)).2.1 fun a ha => ?_
    rw [w i mi.1, b₃] at ha
    obtain ⟨w', e1, e2⟩ : ∃ w', (dealtOf x).take O g i (kept R out).fronts[i - 1]! (deals R out i).parcels[l - 1]! = .ok w' ∧ w'.2 = z := by
      revert e; cases (dealtOf x).take O g i _ _ <;> intro e <;> cases e; exact ⟨_, rfl, rfl⟩
    exact snd_spec (spec_mono (step_of (b := w'.1) (z := w'.2) ((D (u.seed l 3) (u.lasting l) a).2.2.2.2.2.1 x (word i) _ fun _ => hx)
      (by rw [w i mi.1, ha, dl i mi.1, text_val mi.2, e1])) fun _ c => ⟨c.2.1.trans e2, c.2.2⟩)
  refine each_of ne5 (P := fun l y => (checkedOf y.1, bytes y.2.val) = (holds R out l).check ∧ CheckedGood g y.1) (fun l hl =>
    spec_mono ((D (u.seed l 3) (u.lasting l) nil).2.2.2.2.2.2 (x l) (hx l hl).2) fun ⟨a, r⟩ ⟨c, ha⟩ => ⟨(hx l hl).1 ▸ c, ha⟩)
    (fun l _ y c => by
      rw [show bytes y.2.val = _ from congrArg Prod.snd c.1, Dealt.check, holds_verdicts h]; rfl) fun x₄ h₄ => ?_
  refine val_of (fold_pure (a := checkingOf) (f := fun c l => c.judge O g l (holds R out l).check.2)
    (I := fun c => (checkingOf c).Ok g ∧ (checkingOf c).Began g O) (fun l hl x hx =>
    spec_mono ((Ck.2 x hx.1).1 hx.2 (word l) (x₄ l).2.deref nil).2.2 fun y c => by
      rw [w5 l hl, deref_val, show bytes (x₄ l).2.val = _ from congrArg Prod.snd (h₄ l hl).1] at c
      exact ⟨c.1, c.2, c.1 ▸ Began.judge hx.2 ..⟩) ⟨o₃, g₃⟩) fun c₄ ⟨b₄, o₄, g₄⟩ => ?_
  replace b₄ : checkingOf c₄ = heard R out := by rw [b₄, b₃]; rfl
  refine ⟨fun p hp => by rw [show nats c₄.named.val = _ from congrArg Checking.named b₄]; exact (heard_facts h F).2.1 p hp, ?_⟩
  refine val_of (P := fun y => (countedOf y.1, bytes y.2.val) = (counted R out, ask R) ∧ (countedOf y.1).Ok g)
    (spec_bind ((Ck.2 c₄ o₄).2.1 (word 6) (by rw [w6]; exact p6)).2.2 fun c ⟨e, hc⟩ => value_of ((Ck.2 c hc).2.2 u.salt (e ▸ g₄))
      (by rw [e, b₄, w6]; exact count_eq h F)) fun c₅ ⟨b₅, o₅⟩ => ⟨congrArg (·.1.dealers) b₅, ?_⟩
  simp only [Prod.mk.injEq] at b₅
  have g₅ : (countedOf c₅.1).dealt.Began g O := b₅.1 ▸ Began.count (x := (heard R out).leaveOut 6) (b₄ ▸ g₄) (count_eq h F)
  have q₅ : bytes c₅.2.deref.val = ask R := deref_val c₅.2 ▸ b₅.2
  refine each_of ne5 (fun l hl => value_of (b := (echoed R l, echoes R l)) ((E c₅.2.deref (short_of q₅ (by
      rw [ask, List.length_append, fair.salt]; decide))).1 (x₄ l).1 fun _ => (h₄ l hl).2)
    (by rw [show checkedOf (x₄ l).1 = _ from congrArg Prod.fst (h₄ l hl).1, q₅]; exact echo_eq h l)) (fun _ _ _ _ => trivial) fun x₅ h₅ => ?_
  simp only [Prod.mk.injEq] at h₅
  refine val_of (P := fun t => ∀ l, bytes (sentTo t l).val = tags R l) (spec_mono (Ck.1 _).2.1 fun t c l => by
    rw [bytes_sentTo, c, texts_owned ok (fun l hl => (h₅ l hl).1.2) fun l _ => vec_fits _]; rfl) fun t₅ e₅ => ⟨trivial, ?_⟩
  refine each_of ne5 (P := fun l y => bytes y.2.1.val = answer R l) (fun l hl => ?_) (fun _ _ _ _ => trivial) fun x₆ h₆ => ?_
  · obtain ⟨s, cols, e⟩ := spares_eq h hl
    have short : (tags R l).length < 2 ^ 61 := by
      have := hold_five h hl
      have n := fair.ok.2
      unfold Links.hold at this
      split at this
      · cases this
      · omega
    exact spec_mono (value_of ((E (sentTo t₅ l) (short_of (e₅ l) short)).2.1 (x₅ l).1 fun _ => (h₅ l hl).2)
      (by rw [(h₅ l hl).1.1, e₅]; exact e)) fun y c => congrArg (·.2.1) c.1
  have six : ∀ l ∈ five ++ [6], l ≠ 6 → l ∈ five := fun l hl n => (List.mem_append.1 hl).resolve_right (by simpa using n)
  refine val_of (value_of (b := judging R out) ((J.1 c₅.1 _ (u.seed 0 6) o₅).2 g₅) (by
    rw [b₅.1, texts_owned ok (y := answer R) (fun l hl => by split; exacts [‹l = 6› ▸ rfl, h₆ l (six l hl ‹_›)]) fun l hl => by
      split
      · have := vec_fits (x₆ 1).2.1
        rw [h₆ 1 List.mem_cons_self] at this
        simp only [answer, pack_length, List.length_append, given_length,
          Refine.RangeKeys.Honest.length_flatMap fun i _ => (opens_on h i).1 _] at this ⊢
        exact this
      · exact vec_fits _]
    exact opens_eq h F _)) fun j ⟨b₆, o₆⟩ => ⟨trivial, ?_⟩
  have g₆ : (judgingOf j).counted.dealt.Began g O := b₆ ▸ Began.spares (b₅.1 ▸ g₅) (opens_eq h F [])
  have dl : nats j.counted.dealers.val = five := congrArg (·.counted.dealers) b₆
  have ll : j.counted.dealers.val.length = 5 := by rw [← nats_length, dl]; rfl
  refine val_of (P := fun es => es.map examinedOf = results R out ∧ ∀ z ∈ es, z.deal = j.counted.deal) (map_keeps fun k hk => by
    have hk := List.mem_range.1 hk
    have := (J.2 j o₆).2.1 (word k) g₆ (by rw [word_val (by omega), ll]; exact hk)
    rwa [word_val (by omega), b₆] at this) fun es ⟨e₆, d₆⟩ => ⟨trivial, ?_⟩
  have ev : (vector es).deref.val = es := by
    rw [deref_val, vector_val (by rw [← List.length_map examinedOf, e₆]; show 5 ≤ _; omega)]
  have fit {y : coordinator.Judging} {fs : List coordinator.Examined} (a : fs.map examinedOf = results R out)
      (b : nats y.counted.dealers.val = five) : fs.map (·.dealer) = y.counted.dealers.val := nats_inj (by
    rw [b, nats, List.map_map]
    exact (List.map_map (f := examinedOf) (g := Examined.dealer)).symm.trans (congrArg (List.map Examined.dealer) a))
  obtain ⟨s1, s2, s3, s4⟩ := settles h F
  refine val_of (((J.2 j o₆).2.2.1 (vector es).deref).2.1 (word 6) (by rw [w6]; exact p6)) fun d hd => ?_
  rw [ev, e₆, w6, s1] at hd
  refine ⟨hd, val_of (((J.2 j o₆).2.2.1 (vector es).deref).2.2 (word 6) d.deref _ g₆ (ev.symm ▸ ⟨fit e₆ dl, d₆⟩)
    (by rw [deref_val, ← nats_length, hd]; decide)) fun ⟨j', fs⟩ ⟨c, o₇, m₇⟩ => ?_⟩
  have g₇ : (judgingOf j').counted.dealt.Began g O := (show judgingOf j' = _ from congrArg Prod.fst c) ▸ Began.settle g₆ ..
  rw [b₆, ev, e₆, w6, deref_val, hd, text_val (by
    have := Judges.showing_lt fair.fits fair.ok; rw [shows_length h]; omega)] at c
  obtain ⟨c1, c2⟩ := Prod.mk.inj (c.trans s2)
  have named : nats j'.counted.dealt.named.val = (last R out).counted.dealt.named := congrArg (·.counted.dealt.named) c1
  refine ⟨fun p hp => named ▸ s3 p hp, ?_⟩
  obtain ⟨p, e, a, b⟩ := s4 (bytes (u.seed 0 7).val)
  have fv : (vector fs.val).val = fs.val := vector_val fs.property
  refine val_of (value_of (b := p) ((J.2 j' o₇).2.2.2 (vector fs.val) (u.seed 0 7) g₇ (fv.symm ▸ m₇))
    (by rw [fv, c1, c2]; exact e)) fun y ⟨ey, _⟩ => ⟨?_, trivial⟩
  subst ey
  exact ⟨a, fun p hp => (show nats y.1.counted.dealt.named.val = _ from b) ▸ s3 p hp⟩

theorem blameLive : BlameLive := fun hw => by
  obtain ⟨grp, g, M, -, l⟩ := Honest.made (G := cshake256) (n := 7#usize) hw ⟨by decide, by decide⟩ rfl expands
  obtain ⟨x, -, -, -, -, -, -, -, U, n, hs, -⟩ := id M
  have n : g.s = ⟨7⟩ := congrArg Setting.mk n
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all U.group.setting.ok (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg l).toDeals, n, S.trans (by rw [n]; rfl), fun _ _ _ => rfl⟩
  obtain ⟨out, F⟩ := forged h
  exact ⟨_, _, grp, g, u, Honest.hashed fun _ _ => rfl, M, hf, S, sh, out, _, _, blamed U h F⟩

end Refine.Freshet.Prepare.Blame
