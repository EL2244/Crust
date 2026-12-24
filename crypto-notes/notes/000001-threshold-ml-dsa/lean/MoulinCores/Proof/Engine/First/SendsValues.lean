import MoulinCores.Proof.Engine.First.SendsTables
import MoulinCores.Proof.Engine.SimLatePoints

/-! # The messages of the client are those of the game, up to the shifts -/
noncomputable section
namespace MoulinCores.Run.Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Over Core Client
open Wire.First (Lot Label Tag Twin Named tagKey tagOf)
open First (desk replies moved)

theorem pad_sum {H A : Type} [Fintype H] [LinearOrder H] [AddCommGroup A] {O : Finset H} (X : H → A) {i j : H} (hi : i ∈ O) (hj : j ∈ O) :
    X j + ∑ u ∈ O.erase j, signed j u (∑ l with l ≠ i ∧ s(j, u) = s(l, i), -signed l i (X l)) = if i = j then ∑ u ∈ O, X u else 0 := by
  split_ifs with e
  · subst e
    rw [← add_sum_erase O X hi]
    refine congrArg _ (sum_congr rfl fun u hu => ?_)
    have ne := ne_of_mem_erase hu
    rw [sum_eq_single_of_mem u (mem_filter.2 ⟨mem_univ _, ne, Sym2.eq_swap⟩) fun l hl hne => absurd ((mem_filter.1 hl).2.2) fun z => ?_,
      neg_eq_of_add_eq_zero_right (Proof.Pad.signed_swap ne (X u)), Proof.Pad.signed_signed]
    rcases Sym2.eq_iff.1 z with z | z
    exacts [ne z.2, hne z.2.symm]
  · rw [sum_eq_single_of_mem i (mem_erase.2 ⟨e, hi⟩) fun u _ hu => ?_,
      sum_eq_single_of_mem j (mem_filter.2 ⟨mem_univ _, Ne.symm e, rfl⟩) fun l hl hne => absurd ((mem_filter.1 hl).2.2) fun z => ?_]
    · unfold signed; split_ifs <;> simp
    · rcases Sym2.eq_iff.1 z with z | z
      exacts [hne z.1.symm, e z.1.symm]
    · rw [sum_eq_zero fun l hl => absurd ((mem_filter.1 hl).2.2) fun z => ?_, Proof.Pad.signed_zero]
      rcases Sym2.eq_iff.1 z with z | z
      exacts [hu z.2, e z.1.symm]

variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
  {k₀ k : p.Party → F.Weights} {s : First.Copy F C C'} {V : Wire.Desk F.rings} {B : Wire.First.Desk F.rings} {key : Key} {j : p.Party}

theorem naming_holds (n extra a) : (s.naming n extra a).holds = s.base.orders[n]?.elim s.base.named fun o => holds o s.base.named (outs s.base n) a := by
  have : ((s.record n).bind fun y => y.2.first.map (·.2)).getD 0 = outs s.base n := by
    unfold First.Copy.record outs
    rcases s.base.name n with _ | rid
    · rfl
    · simp only [Option.bind_some]; rcases s.base.func.records rid with _ | b <;> rfl
  simp only [First.Copy.naming, this]
theorem naming_tag (n extra) (a : F.Index) (v) : (s.naming n extra a).tag v = ((default, fun l => outs s.base n .low (a, v) l + (s.shift (n, a) v).1),
    (default, fun l => outs s.base n .high (a, v) l + (s.shift (n, a) v).2)) := by
  have : ((s.record n).bind fun y => y.2.first.map (·.2)).getD 0 = outs s.base n := by
    unfold First.Copy.record outs
    rcases s.base.name n with _ | rid
    · rfl
    · simp only [Option.bind_some]; rcases s.base.func.records rid with _ | b <;> rfl
  simp only [First.Copy.naming, this, a.2, dite_true, Fin.eta]
theorem shift_eq' (a : Name) (v) : s.shift a v = s.moveTag a v + replies ((s.base.name a.1).elim 0 (ownTau s.base)) a.2 v := by
  have z : replies (0 : F.Values) a.2 v = 0 := by unfold replies; split_ifs <;> rfl
  unfold First.Copy.shift First.Copy.record ownTau
  rcases s.base.name a.1 with _ | rid
  · exact congrArg _ z.symm
  · simp only [Option.bind_some, Option.elim_some]; rcases s.base.func.records rid with _ | b
    exacts [congrArg _ z.symm, rfl]
theorem at_named (bd : Boards s V B) {n extra} (h : s.more.named n = some extra) (a) : B.at' (some n) a = s.naming n extra a := by
  simp only [Wire.First.Desk.at', (bd.named n).1, h, Option.map_some, Option.elim_some]
theorem at_extra (bd : Boards s V B) (n a) : (B.at' (some n) a).blind = ((desk s.base.toFront s.more).at' (some n) a).blind ∧
    (B.at' (some n) a).screen = ((desk s.base.toFront s.more).at' (some n) a).screen ∧
    (B.at' (some n) a).factor = ((desk s.base.toFront s.more).at' (some n) a).factor := by
  simp only [Wire.First.Desk.at', (bd.named n).1, desk]
  rcases s.more.named n with _ | e <;> exact ⟨rfl, rfl, rfl⟩
theorem at_key (bd : Boards s V B) {n} (h : s.more.named n ≠ none) : (B.at' none 0).tagKey = s.more.key.tagKey ∧ (B.at' none 0).sigma = s.more.key.sigma ∧
    (B.at' none 0).holds.s₁ = s.base.named.s₁ ∧ (B.at' none 0).holds.s₂ = s.base.named.s₂ ∧ (B.at' none 0).holds.gamma = s.base.named.gamma := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (bd.key.2 n h)
  simpa only [Wire.First.Desk.at', he, Option.elim_some] using (bd.key.1 e he).2
theorem requests_eq (bd : Boards s V B) (fi : Fine s.base V) : B.book.requests = s.base.desk.book.requests := by rw [bd.book, fi.book]
theorem program_eq (bd : Boards s V B) (fi : Fine s.base V) (m) : B.program = (desk s.base.toFront m).program :=
  funext fun n => by simp only [Wire.First.Desk.program, requests_eq bd fi, desk]
/-- An owned item: its request and index, and what was named for its batch. -/
theorem owned_at (bd : Boards s V B) (fi : Fine s.base V) {a : Name} {g} (h : Owns s.base.toFront j a g) : ∃ o extra, ∃ i : F.Index,
    a.2 = i ∧ s.base.orders[a.1]? = some o ∧ o.Has g i ∧ s.more.named a.1 = some extra := by
  obtain ⟨st, r, hr, hg, hs⟩ := h
  obtain ⟨extra, he⟩ := Option.ne_none_iff_exists'.1 (bd.passed j _ st).1
  obtain ⟨o, -, -, ho, -⟩ := (bd.named _).2 (bd.passed j _ st).1
  obtain ⟨-, r', hr', e₁, -, e₃, e₄, -⟩ := fi.named _ o ho
  cases hr.symm.trans hr'
  exact ⟨o, extra, ⟨a.2, by omega⟩, rfl, ho, ⟨e₁ ▸ hg, e₃ ▸ hs⟩, he⟩
/-- The values that a signer was shown. -/
theorem shown_eq (bd : Boards s V B) (fi : Fine s.base V) {n} (st : s.base.desk.book.status j n = .passed) :
    (if e : ∃ m out, s.base.runs j m = some n ∧ s.base.func.stand j m = .passed out then e.choose_spec.choose.shown else 0) = s.shown j n ∧
    ∀ o (a : F.Index), s.base.orders[n]? = some o → o.Has .attempts a → moved (s.shown j n) a = moved ((s.record n).elim 0 (·.2.named)) a := by
  obtain ⟨-, m, out, h₁, h₂, h₃⟩ := bd.passed j n st
  obtain ⟨m', out', rid, b, y, g₁, g₂, g₃, g₄, -, g₆, g₇⟩ := fi.passed j n st
  have one {u w} (a : s.base.runs j u = some n) (b : s.base.func.stand j u = .passed w) : w = out' := by
    cases g₆ _ _ a b; cases b.symm.trans g₂; rfl
  have e : ∃ m out, s.base.runs j m = some n ∧ s.base.func.stand j m = .passed out := ⟨m, out, h₁, h₂⟩
  refine ⟨by rw [dif_pos e, one e.choose_spec.choose_spec.1 e.choose_spec.choose_spec.2, h₃, one h₁ h₂], fun o a ho ha => ?_⟩
  obtain ⟨⟨rid', b', e₁, e₂, e₃⟩, -⟩ := fi.named n o ho
  cases g₃.symm.trans e₁; cases g₄.symm.trans e₂
  rw [h₃, one h₁ h₂, g₇ o a e₃ ha, First.Copy.record, g₃, Option.bind_some, g₄]; rfl
theorem tag_move (w : F.Weights) (t) (x : Vec 6 F.F.Λ) (y : Vec 6 Fq) : tagOf (R := F.rings) w t x =
    tagOf (R := F.rings) w t (fun i => x i - F.embQ (y i)) + tagOf (R := F.rings) w 0 fun i => F.embQ (y i) := by
  simp only [tagOf, Prod.mk_add_mk, ← sum_add_distrib, Pi.zero_apply, mul_zero, add_zero, ← mul_add, sub_add_cancel]
theorem trueMove_top (a v) : (trueMove k s a v).2 = 0 := by simp only [trueMove, tagOf, Pi.zero_apply, mul_zero, sum_const_zero]
theorem moveTag_eq (hk : k = tagKey (R := F.rings) C'.1 s.more.key.tagKey k₀) (a v) : s.moveTag a v = if v ∈ C'.1 then trueMove k s a v else 0 := by
  unfold First.Copy.moveTag trueMove
  split_ifs with h
  · rw [hk, tagKey, if_pos h]
  · rfl

/-- The entry of the tags toward `i`. -/
theorem tag_step (G : Given X) (hk : k = tagKey (R := F.rings) C'.1 s.more.key.tagKey k₀) (r : MoulinCores.Request p) (a : Name) {i : p.Party}
    (hj : j ∈ p.signers r.crew \ C) (hi : i ∈ p.signers r.crew) (t x) (y : p.Party → F.F.Λ) (z : p.Party → F.K.Λ) :
    let S := p.signers r.crew; let τ := tagOf (R := F.rings) (k i) t x
    let ζ := tagOf (R := F.rings) (k i) t (fun l => x l - F.embQ (moved ((s.record a.1).elim 0 (·.2.named)) a.2 l)) -
      replies ((s.base.name a.1).elim 0 (ownTau s.base)) a.2 i
    let L := F.F.pts.weight (F.F.slot default) S j; let M := F.K.pts.weight (F.K.slot default) S j
    (L * F.F.pts.fill (F.F.slot default) C'.1 τ.1 (fun l => y l + (s.shift a i).1) j,
      M * F.K.pts.fill (F.K.slot default) C'.1 τ.2 (fun l => z l + (s.shift a i).2) j) +
      ∑ u ∈ (S \ C).erase j, signed j u (if i ∉ C'.1 then ∑ l with l ≠ i ∧ s(j, u) = s(l, i), -signed l i (hiddenPart k s S a l i) else 0) =
    (L * F.F.pts.fill (F.F.slot default) C'.1 ζ.1 y j, M * F.K.pts.fill (F.K.slot default) C'.1 ζ.2 z j) +
      (s.weighed r a j i + if i = j ∧ j ∉ C'.1 then trueMove k s a j else 0) := by
  intro S τ ζ L M
  have within : C ⊆ C'.1 := G.setting.within
  have e : τ = ζ + s.shift a i + if i ∈ C'.1 then 0 else trueMove k s a i := by
    rw [shift_eq', moveTag_eq hk, show τ = _ + trueMove k s a i from tag_move ..]
    simp only [ζ]; split_ifs <;> abel
  have w : s.weighed r a j i = (L * (s.shift a i).1, M * (s.shift a i).2) := rfl
  rw [e, Prod.fst_add, Prod.fst_add, Prod.snd_add, Prod.snd_add, fill_add _ (F.F.isSlot _), fill_add _ (F.K.isSlot _), w]
  by_cases h : i ∈ C'.1
  · simp only [h, not_true, if_false, if_true, Proof.Pad.signed_zero, sum_const_zero, if_neg (show ¬ (i = j ∧ j ∉ C'.1) from fun z => z.2 (z.1 ▸ h))]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
  · have sum := pad_sum (O := S \ C) (fun l => hiddenPart k s S a l i) (mem_sdiff.2 ⟨hi, fun z => h (within z)⟩) hj
    have all : ∑ u ∈ S \ C, hiddenPart k s S a u i = trueMove k s a i := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, hiddenPart, ← sum_mul]
        rw [sum_phi _ (F.F.isSlot _) _ within (by rw [C'.2, G.profile.sizes.2.2]; exact G.profile.sizes.1), one_mul]
      · simp only [Prod.snd_sum, hiddenPart, sum_const_zero, trueMove_top]
    rw [all] at sum
    have same : (if i = j ∧ j ∉ C'.1 then trueMove k s a j else 0) = if i = j then trueMove k s a i else 0 := by
      by_cases z : i = j
      · subst z; simp [h]
      · simp [z]
    simp only [h, not_false_iff, if_false, if_true, same, ← sum, trueMove_top]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, hiddenPart, L] <;> ring

variable (k s) in
/-- The shift of the entries of tags in a message of `j`. -/
def moves (r : MoulinCores.Request p) (c : p.Crew) (l : Label F.rings) (j i : p.Party) : Tag F.rings := if Reads l ∧ i ∈ p.signers c then
  s.weighed r l.attempt j i + if i = j ∧ j ∉ C'.1 then trueMove k s l.attempt j else 0 else 0
variable (key k s V) in
/-- What the service gives a signer. -/
abbrev heldOf (U : Vault p) (y : Name → p.Party → Vec 5 Fq) (j : p.Party) (a n κ : Name) : Held F :=
  Core.guard s.base.toFront j a n κ (@heldR (D.withTau F (ownTau s.base)) p F C C' key s.base (V, U, y) k j a n κ)
/-- **A message.** -/
theorem send_twins (G : Given X) (tg : F.tagged) {g : Wire.First.State F.rings} (bd : Boards s V g.desk) (fi : Fine s.base V)
    (ow : Owned C s.base.toFront) (hk : k = tagKey (R := F.rings) C'.1 s.more.key.tagKey k₀) (l : Label F.rings) {r : MoulinCores.Request p}
    (hr : s.base.desk.book.requests[l.attempt.1]? = some r) (hA : Owns s.base.toFront j l.attempt .attempts)
    (hK : Reads l → Owns s.base.toFront j l.kit .kits) : let a := l.attempt; let n := r.nonce a.2; let h := heldOf k s V key g.vault g.noise j a n l.kit
    Twins k₀ k s (fun u u' => u' = u + onTags l (moves k s r ((desk s.base.toFront s.more).crew r l) l j))
      (onFirst (First.ownSend panel C C'.1 ((desk s.base.toFront s.more).crew r l) (named C C' s.base.toFront s.more r a n l.kit)
        (fun i => F.embQ (key.2.2 i)) h.points h.masks h.noise n j l)) (onFirst (g.send panel C C'.1 key r j l)) := by
  intro a n h
  obtain ⟨sj, hN⟩ := ow.attempt hA hr
  obtain ⟨o, ea, ia, e₁, ho, has, na⟩ := owned_at bd fi hA
  obtain ⟨o', en, i', e₂, ho', -, nn⟩ := owned_at bd fi hN
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := at_key bd (na ▸ Option.some_ne_none _ : s.more.named l.attempt.1 ≠ none)
  have crew : g.desk.crew r l = (desk s.base.toFront s.more).crew r l := by
    cases l <;> simp only [Wire.First.Desk.crew, program_eq bd fi s.more]
  have noise : h.noise = g.noise a j := if_pos hA
  have val : Wire.First.values key g l.attempt (r.nonce l.attempt.2) l.kit =
      { Wire.values key V g.vault l.attempt l.kit with product i := F.embP ((g.vault.nonces (r.nonce l.attempt.2)).product i) } := by
    simp only [Wire.First.values, Wire.values, bd.lead]
  rw [Wire.First.State.send, crew, noise]
  refine twins_send l (na ▸ Option.some_ne_none _) fun u hand ξ pads hu => ?_
  obtain ⟨d, hd⟩ : ∃ d : Sym2 p.Party → p.Party → Tag F.rings, (∀ z, padShift k s l z = onTags l (d z)) ∧ ∀ b v, l = .stage b p.last v → ∀ z i,
      d z i = if i ∉ C'.1 then ∑ j with j ≠ i ∧ z = s(j, i), -signed j i (hiddenPart k s (p.signers r.crew) b j i) else 0 := by
    cases l with
    | stage b t v => exact ⟨fun z => (padShift k s (.stage b t v) z).2.2, fun _ => rfl, fun _ _ e z i => by
        cases e; simp only [padShift, show s.base.desk.book.requests[b.1]? = some r from hr, Option.elim_some, true_and]⟩
    | _ => exact ⟨0, fun _ => rfl, fun _ _ e => by cases e⟩
  simp only [Pi.add_apply, hd.1]
  refine gather_eq panel C _ u _ _ hand ξ l pads d _ k₁.symm k₂.symm (at_extra bd _ _).1.symm (at_extra bd _ _).2.1.symm (at_extra bd _ _).2.2.symm
    (fun e => ⟨?_, ?_⟩) (fun e => ⟨?_, ?_⟩) (fun e => ⟨(congrArg (· e |>.1) k₃).symm, ?_⟩) (fun e => ⟨(congrArg (· e |>.1) k₄).symm, ?_⟩) (fun e => ⟨?_, ?_⟩)
    (fun e => ⟨(congrArg (· e |>.1) k₅).symm, ?_⟩) (fun z => ?_) fun b v hl i hi => ?_
  · obtain ⟨-, r', hr', -, -, -, -, sl⟩ := fi.named _ o ho
    cases hr.symm.trans hr'
    simp only [Wire.First.Desk.points, at_named bd na, naming_holds, a, ho, Option.elim_some, e₁, holds, ia.2, dite_true, Fin.eta, Order.bitSlot,
      ← sl ia _ has]
    rw [← e₁]; rfl
  · simp only [h, a, n, heldOf, Core.guard, if_pos hA, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, at_named bd na, naming_holds, a, val]
  · simp only [Wire.First.Desk.points, at_named bd na, naming_holds, a, ho, Option.elim_some, e₁, holds, ia.2, dite_true]; rfl
  · simp only [h, a, n, heldOf, Core.guard, if_pos hA, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, at_named bd na, naming_holds, a, val]
  · simp only [h, a, n, heldOf, Core.guard, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, k₃, val]
  · simp only [h, a, n, heldOf, Core.guard, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, k₄, val]
  · simp only [Wire.First.Desk.points, n, a, at_named bd nn, naming_holds, ho', Option.elim_some, e₂, holds, i'.2, dite_true]; rfl
  · simp only [h, a, n, heldOf, Core.guard, n, a, if_pos hN, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, at_named bd nn, naming_holds, val]
  · simp only [h, a, n, heldOf, Core.guard, heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, k₅, val]
  · obtain ⟨ok, ek, ik, e₃, hok, -, nk⟩ := owned_at bd fi (hK z)
    refine ⟨⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
    · simp only [Wire.First.Desk.points, at_named bd nk, naming_holds, hok, Option.elim_some, e₃, holds, ik.2, dite_true]; rfl
    · simp only [h, a, n, heldOf, Core.guard, if_pos (hK z), heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, at_named bd nk, naming_holds, val]
    · simp only [Wire.First.Desk.points, at_named bd nk, naming_holds, hok, Option.elim_some, e₃, holds, ik.2, dite_true]; rw [← e₃]; rfl
    · simp only [h, a, n, heldOf, Core.guard, if_pos (hK z), heldR, Wire.Rings.Outputs.zip, Wire.First.Desk.points, at_named bd nk, naming_holds, val]
  · subst hl
    obtain ⟨b, i₀⟩ := b
    obtain rfl : i₀ = ia := e₁
    obtain ⟨-, r', hr', -, c₂, -⟩ := fi.named _ o ho
    cases hr.symm.trans hr'
    replace hi : i ∈ p.signers r.crew := hi
    obtain ⟨s₁, s₂⟩ := shown_eq bd fi hA.1
    have tgs : (ia : ℕ) < F.most ∧ ∃ o, s.base.orders[b]? = some o ∧ ∀ h, o.Tags ⟨ia, h⟩ i := ⟨ia.2, o, ho, fun _ => ⟨tg, has, c₂ ▸ hi⟩⟩
    have ki : tagKey (R := F.rings) C'.1 (g.desk.points (b, ia) n v.kit).tagKey u.tagKeys i = k i := by rw [hk, hu, ← k₁]; rfl
    have tag : (g.desk.points (b, ia) n v.kit).tag i = _ := (congrFun (congrArg Named.tag (at_named bd na ia)) i).trans (naming_tag b ea ia i)
    simp only [Label.attempt, Label.kit] at val s₁ s₂ hA
    let H := @heldR (D.withTau F (ownTau s.base)) p F C C' key s.base (V, g.vault, g.noise) k j (b, ia) (r.nonce ia) v.kit
    let x := Wire.values key V g.vault (b, ia) v.kit
    have mk : h.masks i = (let ζ := tagOf (R := F.rings) (k i) x.top (fun l => x.point l - F.embQ (moved H.shown ia l)) -
          (replies ((s.base.name b).elim 0 ((D.withTau F (ownTau s.base)).tau F)) ia i);
        (F.F.pts.fill (F.F.slot default) C'.1 ζ.1 (outs s.base b .low (ia, i)) j, F.K.pts.fill (F.K.slot default) C'.1 ζ.2 (outs s.base b .high (ia, i)) j)) :=
      (congrFun (if_pos hA) i).trans (dif_pos tgs)
    rw [show H.shown = _ from s₁, s₂ o ia ho has, Draws.withTau_tau] at mk
    have := tag_step G hk r (b, ia) sj hi x.top x.point (outs s.base b .low (ia, i)) (outs s.base b .high (ia, i))
    simp only [Label.attempt, Label.kit, Wire.First.Desk.crew, a, n, moves, Reads, hi, and_self, if_true, mk] at ki tag ⊢
    rw [ki, tag, val]
    simp only [hd.2 _ _ rfl]
    exact this

end MoulinCores.Run.Sends
