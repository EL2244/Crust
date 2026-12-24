import Gyre.Async.Proof.Model.OutputKey

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P)

structure Hyps (σ : State P A) : Prop where
  good : c.Good
  inv : Inv c σ
  shown : c.HeldShown σ
  joinedOk : c.JoinedOk σ
  oneDec : σ.OneDecision
  fam : c.OneFamily Faults.none σ
  dec : c.DecodedTrue Faults.none σ

def TrueOut (σ : State P A) (o : Out P A) : Prop :=
  o.sid.origin.hd.kind = .keygen ∧ σ.Joined o.sid.origin ∧ ∃ ys, c.ValuesAre Faults.none σ o.sid.origin ys ∧
    o.body.key = (if o.sid.src = [] then none else some (c.keyOn o.sid.origin.f' ys)) ∧
    ∃ sh, c.TrueShares Faults.none o ys sh ∧
      ∀ j p, o.body.committee.party j = some p → c.cor p = false → c.readShare p o j = some (sh j)

variable {c} {σ : State P A} {s : Sid P A}

theorem give_of_fix (H : Hyps c σ) {acks : Acks A} (hJ : σ.Joined s) (hfix : σ.Had (.held (.fix s acks))) :
    ∃ pub, c.Prescribed Faults.none σ s .give pub := by
  obtain ⟨-, hk, hposn, hlen, hacks⟩ := held_log H.inv hfix
  obtain ⟨a, ha, q, hq, hqc⟩ := exists_honest_ack c ((H.joinedOk s hJ).2.1 hk) hposn hlen
  obtain ⟨q', hq', hsq⟩ := hacks a ha
  rw [hq] at hq'
  cases hq'
  rcases hsq with hc | hsq
  · rw [hqc] at hc
    cases hc
  obtain ⟨x, hx, -, j, v, -, hv, -⟩ := sig_ack H.inv hsq
  obtain ⟨j', pub, -, hpub, -⟩ := H.dec.2.1 x hx s v hv
  exact ⟨pub, hpub⟩

theorem giveVals_true {pub : Pub P A} (h : c.Prescribed Faults.none σ s .give pub) (j : ℕ) :
    c.giveVals Faults.none s pub j (c.truePt s 0) =
      c.newShare s (c.shape Faults.none s 1 pub.deal) pub.vals (trueWires c Faults.none s pub.deal) j := by
  rw [Ctx.giveVals, Ctx.shareWires_none, presc_shape h, presc_wires h]

theorem bits_ok (hG : c.Good) (hBits : c.BitsOk) {pub : Pub P A} (h : c.Prescribed Faults.none σ s .give pub) {j : ℕ}
    (hj : j ∈ s.positions') : binaryOpenings
      (c.newShare s (c.shape Faults.none s 1 pub.deal) pub.vals (trueWires c Faults.none s pub.deal) j) = true := by
  have hm := presc_reads h (by simp [Step.needs])
  refine hBits s _ _ pub.vals hm (fun y hy => ?_) (presc_shape h ▸ h.2.2.2.2.2) j hj
  exact preOn_of_trueOpen hG (h.2.2.2.1 y hy)
    (reads_none hG (st := .give) rfl (hm ▸ List.mem_map.2 ⟨y, hy, rfl⟩))

theorem coms_true (H : Hyps c σ) {pub : Pub P A} (hP : c.Prescribed Faults.none σ s .give pub) {acks : Acks A}
    (hfix : σ.Had (.held (.fix s acks))) {cs : List A} (hcs : σ.Had (.opened s .coms cs)) :
    cs = padded s.f (c.comsVals Faults.none s (c.shape Faults.none s 1 pub.deal) pub.vals acks
      (trueWires c Faults.none s pub.deal)) := by
  obtain ⟨pc, hC, rfl⟩ := H.dec.1 s .coms cs hcs
  obtain ⟨acks', e, hfix'⟩ := presc_fix hC rfl
  cases (Entry.fix.inj (H.oneDec _ _ hfix' hfix rfl)).2
  simp only [Ctx.stepVals, Ctx.reshareVals, e, Option.getD_some]
  rw [presc_shape hC, presc_wires hC, presc_deal H.oneDec hC hP, presc_vals H.good H.oneDec hC hP (Or.inr rfl)]

theorem rho_true (H : Hyps c σ) {D : Stmts P A} (hD : σ.Had (.held (.deal s 1 D))) {rho : List A}
    (hrho : σ.Had (.opened s .rho rho)) :
    rho = padded s.f (c.omegaOn fun k => trueWires c Faults.none s D (.key k)) := by
  obtain ⟨pr, hR, rfl⟩ := H.dec.1 s .rho rho hrho
  have e1 : pr.deal = D := (Entry.deal.inj (H.oneDec _ _ (presc_held hR) hD rfl)).2.2
  simp only [Ctx.stepVals, Ctx.reshareVals]
  rw [presc_wires hR, e1]

theorem pub_true (H : Hyps c σ) (hb : s.fromBlank = true) {D : Stmts P A} (hD : σ.Had (.held (.deal s 1 D)))
    {pb : List A} (hpb : σ.Had (.opened s .pub pb)) :
    pb = padded s.f (c.teeOn (padded s.f (c.omegaOn fun k => trueWires c Faults.none s D (.key k)))
      fun k => trueWires c Faults.none s D (.key k)) := by
  obtain ⟨pp, hP, rfl⟩ := H.dec.1 s .pub pb hpb
  have e2 : pp.deal = D := (Entry.deal.inj (H.oneDec _ _ (presc_held hP) hD rfl)).2.2
  have hm : Step.rho ∈ pp.vals.map (·.1) := by
    rw [presc_reads hP (by simp [Step.needs])]
    exact H.good.pub_reads s _ hb
  have hv : valsAt pp.vals .rho = padded s.f (c.omegaOn fun k => trueWires c Faults.none s D (.key k)) := by
    obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
    unfold valsAt
    cases hl : pp.vals.lookup .rho with
    | none => exact absurd (List.lookup_eq_none_iff.1 hl y hy) (by simp [hy1])
    | some xs =>
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hl
      have k := hP.2.2.2.1 (.rho, xs) (by simp [e])
      rw [← e2]
      exact trueOpen_rho k
  simp only [Ctx.stepVals, Ctx.reshareVals, show Faults.none Flag.rhoNotAlone = false from rfl, Bool.false_eq_true,
    if_false]
  rw [presc_wires hP, e2, hv]

theorem valuesAre_unique (hG : c.Good) (hD : σ.OneDecision) {g : Sid P A} {ys ys' : ℕ → A}
    (h : c.ValuesAre Faults.none σ g ys) (h' : c.ValuesAre Faults.none σ g ys') : ys = ys' := by
  obtain ⟨pub, hP, e⟩ := h
  obtain ⟨pub', hP', e'⟩ := h'
  funext k
  rw [e, e', presc_shape hP, presc_shape hP', presc_wires hP, presc_wires hP', presc_deal hD hP hP',
    presc_vals hG hD hP hP' (Or.inl rfl)]

theorem origin_of_out {o : Out P A} (ho : s.out = some o) : s.origin = o.sid.origin := by
  cases hsrc : s.src with
  | nil => simp [out_nil hsrc] at ho
  | cons y rest =>
    rw [out_cons hsrc] at ho
    cases ho
    exact origin_cons hsrc

theorem wires_of_out (H : Hyps c σ) (hJ : σ.Joined s) {o : Out P A} (ho : s.out = some o) (h : TrueOut c σ o)
    {ys : ℕ → A} (hys : c.ValuesAre Faults.none σ s.origin ys) {D : Stmts P A} (hD : σ.Had (.held (.deal s 1 D)))
    {k : ℕ} (hk : k < o.body.chunks) : trueWires c Faults.none s D (.key k) = ys k := by
  obtain ⟨hr, -, -, hout, -⟩ := H.joinedOk s hJ
  obtain ⟨-, -, ys', hys', -, sh, hT, -⟩ := h
  rw [valuesAre_unique H.good H.oneDec hys (origin_of_out ho ▸ hys')]
  exact keys_true H.good H.inv H.fam hr ho (H.shown o (hout o ho)).2.1 hT hD hk

theorem wires_of_blank (H : Hyps c σ) (hJ : σ.Joined s) {o : Out P A} (ho : s.out = some o) (h : TrueOut c σ o)
    (hy : o.body.key = none) {ys : ℕ → A} (hys : c.ValuesAre Faults.none σ s.origin ys) {D : Stmts P A}
    (hD : σ.Had (.held (.deal s 1 D))) :
    s.f = s.origin.f' ∧ (fun k => trueWires c Faults.none s D (.key k)) = ys := by
  have hro := (H.shown o ((H.joinedOk s hJ).2.2.2.1 o ho)).2.1
  have hK := fun k => wires_of_out H hJ ho h hys hD (k := k)
  obtain ⟨h1, -, ys', -, hkey, -⟩ := h
  have hsrc : o.sid.src = [] := by
    by_contra e
    simp [hy, e] at hkey
  have horig : o.sid.origin = o.sid := by simp [Sid.origin, hsrc]
  refine ⟨by rw [origin_of_out ho, horig, Sid.f, Sid.f', committee_of_out ho, hro], funext fun k => ?_⟩
  by_cases hk3 : k < 3
  · exact hK k (by simp [Body.chunks, hy, hk3])
  · obtain ⟨pg, -, hpg⟩ := hys
    rw [hpg k, if_neg (by simpa [Sid.chunks', origin_of_out ho, h1] using hk3)]
    exact Values.wire_key_none (by simpa [Sid.chunks, ho, Body.chunks, hy] using hk3)

theorem values_of_held (H : Hyps c σ) (hJ : σ.Joined s) (hk : s.hd.kind ≠ .sign)
    (ih : ∀ o, s.out = some o → σ.Had (.holds o) → TrueOut c σ o) {pub : Pub P A}
    (hP : c.Prescribed Faults.none σ s .give pub) {rho pb : List A}
    (hb : s.fromBlank = true → σ.Had (.opened s .rho rho) ∧ σ.Had (.opened s .pub pb)) :
    s.origin.hd.kind = .keygen ∧ σ.Joined s.origin ∧ ∃ ys, c.ValuesAre Faults.none σ s.origin ys ∧
      (if s.fromBlank then some (c.circ.key rho pb) else s.key) =
        (if s.src = [] then none else some (c.keyOn s.origin.f' ys)) ∧
      ∀ k < s.chunks', c.newVal s (c.shape Faults.none s 1 pub.deal) pub.vals
        (trueWires c Faults.none s pub.deal) k = ys k := by
  obtain ⟨-, -, hop, hout, -⟩ := H.joinedOk s hJ
  have hgen := openOk_keygen hop
  cases hsrc : s.src with
  | nil =>
    have horig : s.origin = s := by simp [Sid.origin, hsrc]
    rw [horig]
    refine ⟨hgen.2 hsrc, hJ, _, ⟨pub, hP, fun _ => rfl⟩, by simp [Sid.fromBlank, Sid.key, out_nil hsrc], fun k hk => ?_⟩
    rw [if_pos hk, presc_shape hP, presc_wires hP]
  | cons y rest =>
    have hkg : s.hd.kind ≠ .keygen := fun e => by simp [hgen.1 e] at hsrc
    have ho := out_cons hsrc
    have hT := ih _ ho (hout _ ho)
    obtain ⟨h1, h2, ys, hys, hkey, -⟩ := id hT
    rw [← origin_of_out ho] at h1 h2 hys hkey
    refine ⟨h1, h2, ys, hys, ?_, fun k hk' => ?_⟩
    · rw [if_neg (List.cons_ne_nil _ _)]
      have hh : s.hd.kind = .reshare := by cases e : s.hd.kind <;> simp_all
      dsimp only at hkey
      cases hy : y.2.key with
      | some y0 =>
        have hs : s.key = some y0 := by simp [Sid.key, ho, hy]
        rw [fromBlank_of_key hs, if_neg Bool.false_ne_true, hs, ← hy, hkey, if_neg]
        rintro rfl
        simp [hy] at hkey
      | none =>
        have hfb : s.fromBlank = true := by simp [Sid.fromBlank, hh, ho, hy]
        obtain ⟨hf, hw⟩ := wires_of_blank H hJ ho hT hy hys (presc_held hP)
        rw [if_pos hfb, rho_true H (presc_held hP) (hb hfb).1, pub_true H hfb (presc_held hP) (hb hfb).2, hw, hf]
        rfl
    · simp only [Sid.chunks', if_neg hkg] at hk'
      simp only [Ctx.newVal, if_neg hkg]
      exact wires_of_out H hJ ho hT hys (presc_held hP) (by unfold Body.chunks; split_ifs <;> omega)

theorem held_true (H : Hyps c σ) (hBits : c.BitsOk) : ∀ (n : ℕ) (o : Out P A), o.sid.src.length = n →
    σ.Had (.holds o) → TrueOut c σ o := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro o hn hheld
  obtain ⟨hJ, hro, hsome, -, x, hx, -, -, -, acks, cs, rho, pb, hfix, hcs, hb, ho⟩ := H.shown o hheld
  have hfixH : σ.Had (.held (.fix o.sid acks)) := ⟨x, hx, hfix⟩
  obtain ⟨-, hk, -, -, hacks⟩ := held_log H.inv hfixH
  have hnd := (committeeOk_spec c ((H.joinedOk o.sid hJ).2.1 hk)).1
  obtain ⟨pub, hP⟩ := give_of_fix H hJ hfixH
  have hcsv := coms_true H hP hfixH ⟨x, hx, hcs⟩
  have hbody : o.body = (c.mkOut Faults.none o.sid acks cs rho pb).body := congrArg Out.body ho
  have hch : o.body.chunks = o.sid.chunks' := by
    have hgen := openOk_keygen (H.joinedOk o.sid hJ).2.2.1
    unfold Body.chunks Sid.chunks'
    by_cases e : o.sid.src = [] <;> simp [hsome, hgen, e]
  obtain ⟨h1, h2, ys, hys, hkey, hval⟩ := values_of_held H hJ hk (fun o' ho' hh => ih o'.sid.src.length (by
      rw [← hn]
      cases hsrc : o.sid.src with
      | nil => simp [out_nil hsrc] at ho'
      | cons y rest =>
        rw [out_cons hsrc] at ho'
        cases ho'
        simp) o' rfl hh) hP (rho := rho) (pb := pb) fun e => ⟨⟨x, hx, (hb e).1⟩, ⟨x, hx, (hb e).2⟩⟩
  refine ⟨h1, h2, ys, hys, by rw [hbody, mkOut_key]; exact hkey,
    c.newShare o.sid (c.shape Faults.none o.sid 1 pub.deal) pub.vals (trueWires c Faults.none o.sid pub.deal),
    ⟨fun k hk => ?_, fun j hj => ?_⟩, fun j p hj hpc => ?_⟩
  · rw [hch] at hk
    simp only [Ctx.newShare, getD_range_map, if_pos hk]
    rw [hro]
    exact ⟨isPoly_newChunk c _ _ _ _ k, (newChunk_zero c _ _ _ _ k).trans (hval k hk)⟩
  · simp only [Ctx.sharePass, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨by rw [newShare_length, hch], Or.inr (bits_ok H.good hBits hP hj)⟩, ?_⟩
    rw [hbody, mkOut_com c hcsv hj]
  · rw [hro] at hj
    unfold Ctx.readShare
    rw [hbody, mkOut_slot c hcsv (party'_mem hj)]
    cases hl : acks.lookup j with
    | none => rfl
    | some y =>
      obtain ⟨p', hp', hsq⟩ := hacks (j, y) (mem_of_lookup hl)
      cases hj.symm.trans hp'
      rcases hsq with hc | hsq
      · rw [hpc] at hc
        cases hc
      obtain ⟨x', hx', hxp, j', v, hposn, hv, hz⟩ := sig_ack H.inv hsq
      rw [positionIn_of_party hnd hj] at hposn
      cases hposn
      obtain ⟨j'', pub'', hj'', hpub'', hvv⟩ := H.dec.2.1 x' hx' o.sid v hv
      rw [hxp] at hj''
      cases party_inj hnd hj'' hj
      dsimp only at hz
      simp only [Option.map_some]
      rw [hz, decrypt_encrypt, hvv, giveVals_same H.good H.oneDec hpub'' hP, giveVals_true hP]

theorem opened_of_blank (H : Hyps c σ) (hBits : c.BitsOk) (hb : s.fromBlank = true) {st : Step}
    (hst : st = .rho ∨ st = .pub) {xs : List A} (h : σ.Had (.opened s st xs)) :
    ∃ ys, c.ValuesAre Faults.none σ s.origin ys ∧ xs = padded s.origin.f'
      (if st = .rho then c.omegaOn ys else c.teeOn (padded s.origin.f' (c.omegaOn ys)) ys) := by
  obtain ⟨pub, hP, -⟩ := H.dec.1 s st xs h
  have hD := presc_held hP
  have hJ := held_joined H.inv hD
  simp only [Sid.fromBlank, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at hb
  obtain ⟨hk, o, ho, hy⟩ := hb
  have hb : s.fromBlank = true := by simp [Sid.fromBlank, hk, ho, hy]
  have hT := held_true H hBits _ o rfl ((H.joinedOk s hJ).2.2.2.1 o ho)
  obtain ⟨-, -, ys, hys, -⟩ := id hT
  rw [← origin_of_out ho] at hys
  obtain ⟨hf, hw⟩ := wires_of_blank H hJ ho hT hy hys hD
  refine ⟨ys, hys, ?_⟩
  rcases hst with rfl | rfl
  · rw [rho_true H hD h, hw, hf, if_pos rfl]
  · rw [pub_true H hb hD h, hw, hf, if_neg (by simp)]

end Output

namespace Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem noLuck_outputsTrue (c : Ctx K A P) (hS : c.Always c.HeldShown) (hJ : c.Always c.JoinedOk)
    (hD : c.Always State.OneDecision) (hF : c.AlwaysNoLuck (c.OneFamily Faults.none))
    (hT : c.AlwaysNoLuck (c.DecodedTrue Faults.none)) : c.AlwaysNoLuck (c.OutputsTrue Faults.none) :=
  fun hG σ hR hL hBits o ho => Output.held_true
    ⟨hG, Output.inv_reach c hR, hS hG σ hR, hJ hG σ hR, hD hG σ hR, hF hG σ hR hL, hT hG σ hR hL⟩ hBits _ o rfl ho

theorem noLuck_valuesTrue (c : Ctx K A P) (hS : c.Always c.HeldShown) (hJ : c.Always c.JoinedOk)
    (hD : c.Always State.OneDecision) (hF : c.AlwaysNoLuck (c.OneFamily Faults.none))
    (hT : c.AlwaysNoLuck (c.DecodedTrue Faults.none)) : c.AlwaysNoLuck (c.ValuesTrue Faults.none) := by
  intro hG σ hR hL hBits s st pub hjo hsrc hP
  have H : Output.Hyps c σ :=
    ⟨hG, Output.inv_reach c hR, hS hG σ hR, hJ hG σ hR, hD hG σ hR, hF hG σ hR hL, hT hG σ hR hL⟩
  obtain ⟨y, rest, e⟩ := List.exists_cons_of_ne_nil hsrc
  have ho := Output.out_cons e
  have hO := Output.held_true H hBits _ _ rfl ((H.joinedOk s hjo).2.2.2.1 _ ho)
  obtain ⟨-, -, ys, hys, -⟩ := id hO
  rw [← Output.origin_of_out ho] at hys
  refine ⟨ys, hys, fun k hk => ?_⟩
  rw [Output.presc_wires hP]
  exact Output.wires_of_out H hjo ho hO hys (Output.presc_held hP) (by simpa [Sid.chunks, ho] using hk)

theorem noLuck_oneKey (c : Ctx K A P) (hS : c.Always c.HeldShown) (hJ : c.Always c.JoinedOk)
    (hD : c.Always State.OneDecision) (hF : c.AlwaysNoLuck (c.OneFamily Faults.none))
    (hT : c.AlwaysNoLuck (c.DecodedTrue Faults.none)) : c.AlwaysNoLuck c.OneKey := by
  intro hG σ hR hL hBits
  have H : Output.Hyps c σ :=
    ⟨hG, Output.inv_reach c hR, hS hG σ hR, hJ hG σ hR, hD hG σ hR, hF hG σ hR hL, hT hG σ hR hL⟩
  refine ⟨fun s s' st xs xs' hb hb' horig hst h h' => ?_, fun o o' y y' ho ho' horig hy hy' => ?_⟩
  · obtain ⟨ys, hys, e⟩ := Output.opened_of_blank H hBits hb hst h
    obtain ⟨ys', hys', e'⟩ := Output.opened_of_blank H hBits hb' hst h'
    rw [horig] at hys e
    rw [e, e', Output.valuesAre_unique hG H.oneDec hys hys']
  · obtain ⟨-, -, ys, hys, hk, -⟩ := Output.held_true H hBits _ o rfl ho
    obtain ⟨-, -, ys', hys', hk', -⟩ := Output.held_true H hBits _ o' rfl ho'
    rw [horig] at hys hk
    rw [Output.valuesAre_unique hG H.oneDec hys hys', hy] at hk
    rw [hy'] at hk'
    split_ifs at hk hk'
    exact (Option.some.inj hk).trans (Option.some.inj hk').symm

end Ctx

end Gyre.Async
