import Gyre.Async.Proof.Keys.MapTabBase
import Gyre.Async.Proof.Keys.MapTabHead
open Gyre.Async.Game Common
set_option linter.unusedVariables false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I} {a : Foe L} {n : ℕ}

theorem head_of (hE : E.Fit) (hΘ : Θ.Ranged) {σ} (hin : Inside E ω σ) {s i ks H} (hd : DealtBy σ s i ks H) :
    (E.c ω).masked s i H.prev H.N H.roots ((E.c ω).truePt s 0 i H + (E.plan ω Θ σ).val E s H.b i) = H.masked ∧
      (∀ e < 2, ((E.c ω).forms s i H.prev H.N H.roots H.masked e).lin ((E.plan ω Θ σ).val E s H.b i) = 0) ∧
      (E.c ω).score s i H ((E.c ω).total ((E.c ω).weighs s i H) s H.prev ((E.plan ω Θ σ).val E s H.b i)) = 0 := by
  obtain ⟨sh, -, hw, hpair⟩ := dealt_honest hE hin hd
  let R : ℕ → V L := E.rowsAt ω Θ σ s H.b i
  let d : Val → V L := fun v => match v with
    | .a r => R r | .share k => (held Θ.out s i k).1 | .opn k => (held Θ.out s i k).2 | _ => 0
  have hG : (E.c ω).Good := (Env.good hE).1
  have hk : KeptIn (inE L (degree s.committee)) (E.c ω) s i H d :=
    kept_params (p := E.p) (u := E.u) (τ := ω.τ) (υ := ω.υ) (π := ω.π) (circ := E.p.circuit E.u ω.H)
      (strm := fun s b i l key v => ω.τ (.stream s b i l (if E.p.pair s i l then key + diag (ω.τ (.offset s b i l) 0) else key) v))
      (lies_inField sidOf ω.raw)
      (fun b l key v c => inField_mem sidOf ω.raw (.stream s b i l (if E.p.pair s i l then key + diag (ω.τ (.offset s b i l) 0) else key) v) c)
      hG hw d fun k => (held_range hΘ s i k).2
  obtain ⟨δ, k3, k4⟩ : KeptAll (inE L (degree s.committee)) (E.c ω) s i H d :=
    keptAll_params (lies_inField sidOf ω.raw) (fun v => by
      cases v with
      | a r => exact .inl (rowsAt_range (E := E) (ω := ω) (σ := σ) (Θ := Θ) s H.b i r)
      | mask n => exact .inr ⟨n, rfl⟩
      | share k => exact .inl (held_range hΘ s i k).1
      | opn k => exact .inl (held_range hΘ s i k).2) hk
  obtain ⟨k1, k2, -⟩ := hk
  have hΔ : (E.plan ω Θ σ).val E s H.b i = fun v => match v with | .mask n => E.dmasks ω Θ s R i H n | v => d v := by
    funext v
    simp only [Plan.val, hpair, not_true, if_false, Env.plan, dealtOf_eq hE hin hd]
    cases v <;> rfl
  rw [hΔ]
  unfold Env.dmasks
  simp only []
  split_ifs with h
  · exact h.choose_spec.2 _ (fun _ _ _ => rfl) k1 k2
  · exact absurd ⟨δ, k3, fun y a1 a2 a3 => k4 y _ a1 a2 a3
      (fun v hv => by cases v <;> first | rfl | exact absurd rfl (hv _)) fun _ => rfl⟩ h
section Cells
variable {σ : State ℕ (V L)} {pl : Plan L} {s : Sd L} {b i l : ℕ} {u : Use} {T : Tapes I} {U : Tabs I}
  {ms : List (Sd L × ℕ × ℕ)}
theorem raw_traded (ht : Traded E ω σ s b i l u) (hm : Place.stream s b i l (hid ω.τ s b i l) u ∈ I.S) :
    Ω.raw (Φtab E ω σ pl, T) (.stream s b i l (hid ω.τ s b i l) u) = ω.raw' (.stream s b i l 0 u) :=
  (dif_pos hm).trans (if_pos ⟨ht, rfl⟩)
theorem raw_rest {x} (hx : ∀ s b i l u, Traded E ω σ s b i l u → x ≠ .stream s b i l (hid ω.τ s b i l) u) :
    Ω.raw (Φtab E ω σ pl, T) x = ω.raw x := by
  by_cases h : x ∈ I.S
  · refine (dif_pos h).trans ?_
    cases x with
    | stream s b i l κ u => exact if_neg fun ⟨ht, e⟩ => hx s b i l u ht (by rw [e])
    | _ => rfl
  · exact (dif_neg h).trans (show ω.raw x = 0 from dif_neg h).symm
theorem tab_rest {x} (hx : ∀ s b i l u, Traded E ω σ s b i l u → x ≠ .stream s b i l (hid ω.τ s b i l) u) :
    Ω.τ (Φtab E ω σ pl, T) x = ω.τ x := by
  simp only [Ω.τ]
  exact inField_congr _ (raw_rest hx)
theorem raw_copy_traded (ht : Traded E ω σ s b i l u) (hm : Place.stream s b i l 0 u ∈ I.S) :
    Ω.raw' (Φtab E ω σ pl, T) (.stream s b i l 0 u) =
      ω.raw (.stream s b i l (hid ω.τ s b i l) u) + rawOf u (pl.move E s b i l u) :=
  (dif_pos hm).trans (if_pos ⟨ht, rfl⟩)
theorem copy_traded (ht : Traded E ω σ s b i l u) (hm : Place.stream s b i l 0 u ∈ I.S)
    (hd : ∀ c, rawOf u (pl.move E s b i l u) c ∈ field L (degree s.committee)) :
    Ω.τ' (Φtab E ω σ pl, T) (.stream s b i l 0 u) =
      ω.τ (.stream s b i l (hid ω.τ s b i l) u) + rawOf u (pl.move E s b i l u) := by
  have e := raw_copy_traded (pl := pl) (T := T) ht hm
  funext c
  show (onto L (degree s.committee) (Ω.raw' (Φtab E ω σ pl, T) (.stream s b i l 0 u) c) : L) =
    (onto L (degree s.committee) (ω.raw (.stream s b i l (hid ω.τ s b i l) u) c) : L) + rawOf u (pl.move E s b i l u) c
  rw [e, Pi.add_apply, LinearMap.map_add, IntermediateField.coe_add, onto_of_mem (hd c)]
theorem raw_copy_rest {x} (hx : ∀ s b i l u, Traded E ω σ s b i l u → x ≠ .stream s b i l 0 u) :
    Ω.raw' (Φtab E ω σ pl, T) x = ω.raw' x := by
  by_cases h : x ∈ I.S
  · refine (dif_pos h).trans ?_
    cases x with
    | stream s b i l κ u => exact if_neg fun ⟨ht, e⟩ => hx s b i l u ht (by rw [e])
    | _ => rfl
  · exact (dif_neg h).trans (show ω.raw' x = 0 from dif_neg h).symm
def Plan.decrypt (pl : Plan L) (x : PadName L) : V L :=
  if x.2.1.party' x.2.2.1 = some x.1 then
    (if x.2.2.2.2.2 then (pl.out x.2.1 x.2.2.1 x.2.2.2.2.1).2 else (pl.out x.2.1 x.2.2.1 x.2.2.2.2.1).1) else 0
theorem pad_cell {x : PadName L} (hx : x ∈ I.P) : Ω.π (Φtab E ω σ pl, T) x = ω.π x - pl.decrypt x := dif_pos hx
def TapeCell (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (t : ℕ × ℕ) : Prop :=
  ∃ z : Sd L × Stmts ℕ (V L) × ℕ, z.1.hd.kind = .sign ∧ heldOf σ z.1 = some z.2.1 ∧
    z.2.2 < E.p.counts.tau z.1 ((E.c ω).shape .none z.1 1 z.2.1) ∧ t = (Game.origin z.1, attemptNo z.1 z.2.2)
theorem tape_traded (hE : E.Fit) (hin : Inside E ω σ) (hn : (E.c ω).NoLuck σ) {D r} (hk : s.hd.kind = .sign)
    (hD : σ.Had (.held (.deal s 1 D))) (hr : r < E.p.counts.tau s ((E.c ω).shape .none s 1 D))
    (hm : (Game.origin s, attemptNo s r) ∈ I.T) {u : ℕ} (hu : u < 137077) :
    Ω.t (U, Φtape E ω σ ms) (Game.origin s) (attemptNo s r) u = E.fresh ω s D r u := by
  have hsz := hin.sizes hE hn (joined_of_held hin hD)
  have he : TapeCell E ω σ (Game.origin s, attemptNo s r) := ⟨(s, D, r), hk, heldOf_eq hE hin hD, hr, rfl⟩
  unfold TapeCell at he
  simp only [Φtape, Ω.t, table, dif_pos hm, nth, dif_pos hu]
  rw [dif_pos he]
  have h := he.choose_spec
  generalize he.choose = z at h
  obtain ⟨s', D', r'⟩ := z
  obtain ⟨rfl, rfl⟩ := hsz.2.2.2.2.2.2 s' r r' (joined_of_held hin (held_of_heldOf h.2.1)) (Prod.mk.inj h.2.2.2).2
  obtain rfl : D = D' := Option.some.inj ((heldOf_eq hE hin hD).symm.trans h.2.1)
  rfl
theorem tape_rest {t : I.T} (h : ¬ TapeCell E ω σ t.1) : (Φtape E ω σ ms).1 t = ω.2.1 t := funext fun _ => dif_neg h
theorem blank_rest {κ : I.K} (h : keygenOf σ κ.1 = none) : (Φtape E ω σ ms).2.1 κ = ω.2.2.1 κ := if_neg (by simp [h])
theorem opening_rest {k : I.C} (h : ∀ s j c, ms[k.1]? = some (s, j, c) → comsOf σ s = none) :
    (Φtape E ω σ ms).2.2 k = ω.2.2.2 k := by
  simp only [Φtape]
  split
  · rename_i e
    rw [h _ _ _ e]
    rfl
  · rfl
theorem traded_of (hE : E.Fit) (hin : Inside E ω σ) {ks H} (hd : DealtBy σ s i ks H) (hl : l ∈ s.members) (hli : l ≠ i)
    (hp : E.p.pair s i l) (hu : Usable (E.c ω) s H u) : Traded E ω σ s H.b i l u :=
  ⟨⟨(ks, H), dealtOf_eq hE hin hd, hu⟩, hp, hl, hli⟩
end Cells
theorem linked_hash : (Φ E a n ω).H = ω.H := rfl
theorem linked_kept : (Φ E a n ω).υ = ω.υ ∧ (Φ E a n ω).ς = ω.ς := ⟨rfl, rfl⟩
theorem linked_rest (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) :
    ∀ x, (∀ s b i l u, E.p.pair s i l → x ≠ .stream s b i l (hid ω.τ s b i l) u) → (Φ E a n ω).τ x = ω.τ x :=
  fun _ hx => tab_rest fun s b i l u ht => hx s b i l u ht.2.1
theorem linked_corrupt : ∀ s b i, ¬ (E.c ω).honest s i → (E.chg a n ω).val s b i = 0 := by
  intro s b i h
  funext v
  exact if_pos fun hp => h (hp i (by simp))
theorem linked_share : ∀ s o j k, s.out = some o → (E.c ω).honest s j →
    (E.chg a n ω).val s 1 j (.share k) = ((E.chg a n ω).out o.sid j k).1 ∧
      (E.chg a n ω).val s 1 j (.opn k) = ((E.chg a n ω).out o.sid j k).2 := by
  intro s o j k ho hj
  have hpair : E.p.pair s j j := fun j' hj' => by
    obtain rfl : j' = j := by simpa using hj'
    exact hj
  simp only [Env.shift, Plan.val, hpair, not_true, if_false, held, ho, Option.map_some, Option.getD_some, Env.plan, and_self]
theorem linked_strm (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s i ks H,
    DealtBy (realAt E ω a n).st s i ks H → ∀ l ∈ s.members, l ≠ i → E.p.pair s i l → ∀ v ∈ (E.c ω).layout s H.prev,
    let now u := E.p.draw (ω.τ (.stream s H.b i l (hid ω.τ s H.b i l) u)) u
    let new u := E.p.draw ((Φ E a n ω).τ' (.stream s H.b i l 0 u)) u
    new (.point v) = now (.point v) + E.p.lag s l • (E.chg a n ω).val s H.b i v := by
  intro s i ks H hd l hl hli hpair v hv
  have hin := inside (ω := ω) (a := a) hE n
  have hposn : l ∈ s.positions := List.mem_of_mem_filter hl
  have cell (u : Use) (hu : Usable (E.c ω) s H u) : (Φ E a n ω).τ' (.stream s H.b i l 0 u) =
      ω.τ (.stream s H.b i l (hid ω.τ s H.b i l) u) + rawOf u ((E.plan ω (E.oneAt a n ω) (realAt E ω a n).st).move E s H.b i l u) :=
    copy_traded (traded_of hE hin hd hl hli hpair hu) ((hS.2 ω n).1 s i ks H hd l hposn 0 u hu) (move_mem one_ranged s H.b i l u)
  have hr := (change_range (E := E) (ω := ω) (σ := (realAt E ω a n).st) (Θ := E.oneAt a n ω) one_ranged s H.b i v).smul (E.p.lag s l)
  simp only [cell (.point v) hv]
  exact draw_raw E.p.toSetup hr _
theorem linked_head (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s i ks H,
    DealtBy (realAt E ω a n).st s i ks H → let c := E.c ω
    c.masked s i H.prev H.N H.roots (c.truePt s 0 i H + (E.chg a n ω).val s H.b i) = H.masked ∧
      (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).lin ((E.chg a n ω).val s H.b i) = 0) ∧
      c.score s i H (c.total (c.weighs s i H) s H.prev ((E.chg a n ω).val s H.b i)) = 0 :=
  fun _ _ _ _ hd => head_of hE one_ranged (inside hE n) hd
theorem linked_tape (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s D, s.hd.kind = .sign →
    (realAt E ω a n).st.Had (.held (.deal s 1 D)) → ∀ r < E.p.sizes.tau s ((E.c ω).shape .none s 1 D), ∀ u < 137077,
    (Φ E a n ω).t (Game.origin s) (attemptNo s r) u = E.fresh ω s D r u := by
  intro s D hk hD r hr u hu
  have hin := inside (ω := ω) (a := a) hE n
  have hj := joined_of_held hin hD
  exact tape_traded hE hin hF.luck hk hD (by rw [tau_eq]; exact hr)
    (((hS.2 ω n).2.1 s hj).2 r (lt_of_lt_of_le hr ((hin.sizes hE hF.luck hj).2.2.2.1 _))) hu
theorem fixOf_eq (hE : E.Fit) {σ} (h : Inside E ω σ) {s acks} (hd : σ.Had (.held (.fix s acks))) : fixOf σ s = some acks := by
  have he : ∃ acks, σ.Had (.held (.fix s acks)) := ⟨acks, hd⟩
  rw [fixOf, dif_pos he]
  have := Ctx.always_oneDecisionF (E.c ω) (Env.good hE).1 σ (from_of_reach h.reach) _ _ he.choose_spec hd rfl
  rw [(Entry.fix.inj this).2]
theorem acks_held (hE : E.Fit) {σ} (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) {s run pub acks}
    (hu : σ.Had (.used s .coms run pub)) (hd : σ.Had (.held (.fix s acks))) : pub.acks = some acks := by
  have hp : σ.PubHeld s .coms pub := by
    rcases Top.usedPrescribed _ (Env.good hE).1 σ h.reach hn s _ run pub hu with ⟨-, k⟩ | ⟨-, k⟩
    exacts [k.2.1, k.2.1]
  have k := hp.2.2
  rw [if_pos (show Step.coms.needs = some .fix from rfl)] at k
  obtain ⟨acks', e, hd'⟩ := k
  rw [e, ← fixOf_eq hE h hd, fixOf_eq hE h hd']
theorem linked_still (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s j,
    ¬ (E.c ω).honest' s j ∨ s.hd.kind = .sign ∨
      (∃ acks, (realAt E ω a n).st.Had (.held (.fix s acks)) ∧ acks.lookup j = none) → (E.chg a n ω).out s j = 0 := by
  intro s j h
  funext k
  show E.out ω _ _ s j k = 0
  unfold Env.out
  split_ifs with hc
  swap
  · rfl
  rcases h with h | h | ⟨acks, hf, hl⟩
  · exact absurd hc.2 h
  · exact absurd h hc.1
  have hin := inside (ω := ω) (a := a) hE n
  have hj : j ∈ s.positions' := by
    have := hc.2
    simp only [Sid.party', Committee.party] at this
    split_ifs at this with h0
    · simp at this
    · cases e : s.hd.target.ps[j - 1]? with
      | none => simp [e] at this
      | some q =>
        have := (List.getElem?_eq_some_iff.1 e).1
        simp only [Sid.positions', Sid.n', Committee.n, List.mem_range'_1]
        omega
  have h1 : Hiding.lag nodes (E.outZeros (realAt E ω a n).st s) j = (0 : Fq) := by
    refine Alg.w_other _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filter.2 ⟨hj, ?_⟩))) ?_
    · simp [fixOf_eq hE hin hf, hl]
    · have := (List.mem_range'_1.1 hj).1
      omega
  have h2 : (made E ω a n).idxOf? (s, j, k) = none := by
    refine List.idxOf?_eq_none_iff.2 fun hm => ?_
    obtain ⟨run, pub, hu, hk⟩ := mem_pairs.1 (((made_spec hE n).2.2.1 _).1 hm)
    have := (List.mem_filter.1 (List.mem_product.1 hk).1).2
    rw [acks_held hE hin hF.luck hu hf] at this
    simp [hl] at this
  rw [h1, h2, zero_smul]
  rfl
theorem linked_encrypted (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ q s r v,
    (realAt E ω a n).st.SignedBy q (.ack s r v) → ∀ j, s.party' j = some q → ∀ k < s.chunks',
    (E.own (Φ E a n ω) (E.p.circuit E.u ω.H)).pad q s j r k = (E.c ω).pad q s j r k - (E.chg a n ω).out s j k := by
  intro q s r v hs j hj k hk
  have hb : j ≤ s.n' := by
    simp only [Sid.party', Committee.party] at hj
    split_ifs at hj
    have := (List.getElem?_eq_some_iff.1 hj).1
    simp only [Sid.n', Committee.n]
    omega
  have h3 : k < 3 := by
    unfold Sid.chunks' at hk
    split_ifs at hk <;> omega
  have cell b : (Φ E a n ω).π (q, s, j, r, k, b) = ω.π (q, s, j, r, k, b) +
      -(if b then ((E.chg a n ω).out s j k).2 else ((E.chg a n ω).out s j k).1) := by
    rw [← sub_eq_add_neg]
    exact (pad_cell ((hS.2 ω n).2.2.1 q s r v hs j hb k h3 b)).trans (congrArg _ (if_pos hj))
  have hr := one_ranged (E := E) (ω := ω) (σ := (realAt E ω a n).st) (ms := made E ω a n) s j k
  have r1 := hr.1.smul (-1)
  have r2 := hr.2.smul (-1)
  rw [neg_one_smul] at r1 r2
  show (E.p.draw ((Φ E a n ω).π (q, s, j, r, k, false)) (.point (.share k)), E.p.draw ((Φ E a n ω).π (q, s, j, r, k, true)) (.point (.opn k))) =
    (E.p.draw (ω.π (q, s, j, r, k, false)) (.point (.share k)), E.p.draw (ω.π (q, s, j, r, k, true)) (.point (.opn k))) - _
  rw [cell, cell, sub_eq_add_neg]
  exact Prod.ext (draw_raw E.p.toSetup r1 _) (draw_raw E.p.toSetup r2 _)
end Gyre.Async.Coupling
