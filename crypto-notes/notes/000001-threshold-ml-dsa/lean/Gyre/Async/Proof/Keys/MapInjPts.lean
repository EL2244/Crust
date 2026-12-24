import Gyre.Async.Proof.Keys.MapInjBase
import Gyre.Async.Proof.Signing.AgreeDealCore
import Gyre.Async.Proof.Signing.MapInjPts
open Gyre.Async.Base Gyre.Async.Dealing Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {a : Foe L} {n : ℕ}

theorem Twins.corrupt (h : Twins E a n ω ω₂) {s i} (hi : ¬ (E.c ω).honest s i) (x H v) :
    (E.c ω).truePt s x i H v = (E.c ω₂).truePt s x i H v := by
  obtain ⟨S, Q, e⟩ := h.ctx
  have hS : ∀ b l key u, S s b i l key u = (E.c ω₂).strm s b i l key u := by
    intro b l key u
    have hp : ¬ E.p.pair s i l := fun hp => hi (by
      have := hp i (by simp)
      exact this)
    have e1 : S s b i l key u = (E.c ω).strm s b i l key u := by rw [e]
    rw [e1]
    show E.p.draw (ω.τ _) u = E.p.draw (ω₂.τ _) u
    simp only [if_neg hp]
    rw [h.untraded fun ⟨ht, _⟩ => hp ht.2.1]
  rw [e]
  exact congrFun (congrFun (truePt_strm { E.c ω₂ with pad := Q } S hS x) H) v
theorem c_strm (ω : Ω I) (s b i l key u) : (E.c ω).strm s b i l key u =
    E.p.draw (ω.τ (.stream s b i l (if E.p.pair s i l then key + diag (ω.τ (.offset s b i l) 0) else key) u)) u := rfl
theorem Twins.committeeOk (h : Twins E a n ω ω₂) : (E.c ω₂).committeeOk = (E.c ω).committeeOk := by
  obtain ⟨S, Q, e⟩ := h.ctx
  rw [e]
  rfl
theorem layout_share {c : Ctx Fq (V L) ℕ} {s : Sd L} {H : Header ℕ (V L)} {k : ℕ}
    (h : .share k ∈ c.layout s H.prev ∨ .opn k ∈ c.layout s H.prev) : H.b = 1 ∧ k < s.chunks := by
  by_cases hp : H.prev = []
  · exact ⟨by simp [Header.b, hp], by simpa [Ctx.layout, hp] using h⟩
  · simp [Ctx.layout, hp] at h
theorem share_length {σ} (h : Inside E ω σ) {s i sh} (hj : σ.Had (.joined s i sh)) : sh.length = s.chunks := by
  obtain ⟨x, hx, hj⟩ := hj
  obtain ⟨h1, h2⟩ := ((Basic.loc_reach _ σ h.reach x hx).1 _ hj).2.2.2.2.2
  unfold Sid.chunks
  cases ho : s.out with
  | none => rw [h1 ho]; rfl
  | some o =>
    have := (h2 o ho).2.2.1
    simp only [Ctx.sharePass, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
theorem share_at {μ μ₂ : Both.Move₂ Fq (V L) ℕ} {s i k} {sh sh₂ : Share (V L)} (h : μ.share s i sh = μ₂.share s i sh₂)
    (h1 : k < sh.length) (h2 : k < sh₂.length) :
    ((sh.getD k 0).1 + μ.Δ s 1 i (.share k), (sh.getD k 0).2 + μ.Δ s 1 i (.opn k)) =
      ((sh₂.getD k 0).1 + μ₂.Δ s 1 i (.share k), (sh₂.getD k 0).2 + μ₂.Δ s 1 i (.opn k)) := by
  have := congrArg (·[k]?) h
  simpa [Both.Move₂.share, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
theorem Twins.moved (h : Twins E a n ω ω₂) {s i ks H} (hd : DealtBy (realAt E ω a n).st s i ks H) {v}
    (hv : v ∈ (E.c ω).layout s H.prev) (x : ℕ) :
    E.moved ω (E.chg a n ω) s x i H v = E.moved ω₂ (E.chg a n ω₂) s x i H v := by
  have hE := h.fit
  have hin := inside (ω := ω) (a := a) hE n
  have hin₂ := inside (ω := ω₂) (a := a) hE n
  have hd₂ : DealtBy (realAt E ω₂ a n).st s i ks H := h.alike.dealtBy ▸ hd
  have hv₂ : v ∈ (E.c ω₂).layout s H.prev := h.layout ▸ hv
  obtain ⟨sh, hj, hw, hpi⟩ := dealt_honest hE hin hd
  obtain ⟨sh₂, hj₂, hw₂, -⟩ := dealt_honest hE hin₂ hd₂
  have hks : ks = Base.keys ω.τ s H.b i := (hin.dealt _ _ _ _ hd).1
  have hr := hw.ros
  have hm := hw.many
  have hi := hw.mem
  have hN := hw.hN
  have hsz := Dealing.sized hr
  let F : ℕ → V L := fun x => E.moved ω (E.chg a n ω) s x i H v
  let G : ℕ → V L := fun x => E.moved ω₂ (E.chg a n ω₂) s x i H v
  have hF : ∀ x, F x = (E.c ω).dealPt s i H.prev H.N ks sh v x + E.p.lag s x • (E.chg a n ω).val s H.b i v := fun x => by
    simp only [F, Env.moved, hw.truePt (Env.good hE).1 hv x]
  have hG : ∀ x, G x = (E.c ω₂).dealPt s i H.prev H.N ks sh₂ v x + E.p.lag s x • (E.chg a n ω₂).val s H.b i v := fun x => by
    simp only [G, Env.moved, hw₂.truePt (Env.good hE).1 hv₂ x]
  have hlag := lag_poly (p := E.p.toSetup) (c := E.c ω) rfl rfl hr
  have pF : IsPoly Fq s.f F := by
    rw [show F = _ from funext hF]
    exact (Dealing.dealPt_isPoly (c := E.c ω) (prev := H.prev) (keys := ks) (sh := sh) hN v).add (hlag ((E.chg a n ω).val s H.b i v))
  have pG : IsPoly Fq s.f G := by
    rw [show G = _ from funext hG]
    exact (Dealing.dealPt_isPoly (c := E.c ω₂) (prev := H.prev) (keys := ks) (sh := sh₂) hN v).add (hlag ((E.chg a n ω₂).val s H.b i v))
  have hr₂ : (E.c ω₂).committeeOk s.committee = true := by rw [h.committeeOk]; exact hr
  have hNN : (E.c ω).I.N = (nodes : Nodes Fq).N := rfl
  obtain ⟨hsnd, hsin⟩ := strPositions_spec hr hm hi hN v
  have atPosition : ∀ l ∈ Ctx.strPositions s i H.N v, F l = G l := by
    intro l hl
    obtain ⟨hlm, hli⟩ := hsin l hl
    rw [hF, hG, Dealing.dealPt_str hr hm hi hN hl, Dealing.dealPt_str (c := E.c ω₂) hr₂ hm hi hN hl]
    by_cases hp : E.p.pair s i l
    · have e1 := linked_strm hE h.plain h.enough h.fine s i ks H hd l hlm hli hp v hv
      have e2 := linked_strm hE h.plain h.enough h.fine₂ s i ks H hd₂ l hlm hli hp v hv₂
      simp only at e1 e2
      have k1 : (E.c ω).strPt s i H.prev ks v l = E.p.draw (ω.τ (.stream s H.b i l (Base.hid ω.τ s H.b i l) (.point v))) (.point v) := by
        rw [Ctx.strPt, Ctx.stream, c_strm, if_pos hp, hks]
        rfl
      have k2 : (E.c ω₂).strPt s i H.prev ks v l = E.p.draw (ω₂.τ (.stream s H.b i l (Base.hid ω₂.τ s H.b i l) (.point v))) (.point v) := by
        rw [Ctx.strPt, Ctx.stream, c_strm, if_pos hp, hks, h.keys]
        rfl
      rw [k1, k2, ← e1, ← e2, h.image]
    · have hl0 : ¬ (E.c ω).honest s l := fun hh => hp (by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hpi _ (by simp)
        · exact hh)
      have hposn := members_positions hlm
      rw [lag_corrupt (c := E.c ω) rfl rfl hr hposn hl0, zero_smul, zero_smul, add_zero, add_zero]
      rw [Ctx.strPt, Ctx.stream, Ctx.strPt, Ctx.stream, c_strm, c_strm, if_neg hp, if_neg hp,
        h.untraded fun ⟨ht, _⟩ => hp ht.2.1]
  have bound : ∀ l ∈ Ctx.strPositions s i H.N v, l ≤ (nodes : Nodes Fq).N := fun l hl =>
    by have := (Dealing.members_bounds (hsin l hl).1).2; have := hsz.2.2.2; omega
  have hlen := strPositions_length hN v
  have key : F = G := by
    by_cases hfree : v.free = true
    · refine poly_eq hsnd bound (by rw [hlen, if_pos hfree]; omega) pF pG atPosition
    · have h0 : F 0 = G 0 := by
        rw [hF, hG, Dealing.dealPt_zero hr hN, Dealing.dealPt_zero (c := E.c ω₂) hr₂ hN]
        cases v with
        | a r => exact absurd rfl hfree
        | mask k => exact absurd rfl hfree
        | share k =>
          obtain ⟨hb, hk⟩ := layout_share (.inl hv)
          rw [lag_at_zero (c := E.c ω) rfl rfl hr, one_smul, one_smul, hb]
          exact congrArg Prod.fst (share_at (h.share s i sh sh₂ hj hj₂) (share_length hin hj ▸ hk) (share_length hin₂ hj₂ ▸ hk))
        | opn k =>
          obtain ⟨hb, hk⟩ := layout_share (.inr hv)
          rw [lag_at_zero (c := E.c ω) rfl rfl hr, one_smul, one_smul, hb]
          exact congrArg Prod.snd (share_at (h.share s i sh sh₂ hj hj₂) (share_length hin hj ▸ hk) (share_length hin₂ hj₂ ▸ hk))
      refine poly_eq (S := 0 :: Ctx.strPositions s i H.N v) ?_ ?_ (by simp [hlen, hfree]) pF pG ?_
      · exact List.nodup_cons.2 ⟨fun h0 => by have := (Dealing.members_bounds (hsin 0 h0).1).1; omega, hsnd⟩
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact Nat.zero_le _
        · exact bound l hl
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact h0
        · exact atPosition l hl
  exact congrFun key x
theorem prev_eq (hE : E.Fit) {σ} (hin : Inside E ω σ) {s i ks H} (hd : DealtBy σ s i ks H) {Ds : List (Stmts ℕ (V L))}
    (hD : ∀ b D, Ds[b]? = some D → σ.Had (.held (.deal s (b + 1) D))) {b : ℕ} (hb : H.b = b + 1) (hl : b ≤ Ds.length) :
    ((E.c ω).shapes .none s Ds).take b = H.prev := by
  obtain ⟨x, hx, -, hm⟩ := hd
  obtain ⟨⟨ds, h1, h2⟩, -⟩ := (Dealing.inv_reachF (Env.good (ω := ω) hE).1 (from_of_reach hin.reach)).facts x hx _ hm
  have hlen : ds.length = b := by
    have := congrArg List.length h2
    simp only [Ctx.shapes, List.length_map, List.length_zipIdx] at this
    rw [Header.b] at hb
    omega
  rw [h2]
  refine List.ext_getElem (by simp [Ctx.shapes, hlen, hl]) fun u k1 k2 => ?_
  have hu : u < ds.length := by simpa [Ctx.shapes] using k2
  have hu' : u < Ds.length := by omega
  have := Ctx.always_oneDecisionF (E.c ω) (Env.good hE).1 σ (from_of_reach hin.reach) _ _ (hD u _ (List.getElem?_eq_getElem hu'))
    ⟨x, hx, h1 u _ (List.getElem?_eq_getElem hu)⟩ rfl
  simp only [Ctx.shapes, List.getElem_take, List.getElem_map, List.getElem_zipIdx, (Entry.deal.inj this).2.2]
theorem wires_pad (c : Ctx Fq (V L) ℕ) (Q) : ({ c with pad := Q } : Ctx Fq (V L) ℕ).wires = c.wires := by
  funext F s pub pt w
  have e : ({ c with pad := Q } : Ctx Fq (V L) ℕ).shapes = c.shapes := rfl
  simp only [Ctx.wires, e]
  unfold Ctx.wire
  rfl
theorem Twins.wires (h : Twins E a n ω ω₂) {s} {pub : Pub ℕ (V L)}
    (hD : ∀ b D, pub.deals[b]? = some D → (realAt E ω a n).st.Had (.held (.deal s (b + 1) D))) (j : ℕ) :
    (E.c ω).wires .none s pub (E.moved ω (E.chg a n ω) s j) = (E.c ω₂).wires .none s pub (E.moved ω₂ (E.chg a n ω₂) s j) := by
  have hw : (E.c ω₂).wires = (E.c ω).wires := by
    obtain ⟨S, Q, e⟩ := h.ctx
    exact ((congrArg Ctx.wires e).trans ((wires_strm { E.c ω₂ with pad := Q } S).trans (wires_pad _ Q))).symm
  rw [hw, Ctx.wires, Ctx.wires]
  have hin := inside (ω := ω) (a := a) h.fit n
  have hI := Dealing.inv_reachF (Env.good (ω := ω) h.fit).1 (from_of_reach hin.reach)
  refine Values.wire_congr fun b d hd v hv => ?_
  by_cases hb : b < pub.deals.length
  swap
  · simp [Ctx.countedAll, List.getD_eq_getElem?_getD, Nat.le_of_not_lt hb] at hd
  have hd' : d ∈ Ctx.counted .none s (b + 1) pub.deals[b] := by
    simpa [Ctx.countedAll, List.getD_eq_getElem?_getD, hb] using hd
  obtain ⟨x, hx, k⟩ := hD b _ (List.getElem?_eq_getElem hb)
  obtain ⟨hok, hr⟩ := hI.facts x hx _ k s (b + 1) _ rfl
  obtain ⟨m1, m2⟩ := Dealing.counted_mem hd'
  by_cases hh : (E.c ω).honest s d.1 = true
  · obtain ⟨z, hz, ks, sh, h1, h2⟩ := Dealing.counted_dealt hI hok hr (Dealing.members_bounds m1).1 m2 hh
    have hdb : DealtBy (realAt E ω a n).st s d.1 ks d.2 := ⟨z, hz, ⟨sh, h1⟩, h2⟩
    rw [prev_eq h.fit hin hdb hD (Opening.counted_b hd') hb.le] at hv
    exact h.moved hdb hv j
  · have hp' : ¬ E.p.pair s d.1 d.1 := fun hp' => hh (hp' d.1 (by simp))
    simp only [Env.moved, Env.chg, Env.shift, Plan.val, hp', not_false_eq_true, if_true, h.corrupt hh]
end Gyre.Async.Coupling
