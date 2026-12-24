import MoulinProg.KEngC
/-! The procedure next of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable (O : Oracle) {R : Par} {i : Place} {o : Ops} {rid : Y} {vi : View} {key : E2E.Vec} {ky : Key} {hd px sx ks inp ix res rho : Vec}
  {tq : List Reply} {y : Got} {rc : Nat} {c : Common} {ok : Place → Bool}

section
variable {a d : Vec} {s : Nat} (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px a) (hky : Keys o R i rid vi.s key hd ks) (hd' : IsD R d)
  (z : Has a s (List.replicate 48 0)) (hs : ∀ cs, tq.map (·.com) ++ [c] <+: cs → StepIn o R i rid vi tq y rc c cs hd inp ix res (s + 48))
include hO kb hh hky hd' z hs
theorem mid_zero (h0 : tq = []) (hdi : Dithers o R i rid ks vi.blk y.1.x.com.word) :
    j_step3.Does O [s + 48] [a, hd, ks, inp, ix, d] fun e out => e < 2 ^ 41 ∧
      Mid o R i vi key ky tq ⟨c, { y.1.x.prv with ok := ok }⟩ hd ks s 2 px (out 0) (wr res 1 e) := by
  have I := hs _ (List.prefix_refl _)
  refine (step3_spec O (ok := ok) hO kb hh hky hd' I h0 hdi).mono fun e out ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ => ?_
  subst h0
  have w := hh.words; have st := I.start; have ly := lay R; have r4 := I.res; have b := hh.eng; have e7 := a7.2
  have r1 : rd (wr res 1 e) 1 = e := rd_wr_same (by omega)
  have h' : HdrK R i hd px (out 0) := hh.kkeep rfl hh.bpx a1.1 a1.2.1 (Nat.le_refl _)
  refine ⟨by omega, h', a1.has z fun r hr => ?_, ⟨by rw [size_wr, r4], by omega, by omega, Nat.le_refl _⟩, ⟨nofun, fun n => absurd a3 n⟩,
    ⟨fun _ => ⟨a3, a4⟩, fun _ => rfl⟩, fun _ => ?_, fun _ _ _ => InvK.one kb h', fun _ _ => ⟨a5, ?_, by omega, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with e | e <;> subst e <;> simp only [List.length_replicate] <;> omega
  · rw [← shP_vw, ← shQ_vw]; exact a2
  · rw [r1, List.nil_append, if_pos a6]; exact a7
variable (S : StK o R i vi.s ky tq px a) (h1 : 1 ≤ tq.length) (hr : tq.length < R.k)
include S h1 hr
theorem mid_key (hg : R.kind = .keygen) : j_keyStep.Does O [s + 48] [px, a, res, hd, ks, inp, d] fun r out =>
      Mid o R i vi key ky tq ⟨c, { y.1.x.prv with ok := ok }⟩ hd ks s r (out 0) (out 1) (out 2) := by
  have sh := S.shares h1 (by omega); have iv := S.early h1 hr
  rw [← shP_vw, ← shQ_vw] at sh iv
  have : Nonempty {cs // tq.map (·.com) ++ [c] <+: cs} := ⟨⟨_, List.prefix_refl _⟩⟩
  exact (Does.all O fun cs : {cs // tq.map (·.com) ++ [c] <+: cs} => keyStep_spec O (ok := ok) hO kb hh hky hd' (hs _ cs.2) h1 hr sh
    (iv _ ((List.prefix_append ..).trans cs.2)) hg).mono fun _ _ h => .of_steps hh h1 (by have := (hs _ (List.prefix_refl _)).start; omega) z sh h
end

theorem nextK_spec (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px sx) (hky : Keys o R i rid vi.s key hd ks) (S : StK o R i vi.s ky tq px sx)
    (ht : tq.length < R.stop i) (h9 : rd hd 9 = tq.length + 2) (L : Located (runPlan R i tq.length rc) y inp ix) (h1 : res.size = 4)
    (h0 : rd res 0 ≤ 40000) (hρ : rho.toList = rhoBytes ky.ρ) (e1 : c.sum = y.1.x.com.sum) (e2 : c.ents = y.1.x.com.ents)
    (e3 : c.word = match y.1.x.com.word with
      | .salt b => if R.kind = .batch ∧ tq.length = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
      | w => w) (hdi : tq = [] → Dithers o R i rid ks vi.blk y.1.x.com.word) :
    j_nextK.Does O [] [px, sx, res, hd, ks, rho, inp, ix] fun r out => NextOut (StK o R i vi.s ky) o R i vi key ky tq
      ⟨c, { y.1.x.prv with ok := ok }⟩ hd ks (rd res 0) r (out 0) (out 1) (out 2) := by
  have w := hh.words; have sz := hh.size; have bh := hh.bnd; have sm := (places_small kb.eup hh.ok hh.toParams).1
  have hw : Threshold.Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have kk := kb.ek_eq hh.ok; have k1 := hh.par.1; have st := (kb.estop (i := i)).1; have ly := lay R
  have sr : rho.size = 32 := by rw [size_of_toList hρ]; simp [rhoBytes, tab]
  have si := L.size; have sk := hky.size; have ck := chk_le (R := R)
  have I := fun s (e : s = word hd 288 + rd res 0) cs (m : tq.map (·.com) ++ [c] <+: cs) =>
    (⟨h9, L, h1, by omega, e1, e2, e3, m⟩ : StepIn o R i rid vi tq y rc c cs hd inp ix res (s + 48))
  have F := form_late (ok := ok) kb.eup (by rw [kk.1]; exact nofun) L e1 e2 e3
  have C := fun d (g : (offK R).In R d) (h : R.k ≤ tq.length ∧ tq.length ≤ R.k + 5) => ckK_spec O (x := ⟨c, { y.1.x.prv with ok := ok }⟩) kb.ene kb.eup
    (hh.kkeep rfl hh.bpx rfl hh.bsx ck.1) h1 h0 g
    (shP_vw vi tq ▸ shQ_vw vi tq ▸ logK_of (mx := 0) kb hh (S.shares (by omega) h.2) (S.log h.1 h.2).1) hO hky h h9 L ⟨e1, e2⟩ (Nat.le_refl _)
    (shP_vw vi tq ▸ (S.log h.1 h.2).2)
  generalize hx0 : rd res 0 = x0 at h0 I C ⊢
  vc_start
  vc_step 5
  vc_call offK_spec O kb.eup hh.ok hh.toParams size_zeros
  have g := h_j_offK.get
  have es : s = word hd 288 + x0 := by rw [hs, h_load64.1, hw]
  vc_split
  · vc_step 1
    have e48 : (slice sx s 48).size = 48 := size_slice (by omega)
    rw [e48]
    have z := has_zeros (a := sx) (s := s) (by omega)
    have hh' : HdrK R i hd px (splice sx s (Lang.zeros 48)) := hh.kkeep rfl hh.bpx size_splice (hh.bsx.splice (.zeros (by decide))) (Nat.le_refl _)
    have S' := S.keep (sx' := splice sx s (Lang.zeros 48)) hh.ok .refl (.splice (.inl (by omega)))
    generalize splice sx s (Lang.zeros 48) = a at z hh' S' ⊢
    vc_cut Mid o R i vi key ky tq ⟨c, { y.1.x.prv with ok := ok }⟩ hd ks s v px sx res
    · vc_split
      · have t0 : tq = [] := List.eq_nil_of_length_eq_zero (by omega)
        vc_call mid_zero O (ky := ky) (ok := ok) hO kb hh' hky h_j_offK z (I s es) t0 (hdi t0)
        vc
        exact h_j_step3.2
      · vc_call mid_key O (ok := ok) hO kb hh' hky h_j_offK z (I s es) S' (by omega) (by omega) kk.1
        vc
        exact h_j_keyStep
    · have m := hcut.res1
      vc_step 4
      vc_split
      · have M := hcut.logK kb (by omega) hc.2 (by omega)
        vc_call (fun res' h1 h0 => ckK0_spec O (res := res') kb.ene kb.eup (hcut.hdr.kkeep rfl hcut.hdr.bpx rfl hcut.hdr.bsx ck.1) h1 h0 g.2.2.2.2.2.2 M
          (by simp; omega))
        vc
        refine hcut.coins kb (by omega) hc.2 (by omega) h_j_ckK0.1 ?_
        have := h_j_ckK0.2
        simpa [rd_wr, m.1] using this
        simpa [rd_wr, m.1] using h0
      · vc
        exact hcut.early kb (by omega) es (by omega) (by simp [m.1]) (by simp [rd_wr, m.1]) (by simp [rd_wr, m.1]) (by simp [rd_wr, m.1])
  · vc_split
    · vc_call C _ g.2.2.2.2.2.2 ⟨by omega, by omega⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := h_j_ckK
      have sx' := c1.ssx
      vc_split
      · vc
        refine S.check hh (by omega) (by omega) F c1 c3 c4 c5 (.inr ⟨by omega, ?_⟩)
        rw [g.2.1, g.2.2.2.2.2.1, size_slice (by omega)]
      · vc
        exact S.check hh (by omega) (by omega) F c1 c3 c4 c5 (.inl rfl)
    · vc
      exact S.locked hh (by omega) F
end Threshold.JPf
