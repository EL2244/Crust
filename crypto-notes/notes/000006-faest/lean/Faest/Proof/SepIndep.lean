import Faest.Proof.SepIndepA
/-! Signatures on distinct messages. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem sign_eq (k pk msg rho) : C.sign k pk msg rho =
    (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)).bind fun t =>
    (C.hash .H4 (C.zH4 (t.extractLsb' C.P.lam _) mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
      Faest.Ideal.Sane.signTail C k pk mu (t.extractLsb' C.P.lam _) iv
        (C.fullKeys iv (t.extractLsb' 0 _), C.leaves uh iv (C.fullKeys iv (t.extractLsb' 0 _)),
          C.streams iv (C.leaves uh iv (C.fullKeys iv (t.extractLsb' 0 _))), C.prg (t.extractLsb' 0 _) iv (2 ^ 31 - 1) _) := by
  simp only [Faest.Ideal.Sane.signTail, sign, bind_eq, pure_eq]
  generalize 2 ^ 32 = n
  iterate 8 refine Ideal.Sane.bind_congr' rfl fun _ => ?_
  refine Ideal.Sane.bind_congr' rfl fun g => ?_
  match g with
  | none => rfl
  | some (_, _) => rfl

/-- The cache gives the root and the IV of the signature. -/
def Reads (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) (c : Cache C.P.M) (r : C.Key) (iv : Block) : Prop :=
  ∃ mu t, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu ∧
    evalIn c (C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)) = some t ∧
    evalIn c (C.hash .H4 (C.zH4 (t.extractLsb' C.P.lam _) mu) 128) = some iv ∧ r = t.extractLsb' 0 _

theorem made (hP : ParamsOK C.P) {k pk msg rho c σ r iv} (h : evalIn c (C.sign k pk msg rho) = some σ)
    (hr : Reads k pk msg rho c r iv) : Made C k pk c msg (σ.map Signature.toBits) ⟨r, iv, chal σ⟩ := by
  cases σ with
  | none => exact .inl ⟨rfl, jammed_of_sign h⟩
  | some σ =>
    obtain ⟨mu', t', e1, e2, e3, rfl⟩ := hr
    have key := @evalIn_grind C c
    unfold sign at h
    generalize 2 ^ 32 = fuel at h
    simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
    obtain ⟨mu, hmu, t, ht, iv', hiv, uh, huh, com, -, hs, -, ch1, -, ch2, -, g, hg, h⟩ := h
    obtain rfl : mu = mu' := Option.some.inj (hmu.symm.trans e1)
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans e2)
    obtain rfl : iv' = iv := Option.some.inj (hiv.symm.trans e3)
    match g, hg, h with
    | none, _, h => simp at h
    | some (ch3, ctr), hg, h =>
      have hlen := ((admissible_iff hP ch3).1 (key hg).1).2
      simp only [evalIn_pure, Option.some.injEq] at h
      subst h
      refine .inr ⟨_, mu, uh, rfl, hmu, hiv, huh, rfl, hlen, fun i hi => ?_, rfl, rfl, rfl⟩
      exact (vector_ofFn_getD _ _ hi).trans (congrArg Prod.snd (leaves_getD_getD uh iv' _ hi (idx_lt _ i) _))

theorem Made.ext {k pk c c' msg b z} (h : Made C k pk c msg b z) (e : Ext c c') : Made C k pk c' msg b z :=
  h.imp (fun h => ⟨h.1, h.2.ext e⟩) fun ⟨σ, mu, uh, h0, h1, h2, h3, h4⟩ =>
    ⟨σ, mu, uh, h0, (evalIn_ext e h1).1, (evalIn_ext e h2).1, (evalIn_ext e h3).1, h4⟩

def risk (c : Cache C.P.M) : Rat := (count .H3 c + count .H4 c + count .H21 c : Nat) / 2 ^ (2 * C.P.lam) +
  (count .H22 c / 2 ^ (8 * C.P.lam + 64) + count .H23 c / 2 ^ (3 * C.P.lam + 64))

theorem div_nonneg' (x n : Nat) : (0 : Rat) ≤ x / 2 ^ n := by
  have := div_le_div_right' (c := 2 ^ n) (Rat.pow_nonneg (by decide)) (Rat.natCast_nonneg (a := x))
  rwa [Rat.div_def 0, Rat.zero_mul] at this

theorem sign_le (hP : ParamsOK C.P) (k pk msg rho) {c : Cache C.P.M} (hc : c.lookup ⟨.H20, C.z0 pk msg⟩ = none)
    {Φ : Option (Signature C.P) × Cache C.P.M → Rat} {Ψ : Seed C.P → (Block → C.Ans) → Rat}
    (h0 : ∀ z H, 0 ≤ Ψ z H) (h1 : ∀ r, Φ r ≤ 1)
    (h : ∀ x r iv, Reads k pk msg rho x.2 r iv → Φ x ≤ val x.2 (Ψ ⟨r, iv, chal x.1⟩)) :
    wp (C.sign k pk msg rho) c Φ ≤ val c (fun H => ((pick C (2 ^ 32)).bind (seed C)).expect (Ψ · H)) + risk c := by
  classical
  have tl := @tail_le C k pk
  generalize 2 ^ 32 = fuel at tl ⊢
  have lam := hP.lam_ge
  let o := (C.skPrefix pk.x ++ toBits k).length
  let s := seen .H3 o (2 * C.P.lam) c ++ seen .H4 128 (2 * C.P.lam) c ++ seen .H21 0 (2 * C.P.lam) c
  have hs : count .H3 c + count .H4 c + count .H21 c = s.length := by simp only [s, List.length_append, seen_length]
  have e0 := Rat.add_nonneg (div_nonneg' (count .H22 c) (8 * C.P.lam + 64)) (div_nonneg' (count .H23 c) (3 * C.P.lam + 64))
  rw [sign_eq, wp_hash hc, risk, hs, Rat.add_comm (_ / _), ← Rat.add_assoc]
  generalize hε : (count .H22 c / 2 ^ (8 * C.P.lam + 64) + count .H23 c / 2 ^ (3 * C.P.lam + 64) : Rat) = ε at e0
  refine avg_guard (by unfold Params.M; omega) s
    (Rat.add_nonneg (le_avgFun fun H _ => expect_nonneg _ fun z => h0 z H) e0) (fun _ => wp_le _ _ h1) fun a ha => ?_
  simp only [s, List.mem_append, not_or] at ha
  have f3 := fresh_of (inp := C.zH3 pk.x k (a.setWidth _) rho) (pre := C.skPrefix pk.x ++ toBits k) ha.1.1
    (by simp only [zH3, List.append_assoc]; rfl) rfl
  have f4 (p) := fresh_of (inp := C.zH4 p (a.setWidth _)) (pre := toBits p) (post := []) ha.1.2 (by simp [zH4]) (by simp)
  rw [wp_hash ((lookup_cons_ne (by simp) ..).trans f3)]
  have reg : Reg fun x : C.Ans => (x.setWidth (C.P.lam + 128)).extractLsb' 0 C.P.lam :=
    (Reg.extract 0 _ (by omega)).comp (Reg.setWidth (by unfold Params.M; omega))
  have reg' := Reg.setWidth (m := C.P.M) (n := 128) (by unfold Params.M; omega)
  let U (r : C.Key) (iv : Block) := val c fun H => (pick C fuel).expect fun δ => Ψ ⟨r, iv, δ⟩ H
  have eU : val c (fun H => ((pick C fuel).bind (seed C)).expect (Ψ · H)) = avg fun r => avg fun iv => U r iv := by
    simp only [U, val_expect, expect_bind, seed, expect_bits, expect_pure, ← expect_avg_comm]
    refine congrArg _ (funext fun δ => ?_)
    rw [avg_comm (f := fun (r : C.Key) (iv : Block) => val c (Ψ ⟨r, iv, δ⟩))]
    simp only [val, avgFun_avg_comm]
  rw [eU, ← reg, ← avg_const (α := C.Ans) ε, ← avg_add]
  refine avg_mono fun b => ?_
  rw [wp_hash ((lookup_cons_ne (by simp) ..).trans ((lookup_cons_ne (by simp) ..).trans (f4 _))), ← reg',
    ← avg_const (α := C.Ans) ε, ← avg_add]
  refine avg_mono fun d => ?_
  generalize hc3 : (_ :: _ :: _ :: c : Cache C.P.M) = c3
  have rd : Reads k pk msg rho c3 ((b.setWidth (C.P.lam + 128)).extractLsb' 0 C.P.lam) (d.setWidth 128) := by
    subst hc3
    refine ⟨_, _, evalIn_hash.2 ⟨a, ?_, rfl⟩, evalIn_hash.2 ⟨b, ?_, rfl⟩, evalIn_hash.2 ⟨d, ?_, rfl⟩, rfl⟩
    · rw [lookup_cons_ne (by simp), lookup_cons_ne (by simp), lookup_cons_self]
    · rw [lookup_cons_ne (by simp), lookup_cons_self]
    · exact lookup_cons_self ..
  have sm : Same c c3 := by
    subst hc3
    intro q hq
    rw [lookup_cons_ne, lookup_cons_ne, lookup_cons_ne] <;> rintro rfl <;> simp at hq
  have ev (f) : val c f = val c3 f := by
    subst hc3
    rw [val_junk (by decide), val_junk (by decide), val_junk (by decide)]
  refine Rat.le_trans (wp_mono_on (g := fun x => if Ext c3 x.2 then Φ x else 0) (run_suffix _ c3)
    fun x hx => by rw [ite_eq_left hx.2]; exact Rat.le_refl) ?_
  simp only [U, ev]
  refine skip (atMost_uhash _) (atMost_uhash _) (atMost_uhash _) sm fun uh c4 h4 => hε ▸ tl _ _ _ _ h4 ha.2
    (fun _ _ => h0 _ _) (fun x => ?_) fun x => ?_
  · split
    · exact h1 x
    · decide
  · split
    · next e =>
      obtain ⟨mu, t, e1, e2, e3, e4⟩ := rd
      exact h x _ _ ⟨mu, t, (evalIn_ext e e1).1, (evalIn_ext e e2).1, (evalIn_ext e e3).1, e4⟩
    · exact le_avgFun fun H _ => h0 _ H

/-- The signer asks `H₂⁰` only at its message. -/
theorem sign_keeps (k pk msg rho) (c : Cache C.P.M) : All (fun r => ∀ m, m ≠ msg →
    r.2.lookup ⟨.H20, C.z0 pk m⟩ = c.lookup ⟨.H20, C.z0 pk m⟩) (run (C.sign k pk msg rho) c) := by
  rw [sign_eq]
  refine all_run_bind.2 ?_
  have : All (fun r => ∀ m, m ≠ msg → r.2.lookup ⟨.H20, C.z0 pk m⟩ = c.lookup ⟨.H20, C.z0 pk m⟩)
      (run (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) c) :=
    all_run_bind.2 (all_run_ask (fun _ _ _ _ => rfl) fun _ _ m hm =>
      lookup_cons_ne (fun e => hm (z0_inj (congrArg Query.inp e)).2) ..)
  refine this.mono fun r hr => (run_lookup_of_atMost_zero (P := hasTag .H20) ?_ r.2).mono fun x hx m hm =>
    (hx _ rfl).trans (hr m hm)
  refine AtMost.bind0 (atMost_hash ..) fun _ => AtMost.bind0 (atMost_hash ..) fun _ => AtMost.bind0 (atMost_uhash _) fun _ => ?_
  exact (Ideal.Sane.atMost_tail _ _ _ _ _ _ (by simp [leaves])).mono (by simp [tg])

def Small (j : Nat) (c : Cache C.P.M) : Prop := ∀ t, count t c ≤ j * C.signCost t

theorem risk_le (hP : ParamsOK C.P) {j} {c : Cache C.P.M} (h : Small j c) (hj : j ≤ 2 ^ 64) : risk c ≤ 1 / 2 ^ 170 := by
  have lam := hP.lam_ge
  have key {x n y m : Nat} (hx : x ≤ y) (hn : m ≤ n) : (x : Rat) / 2 ^ n ≤ y / 2 ^ m := by
    refine Rat.le_trans (div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 hx)) ?_
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left (Ideal.inv_anti (Rat.pow_pos (by decide)) (pi_pow_mono (by decide) hn))
      Rat.natCast_nonneg
  have a1 := h .H3; have a2 := h .H4; have a3 := h .H21; have a4 := h .H22; have a5 := h .H23
  simp only [signCost] at a1 a2 a3 a4 a5
  have b1 := key (x := count .H3 c + count .H4 c + count .H21 c) (y := 2 ^ 66) (m := 256) (n := 2 * C.P.lam)
    (by omega) (by omega)
  have b2 := key (x := count .H22 c) (y := 2 ^ 64) (m := 256) (n := 8 * C.P.lam + 64) (by omega) (by omega)
  have b3 := key (x := count .H23 c) (y := 2 ^ 96) (m := 448) (n := 3 * C.P.lam + 64) (by omega) (by omega)
  have : ((2 ^ 66 : Nat) : Rat) / 2 ^ 256 + ((2 ^ 64 : Nat) / 2 ^ 256 + (2 ^ 96 : Nat) / 2 ^ 448) ≤ 1 / 2 ^ 170 := by
    decide +kernel
  refine Rat.le_trans ?_ this
  exact Rat.le_trans (Rat.add_le_add_right.2 b1) (Rat.add_le_add_left.2
    (Rat.le_trans (Rat.add_le_add_right.2 b2) (Rat.add_le_add_left.2 b3)))

theorem signs_le (hP : ParamsOK C.P) (det k pk) (p : Prog Sig.empty (Seed C.P)) (hp : p = (pick C (2 ^ 32)).bind (seed C))
    (ms : List Bits) (hn : ms.Nodup) (j : Nat) (hj : j + ms.length ≤ 2 ^ 64)
    (c : Cache C.P.M) (hs : Small j c) (hc : ∀ m ∈ ms, c.lookup ⟨.H20, C.z0 pk m⟩ = none)
    (F : List (Option Bits) × Cache C.P.M → Rat) (G : List (Seed C.P) → (Block → C.Ans) → Rat)
    (h1 : ∀ r, F r ≤ 1) (h0 : ∀ zs H, 0 ≤ G zs H)
    (h : ∀ bs c' zs, Ext c c' → bs.length = ms.length → zs.length = ms.length →
      (∀ x ∈ ms.zip (bs.zip zs), Made C k pk c' x.1 x.2.1 x.2.2) → F (bs, c') ≤ val c' (G zs)) :
    wp (mapList (C.signBits det k pk) ms) c F ≤
      val c (fun H => (mapList (fun _ => p) ms).expect (G · H)) + ms.length * (1 / 2 ^ 170) := by
  induction ms generalizing j c F G with
  | nil => simpa [mapList] using h [] c [] (Ext.refl c) rfl rfl (by simp)
  | cons m ms ih =>
    classical
    obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
    have e0 : (0 : Rat) ≤ ms.length * (1 / 2 ^ 170) := Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
    have one (rho) : wp (C.sign k pk m rho) c (fun x => wp (mapList (C.signBits det k pk) ms) x.2
        fun y => F (x.1.map Signature.toBits :: y.1, y.2)) ≤
        val c (fun H => (mapList (fun _ => p) (m :: ms)).expect (G · H)) + (m :: ms).length * (1 / 2 ^ 170) := by
      let P (x : Option (Signature C.P) × Cache C.P.M) := evalIn x.2 (C.sign k pk m rho) = some x.1 ∧ Ext c x.2 ∧
        Small (j + 1) x.2 ∧ ∀ m' ∈ ms, x.2.lookup ⟨.H20, C.z0 pk m'⟩ = none
      have hA : All P (run (C.sign k pk m rho) c) := by
        have cnt : All (fun x => ∀ t ∈ allTags, count t x.2 ≤ count t c + C.signCost t) (run (C.sign k pk m rho) c) := by
          generalize allTags = l
          induction l with
          | nil => exact all_of_forall (by simp) _
          | cons t l ih => exact ((run_count t (atMost_sign t k pk m rho) c).and ih).mono fun _ h => List.forall_mem_cons.2 h
        refine ((((run_evalIn (noCoin_sign k pk m rho) c).and (run_suffix _ c)).and cnt).and (sign_keeps k pk m rho c)).mono
          fun x hx => ⟨hx.1.1.1, hx.1.1.2.2, fun t => ?_, fun m' hm' => ?_⟩
        · have := hx.1.2 t (by cases t <;> decide); have := hs t; rw [Nat.succ_mul]; omega
        · exact (hx.2 m' fun e => hm (e ▸ hm')).trans (hc m' (.tail _ hm'))
      have := sign_le hP k pk m rho (hc m (.head _))
        (Φ := fun x => if P x then wp (mapList (C.signBits det k pk) ms) x.2
          fun y => F (x.1.map Signature.toBits :: y.1, y.2) else 0)
        (Ψ := fun z H => (mapList (fun _ => p) ms).expect (fun zs => G (z :: zs) H) + ms.length * (1 / 2 ^ 170))
        (fun z H => Rat.add_nonneg (expect_nonneg _ fun _ => h0 _ _) e0)
        (fun x => by
          split
          · exact wp_le _ _ fun _ => h1 _
          · decide)
        fun x r iv hr => by
          split
          · next hx =>
            rw [val, avgFun_add, avgFun_const]
            refine ih hn (j + 1) (by simp at hj; omega) x.2 hx.2.2.1 hx.2.2.2 _ (fun zs => G (_ :: zs)) (fun _ => h1 _)
              (fun _ _ => h0 _ _) fun bs c' zs e l1 l2 hz => h _ c' _ (hx.2.1.trans e) (by simp [l1]) (by simp [l2]) ?_
            simp only [List.zip_cons_cons, List.forall_mem_cons]
            exact ⟨(made hP hx.1 hr).ext e, hz⟩
          · exact le_avgFun fun H _ => Rat.add_nonneg (expect_nonneg _ fun _ => h0 _ _) e0
      rw [← hp] at this
      refine Rat.le_trans (wp_mono_on hA fun x hx => by rw [ite_eq_left hx]; exact Rat.le_refl) (Rat.le_trans this ?_)
      have hr := risk_le hP hs (by omega)
      simp only [expect_add, expect_const, val, avgFun_add, avgFun_const, mapList, expect_bind, expect_pure,
        List.length_cons, Rat.natCast_add]
      generalize avgFun enc0 c _ = X
      generalize (1 / 2 ^ 170 : Rat) = ε at *
      have : ((1 : Nat) : Rat) = 1 := rfl
      grind
    simp only [mapList, signBits, bind_eq, pure_eq, wp_bind, wp_pure] at one ⊢
    unfold pickRho
    split
    · exact one 0
    · rw [wp_bits]; exact avg_le one

theorem independent (h : Good C) : Independent C := fun det k pk ms hn hl F G h1 h0 hF => by
  have := signs_le h.params det k pk _ rfl ms hn 0 (by omega) [] (fun _ => Nat.zero_le _) (fun _ _ => rfl) F G h1 h0
    fun bs c zs _ => hF bs c zs
  rw [val_expect] at this
  refine Rat.le_trans this (Rat.add_le_add_left.2 ?_)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hl) (by decide +kernel)) (by decide +kernel)

end Faest.Sep
