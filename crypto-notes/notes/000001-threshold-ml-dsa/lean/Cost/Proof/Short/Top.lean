import Cost.Proof.Short.Bound
/-! # One signer, with counted reductions -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
open ShortLived.Plan
variable {O : Oracles} {S : Signer} {W : Widths} {cap B : ℕ}

def keySource (O : Oracles) (W : Widths) : Source O cap := fun cs i => (fun y => (i.2 + Common.image i.1.2 y.1, y.2)) <$> sample (keyLaw W cs)
def sisSource (O : Oracles) (W : Widths) : Source O cap := fun cs i => (i.2, ·) <$> sample (hintLaw W cs)
theorem keySource_made (h : KeyCode) (r : Ranges W B cap) : Made 14966000 fun c => ∀ O, Sources O (keySource (cap := cap) O W) c (cap * 2 ^ 36 + 2 ^ 40 + 433000000) :=
  ⟨_, fun O cs i u w p p' => (Ex.mapBy (f := fun y : Pair × (Fin cap → Pair) => (i.2 + Common.image i.1.2 y.1, y.2)) (((h W B cap r).spec O cs u p).after (v := pair u w) (c' := .fst) (k := 1) rfl) fun y =>
    ev_both ((⟨_, _, rfl, p'.2, le_rfl⟩ : Ev O.library (pair (pair u w) y.w) i.2 (vec 6) (.comp .snd (.comp .snd .fst)) 5).via
      ((⟨_, _, rfl, p'.1.2, le_rfl⟩ : Ev O.library (pair (pair u w) y.w) i.1.2 mat (.comp .snd (.comp .fst (.comp .snd .fst))) 7).via
        (⟨_, _, rfl, y.ok.1, le_rfl⟩ : Ev O.library (pair (pair u w) y.w) y.a.1 (pairOf 1800) (.comp .fst .snd) 3)
        ((image_wide 1800).spec _ _ _)) ((addMod Common.q wd_q).spec _ _ _))
      (⟨_, _, rfl, y.ok.2, le_rfl⟩ : Ev O.library (pair (pair u w) y.w) y.a.2 (table (pairOf 60)) (.comp .snd .snd) 3)).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem sisSource_made (h : HintCode) (r : cap ≤ 2 ^ 13) : Made 14966000 fun c => ∀ O, Sources O (sisSource (cap := cap) O W) c (cap * 2 ^ 36 + 2 ^ 40 + 433000000) :=
  ⟨_, fun O cs i u w p p' => (Ex.mapBy (((h W cap r).spec O cs u p).after (v := pair u w) (c' := .fst) (k := 1) rfl) fun y =>
    ev_both (⟨_, _, rfl, p'.2, le_rfl⟩ : Ev O.library (pair (pair u w) y.w) i.2 (vec 6) (.comp .snd (.comp .snd .fst)) 5) (ev_snd y.ok)).mono
      (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The steps of the last step, on an output of k bits with l signatures. -/
def closing (O : Oracles) (l k : ℕ) : ℕ := (l + 1) * perSig O k + l * (330100 + 2 * k) + 9000000
theorem out_parts (y : Bytes × List Sig) : y.2.length ≤ (code y).size ∧ (code y.1).size ≤ (code y).size ∧ (code y.2).size ≤ (code y).size := by
  have := (many_of_code y.2 le_rfl).2
  have e : (code y).size = (code y.1).size + (code y.2).size + 1 := rfl
  omega
theorem lastKey_made (cap : ℕ) [Few cap] : Made 50000 fun c => ∀ (O : Oracles) (S : Signer), S.cap = cap → ∀ y (s : Mem S.cap) u, memory s u →
    Ex O.library 0 O.port (pair (code y) u) (lastKey O y s) (sized 50000) c (closing O y.2.length (code y).size) := by
  refine ⟨orElse (.comp .fst (.comp .snd (.comp .snd .snd))) (.comp (wins_made cap).code (.pair (.pair (.pair (.pair
      (.comp .fst (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst))))) (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))))
      (.comp high_made.code (.comp .fst .snd)))) (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd .fst)))
      (.pair (.comp sigs_made.code (.comp .snd (.comp .fst .fst))) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))) (.num 0),
    fun O S e y s _ ⟨tbl, pw, dw, e', h1, h2, h3, _⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  subst e e'
  obtain ⟨p1, p2, p3⟩ := out_parts y
  refine (ex_elim (⟨_, _, rfl, h3.1, le_rfl⟩ : Ev O.library (pair (code y) (pair tbl (pair pw dw))) s.2.2.1 _ _ 7)
    (n := closing O y.2.length (code y).size - 18) (fun _ => (Ex.pure (h := ev_false id)).mono (fun _ _ => sized_le (by decide))
      (by unfold closing; omega)) fun t => ?_).mono (fun _ _ => id) (by unfold closing; omega)
  obtain ⟨a, i, a1, a2, a3⟩ := (high_made.spec O.library t.a.1 _ t.ok.1).out
  obtain ⟨b, j, b1, b2, b3⟩ := (sigs_made.spec O.library y.2 _ p3).out
  exact (((wins_made S.cap).spec O _ (.of s.1.1 t.a.1) s.2.1 s.2.2.2 y (pair pw.fst.fst (pair pw.fst.snd a)) _ tbl b dw.snd p1 ⟨h2.1.1, h2.1.2, a2⟩
    ⟨rfl, p2⟩ h1.1 b2 h3.2).after (k := i + j + 57) (by
      simp only [run]
      change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run _ high_made.code t.w.fst) _) _) _) _) _) _ = _
      rw [a1]
      change Prog.bind (Prog.bind (Prog.bind (run _ sigs_made.code (code y.2)) _) _) _ = _
      rw [b1]
      exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega)))).mono (fun _ _ => sized_le (by decide)) (by unfold closing; omega)
theorem lastSis_made : Made 50000 fun c => ∀ (O : Oracles) (S : Signer) y (s : Mem S.cap) u, memory s u →
    Ex O.library 0 O.port (pair (code y) u) (lastSis O y s) (sized 50000) c (closing O y.2.length (code y).size) := by
  refine ⟨.comp found_made.code (.pair (.pair (.pair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .snd .snd))))
      (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .snd .snd)))) (.comp high_made.code (.comp .fst (.comp .snd (.comp .fst (.comp .snd .snd)))))))
      (.comp .fst .fst)) (.comp .fst .snd)) (.pair (.comp sigs_made.code (.comp .snd .fst)) (.num 0))),
    fun O S y s _ ⟨tbl, pw, dw, e', h1, h2, h3, _⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  subst e'
  obtain ⟨p1, p2, p3⟩ := out_parts y
  obtain ⟨a, i, a1, a2, a3⟩ := (high_made.spec O.library s.1.2.1 _ h2.2.1).out
  obtain ⟨b, j, b1, b2, b3⟩ := (sigs_made.spec O.library y.2 _ p3).out
  exact ((found_made.spec O _ (.of s.1.1 s.1.2.1) s.2.1 y (pair pw.fst.fst (pair pw.fst.snd a)) _ tbl b (num 0) p1 ⟨h2.1.1, h2.1.2, a2⟩
    ⟨rfl, p2⟩ h1.1 b2).after (k := i + j + 45) (by
      simp only [run]
      change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run _ high_made.code pw.snd.fst) _) _) _) _) _) _ = _
      rw [a1]
      change Prog.bind (Prog.bind (Prog.bind (run _ sigs_made.code (code y.2)) _) _) _ = _
      rw [b1]
      exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero]; omega)))).mono (fun _ _ => id) (by unfold closing; omega)
theorem steps_ge (O : Oracles) (cap t n w : ℕ) {u m l k : ℕ} (hl : l ≤ m) (hk : k ≤ u) :
    cap * 2 ^ 36 + 2 ^ 40 + 433000000 + 925000000000 + 8192 * O.fix + 8192 * 390 * O.slope + 2 ^ 18 +
      (n * perMove O t w + (closing O l k + u + 50000)) ≤ steps O cap t n w u m := by
  have e (j : ℕ) : O.toll j = O.g * (j / 1088) + O.fix := by unfold Oracles.toll Oracles.fix; ring
  have f : O.g ≤ O.fix := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have s1 := O.slope_le 390
  have s2 := O.slope_le (16200 + w); have s3 := O.slope_le (40000 + 4 * u)
  have g2 : O.g * ((16200 + w) / 1088 + 1) ≤ O.g * (2 * ((w + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have g3 : O.g * ((40000 + 4 * u) / 1088 + 1) ≤ O.g * (8 * ((u + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have a := Nat.mul_le_mul_left n (show perMove O t w ≤ 2 ^ 30 + 2 * t + 2 ^ 6 * w + 2 * O.toll (w + 2 ^ 14) by
    unfold perMove; rw [e]; rw [Nat.mul_add O.slope, Nat.mul_left_comm O.g] at *; omega)
  have b : perSig O k + (330100 + 2 * k) + u + 9050000 ≤ 2 ^ 30 + 2 ^ 8 * u + 8 * O.toll (u + 2 ^ 14) := by
    have := Nat.mul_le_mul_left O.slope hk
    unfold perSig; rw [e]; rw [Nat.mul_add O.slope, Nat.mul_left_comm O.slope, Nat.mul_left_comm O.g] at *; omega
  have c : closing O l k + u + 50000 ≤ (m + 1) * (2 ^ 30 + 2 ^ 8 * u + 8 * O.toll (u + 2 ^ 14)) :=
    le_trans (by unfold closing; nlinarith) (Nat.mul_le_mul (Nat.succ_le_succ hl) b)
  have d : 8192 * O.fix + 8192 * 390 * O.slope ≤ 2 ^ 13 * O.toll (2 ^ 11) + 8192 * 390 := by rw [e]; norm_num at *; omega
  unfold steps
  generalize cap * 2 ^ 36 = x at *
  linarith
theorem first_same {α' : Type} (src : Source O S.cap) (i : Instance) (g : (Rho × Mat) × Mem S.cap → Prog O.Q O.R α')
    (f : (ℕ → Out) × (ℕ → Fin 256 → ℤ) → Prg α') (h : ∀ x : (Fin S.cap → Out) × (Fin S.cap → Fin 256 → ℤ),
      Ladder.Same (src (keptBy S.B x.2) i >>= fun y => g (i.1, begun S.B i x y)) ((f (spread x.1, spread x.2)).via O.hash)) :
    Ladder.Same (firstBy O S.B src i >>= g) ((ahead S >>= f).via O.hash) := by
  rw [Common.via_bind, ahead_hash, firstBy, LawfulMonad.bind_assoc, bind_map_left]
  exact .right _ fun x => by rw [bind_map_left]; exact h x
theorem mlwe_hash (ν : (z : O.Z) → PMF (O.V z)) (D : World.rom.Distinguisher (Vec 6 Fq)) :
    World.rom.mlwe65 D = (World.romWith ν).mlwe65 fun a t => (D a t).via O.hash :=
  congrArg₂ (· - ·) (pr_hash ν _).symm (pr_hash ν _).symm
theorem stmsis_hash (ν : (z : O.Z) → PMF (O.V z)) (D : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target) :
    World.rom.stmsis65 D = (World.romWith ν).stmsis65 fun a t => (D a t).via O.hash := by
  refine (pr_hash ν _).symm.trans (congrArg (World.romWith ν).Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))))
  exact Cost.via_bind O.hash (D a t) _
theorem oneSigner_of (hint : HintsNear) (key : KeyNear) (hc : HintCode) (kc : KeyCode) : OneSigner := fun W B cap c c' z => by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, hB, few⟩ := z
  have : Few cap := ⟨few⟩
  by_cases r : Ranges W B cap
  swap
  · exact ⟨⟨.id, .id, .id, .id⟩, ⟨.id, .id, .id, .id⟩, by change 4 ≤ _; omega, by change 4 ≤ _; omega, fun O S _ eS μ t e _ fit => absurd
      ⟨⟨fit.widths.2.1, z1, fit.widths.2.2.1, z2⟩, ⟨z3, z4, z5, z6⟩, ⟨z7, z8⟩, e ▸ fit.widths.2.2.2.2.2, hB, few⟩ r⟩
  have size (sis : Bool) {d b : Code} (hd : d.size ≤ 14966000) (hb : b.size ≤ 50000) : Reduction.size ⟨(first_made cap B hB d).code, readCode,
      hostCode cap B hB sis c c', b⟩ ≤ 2 ^ 24 + c.size + c'.size := by
    have := size_hostCode (cap := cap) (c := c) (c' := c') hB sis; have := Sized.out (c := readCode); have := Sized.out (c := (first_made cap B hB d).code)
    simp only [Reduction.size]; omega
  refine ⟨_, _, size false (Sized.out (c := (keySource_made kc r).code)) (Sized.out (c := (lastKey_made cap).code)),
    size true (Sized.out (c := (sisSource_made (W := W) hc few).code)) (Sized.out (c := lastSis_made.code)),
    fun O S _ eS μ t e e' fit hf hp A n w u m hA => ?_⟩
  subst e e'
  have top := le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (steps_ge O S.cap t n w (le_refl m) (le_refl u))
  have one := runs hB false hf hp ((first_made S.cap S.B hB _).spec O _ _ ((keySource_made kc r).spec O)) ((lastKey_made S.cap).spec O S rfl)
    (fun y => steps_ge O S.cap t n w) top hA
  have two := runs hB true hf hp ((first_made S.cap S.B hB _).spec O _ _ ((sisSource_made (W := W) hc few).spec O)) (lastSis_made.spec O S)
    (fun y => steps_ge O S.cap t n w) top hA
  refine ⟨one.1, two.1, fun ν v k hv hk => ?_⟩
  have e₁ := mlwe_same (W := .romWith ν) (χ := Stock.key) (D' := fun a b => (keyProg W A a b).via O.hash) fun a b =>
    (one.2 (a, b)).trans (first_same _ (a, b) _ _ fun x => by
      rw [keySource, bind_map_left, keptBy_eq]
      exact .right _ fun y => served false A (a, b) x (b + Common.image a.2 y.1, y.2) fun o s hs => by
        rw [lastKey_eq (spread x.2) y.2, hs]; rfl)
  have e₂ := stmsis_same (W := .romWith ν) (b₁ := 724481) (b₂ := 724481) (B' := fun a b => (sisOn (hintLaw W) A a b).via O.hash) fun a b =>
    (two.2 (a, b)).trans (first_same _ (a, b) _ _ fun x => by
      rw [sisSource, bind_map_left, keptBy_eq]
      exact .right _ fun y => served true A (a, b) x (b, y) fun o s hs => by rw [lastSis_eq (spread x.2) y, hs]; rfl)
  have := bound hint key fit r A m v (fun a => Sim.bind_ret (A a) ▸ leaves_bind (f := .ret) (fun _ u => u.1) (hA a).2.2) hv hk
  rwa [mlwe_hash ν, stmsis_hash ν, World.mlwe65, World.stmsis65, ← e₁, ← e₂] at this
theorem steps_claim : Steps := fun O h g => by
  have t (j : ℕ) : O.toll j ≤ 2 ^ 20 * (j / 1088 + 2) := by unfold Oracles.toll; rw [h]; exact Nat.mul_le_mul g (by omega)
  have a := t (2 ^ 11); have b := t (2 ^ 20 + 2 ^ 14); have c := t (2 ^ 28 + 2 ^ 14)
  unfold steps
  norm_num at *
  omega
end Cost.Short
