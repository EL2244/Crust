import MoulinTracked.Proof.Lines35.KernC0a
import MoulinTracked.Proof.Lines35.KernC0b
import MoulinTracked.Proof.Lines35.KernC0c
import MoulinTracked.Proof.Lines35.KernC0d
import MoulinTracked.Proof.Lines35.KernC0e
import MoulinTracked.Proof.Lines35.KernC0f
import MoulinTracked.Proof.Lines35.KernC1a
import MoulinTracked.Proof.Lines35.KernC1b
import MoulinTracked.Proof.Lines35.KernOkA
import MoulinTracked.Proof.Lines35.KernOkB
import MoulinTracked.Proof.Lines35.KernOkC
import MoulinTracked.Proof.Lines35.LayMain
import MoulinTracked.Proof.Lines35.LaySum
import MoulinTracked.Proof.Lines35.QuadTop

open Finset

set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.High

lemma lev_ok : LevOK l1 al be where
  ua := ub_of (q := 24 / 49 / 10300888) (by norm_num [al]) (by decide +kernel)
  da := ub_of (q := -(24 / 49 / 10300888)) (by norm_num [al]) (by decide +kernel)
  ub := ub_of (q := 24 / 10300888) (by norm_num [be]) (by decide +kernel)
  db := ub_of (q := -(24 / 10300888)) (by norm_num [be]) (by decide +kernel)
  J := rfl
  r0 := rfl
  pos := by norm_num [al]
  top := by norm_num [al]
  fall := by norm_num [al, be]

lemma tab_ok : TabOK tb al be := tabOK lev_ok fun p hp => by
  rcases lt_or_ge p 300 with h0 | h0
  · exact okFrom_at okA p.zero_le (by omega)
  rcases lt_or_ge p 600 with h1 | h1
  · exact okFrom_at okB h0 (by omega)
  exact okFrom_at okC h1 (by omega)

lemma cn_ok : (√(1 - (24 / 25) ^ 2))⁻¹ * (2 : ℝ) ^ 64 ≤ cn1 := by
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), ← div_le_iff₀ (by norm_num [cn1])]
  exact Real.le_sqrt_of_sq_le (by norm_num [cn1])

lemma typ0 : TypOK t0 0 0 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
lemma setB0 : SettOK sB0 t0 (7 / 2) (2 / 5) (11 / 25) :=
  settOK (w := 7 / 2) (x := 2 / 5) (κ := 11 / 25) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma typ1 : TypOK t1 1 0 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
lemma setB1 : SettOK sB1 t1 (7 / 2) (2 / 5) (11 / 25) :=
  settOK (w := 7 / 2) (x := 2 / 5) (κ := 11 / 25) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
lemma typ2 : TypOK t1 2 0 := ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

lemma setL00 : SettOK sL00 t0 (27 / 25) 1 ((21 / 25 : ℚ) : ℝ) :=
  settOK (w := 27 / 25) (x := 1) (by norm_num) (by norm_num) rfl (by decide +kernel)
lemma setL01 : SettOK sL01 t1 (27 / 25) 1 ((21 / 25 : ℚ) : ℝ) :=
  settOK (w := 27 / 25) (x := 1) (by norm_num) (by norm_num) rfl (by decide +kernel)
lemma setL10 : SettOK sL10 t0 (27 / 25) 1 ((0 / 1 : ℚ) : ℝ) :=
  settOK (w := 27 / 25) (x := 1) (by norm_num) (by norm_num) rfl (by decide +kernel)
lemma setL11 : SettOK sL11 t1 (27 / 25) 1 ((0 / 1 : ℚ) : ℝ) :=
  settOK (w := 27 / 25) (x := 1) (by norm_num) (by norm_num) rfl (by decide +kernel)

def phiB : ℕ → ℚ
  | 0 => -20214 / 10 ^ 7
  | 1 => -20212 / 10 ^ 7
  | _ => -20212 / 10 ^ 7

def bd : ℕ → Lay.Bd
  | 0 => ⟨63, 20, 110, 189 / 100, 21 / 25, 1617 / 1000000, 1903 / 2000000, 33757 / 100, 0, 6247, -39335 / 10 ^ 7, -39335 / 10 ^ 7, -39335 / 10 ^ 7⟩
  | 1 => ⟨63, 20, 109, 189 / 100, 21 / 25, 5329 / 1000000, 4987 / 1000000, 33757 / 100, 6247, 19539, -28055 / 10 ^ 7, -28055 / 10 ^ 7, -28055 / 10 ^ 7⟩
  | 2 => ⟨63, 20, 108, 189 / 100, 21 / 25, 769 / 50000, 411 / 25000, 33757 / 100, 19539, 60555, 88326 / 10 ^ 7, 88322 / 10 ^ 7, 88322 / 10 ^ 7⟩
  | 3 => ⟨63, 20, 89, 189 / 100, 21 / 25, 2709 / 50000, 1039 / 25000, 33757 / 100, 60555, 177924, 827266 / 10 ^ 7, 827194 / 10 ^ 7, 827194 / 10 ^ 7⟩
  | 4 => ⟨63, 20, 38, 189 / 100, 21 / 25, 391 / 2500, 3531 / 50000, 33757 / 100, 177924, 371084, 3222490 / 10 ^ 7, 3221689 / 10 ^ 7, 3221689 / 10 ^ 7⟩
  | _ => ⟨35, 5, 5, 0 / 1, 0 / 1, 0 / 1, 1877 / 100000, 0 / 1, 371084, 1719569, 3600257 / 10 ^ 7, 3599235 / 10 ^ 7, 3599235 / 10 ^ 7⟩

lemma chain_ok : Lay.Chain bd 5 112 := by decide +kernel

theorem line0 : (bd 0).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL00 (by decide) (eu := eu0) (ed := ed0) (h1 := 34) rfl
      [(0, 6, 287383886981844), (6, 6, 41696661450), (12, 6, 38187798653382), (18, 6, 6302374990381442), (24, 5, 98750630144212535), (29, 5, 413537999697346531)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.1, c0b.2.1, c0c.2.1, c0d.2.1, c0e.2.1, c0f.2.1, nofun⟩) (by decide) c0mid.2.1
      (β := 1903 / 2000000) (Φ := -39335 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL01 (by decide) (eu := eu0) (ed := ed0) (h1 := 38) rfl
      [(0, 19, 293071786768073), (19, 19, 521574295259272021)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.1, c1b.2.1, nofun⟩) (by decide) c1mid.2.1
      (β := 1903 / 2000000) (Φ := -39335 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL01 (by decide) (eu := eu0) (ed := ed0) (h1 := 38) rfl
      [(0, 19, 293071786768073), (19, 19, 521574295259272021)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.1, c1b.2.1, nofun⟩) (by decide) c1mid.2.1
      (β := 1903 / 2000000) (Φ := -39335 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem line1 : (bd 1).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL00 (by decide) (eu := eu1) (ed := ed1) (h1 := 34) rfl
      [(0, 6, 315025913335809), (6, 6, 43040555417), (12, 6, 38809912692428), (18, 6, 6348117867648864), (24, 5, 99028944633022245), (29, 5, 413819878302214060)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.2.1, c0b.2.2.1, c0c.2.2.1, c0d.2.2.1, c0e.2.2.1, c0f.2.2.1, nofun⟩) (by decide) c0mid.2.2.1
      (β := 4987 / 1000000) (Φ := -28055 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL01 (by decide) (eu := eu1) (ed := ed1) (h1 := 38) rfl
      [(0, 19, 320821958191541), (19, 19, 522186468923599727)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.1, c1b.2.2.1, nofun⟩) (by decide) c1mid.2.2.1
      (β := 4987 / 1000000) (Φ := -28055 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL01 (by decide) (eu := eu1) (ed := ed1) (h1 := 38) rfl
      [(0, 19, 320821958191541), (19, 19, 522186468923599727)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.1, c1b.2.2.1, nofun⟩) (by decide) c1mid.2.2.1
      (β := 4987 / 1000000) (Φ := -28055 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem line2 : (bd 2).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL00 (by decide) (eu := eu2) (ed := ed2) (h1 := 34) rfl
      [(0, 6, 651582777661985), (6, 6, 57725586127), (12, 6, 45393557142423), (18, 6, 6824123836983606), (24, 5, 101900911648978687), (29, 5, 416715647544439000)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.2.2.1, c0b.2.2.2.1, c0c.2.2.2.1, c0d.2.2.2.1, c0e.2.2.2.1, c0f.2.2.2.1, nofun⟩) (by decide) c0mid.2.2.2.1
      (β := 411 / 25000) (Φ := 88326 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL01 (by decide) (eu := eu2) (ed := ed2) (h1 := 38) rfl
      [(0, 19, 658500375137137), (19, 19, 528494366431942986)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.1, c1b.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.1
      (β := 411 / 25000) (Φ := 88322 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL01 (by decide) (eu := eu2) (ed := ed2) (h1 := 38) rfl
      [(0, 19, 658500375137137), (19, 19, 528494366431942986)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.1, c1b.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.1
      (β := 411 / 25000) (Φ := 88322 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem line3 : (bd 3).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL00 (by decide) (eu := eu3) (ed := ed3) (h1 := 34) rfl
      [(0, 6, 5787175417225925), (6, 6, 186308565161), (12, 6, 93241395106308), (18, 6, 9948944535601428), (24, 5, 119797694367224766), (29, 5, 434260678139904500)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.2.2.2.1, c0b.2.2.2.2.1, c0c.2.2.2.2.1, c0d.2.2.2.2.1, c0e.2.2.2.2.1, c0f.2.2.2.2.1, nofun⟩) (by decide) c0mid.2.2.2.2.1
      (β := 1039 / 25000) (Φ := 827266 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL01 (by decide) (eu := eu3) (ed := ed3) (h1 := 38) rfl
      [(0, 19, 5800610732706358), (19, 19, 567452940681172443)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.1, c1b.2.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.2.1
      (β := 1039 / 25000) (Φ := 827194 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL01 (by decide) (eu := eu3) (ed := ed3) (h1 := 38) rfl
      [(0, 19, 5800610732706358), (19, 19, 567452940681172443)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.1, c1b.2.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.2.1
      (β := 1039 / 25000) (Φ := 827194 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem line4 : (bd 4).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL00 (by decide) (eu := eu4) (ed := ed4) (h1 := 34) rfl
      [(0, 6, 76806165230286904), (6, 6, 892290225430), (12, 6, 270493298972085), (18, 6, 19062855704518638), (24, 5, 165479813918209172), (29, 5, 475784371592321441)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.2.2.2.2.1, c0b.2.2.2.2.2.1, c0c.2.2.2.2.2.1, c0d.2.2.2.2.2.1, c0e.2.2.2.2.2.1, c0f.2.2.2.2.2.1, nofun⟩) (by decide) c0mid.2.2.2.2.2.1
      (β := 3531 / 50000) (Φ := 3222490 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL01 (by decide) (eu := eu4) (ed := ed4) (h1 := 38) rfl
      [(0, 19, 76805887113028170), (19, 19, 664728909395872494)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.2.1, c1b.2.2.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.2.2.1
      (β := 3531 / 50000) (Φ := 3221689 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL01 (by decide) (eu := eu4) (ed := ed4) (h1 := 38) rfl
      [(0, 19, 76805887113028170), (19, 19, 664728909395872494)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.2.1, c1b.2.2.2.2.2.1, nofun⟩) (by decide) c1mid.2.2.2.2.2.1
      (β := 3531 / 50000) (Φ := 3221689 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem line5 : (bd 5).Line (27 / 25) := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ0) tab_ok cn_ok setL10 (by decide) (eu := eu5) (ed := ed5) (h1 := 34) rfl
      [(0, 6, 51918445109888858), (6, 6, 1868849807026105), (12, 6, 13637855585625650), (18, 6, 85639353842080405), (24, 5, 227977074656077018), (29, 5, 400363717385932957)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.2.2.2.2.2.2, c0b.2.2.2.2.2.2, c0c.2.2.2.2.2.2, c0d.2.2.2.2.2.2, c0e.2.2.2.2.2.2, c0f.2.2.2.2.2.2, nofun⟩) (by decide) c0mid.2.2.2.2.2.2
      (β := 1877 / 100000) (Φ := 3600257 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ1) tab_ok cn_ok setL11 (by decide) (eu := eu5) (ed := ed5) (h1 := 38) rfl
      [(0, 19, 62002723256198409), (19, 19, 723187311348243733)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.2.2, c1b.2.2.2.2.2.2, nofun⟩) (by decide) c1mid.2.2.2.2.2.2
      (β := 1877 / 100000) (Φ := 3599235 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this
  · have := lineB_le (n5 := 0) (by rw [h]; exact typ2) tab_ok cn_ok setL11 (by decide) (eu := eu5) (ed := ed5) (h1 := 38) rfl
      [(0, 19, 62002723256198409), (19, 19, 723187311348243733)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.2.2.2.2.2.2, c1b.2.2.2.2.2.2, nofun⟩) (by decide) c1mid.2.2.2.2.2.2
      (β := 1877 / 100000) (Φ := 3599235 / 10 ^ 7) (by decide +kernel)
    rw [h]; exact this

theorem lineB : LineBoundW (DeltaW (nHat (2 / 5))) (7 / 2) (11 / 25) 95 fun t => phiB t := fun a => by
  have ht := (Zero.typ a).lt
  obtain h | h | h : lineType a = 0 ∨ lineType a = 1 ∨ lineType a = 2 := by omega
  · have := line_le (h ▸ typ0) tab_ok cn_ok setB0 (by decide) (h1 := 34) rfl
      [(0, 6, 1073780318), (6, 6, 7975709640), (12, 6, 25584478238747), (18, 6, 6000919123438638), (24, 5, 99301060833620752), (29, 5, 414694285746415424)]
      (by simp only [List.forall_mem_cons]; exact ⟨c0a.1, c0b.1, c0c.1, c0d.1, c0e.1, c0f.1, nofun⟩) (by decide) c0mid.1
      (Φ := phiB 0) (by decide +kernel)
    rw [h]; exact this
  · have := line_le (h ▸ typ1) tab_ok cn_ok setB1 (by decide) (h1 := 38) rfl
      [(0, 19, 2646382946151), (19, 19, 523014946700492672)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.1, c1b.1, nofun⟩) (by decide) c1mid.1
      (Φ := phiB 1) (by decide +kernel)
    rw [h]; exact this
  · have := line_le (h ▸ typ2) tab_ok cn_ok setB1 (by decide) (h1 := 38) rfl
      [(0, 19, 2646382946151), (19, 19, 523014946700492672)]
      (by simp only [List.forall_mem_cons]; exact ⟨c1a.1, c1b.1, nofun⟩) (by decide) c1mid.1
      (Φ := phiB 2) (by decide +kernel)
    rw [h]; exact this

lemma nHat_one : nHat 1 = nT (24 / 25) := by funext l T; simp [nHat]

theorem genA : genW (nT (24 / 25)) (27 / 25) ≤ Real.exp 112 :=
  by
    simpa only [nHat_one, Nat.cast_ofNat] using Lay.gen_lay chain_ok fun i hi => by
      interval_cases i
      exacts [line0, line1, line2, line3, line4, line5]

theorem genB : genW (nHat (2 / 5)) (7 / 2) ≤ Real.exp 14 :=
  Quad.gen_B lineB (genW_eq _ _) (by norm_num [phiB])

end MoulinTracked.Proof.Lines35.Kern
