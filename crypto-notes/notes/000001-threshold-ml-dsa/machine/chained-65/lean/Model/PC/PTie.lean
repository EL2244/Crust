import Model.PC.Defs
import Model.PE.Hist
import Model.PF.Prod
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] List.finRange List.range

abbrev Row := Fin 2816 → Fin 256
def rowE (r : Row) : List Int := (List.finRange 2816).map fun n => (((r n).val % 16 : Nat) : Int) - 8
def ent (r : Row) (n : Nat) : Int := (rowE r).getD n 0
theorem ent_lt (r : Row) {n : Nat} (h : n < 2816) : ent r n = (((r ⟨n, h⟩).val % 16 : Nat) : Int) - 8 := by
  unfold ent rowE
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact h),
    List.getElem_finRange]
  rfl
theorem rows_getD (V : VB) {l : Nat} (h : l < 49) : V.rows.getD l [] = rowE (V ⟨l, h⟩) := by
  unfold VB.rows
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact h),
    List.getElem_finRange]
  rfl
def lin {F : Type} [Field F] (x : Nat → F) (r : Row) : F := MM.lsum (List.range 2816) fun n => ((ent r n : Int) : F) * x n
theorem rowV_eq {F : Type} [Field F] (V : VB) (x : Nat → F) {l : Nat} (h : l < 49) : rowV V.rows x l = lin x (V ⟨l, h⟩) := by
  unfold rowV lin ent; rw [rows_getD V h]

theorem cast_lsum {F : Type} [Field F] (l : List Nat) (f : Nat → Int) :
    ((MM.lsum l f : Int) : F) = MM.lsum l fun n => ((f n : Int) : F) := by
  induction l with
  | nil => exact Ring.intCast_zero
  | cons a l ih => rw [MM.lsum_cons, MM.lsum_cons, Ring.intCast_add, ih]
def dot (c : Nat → Int) (r : Row) : Int := MM.lsum (List.range 2816) fun n => ent r n * c n
theorem lin_cast {F : Type} [Field F] (c : Nat → Int) (r : Row) : lin (fun n => ((c n : Int) : F)) r = ((dot c r : Int) : F) := by
  unfold lin dot; rw [cast_lsum]; exact MM.lsum_congr fun n _ => (Ring.intCast_mul _ _).symm
theorem lsum_bound (f : Nat → Int) (n : Nat) (h : ∀ i, i < n → -32 ≤ f i ∧ f i ≤ 32) :
    -(32 * n : Int) ≤ MM.lsum (List.range n) f ∧ MM.lsum (List.range n) f ≤ 32 * n := by
  induction n with
  | zero => rw [List.range_zero, MM.lsum_nil]; omega
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n (by omega)
    rw [MM.lsum_range_succ]; omega
theorem dot_bound {c : Nat → Int} (hc : ∀ n, n < 2816 → -4 ≤ c n ∧ c n ≤ 4) (r : Row) : -90112 ≤ dot c r ∧ dot c r ≤ 90112 := by
  have := lsum_bound (fun n => ent r n * c n) 2816 fun i hi => by
    have a := hc i hi
    have b := (r ⟨i, hi⟩).isLt
    show -32 ≤ ent r i * c i ∧ ent r i * c i ≤ 32
    rw [ent_lt r hi]
    generalize c i = x at a
    have : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with e | e | e | e | e | e | e | e | e <;> subst e <;> omega
  unfold dot; omega
theorem lin_congr {F : Type} [Field F] {x y : Nat → F} (h : ∀ n, n < 2816 → x n = y n) (r : Row) : lin x r = lin y r :=
  MM.lsum_congr fun n hn => by rw [h n (List.mem_range.1 hn)]

theorem cast_cenP (x : FP) : ((cenP x : Int) : FP) = x := by
  have a : (((cenP x : Int) : FP).val : Int) = cenP x % 16291530649 := Sig.ZP.val_intCast _
  have b : x.val < 16291530649 := x.val_lt
  have : ((cenP x : Int) : FP).val = x.val := by
    generalize ((cenP x : Int) : FP).val = z at a
    unfold cenP Sig.cmod at a
    split at a <;> omega
  exact Sig.ZP.ext this
theorem cenP_cast (y : Int) : cenP (y : FP) = Sig.cmod y 16291530649 := by
  have a : (((y : FP).val : Nat) : Int) = y % 16291530649 := Sig.ZP.val_intCast _
  unfold cenP; rw [a]; unfold Sig.cmod; simp only [Int.emod_emod]

def eps (a : Sec) (d : Vec) (n : Nat) : Fq := a.q n + cenQ d n + d.q.getD n 0 - ((cenP (a.p n) : Int) : Fq)
theorem two_values (a : Sec) (d : Vec) (l : Nat) (hc : ∀ n, n < 2816 → -4 ≤ cenP (a.p n) ∧ cenP (a.p n) ≤ 4) :
    ∃ t₁ t₂ : Fq, ∀ r : Row, ((cenP (lin a.p r + a.p (4494 + l) - d.p.getD (2816 + l) 0) : Int) : Fq) - lin (cenQ d) r =
      (lin a.q r + a.q (2816 + l)) + lin (d.q.getD · 0) r + d.q.getD (2816 + l) 0 → lin (eps a d) r = t₁ ∨ lin (eps a d) r = t₂ := by
  obtain ⟨B, hB⟩ : ∃ B, B = cenP (a.p (4494 + l) - d.p.getD (2816 + l) 0) := ⟨_, rfl⟩
  refine ⟨(B : Fq) - a.q (2816 + l) - d.q.getD (2816 + l) 0,
    ((if 0 ≤ B then B - 16291530649 else B + 16291530649 : Int) : Fq) - a.q (2816 + l) - d.q.getD (2816 + l) 0, fun r h => ?_⟩
  have y := dot_bound hc r
  have e1 : lin a.p r = ((dot (fun n => cenP (a.p n)) r : Int) : FP) := by
    rw [← lin_cast]; exact lin_congr (fun n _ => (cast_cenP _).symm) r
  have e2 : lin a.p r + a.p (4494 + l) - d.p.getD (2816 + l) 0 = ((dot (fun n => cenP (a.p n)) r + B : Int) : FP) := by
    rw [Ring.intCast_add, hB, cast_cenP, e1]; grind
  have e3 : lin (eps a d) r = lin a.q r + lin (cenQ d) r + lin (d.q.getD · 0) r - ((dot (fun n => cenP (a.p n)) r : Int) : Fq) := by
    rw [← lin_cast]
    unfold lin
    rw [← MM.lsum_add, ← MM.lsum_add, ← MM.lsum_sub]
    exact MM.lsum_congr fun n _ => by unfold eps; grind
  rw [e2, cenP_cast] at h
  have hB' : -8145765324 ≤ B ∧ B ≤ 8145765324 := by
    rw [hB]; unfold cenP Sig.cmod
    generalize ((a.p (4494 + l) - d.p.getD (2816 + l) 0).val : Int) = z
    split <;> omega
  generalize dot (fun n => cenP (a.p n)) r = Y at *
  have c : Sig.cmod (Y + B) 16291530649 = Y + B ∨
      Sig.cmod (Y + B) 16291530649 = Y + (if 0 ≤ B then B - 16291530649 else B + 16291530649) := by
    unfold Sig.cmod; split <;> split <;> omega
  rcases c with c | c <;> rw [c, Ring.intCast_add] at h
  · exact .inl (by rw [e3]; grind)
  · exact .inr (by rw [e3]; grind)

def up (δ : Fin 16) : Fin 256 := ⟨δ.val, by omega⟩
def bump (n : Fin 2816) (δ : Fin 16) (r : Row) : Row := fun m => if m = n then r m + up δ else r m
theorem lin_bump (x : Nat → Fq) (n : Fin 2816) (δ : Fin 16) (r : Row) :
    lin x (bump n δ r) = lin x r + (((((r n + up δ).val % 16 : Nat) : Int) - (((r n).val % 16 : Nat) : Int) : Int) : Fq) * x n := by
  have : lin x (bump n δ r) - lin x r = (((((r n + up δ).val % 16 : Nat) : Int) - (((r n).val % 16 : Nat) : Int) : Int) : Fq) * x n := by
    unfold lin
    rw [← MM.lsum_sub, MM.lsum_single List.nodup_range (List.mem_range.2 n.isLt)]
    · rw [ent_lt _ n.isLt, ent_lt _ n.isLt]
      simp only [bump, Fin.eta, if_true]
      generalize (((r n + up δ).val % 16 : Nat) : Int) = u
      generalize (((r n).val % 16 : Nat) : Int) = v
      simp only [Ring.intCast_sub]
      grind
    · intro m hm e
      have hm := List.mem_range.1 hm
      rw [ent_lt _ hm, ent_lt _ hm]
      simp only [bump, if_neg fun c : (⟨m, hm⟩ : Fin 2816) = n => e (congrArg Fin.val c)]
      grind
  grind
theorem cnt_le_one {α : Type} [FinT α] {p : α → Prop} (h : ∀ a b, p a → p b → a = b) : cnt p ≤ 1 := by
  by_cases c : ∃ a, p a
  · obtain ⟨a, ha⟩ := c
    exact cnt_le_of_list [a] fun b hb => List.mem_singleton.2 (h b a hb ha)
  · rw [cnt_eq_zero fun a ha => c ⟨a, ha⟩]; omega
theorem row_rare {x : Nat → Fq} {n : Fin 2816} (hx : x n ≠ 0) (t₁ t₂ : Fq) :
    cnt (fun r : Row => lin x r = t₁ ∨ lin x r = t₂) ≤ card Row / 8 := by
  have one : ∀ (r : Row) (t : Fq), cnt (fun δ => lin x (bump n δ r) = t) ≤ 1 := fun r t => cnt_le_one fun a b ha hb => by
    rw [lin_bump] at ha hb
    have ea : (r n + up a).val = ((r n).val + a.val) % 256 := Fin.val_add _ _
    have eb : (r n + up b).val = ((r n).val + b.val) % 256 := Fin.val_add _ _
    obtain ⟨u, hu⟩ : ∃ u : Int, u = (((r n + up a).val % 16 : Nat) : Int) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Int, w = (((r n + up b).val % 16 : Nat) : Int) := ⟨_, rfl⟩
    rw [← hu] at ha
    rw [← hw] at hb
    generalize (((r n).val % 16 : Nat) : Int) = v at ha hb
    have e : ((u - w : Int) : Fq) * x n = 0 := by
      simp only [Ring.intCast_sub] at ha hb ⊢; grind
    have e' : ((u - w : Int) : Fq) = 0 := by grind
    have v : ((((u - w : Int) : Fq).val : Nat) : Int) = (u - w) % 8380417 := Sig.ZP.val_intCast _
    rw [e'] at v
    have z : (0 : Fq).val = 0 := rfl
    have h1 := a.isLt
    have h2 := b.isLt
    exact Fin.ext (by omega)
  have := averaging (fun r : Row => lin x r = t₁ ∨ lin x r = t₂) (bump n) (fun δ a b e => funext fun m => by
    have := congrFun e m
    unfold bump at this
    split at this
    · grind
    · exact this) 2 fun r => Nat.le_trans (cnt_or_le _ _) (Nat.add_le_add (one r t₁) (one r t₂))
  unfold PrLe at this
  rw [card_fin] at this
  omega

theorem tieBad_rare (a : Sec) (d : Vec) : (unifT VB).Pr (fun V => decide (TieBad a d V)) ≤ 1 / 2 ^ 147 := by
  have key : PrLe (TieBad a d) 1 (8 ^ 49) := by
    unfold PrLe
    by_cases c : ∃ V, TieBad a d V
    · obtain ⟨_, hc, ⟨n, hn, he⟩, _⟩ := c
      have hx : eps a d (⟨n, hn⟩ : Fin 2816) ≠ 0 := fun e => he (by unfold eps at e; grind)
      have ch := fun l : Fin 49 => two_values a d l hc
      obtain ⟨t₁, ch⟩ := Classical.axiomOfChoice ch
      obtain ⟨t₂, ch⟩ := Classical.axiomOfChoice ch
      have h1 := cnt_forall_le (fun (l : Fin 49) (r : Row) => lin (eps a d) r = t₁ l ∨ lin (eps a d) r = t₂ l) _
        fun l => row_rare hx (t₁ l) (t₂ l)
      rw [card_fin] at h1
      have h2 : cnt (TieBad a d) ≤ _ := Nat.le_trans (cnt_mono fun V hV l => ch l (V l) (by
        have := hV.2.2 l l.isLt
        unfold TieEq at this
        simpa only [rowV_eq V _ l.isLt] using this)) h1
      rw [show card VB = card Row ^ 49 from (card_fun (Fin 49) Row).trans (by rw [card_fin])]
      generalize card Row = N at h2 ⊢
      refine Nat.le_trans (Nat.mul_le_mul_right _ h2) ?_
      rw [← Nat.mul_pow, Nat.one_mul]
      exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
    · rw [cnt_eq_zero fun V h => c ⟨V, h⟩]; omega
  exact Rat.le_trans (PE.pr_of_prLe (by decide) key) (by decide +kernel)

attribute [local irreducible] unifNat unifT
theorem ind_imp {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p → q) : ind (@decide p dp) ≤ ind (@decide q dq) := by
  by_cases c : p
  · rw [decide_eq_true (h c)]; exact ind_le_one _
  · rw [decide_eq_false c]; exact ind_nonneg _
def Hits (a b z : FP) : Prop := a + z = b
theorem sd_rare (c : Nat → FP) (L : List FP) :
    (draws (unifNat 16291530649) 0 12).Pr (fun sd => decide ((tab 12 fun n => c n + (sd n : FP)) = L)) ≤ 1 / 2 ^ 407 := by
  have one : ∀ j ∈ List.range 12, (unifNat 16291530649).Pr (fun x => decide (Hits (c j) (L.getD j 0) (x : FP))) ≤
      1 / 16291530649 := fun j _ => by
    have e := PF.unifNat_Zp P fun z : FP => ind (decide (Hits (c j) (L.getD j 0) z))
    have p : PrLe (Hits (c j) (L.getD j 0)) 1 16291530649 := by
      unfold PrLe
      have := cnt_le_one (p := Hits (c j) (L.getD j 0)) fun a b ha hb => by unfold Hits at *; grind
      have k : card FP = 16291530649 := card_Zp _
      rw [k]; exact Nat.mul_le_mul_right _ this
    have e' : (unifNat 16291530649).Pr (fun x => decide (Hits (c j) (L.getD j 0) (x : FP))) =
        (unifT FP).Pr fun z => decide (Hits (c j) (L.getD j 0) z) := e
    rw [e']; exact Rat.le_trans (PE.pr_of_prLe (by omega) p) (by decide +kernel)
  have := PF.prodF_all_le (fun _ => unifNat 16291530649) (fun _ => 0) (fun j x => Hits (c j) (L.getD j 0) (x : FP))
    (ρ := 1 / 16291530649) (by decide +kernel) List.nodup_range one
  rw [List.length_range] at this
  refine Rat.le_trans (Dist.E_mono _ fun sd => ?_) (Rat.le_trans this (by decide +kernel))
  exact ind_imp fun e j hj => by unfold Hits; rw [← e, PA.getD_tab _ _ (List.mem_range.1 hj)]

end E2E.PC
