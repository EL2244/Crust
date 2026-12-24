import MoulinProg.PDims1
/-! The packed batch: the program for the sizes, last part. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

def tl : Nat → Stmt → Stmt
  | n + 1, .seq _ b => tl n b
  | _, s => s
/-- The rest of j_pdims from statement n on. -/
def Rest (O : Oracle) (n : Nat) (vs : List Nat) (z hd : Vec) (T : Task) (x me : Nat) (tr : Events) : Prop :=
  wp O (tl n j_pdims.body) vs [z, hd] tr (fun vs as tr' => tr' = tr ∧ ∃ r, Val vs as j_pdims.res r ∧
    (fun (_ : Nat) (out : Nat → Vec) => Dims T x me (out 0)) r fun j => (outsOf j_pdims.head.params as).getD j #[]) fun _ => False
def putOrder : List Nat := [1, 2, 3, 4, 5, 0, 6, 7, 59, 60, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 58, 22, 23, 18, 28, 29, 19, 20, 24, 25, 26, 27, 21, 31, 32, 33, 34, 30, 55, 35, 36, 37, 38, 39, 47, 48, 40, 41, 42, 43, 44, 45, 46, 56, 57, 49, 50, 51, 52, 54, 53]
/-- The first n entries in the order of the program stand. -/
structure Got (T : Task) (x me : Nat) (z : Vec) (n : Nat) : Prop where
  size : z.size = 64
  get : ∀ k, k ∈ putOrder.take n → rd z k = (dims T x me).getD k 0
  zero : ∀ k, 61 ≤ k → rd z k = 0
section
variable {T : Task} {x me n : Nat} {z : Vec} (h : Got T x me z n)
include h
theorem Got.more (e : rd z (putOrder.getD n 0) = (dims T x me).getD (putOrder.getD n 0) 0) : Got T x me z (n + 1) :=
  ⟨h.size, fun k hk => by
    rw [List.take_add_one, List.mem_append, Option.mem_toList] at hk
    rcases hk with c | c
    · exact h.get k c
    · rw [List.getD_eq_getElem?_getD, c] at e; exact e, h.zero⟩
theorem Got.other {k : Nat} (v : Nat) (hk : k < 61 ∧ k ∉ putOrder.take n) : Got T x me (wr z k v) n :=
  ⟨size_wr.trans h.size, fun j hj => (rd_wr_ne fun e : j = k => hk.2 (e ▸ hj)).trans (h.get j hj), fun j hj => (rd_wr_ne (by omega)).trans (h.zero j hj)⟩
theorem Got.put {v : Nat} (e : v = (dims T x me).getD (putOrder.getD n 0) 0) (hk : putOrder.getD n 0 < 61 ∧ putOrder.getD n 0 ∉ putOrder.take n := by decide) :
    Got T x me (wr z (putOrder.getD n 0) v) (n + 1) := (h.other v hk).more ((rd_wr_same (by rw [h.size]; omega)).trans e)
end
theorem Got.all {T : Task} {x me : Nat} {z : Vec} (h : Got T x me z 61) : z.toList = dims T x me :=
  toList_of_rd h.size fun k hk => by
    by_cases c : k < 61
    · exact h.get k ((by decide : ∀ k, k < 61 → k ∈ putOrder.take 61) k c)
    · rw [h.zero k (by omega)]; rw [h.size] at hk
      obtain rfl | rfl | rfl : k = 61 ∨ k = 62 ∨ k = 63 := by omega
      all_goals rfl
variable {T : Task} {me x : Nat} {hd : Vec} (t1' : T.m ≤ 128) (h0 : me < T.m) (hs : hd.size = 608) (hb : Bnd hd 256) (h3 : rd hd 3 = T.f)
  (h6 : rd hd 6 = T.κ) (h5 : rd hd 5 = T.K) (h7 : rd hd 7 = T.w) (h10 : rd hd 10 = me) (h8 : rd hd 7 + rd hd 8 = T.m)
  (he : word hd 280 = x) (hx : x < 2 ^ 40)
include t1' h0 hs hb h3 h6 h5 h7 h10 h8
section
include he hx
theorem restE {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 : Nat} {tr : Events} {z : Vec} (names : Names j_pdims.head)
    (hcut : Got T x me z 54) : Rest O 66 [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] z hd T x me tr := by
  have S := pdims_le T t1' hx
  unfold Rest
  have r32 : rd z 32 = a0 T := hcut.get 32 (by decide); have r33 : rd z 33 = a1 T := hcut.get 33 (by decide)
  have r34 : rd z 34 = a2 T := hcut.get 34 (by decide); have r16 : rd z 16 = nD T := hcut.get 16 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_cut Got T x me z 55
  · vc <;> first | exact hcut.put (by simp only [r32, r33, r34, r16]; rfl) | omega
  clear hcut_0 r32 r33 r34 r16
  clear this; clear this; clear this
  have r47 : rd z 47 = xX T x := hcut.get 47 (by decide); have r57 : rd z 57 = nV T := hcut.get 57 (by decide)
  vc_cut Got T x me z 56
  · vc <;> first | exact hcut.put (by simp only [r47, r57]; rfl) | omega
  clear hcut_0 r47 r57
  have r49 : rd z 49 = xT T x := hcut.get 49 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  have r14 : rd z 14 = T.nmx := hcut.get 14 (by decide); have r15 : rd z 15 = T.nun := hcut.get 15 (by decide)
  vc_cut Got T x me z 57
  · vc <;> first | exact hcut.put (by simp only [r49, r2, r14, r15]; rfl) | omega
  clear hcut_0 r49 r2 r14 r15
  have r50 : rd z 50 = xV T x := hcut.get 50 (by decide); have r57 : rd z 57 = nV T := hcut.get 57 (by decide)
  have r0 : rd z 0 = T.m := hcut.get 0 (by decide)
  vc_cut Got T x me z 58
  · vc <;> first | exact hcut.put (by simp only [r50, r57, r0]; rfl) | omega
  clear hcut_0 r50 r57 r0
  have r51 : rd z 51 = xF T x := hcut.get 51 (by decide); have r30 : rd z 30 = nF T := hcut.get 30 (by decide)
  vc_cut Got T x me z 59
  · vc <;> first | exact hcut.put (by simp only [r51, r30]; rfl) | omega
  clear hcut_0 r51 r30
  have r56 : rd z 56 = xC T x := hcut.get 56 (by decide); have r22 : rd z 22 = T.M1 := hcut.get 22 (by decide)
  have r23 : rd z 23 = T.M2 := hcut.get 23 (by decide); have r52 : rd z 52 = xG T x := hcut.get 52 (by decide)
  have r55 : rd z 55 = nG T := hcut.get 55 (by decide); have r47 : rd z 47 = xX T x := hcut.get 47 (by decide)
  have r13 : rd z 13 = T.Kc := hcut.get 13 (by decide); have r35 : rd z 35 = x := hcut.get 35 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  have : x ≤ xX T x := by simp only [xX, xH, xZ, xQ, xB]; omega
  vc_cut Got T x me z 60
  · vc <;> first | exact hcut.put (by simp only [r56, r22, r23, r52, r55, r47, r13, r35]; have := top_eq T x; show top T x - x = es T; omega) | omega
  clear hcut_0 r56 r22 r23 r52 r55 r47 r13 r35
  clear this; clear this; clear this
  have r30 : rd z 30 = nF T := hcut.get 30 (by decide); have r11 : rd z 11 = T.R := hcut.get 11 (by decide)
  have r22 : rd z 22 = T.M1 := hcut.get 22 (by decide); have r23 : rd z 23 = T.M2 := hcut.get 23 (by decide)
  have r55 : rd z 55 = nG T := hcut.get 55 (by decide); have r20 : rd z 20 = T.n2 := hcut.get 20 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_cut Got T x me z 61
  · vc <;> first | exact hcut.put (by simp only [r30, r11, r22, r23, r55, r20]; rfl) | omega
  clear hcut_0 r30 r11 r22 r23 r55 r20
  clear this; clear this
  vc
  exact ⟨hcut.all, t1', h0, hx⟩
theorem restD {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 : Nat} {tr : Events} {z : Vec} (names : Names j_pdims.head)
    (hcut : Got T x me z 42) : Rest O 54 [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] z hd T x me tr := by
  have S := pdims_le T t1' hx
  unfold Rest
  have r37 : rd z 37 = xQ T x := hcut.get 37 (by decide); have r20 : rd z 20 = T.n2 := hcut.get 20 (by decide)
  vc_cut Got T x me z 43
  · vc <;> first | exact hcut.put (by simp only [r37, r20]; rfl) | omega
  clear hcut_0 r37 r20
  have r38 : rd z 38 = xZ T x := hcut.get 38 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  have r16 : rd z 16 = nD T := hcut.get 16 (by decide)
  vc_cut Got T x me z 44
  · vc <;> first | exact hcut.put (by simp only [r38, r9, r16]; rfl) | omega
  clear hcut_0 r38 r9 r16
  have r39 : rd z 39 = xH T x := hcut.get 39 (by decide); have r13 : rd z 13 = T.Kc := hcut.get 13 (by decide)
  vc_cut Got T x me z 45
  · vc <;> first | exact hcut.put (by simp only [r39, r13]; rfl) | omega
  clear hcut_0 r39 r13
  have r47 : rd z 47 = xX T x := hcut.get 47 (by decide); have r21 : rd z 21 = xb T 12 := hcut.get 21 (by decide)
  vc_cut Got T x me z 46
  · vc <;> first | exact hcut.put (by simp only [r47, r21]; rfl) | omega
  clear hcut_0 r47 r21
  have r48 : rd z 48 = xY T x := hcut.get 48 (by decide); have r21 : rd z 21 = xb T 12 := hcut.get 21 (by decide)
  vc_cut Got T x me z 47
  · vc <;> first | exact hcut.put (by simp only [r48, r21]; rfl) | omega
  clear hcut_0 r48 r21
  have r40 : rd z 40 = xL T x := hcut.get 40 (by decide); have r31 : rd z 31 = lb T 12 := hcut.get 31 (by decide)
  vc_cut Got T x me z 48
  · vc <;> first | exact hcut.put (by simp only [r40, r31]; rfl) | omega
  clear hcut_0 r40 r31
  have r41 : rd z 41 = xM T x := hcut.get 41 (by decide); have r10 : rd z 10 = T.b := hcut.get 10 (by decide)
  vc_cut Got T x me z 49
  · vc <;> first | exact hcut.put (by simp only [r41, r10]; rfl) | omega
  clear hcut_0 r41 r10
  have r42 : rd z 42 = xX' T x := hcut.get 42 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  vc_cut Got T x me z 50
  · vc <;> first | exact hcut.put (by simp only [r42, r3]; rfl) | omega
  clear hcut_0 r42 r3
  have r43 : rd z 43 = xY' T x := hcut.get 43 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  vc_cut Got T x me z 51
  · vc <;> first | exact hcut.put (by simp only [r43, r3]; rfl) | omega
  clear hcut_0 r43 r3
  have r44 : rd z 44 = xU T x := hcut.get 44 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  vc_cut Got T x me z 52
  · vc <;> first | exact hcut.put (by simp only [r44, r3]; rfl) | omega
  clear hcut_0 r44 r3
  have r45 : rd z 45 = xN T x := hcut.get 45 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide)
  vc_cut Got T x me z 53
  · vc <;> first | exact hcut.put (by simp only [r45, r2, r10]; rfl) | omega
  clear hcut_0 r45 r2 r10
  have r46 : rd z 46 = xD T x := hcut.get 46 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  have r8 : rd z 8 = T.G := hcut.get 8 (by decide)
  vc_cut Got T x me z 54
  · vc <;> first | exact hcut.put (by simp only [r46, r2, r8]; rfl) | omega
  clear hcut_0 r46 r2 r8
  exact restE O t1' h0 hs hb h3 h6 h5 h7 h10 h8 he hx names hcut
end
end Threshold.JPf.Pk
