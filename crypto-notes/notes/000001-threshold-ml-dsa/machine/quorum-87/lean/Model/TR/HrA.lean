import Model.TR.Twin
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s s' : RWorld K} {x y : SB K} {P : RProc K} {u : Msg} {ρ : Rec K}
attribute [local irreducible] form

theorem Noted.grow {k i j th v} (h : Noted c s x k i j th v) (e : Ext s s') (g : Grow x y) : Noted c s' y k i j th v := h.mono e.disk g
theorem hr_lst {R : Par} {r snd rcv len} : R.lst r ≠ some ⟨some .acc, snd, rcv, len⟩ := fun h => by
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals cases h
theorem hr_toG {U : Setup} {P : RProc K} {nm : Tn} {j : Id} (h : (Tn.acc, j) ∈ toG U P nm) : nm = .acc := by
  obtain ⟨_, _, e⟩ := List.mem_map.1 h
  exact congrArg Prod.fst e
theorem hr_tags {R : Par} {i : Id} {tr : List Reply} {g : Tag} (h : g ∈ (alone R i).newTags J0 i tr {}) : g.nm ≠ .acc := fun q => by
  rw [alone_newTags] at h
  unfold Par.newTags at h
  split at h
  · rename_i e
    split at h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
      dsimp only at q; rw [q] at e; exact hr_lst e
    · cases h
  · cases h
theorem Core.no_acc (C : Core c s x P u ρ) (j : Id) : (Tn.acc, j) ∉ ρ.tl := fun h => by
  cases C with
  | first => cases h
  | run =>
    obtain ⟨g, hg, e⟩ := List.mem_map.1 h
    exact hr_tags hg (congrArg Prod.fst e)
  | pass =>
    dsimp only at h; split at h
    · cases h
    · cases hr_toG h
  | _ => cases hr_toG h
theorem Core.out_eq (C : Core c s x P u ρ) : P.hd.kind = .batch → P.cs ≠ none → ∃ J ω tr,
    Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) J.known ∧
      P.out = (c.U.par P.hd).out (view (alone (c.U.par P.hd) P.i).C ω P.i J) P.i tr := by
  induction C with
  | first _ id _ _ _ _ _ _ _ e => intro _ hc; rw [e] at hc; exact absurd id.2.2.2.1 hc
  | run _ g _ _ e => intro _ hc; rw [e] at hc; exact absurd g.pre hc
  | pass C g o _ _ _ e =>
    intro _ _
    obtain ⟨J, _, _, _, f, _, _, a, _⟩ := C.pr.step g (by rw [o]; nofun) (by rw [o]; nofun)
    rw [a] at o
    rw [e]
    exact ⟨J, _, _, f, (emit_pass o).2.2.2.1⟩
  | loaded _ k a _ _ _ _ _ e ih => intro _ _; rw [e]; exact ih k (by rw [a]; nofun)
  | seed _ k _ _ _ _ _ _ _ _ e => intro q; rw [e] at q; cases k.symm.trans q
  | tz _ k _ _ _ _ _ _ _ e => intro q; rw [e] at q; cases k.symm.trans q
  | tee _ k _ _ _ _ _ _ e => intro q; rw [e] at q; cases k.symm.trans q
  | storedK _ k _ _ _ _ _ _ e => intro q; rw [e] at q; cases k.symm.trans q
  | storedR _ _ _ k _ _ _ e => intro q; rw [e] at q; cases k.symm.trans q
theorem hr_find {α β κ : Type} [DecidableEq κ] (k : α → κ) : ∀ {l : List α} {v : List β}, v.length = l.length → (l.map k).Nodup →
    ∀ {a}, a ∈ l → ∃ b, (a, b) ∈ l.zip v ∧ (l.zip v).find? (fun x => k x.1 = k a) = some (a, b)
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | a :: l, b :: v, hl, nd, e, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.zip_cons_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self, by simp⟩
    · obtain ⟨d, h1, h2⟩ := hr_find k (Nat.succ.inj hl) nd.2 h
      exact ⟨d, List.mem_cons_of_mem _ h1, by
        rw [List.find?_cons_of_neg (by simpa using fun (q : k a = k e) => nd.1 (q ▸ List.mem_map_of_mem h)), h2]⟩
theorem own_out {R : Par} (kb : R.kind = .batch) (v : View) {i k : Id} (tr : List Reply) (hk : k ∈ R.S) (ne : k ≠ i) (lt : k.val < 128)
    {p n : Nat} (hp : p < 32) (hn : n < 60) : ownAt (R.out v i tr) p k n = v.s.p .late (lo i k) (hi i k) (rowNo i k p n) := by
  have e0 : ∀ cs b w m, (R.outP cs b w).p (pd + m) = 0 := fun cs b w m => by
    have a : ¬ pd + m < 3840 := by unfold pd; omega
    have d : xb ≤ pd + m := by unfold pd xb; omega
    have f : R.inX (pd + m) = false := decide_eq_false (by unfold pd xb nPh; omega)
    simp only [Par.outP, a, d, f, if_true, if_false, Bool.false_eq_true]
  have b0 : 8192 * p + 60 * k.val + n < 262144 := by omega
  have b1 : 60 * k.val + n < 8192 := by omega
  have m1 : (8192 * p + 60 * k.val + n) % 8192 = 60 * k.val + n := by rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt b1]
  have e2 : (8192 * p + 60 * k.val + n) % 262144 / 8192 = p := by
    rw [Nat.mod_eq_of_lt b0, Nat.add_assoc, Nat.mul_add_div (by decide), Nat.div_eq_of_lt b1, Nat.add_zero]
  have e3 : (8192 * p + 60 * k.val + n) % 8192 % 60 = n := by rw [m1, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  have e1 : (Fin.ofNat 256 ((8192 * p + 60 * k.val + n) % 8192 / 60) : Id) = k := Fin.ext (by
    show _ % 256 = _; rw [m1, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hn, Nat.add_zero, Nat.mod_eq_of_lt k.isLt])
  have e4 : privAt v.s.p R.S i (pd + (8192 * p + 60 * k.val + n)) = rowAt v.s.p i k p n := by
    unfold privAt
    dsimp only
    rw [Nat.add_sub_cancel_left, e1, e2, e3, if_neg (Nat.not_lt.2 (Nat.le_trans (by decide : pv ≤ pd) (Nat.le_add_right ..))),
      if_neg (Nat.not_lt.2 (Nat.le_add_right ..)), if_pos ⟨Nat.lt_trans b0 (by decide), hk, ne⟩, if_pos b0]
  have e5 : rowAt v.s.p i k p n = v.s.p .late (lo i k) (hi i k) (rowNo i k p n) := by unfold rowAt lo hi; split <;> rfl
  unfold ownAt Par.out
  rw [kb]
  simp only [Sec.add, e0, Par.priv, kb, if_true, e4, e5]
  grind
theorem out_late (B : Base c s x) (C : Core c s x P u ρ) (kb : P.hd.kind = .batch) (hc : P.cs ≠ none) {k : Id}
    (hk : k ∈ mates c.U P.hd P.i) : ∃ z, ans x.1 (x.1.name (P.pk k)) (.late ρ.rid (lo P.i k) (hi P.i k) false) = some z ∧
      ∀ p n, p < 32 → n < 60 → ownAt P.out p k n = rd22 z.2.1 (rowNo P.i k p n) := by
  obtain ⟨J, ω, tr, ⟨bp, bq, e, l1, _, a1, _⟩, o⟩ := C.out_eq kb hc
  have S := B.says C
  have ok := S.static.ok
  have me := (keeps_S ok kb S.static.place).1 (C.pr.keep.1 hc)
  have m := List.mem_filter.1 hk
  have ne : k ≠ P.i := of_decide_eq_true m.2
  have hd : (P.pk k, Lab.late, lo P.i k, hi P.i k) ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk := by
    unfold fcalls; rw [if_pos me]; exact List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)
  obtain ⟨z, z1, z2⟩ := hr_find (·.2) l1 (fcalls_nodup ok _ _ S.rk.1) hd
  refine ⟨z, a1 _ z1, fun p n hp hn => ?_⟩
  rw [o, own_out kb _ _ m.1 ne (ok.S_old k m.1) hp hn, (view_alone ω J _ _ _ (.inr ⟨rfl, me, k, m.1, ne, rfl, rfl⟩)).1, e]
  simp only [mkS]
  rw [z2]; rfl
theorem noted_ticket (B : Base c s x) (C : Core c s x P u ρ) (kb : P.hd.kind = .batch) (hc : P.cs ≠ none) {k : Id}
    (hk : k ∈ mates c.U P.hd P.i) {p j : Nat} {ys : List FP} (hp : p < 32) (hj : j < 3) (nv : isVal (x.1.name (P.pk k)) = false)
    (no : ¬ TermOk P.out p j k ys) : Noted c s x (x.1.name (P.pk k)) P.i P.i ρ.rid ⟨nat k.val :: nat p :: nat j :: ys, []⟩ := by
  obtain ⟨z, a, b⟩ := out_late B C kb hc hk
  refine .inr ⟨k, p, j, ys, z, rfl, hp, hj, (ans_sec _ nv _).symm.trans a, fun q => no (q.trans ?_)⟩
  refine List.map_congr_left fun e he => ?_
  have := List.mem_range.1 he
  rw [b p _ hp (by omega), b p _ hp (by omega)]; rfl

end E2E.TR
