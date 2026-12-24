import MoulinBinary.WideE
/-! Calls. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {V : Proc → Option (Fn × (Dyn → Processor.K Unit))} {L : List Proc}
  {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat}

theorem real_does (hG : G.Ok) {g : Head} {body : Stmt} {res dst os cs vs rs n2 p ps n3 last t3 r3 t4 r4 q i T}
    (hfn : FnOk G ⟨g, body, res⟩ q T) (hP : G.E.P (key g.name) = some (.proc q))
    (hk : ranked G.tbl i q = true) (hr : Rel G x n d bl ρ m s) (hn : n ≤ n2)
    (ho : ∀ o ∈ os, Opd.below n2 o) (hv : os.map (·.val s) = vs) (hc : Passes x d n2 s cs rs g.params)
    (ha : Args g bl vs (rs.map ρ.ptr) ((rs.map (spot x d)).map (·.1)) m) (h1 : pass cs g.params n2 = (p, ps, n3))
    (h3 : Last x dst (res.width g) (.var n3) last) (hf : d.fp + x.frame + i.room ≤ G.top ∧ i.deep < dep)
    (g1 : Big G.E.O G.E.durable body (inner g (rs.map ρ.ptr) m) (entered g vs m) s.done t3 r3)
    (g2 : Then t3 r3 (fun u k' t' r' => ∃ v, res.eval ((inner g (rs.map ρ.ptr) m).view u) = some v ∧
      t' = [.leak (res.leak ((inner g (rs.map ρ.ptr) m).view u))] ∧ r' = some ((left m u).setO dst v, k')) t4 r4) :
    Follows G x n dep d bl ρ (.seq p (.seq (.call (key g.name) (.var 0 :: os ++ ps) (dst.map fun _ => n3)) last))
      (T { d with fp := d.fp + x.frame, ad := (rs.map (spot x d)).map (·.1) }) s t4 r4 := by
  have top : ∀ r ∈ rs, (spot x d r).1 < 2 ^ 64 ∧ (spot x d r).2 < 2 ^ 64 := fun r hr' => by
    obtain ⟨j, e⟩ := List.getElem?_of_mem hr'
    have ly := ha.lies j (ρ.ptr r) (by rw [List.getElem?_map, e]; rfl)
    obtain ⟨a, b, -⟩ := hr.mem.holds ly
    have c := b.end_lt (hr.mem.ends hG)
    rw [a, spot_getD e] at c
    have := Nat.le_mul_of_pos_right (ρ.ptr r).len (nb_pos (g.arr j).w)
    exact ⟨by omega, show (ρ.ptr r).len < _ by omega⟩
  obtain ⟨l3, s3, e3, k3, -, v3⟩ := pass_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) h1 hc fun r h => (top r h).1
  have r3' := hr.same k3 hn
  have av : (.var 0 :: os ++ ps : List Opd).map (·.val s3) = G.E.io :: vs ++ passed (rs.map (spot x d)) g.params := by
    rw [List.map_append, List.map_cons, v3, ← hv, List.map_congr_left fun o h => k3.opd (ho o h)]
    exact congrArg (fun z => z :: _ ++ _) r3'.io.1
  obtain ⟨dep, rfl⟩ : ∃ k, dep = k + 1 := ⟨dep - 1, by omega⟩
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  obtain ⟨len, m4, k4, rfl, fin⟩ := hfn dep { d with fp := d.fp + x.frame, ad := (rs.map (spot x d)).map (·.1) } bl vs
    (rs.map ρ.ptr) m { s3 with var := Ir.bind q.ps (G.E.io :: vs ++ passed (rs.map (spot x d)) g.params) } t3 r3 (fun f hf' => by
      have := hk.2 f hf'
      cases e : G.tbl f with
      | none => simp [e] at this
      | some j =>
        simp only [e, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨j, rfl, by show d.fp + x.frame + q.frame + j.room ≤ _; omega, by omega⟩)
    (by show d.fp + x.frame + q.frame ≤ _; omega) hr.dyn (r3'.mem.same (n := 0) ⟨rfl, rfl, rfl, rfl, nofun⟩) ha (by rw [zip_spot]) (k3.done ▸ g1)
  obtain ⟨_, ⟨v, ev, rfl, rfl⟩, rfl⟩ := g2
  obtain ⟨xv, u, s4, e4, y1, y2, y3, y4, y5, y6⟩ := fin v ev
  simp only [zip_spot] at len
  have all : (G.E.io :: vs ++ passed (rs.map (spot x d)) g.params).all (· < 2 ^ 64) = true := List.all_eq_true.2 fun z hz => decide_eq_true <| by
    rcases List.mem_append.1 hz with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact hG.size.2.2
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
        have := ha.vals j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
        exact Nat.lt_of_lt_of_le this (lim_64 _)
    · obtain ⟨_, h0, e⟩ := passed_mem h
      obtain ⟨r, hr', rfl⟩ := List.mem_map.1 h0
      exact e.elim (· ▸ (top r hr').1) (· ▸ (top r hr').2)
  have e5 : exec G.E (run G.E (dep + 1)) d.fp x.frame (.call (key g.name) (.var 0 :: os ++ ps) (dst.map fun _ => n3)) s3 =
      some (u, false, St.setO { s3 with mem := s4.mem, done := s4.done } (dst.map fun _ => n3) v) := by
    rw [Ir.exec]
    simp only [av, hP]
    rw [if_pos ⟨len.symm, all⟩, e4, ← y1]
  have k5 : Same n3 { s3 with mem := s4.mem, done := s4.done } (St.setO { s3 with mem := s4.mem, done := s4.done } (dst.map fun _ => n3) v) := by
    cases dst
    · exact .refl ..
    · exact .set (Nat.le_refl _)
  have m5 : Mem G bl (left m m4) { s3 with mem := s4.mem, done := s4.done } (d.fp + x.frame) :=
    y3.same (n := 0) ⟨rfl, r3'.mem.read.trans y3.read.symm, rfl, rfl, nofun⟩
  have r5 := (r3'.update m5 (fun _ _ => rfl) rfl r3'.vars).same k5 (by omega)
  obtain ⟨s6, e6, d6, r6, k6⟩ := h3.sound (dep := dep + 1) r5 (fun h => by
    cases dst
    · cases h
    · exact var_set_same ..) xv
  refine .last (exec_seq e3 (exec_seq e5 e6)) ?_ (d6.trans (k5.done.trans y2)) r6 ((Keeps.of_same k3 hn).trans
    (Keeps.trans (s' := { s3 with mem := s4.mem, done := s4.done }) ⟨fun a p z => y4 a p fun w => z ⟨Nat.le_trans (Nat.le_add_right ..) w.1, w.2⟩, rfl,
      fun _ _ => rfl⟩ ((Keeps.of_same k5 (by omega)).trans k6))) fun κ => ?_
  · simp only [List.nil_append, List.append_nil, noLeak_append, y5]; exact (List.append_nil _).symm
  · rw [List.nil_append, List.append_nil, ← k3.done]; exact y6 κ

theorem claimW_call (hW : World G V L) (g : Head) {body : Stmt} (hb : ClaimW G V L body) (res : Expr) (x : Option Nat) (args : List Expr)
    (arrs : List Slice) : ClaimW G V L (.call g body res x args arrs) := by
  have hG := hW.ok
  intro w y n code f h hk dep d bl ρ m s t r hf hr _ hg
  obtain ⟨vs, rs, t1, t2, t3, r3, t4, g1, g2, g3, g4, g5, rfl⟩ := hg
  simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨_, gd, p, os, n1, f1, h1, q, cs, n2, f2, h2, h⟩ := h
  have gd := guard_some gd
  obtain ⟨l1, lv, b1, x1, nl1, u1, s1, e1, k1, v1, w1⟩ := lowArgs_sound (enter := run G.E dep) (frame := y.frame) hr.dyn.1 h1 (Nat.le_refl _)
    (hr.view hG) (fun e he => hk.at_ hG hr (List.mem_append_left _ he)) g1
  have r1 := hr.same k1 (Nat.le_refl _)
  obtain ⟨l2, nl2, -, u2, s2, e2, k2, v2, w2⟩ := lowArrs_sound (enter := run G.E dep) (frame := y.frame) hr.dyn.1 h2 l1
    (r1.view hG) (fun e he => hk.at_ hG r1 (List.mem_append_right _ he)) g2
  have r2 := r1.same k2 l1
  have ha := args_of_passes hr gd lv x1 g2 v2 g3
  have ho : ∀ o ∈ os, Opd.below n2 o := fun o h => (b1 o h).mono l2
  have hv : os.map (·.val s2) = vs := (List.map_congr_left fun o h => k2.opd (b1 o h)).trans v1
  have dn := k2.done.trans k1.done
  have pre : ∀ {c} {F : List (Nat × Nat) → Nat → Processor.K Nat}, Follows G y n dep d bl ρ c (F (rs.map (spot y d))) s2 t4 r →
      Follows G y n dep d bl ρ (.seq p (.seq q c)) (fun k => do f1 d; let l ← f2 d; F l k) s (t1 ++ (t2 ++ t4)) r := fun {_ F} h =>
    .plain e1 nl1 k1 (Nat.le_refl _) (fun κ => w1 _) (g := fun k κ => f2 d fun l => F l k κ) (.plain e2 nl2 k2 l1 (fun κ => w2 _) h)
  obtain ⟨hp, site⟩ := hk.calls ⟨g, body, res⟩ List.mem_cons_self
  split at h
  · rename_i hin
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨b, c, o, e, h3, h⟩ := h
    have fin : ∀ last, Last y x (res.width g) o last → Fit G dep (d.fp + y.frame) b → _ := fun last h5 fb =>
      pre (F := fun l => e { d with ad := l.map (·.1) })
        (inline_does hW hb hin hp r2 (by omega) ho hv v2 ha h3 h5 fb (dn ▸ g4) g5)
    cases x with
    | none => cases h; exact fin _ rfl hf.right.right.right.left
    | some z =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨last, h5, h⟩ := h
      cases h; exact fin _ h5 hf.right.right.right.left
  · rename_i hin
    obtain ⟨i, s2', s3, s4⟩ := site (by simp only [folds, Bool.or_eq_true, not_or] at hin; simpa using hin.1)
    rcases hq : pass cs g.params n2 with ⟨pp, ps, n3⟩
    rw [hq] at h
    have fin : ∀ last, Last y x (res.width g) (.var n3) last →
        Fit G dep (d.fp + y.frame) (.call (key g.name) (.var 0 :: os ++ ps) (x.map fun _ => n3)) → _ := fun last h5 fb =>
      pre (F := fun l k => do (own G.C V ⟨g, body, res⟩).2 { d with fp := d.fp + y.frame, ad := l.map (·.1) }; pure k)
        (real_does hG (own_ok hW hp hb s3 s4) s2' s4 r2 (by omega) ho hv v2 ha hq h5 (by
          obtain ⟨j, a, b⟩ := fb _ List.mem_cons_self
          obtain rfl : i = j := Option.some.inj (s3.symm.trans a)
          exact b) (dn ▸ g4) g5)
    cases x with
    | none => cases h; exact fin _ rfl hf.right.right.right.left
    | some z =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨last, h5, h⟩ := h
      cases h; exact fin _ h5 hf.right.right.right.left

theorem claimW (hW : World G V L) (c : Stmt) : ClaimW G V L c := by
  have hG := hW.ok
  induction c with
  | seq a b ha hb => exact claimW_seq ha hb
  | ite c a b ha hb => exact claimW_ite hG c ha hb
  | «for» i lo hi b hb => exact claimW_for hG i lo hi hb
  | call g b res x args arrs hb => exact claimW_call hW g hb _ _ _ _
  | _ => exact simple (claim hG _) (fun _ _ _ => rfl) rfl

end Small.Wide
