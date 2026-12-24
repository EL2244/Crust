import Model.PW.LowA
/-! The launch and the test. -/
namespace E2E.PW.Lo
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat}

theorem last_mem {J : List Nat} (h : Shape J) : J.getLastD 0 ∈ J := by
  have := h.2.1
  cases J with
  | nil => cases this
  | cons x J => rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]; exact List.getLast_mem _
theorem mem_tab {m a x : Nat} (h : x ∈ tab m (a + ·)) : a ≤ x ∧ x < a + m := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 hj; omega
theorem psi_ok {s l t b V I} {B : HBat} (h : Rel O E k n s l t) (hK : B.K = 32)
    (c : NewOk b V I (s.phs.map fun φ => (φ.b, φ.I)) s.ret) :
    PsiOk B.K b I (tab (nonces I).length (3 * phNo I + ·)) (t.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) t.1.ret := by
  obtain ⟨c1, c2, c4, c5⟩ := c
  have c3 : ∀ a ∈ nonces I, a < B.K := fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    rw [hK]; exact Nat.mod_lt _ (by decide)
  have c6 : phNo I < 24 := Nat.lt_of_lt_of_le c2 (Nat.min_le_left ..)
  have f4 := nonces_le3 c1
  obtain ⟨z, z1, -, z3, z4⟩ := h.phs
  refine ⟨c1, c6, c3, by simp [tab], ?_, fun x hx => by have := mem_tab hx; show x < 80; omega, fun φ hφ e => ?_, h.ret ▸ c5⟩
  · exact List.Pairwise.map _ (fun a b (p : a ≠ b) q => p (Nat.add_left_cancel q)) List.nodup_range
  · rw [z3, List.map_map] at hφ
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨_, _, _, -, -, _, -, r⟩ := z4 w hw
    have d := c4 (w.1.b, w.1.I) (by rw [z1, List.map_map]; exact List.mem_map_of_mem (f := fun x : PD × PL × P3 => (x.1.b, x.1.I)) hw)
      (r.b.2.symm.trans e)
    refine ⟨fun c hc => by show c ∉ w.2.2.I; rw [r.I.2]; exact d c hc, fun x hx hx' => ?_⟩
    have hx' : x ∈ w.2.2.ts := hx'
    rw [r.ts] at hx'
    have a := mem_tab hx; have a' := mem_tab (m := (nonces w.1.I).length) (a := 3 * phNo w.1.I) hx'; have g4 := nonces_le3 r.sp
    have e2 : phNo I = phNo w.1.I := by omega
    have e3 : I.getLastD 0 = w.1.I.getLastD 0 := by
      have := c1.2.2.2.1; have := r.sp.2.2.2.1; unfold phNo at e2; omega
    exact d _ (last_mem c1) (e3 ▸ last_mem r.sp)

attribute [local irreducible] pickPts wShift phNo selOf rowsOf psiAns in
theorem job_psi (I M) : JobSim O E k n (.psi I M) := fun s l t b B V κ i sh h hb hr hs => by
  simp only [serve]; split
  · next φ u e =>
    obtain ⟨-, c2, x, y, a1, -, r, -⟩ := h.at hb hr hs e
    split
    · refine sim_ret h (evD_ret _) (fun _ _ _ => ?_) rfl
      simp only [lowJob, a1, r.ψ, c2, ev3_ret]
    · exact sim_fail
  · next e =>
    split
    · exact sim_fail
    · next c =>
      have c := Classical.not_not.1 c
      have ok : PsiOk B.K b I (tsOf I) _ _ := psi_ok h (h.hs.2 B (List.mem_of_getElem? hb)) c
      have hp := c.1.2.2.2.2.1
      have hi := mem_ix (h.lt hb) hp
      let P : Er → P3 := fun er =>
        { b := b, I := I, ts := tsOf I, rows := (picked O E k sh B V M (κ (phNo I)) I).map (rowsOf k B I (tsOf I) er) }
      refine sim_of (iid kitDraw (nonces I).length) (fun _ => psiAns E V I i M (κ (phNo I)))
        (fun er => { s with phs := s.phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: s.msgs })
        (fun _ => { l with phs := l.phs ++ [{ b := b, I := I, ψ := κ (phNo I) }] })
        (fun er => ({ t.1 with phs := t.1.phs ++ [P er] }, t.2.1, M :: t.2.2)) (fun f => ?_) (fun κ' ag F => ?_) fun er _ => ⟨?_, rfl⟩
      · rw [evD_map, evD_er]
      · have hb3 : t.1.bats[b]? = some B := h.bats ▸ hb
        have hs3 : t.2.1.e = some sh := h.kr ▸ hs
        have a := ag b V κ hr _ (List.mem_range.2 hp)
        have hl : ((nonces I).map fun a m => B.w E k a m + V.kn a m).length ≤ 3 := by rw [List.length_map]; exact nonces_le3 c.1
        have pts : ∀ ψ, ((pool n).pts (b, phNo I) ψ).map O = tab 3 fun j => O (gPt ψ j) := fun ψ => by
          show (tab 3 _).map O = _
          unfold tab; rw [List.map_map]; rfl
        have tl : (tsOf I).length = (nonces I).length := by simp [tsOf, tab]
        simp only [lowJob, h.miss e, ev3_ask, fun3, hb3, hs3, ok, not_true_eq_false, if_false, run_open hi, run, E_bind, E_run_map, run_liftP,
          under_bind, under_picks, muProg, askH, under_ask, under_ret, ev3_ret, a, pts, tl]
        refine E_congr _ fun er => ?_
        rw [zip_tab _ hl _ (selO O E (E.xa k.rho) (O (bytesOf (O (k.key E sh).pk) ++ M)))]
        simp only [P, picked, Option.map_map]; rfl
      · obtain ⟨z, z1, z2, z3, z4⟩ := h.phs
        refine ⟨h.hs, h.vw, h.bats, h.ret, h.kr, congrArg _ h.msgs, h.len, h.cap,
          z ++ [({ b := b, I := I, M := M, er := er }, { b := b, I := I, ψ := κ (phNo I) }, P er)], ?_, ?_, ?_, fun v hv => ?_⟩
        · show s.phs ++ _ = _; rw [z1, List.map_append]; rfl
        · show l.phs ++ _ = _; rw [z2, List.map_append]; rfl
        · show t.1.phs ++ _ = _; rw [z3, List.map_append]; rfl
        · rcases List.mem_append.1 hv with hv | hv
          · exact z4 v hv
          · rw [List.mem_singleton.1 hv]
            exact ⟨B, V, κ, hb, hr, sh, hs, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, c.1, rfl, rfl, rfl, rfl, fun _ q => nomatch q⟩

attribute [local irreducible] selO in
theorem under_pickP (sh B V M ψ) {I} (h : Shape I) (g : Option Ch → Rat) :
    (under O (pickP E k sh B V M ψ I)).E g = g (picked O E k sh B V M ψ I) := by
  rw [pickP, if_neg (Nat.not_lt.2 (nonces_le3 h))]
  simp only [muProg, under_bind, askH, under_ask, under_ret, under_map, under_pickSeed]; rfl
attribute [local irreducible] form in
theorem vAns_pub (B V I y i) : vAns E (pubOf B) V I y i = vAns E B V I y i := by unfold vAns; rfl

attribute [local irreducible] phNo picked rowsOf vAns tbLaw firstChalIx zOpen pubDat in
theorem job_test (I cs) : JobSim O E k n (.test I cs) := fun s l t b B V κ i sh h hb hr hs => by
  simp only [serve]; split
  · next φ u e =>
    obtain ⟨c1, c2, x, y, a1, a3, r, keep, put⟩ := h.at hb hr hs e
    subst c2
    refine sim_up _ (under_pickP _ _ _ _ _ r.sp) ?_
    split
    · exact sim_fail
    · next c =>
      have hy := Classical.not_not.1 c
      split
      · next w hw =>
        split
        · refine sim_ret h (evD_ret _) (fun _ _ _ => ?_) rfl
          simp only [lowJob, a1, r.y, hw, ev3_ret, vAns_pub]
        · exact sim_fail
      · next hw =>
        have rows := r.rows
        rw [hy, Option.map_some] at rows
        generalize rowsOf k B φ.I (tsOf φ.I) φ.er cs = R at rows ⊢
        have hg : t.1.chalIx b φ.I = some (.terms (R.map Prod.fst) (firstChalIx (R.map (·.2.1))) (zOpen R)) := by
          simp only [St3.chalIx, a3, Option.bind_some, rows, Option.map_some]
        refine sim_of tbLaw (fun T => vAns E B V φ.I (shownOf cs R T) i)
          (fun T => { s with phs := s.phs.set u { φ with y := some (shownOf cs R T) } })
          (fun T => { l with phs := l.phs.set u { x with y := some (shownOf cs R T) } }) (fun _ => t) (fun f => ?_) (fun _ _ F => ?_)
          fun T _ => ⟨?_, rfl⟩
        · rw [evD_map, evD_tb]; rfl
        · simp only [lowJob, a1, r.y, hw, ev3_ask, fun3, hg, run, E_pure, ev3_coin, ev3_ret, vAns_pub, shownOf]
        · have := put { φ with y := some (shownOf cs R T) } { x with y := some (shownOf cs R T) } y c1
            ⟨r.b, r.I, r.sp, r.ts, r.ψ, r.rows, rfl, fun w q => ⟨R, rows, by cases q; unfold shownOf pubDat; rfl⟩⟩
          rw [keep] at this; exact this
  · exact sim_fail

end E2E.PW.Lo
