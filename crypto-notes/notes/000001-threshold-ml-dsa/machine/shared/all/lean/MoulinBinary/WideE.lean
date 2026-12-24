import MoulinBinary.WideD
/-! Callees, and calls in line. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {V : Proc → Option (Fn × (Dyn → Processor.K Unit))} {L : List Proc}

theorem own_ok (hW : World G V L) {p : Proc} (hp : p ∈ L) (hc : ClaimW G V L p.body) {i : Info} (hi : G.tbl (key p.head.name) = some i)
    (hk : ranked G.tbl i (own G.C V p).1 = true) : FnOk G p (own G.C V p).1 fun d k => (do (own G.C V p).2 d; pure k) := by
  have hG := hW.ok
  obtain ⟨kb, kt⟩ := hW.procs p hp
  unfold own pack at hk ⊢
  cases hvec : V p with
  | some z =>
    obtain ⟨q', g⟩ := z
    simp only [Option.some_or, Option.getD_some]
    intro dep d bl vs rs m s t r hf ht hd hm ha hv hb
    rcases hW.vec p q' g hvec with ⟨l0, ps, gf, ok⟩ | ok
    case inr => exact ok G hG.size hG.read dep d bl vs rs m s t r hf ht hd hm ha hv hb
    rw [ps] at hv ⊢
    obtain ⟨len, nv, vw⟩ := enter_view (gap := q'.gap) (frame := q'.frame) hG l0 hm ha hv
    have sz := hG.size
    have sp := hm.span
    have ms := hm.size
    obtain ⟨m', rfl, ar, fin⟩ := ok G.E (run G.E dep) d _ _ s _ t r hd.1 vw nv (fun T hT => by
      rw [hd.1]
      refine hm.tab hG ?_
      obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
      exact (List.mem_cons.1 he).elim (fun x => kt T (x ▸ hT)) fun x => kb.tabs e x T hT) (by omega) (by omega) (fun r hr => by
      rcases List.mem_append.1 hr with k | k
      · have := (hG.read r (hm.read ▸ k)).2; simp only [Processor.apart] at this ⊢; omega
      · have := (hm.safe r k).2.1; simp only [Processor.apart] at this ⊢; omega) hb
    refine ⟨len, m', _, rfl, fun v ev => ?_⟩
    obtain ⟨x, u, s', e, y1, y2, y3, y4, y5, y6⟩ := fin v ev
    have y4 : ∀ a, ¬(d.fp ≤ a ∧ a < G.top) → rd s'.mem a = rd s.mem a := fun a p => y4 a (by omega)
    refine ⟨x, u, s', e, y1, y2, Mem.vars (hm.spare hG (exec_read _ s _ e) rfl y3 y4) ?_, fun a _ p => y4 a p, y5, fun κ => ?_⟩
    · simp [left, ar, entered, Head.frame, l0]
    · exact y6 _
  | none =>
    rw [hvec, Option.none_or] at hk
    rw [Option.none_or]
    cases h : made G.C (lowW G.C V p.body true) p with
    | none => simp [h, ranked, Code.calls, hi] at hk
    | some z =>
      simp only [made, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at h
      obtain ⟨y, n, ps, h0, b, c, o, f, h1, rfl⟩ := h
      intro dep d bl vs rs m s t r hf ht hd hm ha hv hb
      obtain ⟨yh, yt, len, s1, bl', e1, d1, r1, sc, back⟩ := enter_sound (enter := run G.E dep) hG h0 ht hd hm ha hv nofun
      obtain ⟨m', k', rfl, fin⟩ := both_does (d := d.enter d.fp y d.ad) hG hc h1 kb kt yt hf.right.left r1 sc t r (d1 ▸ hb)
      refine ⟨len, m', k', rfl, fun v ev => ?_⟩
      obtain ⟨x, u1, s2, u2, s3, e2, e3, v3, dn, mm, kp, nl, tn⟩ := fin v ev
      obtain ⟨a1, a2⟩ := back m' s3 mm kp.write kp.mem
      refine ⟨yh ▸ x, [] ++ (u1 ++ u2), s3, exec_seq e1 (exec_seq e2 e3), v3, dn, a1, a2, nl, fun κ => ?_⟩
      have := tn κ
      rw [neutral_both h1 (fun _ _ k => neutral _ k yt) _ _ κ, d1] at this
      exact this

theorem folds_facts {w g body} (h : folds w g body = true) : g.locals = [] ∧ scalars body = false := by
  simp only [folds, inline, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', Option.isSome_iff_exists] at h
  rcases h with h | ⟨⟨-, a⟩, k, h⟩
  · exact ⟨h.1, scalars_loops h.2⟩
  · unfold looped at h
    split at h <;> first | exact ⟨a, rfl⟩ | cases h
variable {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat}
theorem inline_does (hW : World G V L) {g : Head} {body : Stmt} (hb : ClaimW G V L body) {w res dst os cs vs rs n2 b e r o last t3 r3 t4 r4}
    (hin : folds w g body = true) (hp : (⟨g, body, res⟩ : Proc) ∈ L) (hr : Rel G x n d bl ρ m s) (hn : n ≤ n2)
    (ho : ∀ o ∈ os, Opd.below n2 o) (hv : os.map (·.val s) = vs) (hc : Passes x d n2 s cs rs g.params)
    (ha : Args g bl vs (rs.map ρ.ptr) ((rs.map (spot x d)).map (·.1)) m)
    (h1 : both G.C w (lowW G.C V body w) ⟨g, n2, sized cs g.params, x.scr, x.frame, false⟩ body res (n2 + g.vars.length) = some (b, r, o, e))
    (h3 : Last x dst (res.width g) o last) (hf : Fit G dep (d.fp + x.frame) b)
    (g1 : Big G.E.O G.E.durable body (inner g (rs.map ρ.ptr) m) (entered g vs m) s.done t3 r3)
    (g2 : Then t3 r3 (fun u k' t' r' => ∃ v, res.eval ((inner g (rs.map ρ.ptr) m).view u) = some v ∧
      t' = [.leak (res.leak ((inner g (rs.map ρ.ptr) m).view u))] ∧ r' = some ((left m u).setO dst v, k')) t4 r4) :
    Follows G x n dep d bl ρ (.seq (movs n2 (os ++ .replicate (g.vars.length - g.nargs) (.lit 0))) (.seq b (.seq r last)))
      (e { d with ad := (rs.map (spot x d)).map (·.1) })
      s t4 r4 := by
  have hin := folds_facts hin
  have hG := hW.ok
  obtain ⟨kb, kt⟩ := hW.procs _ hp
  obtain ⟨s3, e3, k3, v3⟩ := movs_sound (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (s := s) (n := n2)
    (os := os ++ .replicate (g.vars.length - g.nargs) (.lit 0)) fun o h => (List.mem_append.1 h).elim (ho o) fun h => by
      rw [List.eq_of_mem_replicate h]; trivial
  have ln := ha.len
  have lo : os.length = vs.length := by rw [← hv, List.length_map]
  have io := hr.io
  have nv := hr.nv.2
  obtain ⟨l1, l2, pg⟩ := hc.get
  have ry : Rel G ⟨g, n2, sized cs g.params, x.scr, x.frame, false⟩ (n2 + g.vars.length) { d with ad := (rs.map (spot x d)).map (·.1) } bl
      (inner g (rs.map ρ.ptr) m) (entered g vs m) s3 := by
    refine ⟨hr.dyn, (hr.mem.same k3).vars (by simp [entered, Head.frame, hin.1]), ⟨(k3.var 0 (by omega)).trans io.1, by show 0 < n2; omega⟩,
      ⟨by simp only [entered, Head.frame, List.size_toArray, List.length_append, List.length_replicate]; omega, Nat.le_refl _⟩,
      fun y hy => ?_, fun a c' hc' => ?_, ha.alias, nofun⟩
    · have e : (entered g vs m).var y = (vs ++ .replicate (g.vars.length - g.nargs) 0).getD y 0 := rd_toArray _
      have hy : y < g.vars.length := hy
      rw [e, v3 y (by simp only [List.length_append, List.length_replicate]; omega), List.map_append, hv, List.map_replicate]
      refine ⟨rfl, ?_⟩
      by_cases z : y < vs.length
      · have := ha.vals y z
        rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left z, ← List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]
        split <;> exact lim_pos _
    · obtain ⟨c, p, e1, e2, b1, b2, b3⟩ := sized_get hc'
      have la := (List.getElem?_eq_some_iff.1 e1).1
      have e4 : rs[a]? = some rs[a] := List.getElem?_eq_getElem (by omega)
      generalize rs[a] = q at e4
      obtain ⟨c2, p2, e5, -, ld, -⟩ := pg a q e4
      obtain rfl : c = c2 := Option.some.inj (e1.symm.trans e5)
      have e6 : (rs.map ρ.ptr)[a]? = some (ρ.ptr q) := by rw [List.getElem?_map, e4]; rfl
      have at_ : Places.at (inner g (rs.map ρ.ptr) m) a = ρ.ptr q := by
        simp [Places.at, inner, List.getD_eq_getElem?_getD, List.getElem?_append_left (show a < (rs.map ρ.ptr).length by simp; omega), e4]
      have ld := ld.same k3 (Nat.le_refl _)
      have lb : ∀ y, c'.len = .var y → y < n2 := fun y h => by
        rcases b3 with b3 | ⟨k, -, b3⟩
        · have := ld.low.2; rwa [← b3, h] at this
        · rw [b3] at h; cases h
      have bb : ∀ y ∈ c'.base, y < n2 := fun y h => ld.low.1 y (b1 ▸ h)
      have ly := ha.lies a _ e6
      rw [at_]
      refine ⟨⟨?_, ?_, fun y h => Nat.lt_add_right _ (bb y h), ?_⟩, by simp [inner]; omega, ?_, fun y h => ⟨Nat.lt_add_right _ (bb y h), .inl (bb y h)⟩,
        fun y h => ⟨Nat.lt_add_right _ (lb y h), .inl (lb y h)⟩⟩
      · rw [b1, b2]; exact ld.at_.trans (spot_getD e4).symm
      · rcases b3 with b3 | ⟨k, sz, b3⟩ <;> rw [b3]
        · exact ld.len
        · exact (fits_get ha.fits (j := a) (by rw [List.getElem?_map, e6]; rfl) e2 sz).symm
      · cases h : c'.len with
        | lit _ => trivial
        | var y => exact Nat.lt_add_right _ (lb y h)
      · show Lies bl _ (g.arr a).w (g.writable a) _
        rw [(arr_param e2).2]
        rwa [show (g.arr a).out = p.out by rw [(arr_param e2).1]] at ly
  obtain ⟨m4, k4, rfl, fin⟩ := both_does (d := { d with ad := (rs.map (spot x d)).map (·.1) }) hG hb h1 kb kt rfl hf ry
    (fun p => by rw [hin.2] at p; cases p) t3 r3 (k3.done ▸ g1)
  obtain ⟨_, ⟨v, ev, rfl, rfl⟩, rfl⟩ := g2
  obtain ⟨x5, u4, s4, u5, s5, e4, e5, v5, d5, q2, q3, nl, q4⟩ := fin v ev
  have same : ∀ y < n2, s5.var y = s.var y := fun y hy => (q3.var y ⟨Nat.lt_add_right _ hy, .inl hy⟩).trans (k3.var y hy)
  have m5 : Mem G bl (left m m4) s5 (d.fp + x.frame) := q2.vars (by
    simp only [left]; rw [← hr.mem.len, q2.len]; exact Array.extract_size)
  have r5 := hr.update m5 (fun y p => same y (Nat.lt_of_lt_of_le p.1 hn)) rfl fun y hy => by rw [same _ (by omega)]; exact hr.vars y hy
  obtain ⟨s6, e6, d6, r6, k6⟩ := h3.sound (dep := dep) r5 (fun _ => v5) x5
  refine .last (exec_seq e3 (exec_seq e4 (exec_seq e5 e6))) ?_ (d6.trans d5) r6
    (Keeps.trans ⟨(Framed.of_mem k3.mem).trans q3.mem, q3.write.trans k3.write, fun y p => same y (Nat.lt_of_lt_of_le p.1 hn)⟩ k6) fun κ => ?_
  · rw [List.nil_append, List.append_nil, nl, noLeak_append]; exact (List.append_nil _).symm
  · rw [List.nil_append, List.append_nil]; exact (k3.done ▸ q4 κ :)

end Small.Wide
