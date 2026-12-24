import Small.LowArgs
/-! Calls in line, and the assignment of the result. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat}

def Last (x : Ctx) (dst : Option Nat) (w : W) (o : Opd) (last : Code) : Prop :=
  match dst with | some v => assign x v w o = some last | none => last = .skip
theorem Last.sound {dst w o last v} (h : Last x dst w o last) (hr : Rel G x n d bl ρ m s) (ho : dst.isSome → o.val s = v) (hv : v < w.lim) :
    ∃ s', exec G.E (run G.E dep) d.fp x.frame last s = some ([], false, s') ∧ s'.done = s.done ∧ Rel G x n d bl ρ (m.setO dst v) s' ∧
      Keeps G x n d.fp bl s s' := by
  cases dst with
  | none => cases h; exact ⟨s, exec_skip, rfl, hr, .refl⟩
  | some y => obtain rfl := ho rfl; exact assign_sound hr h hv
theorem scalars_loops {c : Stmt} (h : loops c = false) : scalars c = false := by
  induction c with
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [loops, Bool.or_eq_false_iff] at h
    simp only [scalars, iha h.1, ihb h.2, Bool.or_self]
  | «for» | reveal => cases h
  | _ => rfl
theorem sized_get : ∀ {cs as} {j : Nat} {c'}, (sized cs as)[j]? = some c' → ∃ c a, cs[j]? = some c ∧ as[j]? = some a ∧ c'.base = c.base ∧
    c'.disp = c.disp ∧ (c'.len = c.len ∨ ∃ k, a.size = some k ∧ c'.len = .lit k)
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp [sized] at h
  | c :: cs, a :: as, 0, _, h => by
    simp only [sized, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases e : a.size
    · exact ⟨c, a, rfl, rfl, rfl, rfl, .inl rfl⟩
    · exact ⟨c, a, rfl, rfl, rfl, rfl, .inr ⟨_, e, rfl⟩⟩
  | c :: cs, a :: as, j + 1, _, h => sized_get (cs := cs) (as := as) (j := j) h
theorem fits_get {g : Head} {k j l z : Nat} {ls : List Nat} {a : Arr} (h : g.fits k ls = true) (h1 : ls[j]? = some l)
    (h2 : g.params[j]? = some a) (h3 : a.size = some z) : l = z := by
  simp only [Head.fits, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (a, l) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, h1, h2]))
  simp [h3] at this
  omega

theorem inline_sound (hG : G.Ok) {g : Head} {body : Stmt} (hb : Claim G body) {res dst os cs vs rs n2 b e r o n3 e' last t3 r3 t4 r4}
    (hin : inline g body = true) (hp : (⟨g, body, res⟩ : Proc) ∈ G.L) (hr : Rel G x n d bl ρ m s) (hn : n ≤ n2)
    (ho : ∀ o ∈ os, Opd.below n2 o) (hv : os.map (·.val s) = vs) (hc : Passes x d n2 s cs rs g.params)
    (ha : Args g bl vs (rs.map ρ.ptr) ((rs.map (spot x d)).map (·.1)) m)
    (h1 : lowC G.C body ⟨g, n2, sized cs g.params, x.scr, x.frame, false⟩ (n2 + g.vars.length) = some (b, e))
    (h2 : lowE G.C ⟨g, n2, sized cs g.params, x.scr, x.frame, false⟩ false res (n2 + g.vars.length) = some (r, o, n3, e'))
    (h3 : Last x dst (res.width g) o last) (hf : Fit G dep (d.fp + x.frame) b)
    (g1 : Big G.E.O G.E.durable body (inner g (rs.map ρ.ptr) m) (entered g vs m) s.done t3 r3)
    (g2 : Then t3 r3 (fun u k' t' r' => ∃ v, res.eval ((inner g (rs.map ρ.ptr) m).view u) = some v ∧
      t' = [.leak (res.leak ((inner g (rs.map ρ.ptr) m).view u))] ∧ r' = some ((left m u).setO dst v, k')) t4 r4) :
    Follows G x n dep d bl ρ (.seq (movs n2 (os ++ .replicate (g.vars.length - g.nargs) (.lit 0))) (.seq b (.seq r last)))
      (fun k => do let k ← e { d with ad := (rs.map (spot x d)).map (·.1) } k; e'.run { d with ad := (rs.map (spot x d)).map (·.1) }; pure k)
      s t4 r4 := by
  simp only [inline, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hin
  obtain ⟨kb, kt⟩ := hG.procs _ hp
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
  obtain ⟨u4, z, s4, e4, nl, k⟩ := hb _ _ b e h1 kb dep { d with ad := (rs.map (spot x d)).map (·.1) } bl _ _ s3 t3 r3 hf ry (fun p => by rw [scalars_loops hin.2] at p; cases p) (k3.done ▸ g1)
  rcases r3 with _ | ⟨m4, k4⟩
  · cases k.2.1
  · obtain ⟨_, ⟨v, ev, rfl, rfl⟩, rfl⟩ := g2
    obtain ⟨rfl, q1, q2, q3, q4⟩ := k
    obtain ⟨-, -, x5, u5, s5, e5, k5, v5, w5⟩ := lowE_sound (enter := run G.E dep) (frame := x.frame) q2.dyn.1 res h2 (Nat.le_refl _)
      (q2.view hG) (only_true _) (fun T hT => q2.dyn.1 ▸ q2.mem.tab hG (kt T hT)) ev
    have same : ∀ y < n2, s5.var y = s.var y := fun y hy =>
      (k5.var y (by omega)).trans ((q3.var y ⟨Nat.lt_add_right _ hy, .inl hy⟩).trans (k3.var y hy))
    have m5 : Mem G bl (left m m4) s5 (d.fp + x.frame) := (q2.mem.same k5).vars (by
      simp only [left]; rw [← hr.mem.len, q2.mem.len]; exact Array.extract_size)
    have r5 := hr.update m5 (fun y p => same y (Nat.lt_of_lt_of_le p.1 hn)) rfl fun y hy => by rw [same _ (by omega)]; exact hr.vars y hy
    obtain ⟨s6, e6, d6, r6, k6⟩ := h3.sound (dep := dep) r5 (fun _ => by simpa using v5) x5
    refine .last (exec_seq e3 (exec_seq e4 (exec_seq e5 e6))) ?_ (d6.trans (k5.done.trans q1)) r6
      (Keeps.trans ⟨(Framed.of_mem k3.mem).trans (q3.mem.trans (.of_mem k5.mem)), k5.write.trans (q3.write.trans k3.write),
        fun y p => same y (Nat.lt_of_lt_of_le p.1 hn)⟩ k6) fun κ => ?_
    · simp only [List.nil_append, List.append_nil, noLeak_append, nl, noLeak_leaks]; exact (List.append_nil _).symm
    · rw [List.nil_append, List.append_nil]
      exact (k3.done ▸ q4 _ :).trans (Words.run_turns w5 _)

end Small
