import Model.PC.VKeep
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB E2E.PB.Tr
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

variable {E : Env} {cap : Caps} {k : FKey} {h : VH} {g : G2}

theorem stored_vec (a : Sec) (d : Vec) : (stored .keygen a d).sec.vec.sec = (stored .keygen a d).sec := by
  obtain ⟨l1, l2⟩ := stored_len .keygen a d
  refine Sec.ext' (fun m => ?_) fun m => ?_
  · rw [(vec_sec _ m).1]; split
    · rfl
    · show 0 = (stored .keygen a d).p.getD m 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [l1]; show 2944 ≤ m; omega)]; rfl
  · rw [(vec_sec _ m).2]; split
    · rfl
    · show 0 = (stored .keygen a d).q.getD m 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [l2]; show 1280 ≤ m; omega)]; rfl

theorem draw_short {d : KeyDraw} (h : keyDraw.Supp d) : Short d.s := by
  unfold keyDraw at h
  obtain ⟨s, hs, h⟩ := supp_bind h
  obtain ⟨x, _, h⟩ := supp_bind h
  obtain ⟨w, _, rfl⟩ := supp_map h
  exact PF.keyLaw_short hs

section
variable (hB : Base E cap k (cap.kg + 1) h g) (hV : Val h g)
include hB
theorem key_fit' {n m k' d R R' fam ka} (e : h.pars[n]? = some R) (par : h.Parent n m k' d) (e' : h.pars[m]? = some R')
    (fa : FitS (sideDeg R') (side R') fam ka) (all : ∀ i' p' k'', h.Stored m i' p' k'' d → (g.s.v.disk p').sec = fam i')
    (hj : ∀ i ∈ R.hon R.S, ∃ src, h.Joined n i src) : FitS R.f (R.hon R.S) (fun i => (g.s.v.key n i).sec) ka := by
  have c := parent_not_keygen hB.legal par e
  obtain ⟨i0, p0, j0, a0, s0⟩ := par
  obtain ⟨R1, m1, j1, k1, d1, R2, e1, -, -, -, s1, e2, fo, -⟩ := joined_src hB.legal a0
  rw [e] at e1; cases e1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := stored_unique hB.legal s0 s1
  rw [e'] at e2; cases e2
  obtain ⟨ω', t', fx', r'⟩ := run_of_par hB e'
  rw [fo.2.1]
  refine FitS.move fa fun i hi => ?_
  obtain ⟨src, ji⟩ := hj i hi
  obtain ⟨R2, e2, -, -, sr⟩ := joined_facts hB.legal ji
  rw [e] at e2; cases e2
  rw [if_neg (by simp [c, (Tr.mem_hon.1 hi).1])] at sr
  obtain ⟨p, m2, j2, k2, d2, R'', rfl, s2, e2, -, dn⟩ := sr
  obtain ⟨rfl, rfl, rfl⟩ := parent_unique hB.legal (⟨i0, p0, j0, a0, s0⟩ : h.Parent n _ _ _) ⟨i, p, j2, ji, s2⟩
  rw [e'] at e2; cases e2
  obtain ⟨_, cs, _, ps, _⟩ := stored_facts hB.legal s2
  have mem := passed_hon hB r' ps
  refine ⟨j2, mem, ?_, by rw [(hB.key n i).1 p ji, all j2 p _ s2]⟩
  rw [← dn]; unfold down
  split
  · rename_i r
    rw [if_pos r] at mem
    have := ((hB.ok R' (List.mem_of_getElem? e')).N_ok r).2.2.1 j2 (Tr.mem_hon.1 mem).1
    have h2 := j2.isLt
    rw [Fin.sub_val_of_le (by exact this)]
    show j2.val % 128 = (j2.val - 128) % 128
    omega
  · rfl

include hV
theorem fits_of {n : Nat} {R ω t x ka} (r : g.s.runs[n]? = some (R, ω, t, some x))
    (fk : FitS R.f (R.hon R.S) (fun i => (g.s.v.key n i).sec) ka) (kg : R.kind = .keygen) (w e) (he : h.All R n w e) (hw : w.lin) :
    Fits R e (form E (secF R ω t x) ka w) := fun u => by
  obtain ⟨o1, fa, -⟩ := hV.kb n R ω t x r
  have key : ∀ i' ∈ R.hon R.S, e i' = form E (famKB R ω t x i') (g.s.v.key n i').sec w := fun i' hi' => by
    have f := he i' hi'
    obtain ⟨h', R1, cs', sf, -, ps', -⟩ := formed_facts hB.legal f
    rw [hB.form n i' w _ f, ← o1 i' cs' (passed_mono sf ps') kg, entry_off (by rw [(lin_nil hB).1]; exact List.not_mem_nil)]
  have := form_fit E fa fk w (What.flat_of_lin hw) u
  exact ⟨this.1.congr fun i' hi' => by rw [key i' hi'], this.2.congr fun i' hi' => by rw [key i' hi']⟩

theorem disk_fam {m n} (rt : h.Root m n) : ∀ R i p k' d, h.pars[m]? = some R → h.Stored m i p k' d →
    ∃ a i0 p0 d0 fam, secAt g n = some a ∧ h.Stored n i0 p0 k' d0 ∧ FitS (sideDeg R) (side R) fam (stored .keygen a d0).sec ∧
      ∀ i' p' k'', h.Stored m i' p' k'' d → (g.s.v.disk p').sec = fam i' := by
  have disk : ∀ {m R d}, h.pars[m]? = some R → ∀ i' p' k'', h.Stored m i' p' k'' d → ∃ cs', h.Passed m i' cs' ∧
      g.s.v.disk p' = stored R.kind (g.s.v.out m i') d := fun e i' p' k'' s' => by
    obtain ⟨R2, cs', e2, ps', _⟩ := stored_facts hB.legal s'
    obtain ⟨R3, e3, _, e4⟩ := hB.store _ i' p' k'' _ s'
    rw [e] at e3; cases e3; exact ⟨cs', ps', e4⟩
  induction rt with
  | @self m R e0 c =>
    intro R0 i p k' d e s
    obtain rfl : R = R0 := Option.some.inj (e0.symm.trans e)
    obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
    obtain ⟨_, cs, _, ps, _⟩ := stored_facts hB.legal s
    have c' : R.kind ≠ .reshare := by rw [c]; decide
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((hB.fix m R ω t fx r).2.1 c').2 ⟨i, cs, ps⟩)
    obtain ⟨o1, fa, -⟩ := hV.kb m R ω t x r
    refine ⟨_, i, p, d, fun i' => (stored .keygen (famKB R ω t x i') d).sec, secAt_of r, s, ?_, fun i' p' k'' s' => ?_⟩
    · unfold sideDeg side; rw [if_neg c', if_neg c']; exact stored_fit _ fa d
    · obtain ⟨cs', ps', e'⟩ := disk e i' p' k'' s'
      rw [e', o1 i' cs' ps' c, c]
  | @step m m1 n k1 d1 par _ ih =>
    intro R i p k' d e s
    obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
    obtain ⟨R1, cs, e1, ps, ls⟩ := stored_facts hB.legal s
    rw [e] at e1; cases e1
    unfold LegalStore at ls
    rw [if_neg (parent_not_keygen hB.legal par e)] at ls
    obtain ⟨c', rfl, m2, d2, par2⟩ := ls
    obtain ⟨rfl, rfl, rfl⟩ := parent_unique hB.legal par par2
    obtain ⟨_, p1, j1, -, s1⟩ := id par
    obtain ⟨R', _, e', -⟩ := stored_facts hB.legal s1
    obtain ⟨a, i0, p0, d0, fam, a1, a2, a3, a4⟩ := ih R' j1 p1 _ _ e' s1
    have all := passed_all hB r ps
    have fk := key_fit' hB e par e' a3 a4 fun i' hi' => (hB.join m R ω t _ r i').1.1 (all i' (hon_S_places hi')).1
    have fk' : FitS R.f (R.hon R.S) (Par.keyAt t) (stored .keygen a d0).sec := FitS.congr fk fun i' hi' => by
      obtain ⟨J', eJ⟩ := Option.isSome_iff_exists.1 (all i' (hon_S_places hi')).1
      unfold Par.keyAt; rw [eJ, ← (hB.join m R ω t _ r i').2 J' eJ]; rfl
    have fa := (hV.rs m R ω t fx r c' i cs ps).2 _ fk'
    rw [(zkey_fit' (ok_of_run hB r) fk').1, stored_vec] at fa
    refine ⟨a, i0, p0, d0, _, a1, a2, by unfold sideDeg side; rw [if_pos c', if_pos c']; exact fa, fun i' p' k'' s' => ?_⟩
    obtain ⟨cs', ps', e''⟩ := disk e i' p' k'' s'
    rw [e'', (hV.rs m R ω t fx r c' i' cs' ps').1, c']

theorem truth : Truth E h g where
  passed n i cs R e c p := by
    obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((hB.fix n R ω t fx r).2.1 (by rw [c]; decide)).2 ⟨i, cs, p⟩)
    exact ⟨_, secAt_of r⟩
  kg n R a e c sa := by
    obtain ⟨R1, ω, t, x, r, rfl⟩ := secAt_some sa
    obtain rfl : R1 = R := by have := par_of_run hB r; rw [e] at this; cases this; rfl
    have hR := ok_of_run hB r
    have ft := fits_of hB hV r (ka := .zero) (FitS.congr (fitS_nil _ _) fun i _ => by
      rw [(hB.key n i).2 fun ⟨p, a⟩ => ?_]
      obtain ⟨R2, _, _, _, _, _, e1, c1, _⟩ := joined_src hB.legal a
      rw [e] at e1; cases e1; exact c1 c) c
    obtain ⟨a0, w0, d, sd, ea⟩ := (hV.kb n R1 ω t x r).2.2 c
    refine ⟨ft, a0, w0, d, sd, ea, fun i p k' d' s => ?_⟩
    obtain ⟨R2, cs, e1, -, ls⟩ := stored_facts hB.legal s
    rw [e] at e1; cases e1
    unfold LegalStore at ls
    rw [if_pos c] at ls
    obtain ⟨e1, e2, tt, V, al1, op1, al2, op2, kt⟩ := ls
    rw [ea] at ft
    obtain ⟨l, v⟩ := longQ_true hR (fun u => (ft _ e1 al1 rfl u).2) op1
    obtain ⟨-, v2⟩ := short_true hR (fun u => (ft _ e2 al2 rfl u).1) op2
    have tp : (form E (newK a0 w0 d) .zero (.tee V)).p = tab 2 (fun n => (newK a0 w0 d).p (4480 + n)) ++
      tab 86 fun l => rowV V (newK a0 w0 d).p l + (newK a0 w0 d).p (4494 + l) := rfl
    have bit : ∀ u, u < 2 → (newK a0 w0 d).p (4480 + u) - 1 = 0 := fun u hu => by
      have := v2 u hu
      rw [tp, List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [tab_len]; exact hu),
        ← List.getD_eq_getElem?_getD, tab_getD, if_pos hu] at this
      rw [← this]
      match u, hu with
      | 0, _ => show (1 : FP) - 1 = 0; grind
      | 1, _ => show (1 : FP) - 1 = 0; grind
    have b : ∀ u, u < 2 → (newK a0 w0 d).p (4480 + u) = testSum d.s u := fun u hu => by
      simp only [newK]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    have c0 := bit 0 (by omega)
    have c1 := bit 1 (by omega)
    rw [b 0 (by omega)] at c0
    rw [b 1 (by omega)] at c1
    refine ⟨(sums_iff (draw_short sd)).1 ⟨by grind, by grind⟩, ?_⟩
    have l' : (form E (newK a0 w0 d) .zero (.tz k'.ρ d')).q.length = 1536 := (form_len E _ _ (.tz k'.ρ d') (fun _ _ _ e => by cases e)).2
    rw [kt, ea, ext_getD 0 (l.trans l'.symm) fun u hu => v u (l ▸ hu)]
  disk m n R i p k' d rt e s := disk_fam hB hV rt R i p k' d e s
end

theorem partV : StmtV := fun E cap =>
  ⟨fun s => Base E cap k0 (cap.kg + 1) s.1 s.2 ∧ Val s.1 s.2, ⟨base_init E cap _ _, nofun, nofun⟩,
   fun s q τ r hI c => ⟨base_keeps E cap _ _ s q τ r hI.1 c, by
      obtain ⟨L, y, sy, rfl⟩ := supp_guarded c
      exact val_step hI.1 hI.2 L sy⟩,
   fun s hI => ⟨hI.1, (lin_nil hI.1).1, (lin_nil hI.1).2, truth hI.1 hI.2⟩,
   fun s q τ r hI c n a e => by
      obtain ⟨L, y, sy, rfl⟩ := supp_guarded c
      exact sec_step hI.1 sy e⟩

end E2E.PC
