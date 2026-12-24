import Model.PB.TrLin
import Model.PB.Hist
import Model.PB.Eng
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2}

section
variable (hB : Base E cap k j h g)
include hB
theorem run_of_par {n : Nat} {R : Par} (e : h.pars[n]? = some R) : ∃ ω t fx, g.s.runs[n]? = some (R, ω, t, fx) := by
  rw [← hB.pars, List.getElem?_map] at e
  cases c : g.s.runs[n]? with
  | none => rw [c] at e; cases e
  | some y => obtain ⟨R', ω, t, fx⟩ := y; rw [c] at e; cases e; exact ⟨ω, t, fx, rfl⟩
theorem par_of_run {n : Nat} {R ω t fx} (e : g.s.runs[n]? = some (R, ω, t, fx)) : h.pars[n]? = some R := by
  rw [← hB.pars, List.getElem?_map, e]; rfl
theorem ok_of_run {n : Nat} {R ω t fx} (e : g.s.runs[n]? = some (R, ω, t, fx)) : R.Ok :=
  hB.ok R (List.mem_of_getElem? (par_of_run hB e))
theorem passed_hon {n : Nat} {R ω t fx i cs} (e : g.s.runs[n]? = some (R, ω, t, fx)) (p : h.Passed n i cs) :
    i ∈ R.hon (if R.kind = .reshare then R.N else R.S) := by
  obtain ⟨a, b, -, -⟩ := (hB.pass n R ω t fx e i cs).1 p
  obtain ⟨c, d⟩ := (hB.eng n R ω t fx e).joined i a
  exact mem_hon.2 ⟨keeps_side (ok_of_run hB e) c b, d⟩
theorem passed_all {n : Nat} {R ω t fx i cs} (e : g.s.runs[n]? = some (R, ω, t, fx)) (p : h.Passed n i cs) :
    ∀ i' ∈ R.hon R.places, (t.join i').isSome ∧ t.tr i' ≠ [] := by
  obtain ⟨-, b, c, -⟩ := (hB.pass n R ω t fx e i cs).1 p
  exact (hB.eng n R ω t fx e).all i b.2 (by have := stop_ge R i; omega)
theorem passed_full {n : Nat} {R ω t fx i cs} (e : g.s.runs[n]? = some (R, ω, t, fx)) (p : h.Passed n i cs) :
    ∀ i' ∈ R.hon R.places, R.kind = .batch → 5 ≤ (t.tr i').length :=
  let ⟨_, b, c, _⟩ := (hB.pass n R ω t fx e i cs).1 p
  fun i' hi' kb => (hB.eng n R ω t fx e).full b c i' hi' ⟨kb, ((ok_of_run hB e).K_ok kb).2⟩
theorem lin_parent {n m k' d} (hn : n ∈ g.s.lin) (p : h.Parent n m k' d) : m ∈ g.s.lin :=
  let ⟨n0, a, b⟩ := (hB.lin n).1 hn; (hB.lin m).2 ⟨n0, a, root_parent hB.legal b p⟩
theorem lin_keygen {n n' R R'} (hn : n ∈ g.s.lin) (hn' : n' ∈ g.s.lin) (e : h.pars[n]? = some R) (e' : h.pars[n']? = some R')
    (c : R.kind = .keygen) (c' : R'.kind = .keygen) : n = n' := by
  obtain ⟨n0, a, b⟩ := (hB.lin n).1 hn
  obtain ⟨n1, a', b'⟩ := (hB.lin n').1 hn'
  rw [a] at a'; cases a'
  rw [root_of_keygen hB.legal b e c, root_of_keygen hB.legal b' e' c']
end

theorem keyAt_mono {h' : VH} {g' : G2} {k'} (c : KeyAt E k h g k') (up : ∀ m ∈ g.s.lin, m ∈ g'.s.lin) (vq : g'.s.vq = g.s.vq)
    (sf : ∀ n i w v, h.Formed n i w v → h'.Formed n i w v) : KeyAt E k h' g' k' :=
  let ⟨n, a, i, ρ, d, v, f, e⟩ := c; ⟨n, up n a, i, ρ, d, v, sf _ _ _ _ f, vq ▸ e⟩
theorem keyAt_rho {k'} (c : KeyAt E k h g k') : k'.ρ = k.rho := let ⟨_, _, _, _, _, _, _, e⟩ := c; e ▸ rfl
theorem hon_S_places {R : Par} {i : Id} (h : i ∈ R.hon R.S) : i ∈ R.hon R.places :=
  mem_hon.2 ⟨List.mem_append_left _ (mem_hon.1 h).1, (mem_hon.1 h).2⟩
theorem hon_N_places {R : Par} {i : Id} (h : i ∈ R.hon R.N) : i ∈ R.hon R.places :=
  mem_hon.2 ⟨List.mem_append_right _ (mem_hon.1 h).1, (mem_hon.1 h).2⟩
theorem stored_p0 {a : Sec} (ha : ∀ m, m < 5504 → a.p m = 0) (d : Vec) (m : Nat) : (stored .keygen a d).sec.p m = 0 := by
  have e : (stored .keygen a d).p = tab 3968 a.p := by unfold stored; rw [if_pos rfl]
  unfold Vec.sec; simp only [e]
  rw [tab_getD]; split
  · exact ha m (by omega)
  · rfl
theorem dpr_low (R : Par) (ω : Om) (t : RunSt) (lt : Ix → FP) (i : Id) :
    (∀ m, m < pv → (dpr R ω t lt i).p m = 0) ∧ ∀ m, (dpr R ω t lt i).q m = 0 :=
  ⟨fun m hm => by show _ - _ = _; rw [(priv_low R _ i).1 m hm, (priv_low R _ i).1 m hm]; grind,
   fun m => by show _ - _ = _; rw [(priv_low R _ i).2 m, (priv_low R _ i).2 m]; grind⟩

variable (hI : Inv E cap k j (h, g))
include hI
theorem store_fam {m i p k' d R} (hm : m ∈ g.s.lin) (s : h.Stored m i p k' d) (e : h.pars[m]? = some R) :
    ∃ fam a, FitS (if R.kind = .reshare then R.f' else R.f) (R.hon (if R.kind = .reshare then R.N else R.S)) fam a ∧
      (∀ x, a.p x = 0) ∧ ∀ i' p' k'', h.Stored m i' p' k'' d →
        i' ∈ R.hon (if R.kind = .reshare then R.N else R.S) ∧ (g.s.v.disk p').sec = fam i' := by
  have hB := hI.1
  obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
  obtain ⟨R1, cs, e1, ps, ls⟩ := stored_facts hB.legal s
  rw [e] at e1; cases e1
  have disk : ∀ i' p' k'', h.Stored m i' p' k'' d → ∃ cs', h.Passed m i' cs' ∧
      g.s.v.disk p' = stored R.kind (g.s.v.out m i') d := fun i' p' k'' s' => by
    obtain ⟨R2, cs', e2, ps', _⟩ := stored_facts hB.legal s'
    obtain ⟨R3, e3, _, e4⟩ := hB.store m i' p' k'' d s'
    rw [e] at e3; cases e3; exact ⟨cs', ps', e4⟩
  unfold LegalStore at ls
  by_cases c : R.kind = .keygen
  · have c' : R.kind ≠ .reshare := by rw [c]; decide
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((hB.fix m R ω t fx r).2.1 c').2 ⟨i, cs, ps⟩)
    obtain ⟨o1, -, a, fa, ka, -⟩ := hI.2.kb m hm R ω t x r
    refine ⟨fun i' => (stored .keygen (famKB R ω t x i') d).sec, (stored .keygen a d).sec, ?_, stored_p0 (ka c).1 d, ?_⟩
    · rw [if_neg c', if_neg c']; exact stored_fit _ fa d
    · intro i' p' k'' s'
      obtain ⟨cs', ps', e'⟩ := disk i' p' k'' s'
      exact ⟨passed_hon hB r ps', by rw [e', o1 i' cs' ps', priv_kg (by rw [c]; decide), c]⟩
  · rw [if_neg c] at ls
    obtain ⟨c', rfl, -⟩ := ls
    obtain ⟨-, z, fa⟩ := hI.2.rs m hm R ω t fx r c' i cs ps
    refine ⟨_, R.kappa t, by rw [if_pos c', if_pos c']; exact fa, z, fun i' p' k'' s' => ?_⟩
    obtain ⟨cs', ps', e'⟩ := disk i' p' k'' s'
    exact ⟨passed_hon hB r ps', by rw [e', (hI.2.rs m hm R ω t fx r c' i' cs' ps').1, c']⟩

theorem key_fit {n R} (hn : n ∈ g.s.lin) (e : h.pars[n]? = some R) (hj : ∀ i ∈ R.hon R.S, ∃ src, h.Joined n i src) :
    ∃ ka, FitS R.f (R.hon R.S) (fun i => (g.s.v.key n i).sec) ka ∧ ∀ x, ka.p x = 0 := by
  have hB := hI.1
  by_cases c : R.kind = .keygen
  · refine ⟨.zero, FitS.congr (fitS_nil _ _) fun i _ => ?_, fun _ => rfl⟩
    rw [(hB.key n i).2 fun ⟨p, a⟩ => ?_]
    obtain ⟨R1, _, _, _, _, _, e1, c1, _⟩ := joined_src hB.legal a
    rw [e] at e1; cases e1; exact c1 c
  obtain ⟨n0, -, rt⟩ := (hB.lin n).1 hn
  have par : ∃ m k' d, h.Parent n m k' d := by
    cases rt with
    | self e1 c1 => rw [e] at e1; cases e1; exact absurd c1 c
    | step p _ => exact ⟨_, _, _, p⟩
  obtain ⟨m, k', d, par⟩ := par
  have hm := lin_parent hB hn par
  obtain ⟨i0, p0, j0, a0, s0⟩ := par
  obtain ⟨R1, m1, j1, k1, d1, R', e1, -, -, -, s1, e', fo, -⟩ := joined_src hB.legal a0
  rw [e] at e1; cases e1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := stored_unique hB.legal s0 s1
  obtain ⟨fam, a, fa, z, all⟩ := store_fam hI hm s0 e'
  refine ⟨a, ?_, z⟩
  rw [fo.2.1]
  refine FitS.move fa fun i hi => ?_
  obtain ⟨src, ji⟩ := hj i hi
  obtain ⟨R2, e2, -, -, sr⟩ := joined_facts hB.legal ji
  rw [e] at e2; cases e2
  rw [if_neg (by simp [c, (mem_hon.1 hi).1])] at sr
  obtain ⟨p, m2, j2, k2, d2, R'', rfl, s2, e2, -, dn⟩ := sr
  obtain ⟨rfl, rfl, rfl⟩ := parent_unique hB.legal (⟨i0, p0, j0, a0, s0⟩ : h.Parent n _ _ _) ⟨i, p, j2, ji, s2⟩
  rw [e'] at e2; cases e2
  obtain ⟨mem, ds⟩ := all j2 p _ s2
  refine ⟨j2, mem, ?_, by rw [(hB.key n i).1 p ji, ds]⟩
  rw [← dn]; unfold down
  split
  · rename_i r
    rw [if_pos r] at mem
    have := ((hB.ok R' (List.mem_of_getElem? e')).N_ok r).2.2.1 j2 (mem_hon.1 mem).1
    have h2 := j2.isLt
    rw [Fin.sub_val_of_le (by exact this)]
    show j2.val % 128 = (j2.val - 128) % 128
    omega
  · rfl

theorem entries_on {n R ω t x} (hn : n ∈ g.s.lin) (r : g.s.runs[n]? = some (R, ω, t, some x)) :
    ∃ a ka, (R.kind = .keygen → (∀ m, m < 5504 → a.p m = 0) ∧ a.p 5504 = 1 ∧ a.p 5505 = 1 ∧
        (∀ m, m < 12 → a.p (5506 + m) = (k.sd m : FP)) ∧ a.q = g.s.vq) ∧
      (R.kind = .batch → a = visB R.K (g.s.yk n) (g.d n).sh) ∧ (∀ m, ka.p m = 0) ∧ ∀ (H : List Id) w (e : Id → Vec), H ⊆ R.hon R.S → (∀ i ∈ H, h.Formed n i w (e i)) → w.flat → ∀ u,
      Fit ptP R.f H (fun i => (e i).p.getD u 0) ((vadd (form E a ka w) (form E (g.hid k n) (hk k) w)).p.getD u 0) ∧
      Fit ptQ R.f H (fun i => (e i).q.getD u 0) ((vadd (form E a ka w) (form E (g.hid k n) (hk k) w)).q.getD u 0) := by
  have hB := hI.1
  have hR := ok_of_run hB r
  have nr : R.kind ≠ .reshare := fun c => by cases (hB.fix n R ω t _ r).1 c
  obtain ⟨i, cs, ps⟩ := ((hB.fix n R ω t _ r).2.1 nr).1 rfl
  obtain ⟨o1, -, a, fa, a1, a2⟩ := hI.2.kb n hn R ω t x r
  obtain ⟨ka, fk, z⟩ := key_fit hI hn (par_of_run hB r) fun i' hi' =>
    (hB.join n R ω t _ r i').1.1 (passed_all hB r ps i' (hon_S_places hi')).1
  refine ⟨a, ka, a1, fun c => (a2 c).1, z, fun H w e sub he hf u => ?_⟩
  have key : ∀ i' ∈ H, e i' = form E ((famKB R ω t x i').add ((g.hid k n).at R.cOld i'))
      ((g.s.v.key n i').sec.add ((hk k).at R.cOld i')) w := fun i' hi' => by
    have f := he i' hi'
    obtain ⟨h', R1, cs', sf, pr, ps', lf⟩ := formed_facts hB.legal f
    have low := low_of_legal (hB.ok R1 (List.mem_of_getElem? (pars_mono sf pr))) lf
    have lw := priv_low R (R.viewAt (fun _ => 0, ω.2) t i') i'
    have e0 : form E (g.s.v.out n i') (g.s.v.key n i').sec w = form E (famKB R ω t x i') (g.s.v.key n i').sec w := by
      rw [o1 i' cs' (passed_mono sf ps')]
      exact form_low E _ (fun m hm => by show _ + _ = _; rw [lw.1 m hm]; grind)
        (funext fun m => by show _ + _ = _; rw [lw.2 m]; grind) w hf low
    rw [hB.form n i' w _ f, form_plus _ _ _ _ _ _ _ _ hf, ← e0]
    unfold G2.entry
    by_cases hw : w.lin = true
    · simp only [r, hn, hw, if_true]
    · have dl := dpr_low R ω t (g.lt n) i'
      rw [if_neg hw, ← form_plus _ _ _ _ _ _ _ _ hf]
      unfold G2.tout G2.tkey
      simp only [r, hn, if_true]
      exact form_low E _ (fun m hm => by show _ + _ = _; rw [dl.1 m hm]; grind)
        (funext fun m => by show _ + _ = _; rw [dl.2 m]; grind) w hf low
  have := form_fit E (FitS.add fa (fitS_at hR.S_cor _ (g.hid k n))) (FitS.add fk (fitS_at hR.S_cor _ (hk k))) w hf u
  rw [form_add _ _ _ _ _ _ hf] at this
  exact ⟨(this.1.subset sub).congr fun i' hi' => by rw [key i' hi'], (this.2.subset sub).congr fun i' hi' => by rw [key i' hi']⟩
theorem entries_fit {n R ω t x} (hn : n ∈ g.s.lin) (r : g.s.runs[n]? = some (R, ω, t, some x)) :
    ∃ a ka, (R.kind = .keygen → (∀ m, m < 5504 → a.p m = 0) ∧ a.p 5504 = 1 ∧ a.p 5505 = 1 ∧
        (∀ m, m < 12 → a.p (5506 + m) = (k.sd m : FP)) ∧ a.q = g.s.vq) ∧
      (R.kind = .batch → a = visB R.K (g.s.yk n) (g.d n).sh) ∧ (∀ m, ka.p m = 0) ∧ ∀ w e, h.All R n w e → w.lin → ∀ u,
      Fit ptP R.f (R.hon R.S) (fun i => (e i).p.getD u 0) ((vadd (form E a ka w) (form E (g.hid k n) (hk k) w)).p.getD u 0) ∧
      Fit ptQ R.f (R.hon R.S) (fun i => (e i).q.getD u 0) ((vadd (form E a ka w) (form E (g.hid k n) (hk k) w)).q.getD u 0) :=
  let ⟨a, ka, a1, a2, z, ft⟩ := entries_on hI hn r
  ⟨a, ka, a1, a2, z, fun w e he hw => ft _ w e (List.Subset.refl _) he (What.flat_of_lin hw)⟩

end E2E.PB.Tr
