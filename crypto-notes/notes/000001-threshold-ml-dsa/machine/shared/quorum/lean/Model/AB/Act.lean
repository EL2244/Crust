import Model.AB.FixK
import Model.AB.FixR
import Model.AB.FixB
import Model.AB.ActB
/-! Steps of runs. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

attribute [local irreducible] Par.step unifT FitS passV SE.fix LR.go mode
theorem pass_of {q : VQ} {v n i o m} (e : passOf (q, (kept v n i o).1) = some m) : IsPass o ∧ ∃ i y, q = .reply m i y := by
  obtain ⟨i', y, o', cs, f, w⟩ := PB.passOf_some.1 e
  injection w with w1 w2
  refine ⟨Classical.byContradiction fun c => ?_, _, _, w1⟩
  rw [kept_np c] at w2; injection w2 with w2; exact c ⟨_, _, _, w2⟩
theorem act_le {c : Cx} {h s σ τ} {z : c.Z} (A : At c h s σ z τ) (gen : Gen (flat h) c.cap) {f f'} (C : c.Cont f f') {q M} (hq : Acts q)
    (nj : ∀ n i l k s, q ≠ .join n i l k s) {n : Nat} {x : RunIn} (hx : ∀ r, load r x = r) (rp : ∀ i y, x = .reply i y → q = .reply n i y)
    (pq : ∀ m i y, q = .reply m i y → m = n) :
    (act1 (some c.k) c.j s n x).E (fun r => f (.a r.1, ((.q q M, .a r.1) :: h, r.2)) τ) ≤
      exF c.E c.k c.cap.blk (σ.act c.E c.j n x) z τ fun r z' τ' => f' (.a r.1, (r.2, z')) τ' := by
  have nn : ∀ P : FS' (VA × SE), 0 ≤ exF c.E c.k c.cap.blk P z τ fun r z' τ' => f' (.a r.1, (r.2, z')) τ' :=
    fun P => exF_nonneg P z τ fun _ _ _ => C.nn _ _
  cases e : s.runs[n]? with
  | none => unfold act1; rw [e]; dsimp only; rw [E_zero_dist]; exact nn _
  | some r =>
  obtain ⟨b, y⟩ := r
  obtain ⟨y', e'⟩ := A.twin e
  have ro := A.base.run n _ e
  have nk : σ.c.nk = s.nk := A.r.blind.2.1
  have kg : b.R.kind = .keygen → b.md = none ∧ ¬ b.Turn x := fun k =>
    ⟨ro.md.1 (by show b.R.kind ≠ _; rw [k]; nofun), fun t => by have := t.1; rw [k] at this; cases this⟩
  have md0 : ¬ b.Turn x → mode (b, y) x = (b, y) := fun t => ((mode_cases (b, y) x).resolve_right fun w => t w.1).2
  unfold SE.act; rw [e']; dsimp only
  by_cases on : n ∈ σ.lin ∨ (First b x ∧ σ.c.nk = c.j)
  case neg =>
    have o := A.r.off n fun w => on (.inl w)
    have nf : ¬ (First b x ∧ s.nk = c.j) := fun w => on (.inr ⟨w.1, nk.trans w.2⟩)
    rw [if_pos on, exF_coin]; unfold act1; rw [o.1, e]; dsimp only
    rw [if_neg nf, E_map, E_map]
    refine E_mono_supp fun u hu => ?_
    obtain ⟨k1, k2⟩ := kept_same o.2 (Par.actor x) u.1
    obtain ⟨s1, s2⟩ := actV_supp hu
    rw [exF_ret]; dsimp only; rw [k1, nk]
    have ln := A.line hq nj (A.firsts (a := (kept s.v n (Par.actor x) u.1).1) e fun m w => by
      obtain ⟨p, i, t, w⟩ := pass_of w
      refine ⟨pq _ _ _ w, fun k c0 j => nf ⟨⟨k, c0, ?_⟩, j⟩⟩
      have := s2 p
      rwa [hx, md0 (kg k).2, keys_none (kg k).1] at this)
    exact C.le _ _ _ _ (link_step A hq e ((Only.refl ..).kept ..) ((Only.refl ..).kept ..) rfl (by split <;> grind) s1 ln.1 (fun _ w => w)
      (fun _ w => .inl w) (fun _ _ => rfl) (.inl ⟨id, rfl⟩) ln.2 (fun _ => ⟨rfl, k2⟩) fun w => absurd (.inl w) on)
  rw [if_neg (fun w => w on)]
  unfold act1; rw [e]; dsimp only; rw [E_map]; unfold actV
  by_cases gd : b.Turn x ∧ ¬ b.All
  · rw [if_pos gd, E_zero_dist]; exact nn _
  rw [if_neg gd, hx]; dsimp only
  have mf : b.md ≠ some false := on.elim (fun w => (A.r.has n w _ e).1) fun w => by rw [(kg w.1.1).1]; nofun
  have fin : ∀ (b' : LR) (y1 : HR) (o : RunOut), ¬ First b x → (IsPass o → b.cs.isSome) → b'.R = b.R → b'.cs = b.cs → y1.O = y.O → y1.W = y.W →
      y1.lt = y.lt → b'.md ≠ some false → (n ∈ σ.lin → b'.md = some true →
        ∃ u, σ.e = some u ∧ y1.κ = kap c.k u ∧ ∀ i : Id, i.val < 128 → y1.K i = sto c.k z (σ.par n) i) →
      f (.a (kept s.v n (Par.actor x) o).1, ((.q q M, .a (kept s.v n (Par.actor x) o).1) :: h,
        ⟨(kept s.v n (Par.actor x) o).2, s.runs.set n (b', y1), if First b x then s.nk + 1 else s.nk⟩)) τ ≤
      f' (.a (kept s.v n (Par.actor x) o).1, (σ.put n (b', y'), z)) τ := fun b' y1 o nf ps a1 a2 a3 a4 a5 a6 a7 => by
    have hn := on.resolve_right fun w => nf w.1
    have ln := A.line hq nj (A.firsts (a := (kept s.v n (Par.actor x) o).1) e fun m w => by
      obtain ⟨p, i, t, w⟩ := pass_of w
      exact ⟨pq _ _ _ w, fun _ c0 => by have := ps p; rw [c0] at this; cases this⟩)
    rw [if_neg nf, ← nk]
    exact C.le _ _ _ _ (link_step (r'' := (b', y')) A hq e ((Only.refl ..).kept ..) (Only.refl ..) rfl (by rw [nk]) (fun w => a2 ▸ w) ln.1 (fun _ w => w)
      (fun _ w => .inl w) (fun _ _ => rfl) (.inl ⟨id, rfl⟩) ln.2 (fun w => absurd hn w) fun w => ⟨a1, a2, a3, a4, a5, a6, a7 w⟩)
  by_cases t : b.Turn x
  · have nf : ¬ First b x := fun w => (kg w.1).2 t
    obtain ⟨K, κ, u, em, a1, a2, a3⟩ := A.arm e (on.resolve_right fun w => nf w.1) t (Classical.byContradiction fun w => gd ⟨t, w⟩)
    rw [if_pos t, em, keys_eq (by nofun) _ y']; dsimp only
    have np : ¬ IsPass ((b.arm fun i => (σ.disk (σ.par n) i).sec).go (keys (b.arm fun i => (σ.disk (σ.par n) i).sec, y')) x).1 := fun ⟨_, _, _, w⟩ => by
      obtain ⟨i, _, -, l⟩ := pass_len w
      have := ro.short t.1 t.2.1 i
      have l : 3 ≤ (b.t.tr i).length := l
      have : (b.t.tr i).length < 2 := this
      omega
    have := fin { y with K := K, κ := κ } _ nf (fun w => absurd w np) (by rw [go_eq]; rfl) (by rw [go_eq]; rfl) rfl rfl rfl (by rw [go_eq]; nofun)
      (b' := ((b.arm fun i => (σ.disk (σ.par n) i).sec).go (keys (b.arm fun i => (σ.disk (σ.par n) i).sec, y')) x).2) fun _ _ => ⟨u, a1, a2, a3⟩
    generalize (b.arm _).go _ x = r at np this ⊢
    obtain ⟨o, b'⟩ := r
    cases o <;> first | exact absurd ⟨_, _, _, rfl⟩ np | (dsimp only; rw [E_pure, exF_ret]; exact this)
  rw [if_neg t, md0 t, keys_eq mf _ y']; dsimp only
  have hs : n ∈ σ.lin → b.md = some true → _ := fun w => (A.r.has n w _ e).2.2
  have eb : (b.go (keys (b, y')) x).2 = { b with t := (b.go (keys (b, y')) x).2.t } := go_eq
  have fp : First b x ↔ b.R.kind = .keygen ∧ b.cs = none ∧ IsPass (b.go (keys (b, y')) x).1 :=
    and_congr_right fun k => by rw [keys_none (kg k).1]
  have pl : ∀ o cs f, (b.go (keys (b, y')) x).1 = .pass o cs f → ∃ i y, x = .reply i y := fun _ _ _ w => let ⟨i, y, u, _⟩ := pass_len w; ⟨i, y, u⟩
  generalize b.go _ x = r at eb fp pl ⊢
  obtain ⟨o, b'⟩ := r
  dsimp only at eb fp pl
  have a1 : b'.R = b.R := by rw [eb]
  have a2 : b'.cs = b.cs := by rw [eb]
  have a3 : b'.md = b.md := by rw [eb]
  by_cases p : IsPass o
  case neg =>
    have := fin b' y o (fun w => p (fp.1 w).2.2) (fun w => absurd w p) a1 a2 rfl rfl rfl (a3 ▸ mf) (a3 ▸ hs)
    cases o <;> first | exact absurd ⟨_, _, _, rfl⟩ p | (dsimp only; rw [E_pure, exF_ret]; exact this)
  obtain ⟨o, cs, f0, rfl⟩ := p
  dsimp only
  by_cases c0 : b'.cs.isSome
  · rw [if_pos c0, exF_ret]
    refine E_le_const _ (C.nn _ _) fun u hu => ?_
    obtain ⟨o', rfl⟩ := passV_old hu c0 (a3 ▸ mf)
    exact fin b' y _ (fun w => by rw [a2, w.2.1] at c0; cases c0) (fun _ => a2 ▸ c0) a1 a2 rfl rfl rfl (a3 ▸ mf) (a3 ▸ hs)
  rw [if_neg c0, ← a1]
  have c1 : b'.cs = none := by simpa using c0
  obtain ⟨i, rp', rfl⟩ := pl _ _ _ rfl
  rw [rp i rp' rfl]
  cases k : b'.R.kind with
  | keygen =>
    have fi : First b (.reply i rp') := fp.2 ⟨a1 ▸ k, a2 ▸ c1, _, _, _, rfl⟩
    have j : s.nk = c.j := on.elim (fun w => absurd (a2 ▸ A.fixedK e w fi.1) c0) fun w => nk.symm.trans w.2
    rw [if_pos ⟨fi, j⟩, if_pos fi]
    exact fix_keygen c h s σ z τ M f f' n b b' y y' i rp' o cs f0 A gen C e eb k c1 nofun j
  | batch =>
    have nf : ¬ First b (.reply i rp') := fun w => by have := w.1; rw [← a1, k] at this; cases this
    rw [if_neg fun w => nf w.1, if_neg nf]
    exact fix_batch c h s σ z τ M f f' n b b' y y' i rp' o cs f0 A gen C e eb k c1 nofun (on.resolve_right fun w => nf w.1)
  | reshare =>
    have nf : ¬ First b (.reply i rp') := fun w => by have := w.1; rw [← a1, k] at this; cases this
    rw [if_neg fun w => nf w.1, if_neg nf]
    cases m : b'.md with
    | none => rw [passV_none k m, E_zero_dist]; exact nn _
    | some w =>
      cases w with
      | false => exact absurd (a3 ▸ m) mf
      | true => exact fix_reshare c h s σ z τ M f f' n b b' y y' i rp' o cs f0 A gen C e eb k c1 (fun _ => m) (on.resolve_right fun w => nf w.1)
theorem step_reply (c : Cx) (n i x) : StepQ c (.reply n i x) := fun h s σ z τ M f f' A l _ C => by
  unfold coreQ simQ; dsimp only; rw [PB.ex_ofD]
  exact act_le A (LegalN.gen l) C (q := .reply n i x) ⟨id, nofun, nofun, nofun⟩ nofun (fun _ => rfl) (fun _ _ e => by cases e; rfl) fun _ _ _ e => by cases e; rfl
theorem step_fin (c : Cx) (n i) : StepQ c (.fin n i) := fun h s σ z τ M f f' A l _ C => by
  unfold coreQ simQ; dsimp only; rw [PB.ex_ofD]
  exact act_le A (LegalN.gen l) C (q := .fin n i) (x := .fin i) ⟨id, nofun, nofun, nofun⟩ nofun (fun _ => rfl) nofun nofun
theorem step_peek (c : Cx) (n i l kn) : StepQ c (.peek n i l kn) := fun h s σ z τ M f f' A g _ C => by
  unfold coreQ simQ; dsimp only; rw [PB.ex_ofD]
  exact act_le A (LegalN.gen g) C (q := .peek n i l kn) (x := .peek i ⟨l, kn, .nil⟩) ⟨id, nofun, nofun, nofun⟩ nofun (fun _ => rfl) nofun nofun

end E2E.AB
