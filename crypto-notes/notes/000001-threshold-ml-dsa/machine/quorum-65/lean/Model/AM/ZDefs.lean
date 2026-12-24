import Model.AM.SReplay
set_option linter.unusedSectionVars false
/-! The ideal resharing with corruptions, and one corruption backwards. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB E2E.AD.MR
open E2E.PR (sh delP delQ ptsP ptsQ view_p view_q)
open E2E.PE (mem_hon PMach)

def minus (a : (Ix → FP) × (Ix → Fq)) (ω : Om) : Om := PR.tr (fun x => - a.1 x) (fun x => - a.2 x) ω
noncomputable def idealZ (R : Par) : PMach (Om × Raw) (Option ZS) RQ EA where
  s0 := none
  step w s q := let s := s.getD ⟨R, w.1, .init, none, none⟩; match q with
    | .inl y => (actZ s y w.2).map fun r => (.out r.1, some r.2)
    | .inr i => if Corruptible s.R i then some (.opened (slice s.R.C i (corruptionZ s i).1), some (corruptionZ s i).2) else none
def StE2R : Prop := ∀ R : Par, R.Ok → R.kind = .reshare → SysDom 1 (realM R).sys (idealZ R).sys

def Less (k' k : Vec) (a : Sec) : Prop :=
  (∀ m, m < 2944 → k.p.getD m 0 = k'.p.getD m 0 + a.p m) ∧ ∀ m, m < 1280 → k.q.getD m 0 = k'.q.getD m 0 + a.q m
/-- With old shares less H the table v sends what ω sends; b: masks plus H are those of ω. -/
structure LinkZ (R : Par) (t : RunSt) (ω v : Om) (H : Id → Sec) (b : Prop) : Prop where
  send : ∀ j ∈ R.hon R.places, ∀ J l k k', l <+: t.tr j → (j ∈ R.S → 2 ≤ l.length → Less k' k (H j)) →
    R.send (view R.C v j J) k' j l = R.send (view R.C ω j J) k j l
  mask : b → ∀ j ∈ R.hon R.N, ∀ J l,
    (∀ m, m < 2944 → sh R ptP (view R.C ω j J).s.p (delP l) j (.inr m) = sh R ptP (view R.C v j J).s.p (delP l) j (.inr m) + (H j).p m) ∧
    ∀ m, m < 1280 → sh R ptQ (view R.C ω j J).s.q (delQ l) j (.inr m) = sh R ptQ (view R.C v j J).s.q (delQ l) j (.inr m) + (H j).q m

attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' Par.step view tab
variable {R : Par} {ω v v' : Om} {t : RunSt} {i : Id} {H : Id → Sec} {b : Prop}
theorem prInv (h : PE.Inv R ω t) : PR.Inv R ω t :=
  ⟨h.hon, h.nil, h.len, fun g hg => let ⟨J, r, a1, _, a3, a4, a5, _⟩ := h.tag g hg
    ⟨J, _, (t.tr g.i).drop r, a1, a4, (List.take_append_drop _ _).symm, a3, a5⟩, fun i J l x rest e z => by
    have := h.took i J l.length x e (by rw [z]; simp)
    rw [z, List.take_left' rfl] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩⟩
theorem amtF_blank (Δ : Sec) : amtF R (blankT t) i Δ = amtF R t i Δ := rfl
theorem plus_minus (a) (ω : Om) : plus a (minus a ω) = ω := by
  obtain ⟨x, y, z⟩ := ω
  simp only [plus, minus, PR.tr, Prod.mk.injEq, and_true]
  constructor <;> funext x <;> grind
variable (h : R.Ok) (k : R.kind = .reshare)
include h k
theorem link_move (hi : PE.Inv R ω t) {κ oP nP oQ nQ} (dP : Dir R ptP oP nP) (dQ : Dir R ptQ oQ nQ) (v : Om) :
    Agree R.C (plus (amtR R t κ oP nP oQ nQ) v) v ∧ LinkZ R t (plus (amtR R t κ oP nP oQ nQ) v) v
      (fun j => if j ∈ R.S then ⟨fun m => κ.p m * oP (ptP j), fun m => κ.q m * oQ (ptQ j)⟩
        else ⟨fun m => κ.p m * nP (ptP j), fun m => κ.q m * nQ (ptQ j)⟩) True := by
  rw [amtR, amtZ_eq h k (ptsP h k), amtZ_eq h k (ptsQ h k)]
  refine ⟨⟨fun x c => ?_, fun _ _ => rfl⟩, fun j hj J l key key' ⟨rest, hl⟩ hkey => Eq.symm ?_, fun _ j hj J l => ?_⟩
  · simp only [plus, PR.tr, amtM_quiet _ _ h k (ptsP h k) dP x (by simpa using c), amtM_quiet _ _ h k (ptsQ h k) dQ x (by simpa using c)]
    constructor <;> grind
  · have h2 := (mem_hon.1 hj).2
    have kk : j ∈ R.S → 2 ≤ l.length → (∀ m, m < 2944 → key.p.getD m 0 = key'.p.getD m 0 + κ.p m * oP (ptP j)) ∧
        ∀ m, m < 1280 → key.q.getD m 0 = key'.q.getD m 0 + κ.q m * oQ (ptQ j) := fun s z => by
      have := hkey s z; simp only [if_pos s] at this; exact this
    refine PR.send_congr k (fun _ hs => PR.deal_move h k (adm_M _ _ h k dP) (adm_M _ _ h k dQ) _ _ (mem_hon.2 ⟨hs, h2⟩) J)
      (fun hl hs => ?_) (fun _ hs => ?_) fun h4 => ?_ <;> simp only [view_p, view_q, plus, PR.tr, amtM]
    · exact ⟨fun m hm => term_M _ _ h k (ptsP h k) dP _ _ _ PR.dimP (by decide) (mem_hon.2 ⟨hs, h2⟩) (kk hs (by omega)).1 hm,
        fun m hm => term_M _ _ h k (ptsQ h k) dQ _ _ _ PR.dimQ (by decide) (mem_hon.2 ⟨hs, h2⟩) (kk hs (by omega)).2 hm⟩
    · exact ⟨fun m hm => coin_M _ _ h k (ptsP h k) dP _ _ _ PR.dimP (by decide) (mem_hon.2 ⟨hs, h2⟩) hm,
        fun m hm => coin_M _ _ h k (ptsQ h k) dQ _ _ _ PR.dimQ (by decide) (mem_hon.2 ⟨hs, h2⟩) hm⟩
    · rw [(coin_at h k (prInv hi) rfl hl.symm h4).1, (coin_at h k (prInv hi) rfl hl.symm h4).2]
      exact ⟨row_M _ _ h k (ptsP h k) dP _ _ _ PR.dimP (by decide) hj fun s => (kk s (by omega)).1,
        row_M _ _ h k (ptsQ h k) dQ _ _ _ PR.dimQ (by decide) hj fun s => (kk s (by omega)).2⟩
  · have n : j ∉ R.S := fun s => (PR.hon_len h k).2.2.2.2 j s (mem_hon.1 hj).1
    simp only [view_p, view_q, plus, PR.tr, amtM, if_neg n]
    exact ⟨fun m hm => mask_M _ _ h k (ptsP h k) dP _ _ _ PR.dimP (by decide) hj hm,
      fun m hm => mask_M _ _ h k (ptsQ h k) dQ _ _ _ PR.dimQ (by decide) hj hm⟩
omit h k in
theorem LinkZ.comp {G A : Id → Sec} (L : LinkZ R t ω v' G b) (M : LinkZ R t v' v A True)
    (e : ∀ j ∈ R.places, (∀ m, (H j).p m = (G j).p m + (A j).p m) ∧ ∀ m, (H j).q m = (G j).q m + (A j).q m) : LinkZ R t ω v H b :=
  ⟨fun j hj J l key key' p hk => (M.send j hj J l (key'.sec.add (A j)).vec key' p fun _ _ =>
      ⟨fun m hm => by simp only [Sec.vec, Sec.add, Vec.sec, getD_tab, if_pos hm], fun m hm => by
        simp only [Sec.vec, Sec.add, Vec.sec, getD_tab, if_pos hm]⟩).trans (L.send j hj J l key _ p fun s z =>
      ⟨fun m hm => by simp only [Sec.vec, Sec.add, Vec.sec, getD_tab, if_pos hm, (hk s z).1 m hm, (e j (mem_hon.1 hj).1).1]; grind,
       fun m hm => by simp only [Sec.vec, Sec.add, Vec.sec, getD_tab, if_pos hm, (hk s z).2 m hm, (e j (mem_hon.1 hj).1).2]; grind⟩),
   fun c j hj J l => have p := FB.N_places R (mem_hon.1 hj).1
    ⟨fun m hm => by rw [(L.mask c j hj J l).1 m hm, (M.mask trivial j hj J l).1 m hm, (e j p).1]; grind,
     fun m hm => by rw [(L.mask c j hj J l).2 m hm, (M.mask trivial j hj J l).2 m hm, (e j p).2]; grind⟩⟩
theorem link_lift (hi : PE.Inv R ω t) (f : Corruptible R i) (sl : slice R.C i v = slice R.C i ω) (z : i ∈ R.S ∨ b → H i = .zero)
    (L : LinkZ (R.addC i) (release R.C ω t i) ω v H b) : LinkZ R t ω v H b := by
  have fz : ∀ {j}, j ∈ R.hon R.places → j ≠ i → ∀ J, view (R.addC i).C v j (freeze R.C ω i j J) = view R.C v j J ∧
      view (R.addC i).C ω j (freeze R.C ω i j J) = view R.C ω j J := fun hj ne J =>
    ⟨by rw [← freeze_of_slice_eq sl J (mem_hon.1 hj).2]; exact AD.view_freeze _ J (mem_hon.1 hj).2 ne, AD.view_freeze _ J (mem_hon.1 hj).2 ne⟩
  have ws : (R.addC i).send = R.send := wc_send
  refine ⟨fun j hj J l key key' p hk => ?_, fun c j hj J l => ?_⟩ <;> by_cases e : j = i
  · subst e
    have d : ∀ {F : Type} [Field F] (pt : Id → F), Dir R pt (fun _ => 0) fun _ => 0 := fun _ =>
      ⟨IsPoly.zero _, rfl, fun _ _ => rfl, IsPoly.zero _, fun _ _ => rfl⟩
    have M := (link_move (κ := .zero) h k hi (d ptP) (d ptQ) ω).2.send j hj J l
    rw [view_of_slice_eq sl J f.1]
    refine (M key key' p fun s y => ?_).trans (M key key p fun s y => ?_).symm <;> simp only [if_pos s]
    · have := hk s y; rw [z (.inl s)] at this
      exact ⟨fun m hm => by rw [this.1 m hm]; simp only [Sec.zero]; grind, fun m hm => by rw [this.2 m hm]; simp only [Sec.zero]; grind⟩
    · exact ⟨fun m _ => by grind, fun m _ => by grind⟩
  · have := L.send j (mem_hon_addC.2 ⟨hj, e⟩) (freeze R.C ω i j J) l key key' (by simp only [release, upd_other _ _ e]; exact p) hk
    rwa [ws, (fz hj e J).1, (fz hj e J).2] at this
  · subst e
    rw [view_of_slice_eq sl J f.1, z (.inr c)]
    exact ⟨fun m _ => (Semiring.add_zero _).symm, fun m _ => (Semiring.add_zero _).symm⟩
  · have := L.mask c j (mem_hon_addC.2 ⟨hj, e⟩) (freeze R.C ω i j J) l
    have p := FB.hon_mono (FB.N_places R) hj
    rw [(fz p e J).1, (fz p e J).2] at this
    exact this
omit h k in
theorem corruptionH_self (hc : R.C i = false) : corruptionH H R i i = .zero := by
  have a : ∀ {p : Nat} [FermatPrime p] (_ : 256 < p), ell (placePt : Id → Zp p) (side R i) (placePt i) ≠ 0 ∧
      ell (placePt : Id → Zp p) (side (R.addC i) i) (placePt i) = 0 := fun hp => by
    unfold side; split
    · exact ⟨ell_open hp hc ‹_›, ell_addC_old _ ‹_›⟩
    · refine ⟨lprod_ne_zero fun c m => ?_, ell_addC_new _ (by omega)⟩
      have m := mem_cNew_iff.1 m
      have ne : i ≠ c := fun e => by rw [e, m.2] at hc; cases hc
      have a := fun e => ne ((placePt_distinct hp (S := [i, c]) (by simp [ne]) (.inr (by simp [m.1]; omega))).inj i (by simp) c (by simp) e)
      have b := placePt_ne hp c
      grind
  have a1 := a big_P; have a2 := a big_q
  refine secx (fun n => ?_) fun n => ?_ <;> simp only [corruptionH, Sec.sub, Sec.at, overR, Sec.zero, a1.2, a2.2] <;> grind
/-- One corruption, backwards. -/
theorem back_Z (hi : PE.Inv R ω t) (f : Corruptible R i) (sl : slice R.C i v' = slice R.C i ω)
    (L : LinkZ (R.addC i) (release R.C ω t i) ω v' (corruptionH H R i) b) :
    ∃ v, plus (amtF R t i (overR (H i) R i)) v = v' ∧ Agree R.C v' v ∧ LinkZ R t ω v H b := by
  have M := link_move (κ := overR (H i) R i) h k hi (dir h f.2 k (ptsP h k).ne) (dir h f.2 k (ptsQ h k).ne)
    (minus (amtF R t i (overR (H i) R i)) v')
  rw [← amtF, plus_minus] at M
  refine ⟨_, plus_minus _ _, M.1, (link_lift h k hi f sl (fun _ => corruptionH_self f.1) L).comp M.2 fun j hj => ?_⟩
  by_cases s : j ∈ R.S
  · simp only [if_pos s, corruptionH, Sec.sub, Sec.at, side, if_pos (h.S_old j s), mOld]
    exact ⟨fun _ => by grind, fun _ => by grind⟩
  · have := (h.N_ok k).2.2.1 j ((List.mem_append.1 hj).resolve_left s)
    simp only [if_neg s, corruptionH, Sec.sub, Sec.at, side, if_neg (show ¬ j.val < 128 by omega), mNew]
    exact ⟨fun _ => by grind, fun _ => by grind⟩

end E2E.AD
