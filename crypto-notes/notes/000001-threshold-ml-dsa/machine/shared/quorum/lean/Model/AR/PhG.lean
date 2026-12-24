import Model.AR.PhE
import Model.AR.Frame
import Model.AR.Box
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z : RW K} {h : Nat} {P P₂ : RProc K} {W : World}

theorem ph_erase (s : RWorld K) (h : Nat) (P : RProc K) (lg : List REv) :
    erase { s.put h P with log := lg } = { (erase s).put h (eraseP P) with log := lg } := by
  simp [erase, RWorld.put, List.map_set]
theorem ph_cnt {α : Type} (p : α → Bool) {l : List α} {h : Nat} {a b : α} (e : l[h]? = some a) (hp : p b = p a) :
    (l.set h b).countP p = l.countP p := by
  induction l generalizing h with
  | nil => cases e
  | cons u l ih =>
    cases h with
    | zero => cases e; simp only [List.set_cons_zero, List.countP_cons, hp]
    | succ n => simp only [List.set_cons_succ, List.countP_cons, ih e]
theorem RInv.real (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (n : Near P P₂) (hd : P.dead = true → P₂.dead = true)
    (h0 : (P.cs.getD []).length ≠ (c.U.par P.hd).k + 9 ∨ P.hd.kind ≠ .batch → P₂.unused = P.unused ∧ P₂.phases = P.phases ∧ P₂.psk = P.psk) (lg : List REv)
    (l1 : ∀ e ∈ s.log, e ∈ lg) (l2 : ∀ e ∈ lg, e ∈ s.log ∨ (∀ hd r i t th, e ≠ .tagged hd r i t th) ∧ ∀ hd p k, e ≠ .wrote hd p k)
    (e : σ' = { σ with w := { σ.w.put h (eraseP P₂) with log := lg } })
    (h1 : P₂.dead = false → ((∀ a ∈ P₂.unused, a ∈ P.unused ∨ ∀ rid, P.rid = some rid → Back σ rid a) ∧
      (PskOk c x P → PskOk c x P₂)) ∧ ∀ φ ∈ P₂.phases, φ ∈ P.phases ∨
      ∀ rid k, P.rid = some rid → P.hd.kh = some k → PhReal c s x σ P rid k (csOf P) φ) :
    RInv c { s.put h P₂ with log := lg } x σ' z := by
  have lt := (List.getElem?_eq_some_iff.1 hP).1
  have mem : ∀ Q' ∈ s.procs.set h P₂, Q' = P₂ ∨ Q' ∈ s.procs := fun Q' e => (List.mem_or_eq_of_mem_set e).symm
  have T : PStep s { s.put h P₂ with log := lg } σ σ' z.w.1 z.w.1 := by
    refine ⟨rfl, fun Q hQ => ?_, fun Q' hQ => ?_, ph_cnt _ hP (by rw [n]), l1, l2, by rw [e], by rw [e]; rfl,
      by rw [e]; exact fun _ a => a, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
      by_cases ej : h = j
      · subst ej
        have : s.procs[h] = P := (List.getElem?_eq_some_iff.1 hP).2
        exact ⟨P₂, List.mem_set lt _, this ▸ n⟩
      · exact ⟨_, List.mem_of_getElem? ((List.getElem?_set_ne ej).trans (List.getElem?_eq_getElem hj)), rfl⟩
    · exact (mem Q' hQ).elim (fun e => ⟨P, List.mem_of_getElem? hP, e ▸ n⟩) fun e => ⟨Q', e, rfl⟩
  have B := H.inv.toInv0.ground
  refine ⟨H.inv.pstep T ((T.mono (x := x)).heard B H.inv.said (by rw [e]) rfl),
    by rw [e, ph_erase, H.shadow], fun Q' hQ nf => ?_, by show (s.procs.set h P₂).length ≤ _; rw [List.length_set]; exact H.len⟩
  rcases mem Q' hQ with rfl | a
  · exact T.pinv B (H.procs P (List.mem_of_getElem? hP) (by rw [n] at nf; exact nf)) n hd h0 fun d =>
      ⟨⟨fun a q => ((h1 d).1.1 a q).imp_right fun g r u => (T.mono (x := x)).back (g r u), (h1 d).1.2⟩, (h1 d).2⟩
  · exact T.mono.pinv B (H.procs Q' a nf)
theorem RInv.ideal (H : RInv c s x σ z) (T : PStep s s σ σ' z.w.1 W) (ew : σ'.w = σ.w) (I' : Inv c none s x σ' (z.pw W)) :
    RInv c s x σ' (z.pw W) :=
  ⟨I', ew.trans H.shadow, fun Q a b => T.mono.pinv H.inv.toInv0.ground (H.procs Q a b), H.len⟩
theorem RInv.phBox (H : RInv c s x σ z) {y : SB K} {z' : RW K} (B : Both x z y z') (l : List (GK K))
    (hl : ∀ k ∈ l, (valAt y.1 k.1 k.2).isSome) (hp : NewP x y (Allowed c none s y { σ with shown := l ++ σ.shown } z')) :
    RInv c s y { σ with shown := l ++ σ.shown } z' :=
  ⟨H.inv.frame B (.refl H.inv.toInv0 B.grow) (.inl rfl) σ.w H.inv.rids l hl hp, H.shadow,
    fun Q a b => (H.procs Q a b).frame H.inv.toInv0 B (.refl s) σ.w (H.inv.rids ▸ List.prefix_rfl) l, H.len⟩
theorem rinv_loc {α γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K α} {k : α → BP K γ} {k' : α → M K δ}
    {R : α → SB K → Prop} (H : RInv c s x σ z) (hT : AllQ (fun q => (∃ b, q = .hash b) ∨ ∃ u, q = .ro (.pub u)) T) (hP : Post c T x R)
    (hk : ∀ a y z', RInv c s y σ z' → R a y → Grow x y → z'.w.1 = z.w.1 → Tri c F (k a) (k' a) y z' S) :
    Tri c F (T.bind k) ((loc c.cd c.nk c.cm σ T).bind k') x z S := by
  have h1 : AllQ Plain T := hT.mono fun q e => by rcases e with ⟨b, rfl⟩ | ⟨u, rfl⟩ <;> first | trivial | rfl
  have h2 : AllQ Dry T := hT.mono fun q e => by rcases e with ⟨b, rfl⟩ | ⟨u, rfl⟩ <;> first | trivial | rfl
  refine Tri.bind (((Tri.dry (D := No) h1 h2 H.inv.same H.inv.sound).post hP).mono (fun _ _ _ _ a => a) nofun)
    fun a y b z' ⟨⟨e, B, _, p⟩, r⟩ => e ▸ hk a y z' (H.both B (NewP.of_eq p _)) r B.grow (by rw [B.w])

structure Here (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (rid : Y) (cs : List Common) (k : Key)
    (Q : RProc K) (m : Inner) (ρ : Rec K) (P' : Proc) (cm : Common) : Prop where
  partySlot : PPartySlot c s x σ z Q m ρ P' cm k
  hrid : ρ.rid = rid
  eqs : Q.i = P.i ∧ Q.hd = P.hd ∧ Q.p = P.p ∧ Q.name = P.name ∧ Q.out = P.out ∧ Q.share = P.share
  hcs : cs = csOf Q ++ [cm]
  pk : ∀ j ∈ (c.U.par P.hd).S, j ≠ P.i → x.1.name (Q.pk j) = x.1.name (P.pk j) ∧
    (isVal (x.1.name (P.pk j)) = true → (c.U.par P.hd).C j = true) ∧ ((c.U.par P.hd).C j = false → Cold x (x.1.name (P.pk j)))
  st : P'.st = P.st
  wh : P'.wh = P.wh ∧ P.wh = whOf c P.hd cm
  unused : ∀ a ∈ P.unused, Had c σ P.hd (csOf Q) rid a
  psk : PskOk c x P
  phases : ∀ φ ∈ P.phases, PhReal c s x σ P rid k cs φ
  rdy : ∃ P₀ m₀ hs ρ₀, Sent c s x P₀ m₀ hs ρ₀ ∧ Sealed c.U x P₀ ∧ ρ₀.rid = rid ∧ Ready c s x σ P₀ P rid ∧ csOf P₀ = csOf Q
theorem ready_partySlot (I : Inv c none s x σ z) {P₀ m₀ hs ρ₀ rid k} (a1 : Sent c s x P₀ m₀ hs ρ₀) (a2 : Sealed c.U x P₀) (a3 : ρ₀.rid = rid)
    (R : Ready c s x σ P₀ P rid) (hk : P₀.hd.kh = some k) : ∃ Q m ρ P' cm, PPartySlot c s x σ z Q m ρ P' cm k ∧ ρ.rid = rid ∧
      Twin c.U x.1 P₀ Q ∧ P.cs = some (csOf Q ++ [cm]) ∧ P.st = P'.st ∧ P'.wh = P.wh ∧ P.wh = whOf c P.hd cm := by
  obtain ⟨b1, b2, b3, b4, cm, b5, -, b7⟩ := R
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 b4
  obtain ⟨_, co⟩ := a1.core'
  have sy := I.toInv0.says co
  obtain ⟨j, j1, j2, j3⟩ := ph_mate sy.static.ok P₀.i
  have pj : j ∈ peers c.U P₀.hd P₀.i P₀.round := by
    unfold peers listed
    rw [if_neg (fun q => by rw [b1] at q; cases q.1), if_pos ⟨b1, by omega⟩]
    exact List.mem_filter.2 ⟨j1, by simpa using j2⟩
  obtain ⟨Q, hs', ρ, r⟩ := (I.true_msg _ _ e).resolve_right (SealedAt.not_gone a2 pj (sy.cold j (S_others j1 j2) j3))
  obtain ⟨_, _, u, _⟩ := SealedAt.isVk r.sealed; obtain ⟨_, _, v, _⟩ := SealedAt.isVk a2
  have q := r.name; rw [u, v] at q; injection q with q1 q2
  obtain ⟨tw, -, er, -⟩ := I.toInv0.base.twin a1 r.sent q2.symm q1.symm
  have o : Open c s x σ Q m ρ := by unfold Open; rw [r.name]; exact ⟨⟨hs', r⟩, e⟩
  have et := tw.rest
  have eh : Q.hd = P₀.hd := by rw [et]
  have ec : csOf Q = csOf P₀ := by rw [et]; rfl
  obtain ⟨P', cm', St⟩ := partySlot_of (k := k) I o (eh ▸ b1) (by rw [et]; exact b2) (eh ▸ hk) (by rw [← er, a3, q2]; exact b3)
  cases last_unique I.toInv0 St.ok St.last (by rw [← er, a3, eh]; exact b5)
  exact ⟨Q, m, ρ, P', _, St, er ▸ a3, tw, by rw [b7, ec], by rw [b7, St.st.1, eh], by rw [b7, St.st.2, eh], by rw [b7]⟩
theorem here_of (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (nf : ¬ Corrupted c.U P.p) (hd : P.dead = false) {rid cs k} (hr : P.rid = some rid)
    (hc : P.cs = some cs) (hk : P.hd.kh = some k) (ry : (P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9) ∨ P.phases ≠ []) :
    ∃ Q m ρ P' cm, Here c s x σ z P rid cs k Q m ρ P' cm := by
  have pi := H.procs P (List.mem_of_getElem? hP) nf
  have B := H.inv.toInv0.base
  have td : P.t.dead P.i = false := by
    cases e : P.t.dead P.i with | false => rfl | true => rw [pi.dead_t e] at hc; cases hc
  obtain ⟨P₀, u, ρ₀, a1, a3, -, a4, a5⟩ := pi.live rid hr hd td
  rcases a5 with rfl | ⟨R, b7, b8⟩
  · rcases ry with ry | ry
    · have := ph_len B a1 ry.1; rw [hc] at this; simp only [Option.getD_some] at this; omega
    · exact absurd (B.says a1).fresh.2.2.2.2 ry
  obtain ⟨m₀, hs, d1, d2, -⟩ := a4.resolve_left (by have := R.2.1; omega)
  have ⟨_, _, _, _, _, _, _, eP⟩ := R
  have eh : P.hd = P₀.hd := by rw [eP]
  obtain ⟨Q, m, ρ, P', cm, St, er, tw, e1, e2⟩ := ready_partySlot (k := k) H.inv d1 d2 a3 R (eh ▸ hk)
  have e := tw.rest
  have ec : csOf P₀ = csOf Q := by rw [e]; rfl
  cases hc.symm.trans e1
  refine ⟨Q, m, ρ, P', cm, St, er, ⟨by rw [e, eP], by rw [e, eP], by rw [e, eP], by rw [e, eP], by rw [e, eP], by rw [e, eP]⟩, rfl,
    fun j hj ne => ?_, e2.1.symm, e2.2, ec ▸ b7.1, b7.2, fun φ hφ => by have := b8 k hk φ hφ; rwa [show csOf P = _ by simp only [csOf, hc]; rfl] at this,
    P₀, m₀, hs, ρ₀, d1, d2, a3, R, ec⟩
  have oj : j ∈ others c.U P₀ := S_others (eh ▸ hj) (by rw [eP] at ne; exact ne)
  have ek : P.pk = P₀.pk := by rw [eP]
  rw [ek, eh]; exact ⟨(tw.pk j oj).symm, ((B.says a1).pk j oj).2.1, (B.says a1).cold j oj⟩

end E2E.AR
