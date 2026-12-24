import Model.TR.RpDefs
import Model.TR.Frame
import Model.TR.Box
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {x y : SB K} {z z' : RW K} {σ : Sh K} {s s' : RWorld K} {h : Nat} {P Q : RProc K}

theorem rpRo (H : RInv c s x σ z) {q : Call K} (hq : apart q = true) :
    Tri c No (getBig (.ro q)) (loc c.cd c.nk c.cm σ (getBig (.ro q))) x z fun a y b v =>
      b = a ∧ RInv c s y σ v ∧ Grow x y ∧ look y.1.ro q = some a := by
  have p : Plain (.ro q) ∧ Dry (.ro q) ∧ Post c (getBig (.ro q)) x fun a y => look y.1.ro q = some a := by
    cases q with
    | pub q => exact ⟨rfl, trivial, Post.roPub q⟩
    | key v u => cases u <;> first | exact ⟨rfl, rfl, Post.roKey v rfl⟩ | cases hq
  exact ((Tri.dry (AllQ.getBig p.1) (AllQ.getBig p.2.1) H.inv.same H.inv.sound).post p.2.2).mono
    (fun _ _ _ _ ⟨⟨e, B, _, n⟩, l⟩ => ⟨e, H.both B (.of_eq n _), B.grow, l⟩) fun _ _ d => d
theorem rpSum (H : RInv c s x σ z) (sk : Nat) (b : Bytes) :
    Tri c No (getBit (.sum sk b)) (loc c.cd c.nk c.cm σ (getBit (.sum sk b))) x z fun a y a' v =>
      a' = a ∧ RInv c s y σ v ∧ Grow x y ∧ (a = true → (y.1.bytes (y.1.name sk)).isSome) :=
  ((Tri.dry (AllQ.getBit (q := .sum sk b) trivial) (AllQ.getBit (q := .sum sk b) trivial) H.inv.same H.inv.sound).post (Post.sum sk b)).mono
    (fun _ _ _ _ ⟨⟨e, B, _, n⟩, l⟩ => ⟨e, H.both B (.of_eq n _), B.grow, fun t => by rw [l.1, l.2.1 t]; rfl⟩) fun _ _ d => d
theorem rpChecks0 (H : RInv c s x σ z) {th : Y} {nm : Tn} {snd : List Id} {e : Id → Vec} {tags : Id → Bytes}
    (h2 : ∀ j ∈ snd, j ≠ P.i → (look x.1.priv (x.1.name (P.pk j), .echo nm j P.i th (e j))).isSome →
      (x.1.name (P.pk j), .echo nm j P.i th (e j)) ∈ σ.shown) :
    Tri c No (checks P.pk P.i th nm snd e tags) (loc c.cd c.nk c.cm σ (checks P.pk P.i th nm snd e tags)) x z fun ok y ok' v =>
      ok' = ok ∧ RInv c s y σ v ∧ Grow x y ∧ (∀ j, ok j = true → j ∈ snd ∧ j ≠ P.i) ∧
      ∀ j, ok j = true → isVal (y.1.name (P.pk j)) = false → (look y.1.priv (y.1.name (P.pk j), .echo nm j P.i th (e j))).isSome := by
  refine (Tri.checks H.inv.same H.inv.sound H.inv.shown h2).mono ?_ fun _ _ d => d
  rintro ok y _ v ⟨rfl, B, _, p, n, a, b⟩
  refine ⟨rfl, H.both B (.of_eq p _), B.grow, a, fun j hj => ?_⟩
  have : y.1.name (P.pk j) = x.1.name (P.pk j) := by unfold ISt.name; rw [n]
  rw [this, p]; exact b j hj
theorem rpNewOm (H : RInv c s x σ z) {u : Msg} {ρ : Rec K} (co : Core c s x P u ρ) (th : Y) (r : Nat) (wd : Word) :
    Tri c No (newOm P ρ.rid th r wd) (loc c.cd c.nk c.cm σ (newSeed (eraseP P) th r)) x z fun ω y sd v =>
      RInv c s y σ v ∧ Grow x y ∧ Drawn y.1 P ρ.rid th r wd sd ω := by
  have sy := H.inv.toInv0.says co
  obtain ⟨_, _, _, _, _, _, e, _⟩ := sy.static.draw
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
  refine (Tri.newOm H.inv.same H.inv.sound sy.static.sv_lt (by rw [e]; rfl) fun d hd => ?_).mono
    (fun _ _ _ _ ⟨B, _, dr, N⟩ => ⟨H.both B (N.mono fun k a => ⟨fun _ _ _ _ e => (by have := a.1; rw [e] at this; cases this), a.2,
      fun _ _ e => (by have := a.1; rw [e] at this; cases this)⟩), B.grow, dr⟩) fun _ _ d => d
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hd
  rw [(sd.2 n d hn).2]; rfl
def SameProc (Q Q' : RProc K) : Prop :=
  Q'.p = Q.p ∧ Q'.hd = Q.hd ∧ Q'.name = Q.name ∧ Q'.i = Q.i ∧ Q'.nonce = Q.nonce ∧ Q'.cts = Q.cts ∧ Q'.sv = Q.sv ∧ Q'.share = Q.share ∧
    Q'.old = Q.old ∧ Q'.pk = Q.pk ∧ Q'.rid = Q.rid
theorem rpSame (Q : RProc K) : SameProc Q Q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rpDead (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (e : SameProc P Q) (hd : Q.dead = true ∨ (Q.rid ≠ none ∧ Q.t.dead Q.i = true))
    (hc : Q.t.dead Q.i = true → Q.cs = none) : RInv c (s.put h Q) x { σ with w := σ.w.put h (eraseP Q) } z := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e
  refine H.put hP ⟨(H.procs P (List.mem_of_getElem? hP)).static.congr ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ fun _ _ => by rw [e10],
    fun a b => ?_, fun _ _ b d => ?_, hc⟩ ⟨e5, e7⟩ (by rw [e11]; exact id)
  · exact hd.elim (fun q => by rw [q] at b; cases b) fun q => absurd a q.1
  · exact hd.elim (fun q => by rw [q] at b; cases b) fun q => by rw [q.2] at d; cases d

structure Counts (c : Cx) (s s₁ : RWorld K) (hd : Head) (rid : Y) : Prop where
  rest : s₁ = { s with kgs := s₁.kgs, bats := s₁.bats, blocks := s₁.blocks }
  kgs : (∀ r ∈ s.kgs, r ∈ s₁.kgs) ∧ s₁.kgs.Nodup ∧ s₁.kgs.length ≤ c.cap.kg
  bats : (s₁.bats = s.bats ∧ s₁.blocks = s.blocks) ∨
    (s₁.bats = rid :: s.bats ∧ rid ∉ s.bats ∧ s₁.blocks = s.blocks + hd.K / 4 ∧ s₁.blocks ≤ c.cap.blk)
theorem rpCounts (H : RInv c s x σ z) (hd : Head) (rid : Y) : Counts c s s hd rid :=
  ⟨rfl, ⟨fun _ a => a, H.inv.kgs.2.1, H.inv.kgs.2.2.1⟩, .inl ⟨rfl, rfl⟩⟩
theorem Counts.ext {s₁ hd rid} (C : Counts c s s₁ hd rid) : Ext s s₁ := by
  refine ⟨?_, ?_, ?_, C.kgs.1, fun r a => ?_, ?_, ?_⟩
  iterate 2 rw [C.rest]; intros; assumption
  · rw [C.rest]; exact List.prefix_rfl
  · rcases C.bats with b | b <;> simp [b.1, a]
  iterate 2 rw [C.rest]; intros; assumption
theorem AtRest.says' {cur u ρ} (R : AtRest c s x σ P u ρ) (I : Inv0 c cur s x σ z) : Says c s x P u ρ := I.says R.core
theorem rpEmit {s₁ : RWorld K} {P' : RProc K} {u₀ u ph : Msg} {ρ₀ ρ : Rec K} (hE : StEmit K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u₀ ρ₀) (C : Counts c s s₁ P.hd ρ.rid) (e : SameProc P P') (e' : P'.rk = P.rk ∧ P'.seeds = P.seeds)
    (hρ : ρ.P = eraseP P') (hr2 : 2 ≤ P'.round ∨ ρ.x ≠ none) (r : Nat) (hr : (P'.round = 2 → r = 0) ∧ (r = 0 → ∀ e ∈ ρ.tl, tval (P'.at c.U).f e.1 u.ent e.2 = .nil))
    (co : ∀ y, Grow x y → Core c s₁ y { P' with sk := 0, round := P'.round + 1 } u { ρ with P := eraseP { P' with sk := 0, round := P'.round + 1 } })
    (shape : ∀ t : List (Id × Bytes), t.map (·.2.length) = (ρ.tl.map fun x => (x.2, List.replicate 32 0)).map (·.2.length) →
      Inner.shape ({ u with seeds := [] }, t) = Inner.shape (holder ph ρ.tl)) :
    Tri c (Lost c.U) ((mkTags P'.pk P'.i P'.th (ρ.tl.map fun e => (e.1, e.2, tval (P'.at c.U).f e.1 u.ent e.2))).bind fun tg =>
        emit c.U s₁ h P' ρ.rid ({ u with seeds := [] }, tg) (hsOf c P' u))
      (.get fun b => sEmit c.cd c.U c.cap c.nk c.cm { σ with w := erase s₁, shown := early b ρ.P P'.th r ρ.tl ++ σ.shown } h ρ ph
        (hsOf c P' u)) x z (Rel c) := by
  refine Tri.bindL ((Tri.mkTags (D := No) H.inv.same H.inv.sound).mono (fun _ _ _ _ q => q) fun _ _ d => d) ?_
  rintro tg y v ⟨B, _, _, _, t, N⟩
  refine Tri.get ?_
  have pr : s₁.procs = s.procs := by rw [C.rest]
  have hP₁ : s₁.procs[h]? = some P := pr ▸ hP
  have lt := (List.getElem?_eq_some_iff.1 hP₁).1
  have E₁ : Ext s₁ (after s₁ h P' ρ.rid 0) :=
    ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  have E := C.ext.trans E₁
  have dk : (after s₁ h P' ρ.rid 0).disk = s.disk := by show s₁.disk = _; rw [C.rest]
  have cy := (co y B.grow).grow E₁ (.refl y)
  have sy := (H.inv.toInv0.base.grow B.grow B.sound dk).says cy
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e
  have s0 := R.says' H.inv.toInv0
  have er : ρ.rid = ρ₀.rid := Option.some.inj (sy.rid.1.symm.trans (e11.trans s0.rid.1))
  have r2 : 2 ≤ P'.round := by
    have a := sy.round; have b := cy.shape
    rcases b with b | b | b
    · rcases hr2 with q | q
      · exact q
      · exact absurd b.2.1 q
    · have := b.1; dsimp only at this; omega
    · have := b.1; dsimp only at this
      have := (last_mid (c.U.par P'.hd)).1
      omega
  have S : Sent c (after s₁ h P' ρ.rid 0) y { P' with sk := 0, round := P'.round + 1 } ({ u with seeds := [] }, tg) (hsOf c P' u)
      { ρ with P := eraseP { P' with sk := 0, round := P'.round + 1 } } :=
    ⟨⟨u, cy, rfl, rfl⟩, by show 3 ≤ P'.round + 1; omega, t, List.mem_cons_self⟩
  have an : Anc σ P' := let ⟨Q, a, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := R.anc
    ⟨Q, a, b1.trans e1.symm, b2.trans e2.symm, b3.trans e3.symm, b4.trans e4.symm, b5.trans e11.symm, b6.trans e7.symm,
      b7.trans e10.symm, b8.trans e'.1.symm, b9.trans e'.2.symm⟩
  have nm : v.x.1.name = y.1.name := funext B.same.name
  have ea : ∀ k, k ∈ early v.x.1 ρ.P P'.th r ρ.tl ↔ r = 0 ∧ ∃ e ∈ ρ.tl, k = (y.1.name (P'.pk e.2), .echo e.1 P'.i e.2 P'.th .nil) := fun k => by
    unfold early; rw [nm, hρ]; split
    · rename_i q; simp only [List.mem_map, q, true_and]; exact ⟨fun ⟨a, b, d⟩ => ⟨a, b, d.symm⟩, fun ⟨a, b, d⟩ => ⟨a, b, d.symm⟩⟩
    · rename_i q; simp [q]
  have mv : Moves c σ s (after s₁ h P' ρ.rid 0) y := by
    have m0 := moves_put H.inv.toInv0 B.grow (P' := { P' with sk := 0, round := P'.round + 1 }) hP
      ((s0.static.grow (.refl s) B.grow).congr ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ fun _ _ => by show P'.pk _ = _; rw [e10]) ⟨e5, e7⟩
      (by show _ → P'.rid.isSome = true; rw [e11]; exact id)
    have pe : (after s₁ h P' ρ.rid 0).procs = (s.put h { P' with sk := 0, round := P'.round + 1 }).procs := by
      show s₁.procs.set _ _ = _; rw [pr]; rfl
    refine ⟨E, dk, by show s₁.rids = _; rw [C.rest], by show s₁.marks = _; rw [C.rest], fun a q => .inl (by
      have : s₁.appr = s.appr := by rw [C.rest]
      exact this ▸ q), .inr C.kgs.2, C.bats.imp id fun b => ?_, fun Q q => ?_, pe ▸ m0.keep, pe ▸ m0.cnt, fun hd p k a => ?_⟩
    · obtain ⟨Q, q1, _, q2, _⟩ := H.inv.toInv0.two_of R.core R.anc
      exact ⟨ρ.rid, Q, er ▸ q1, b.1, b.2.1, by rw [q2]; exact b.2.2.1, b.2.2.2⟩
    · rcases List.mem_or_eq_of_mem_set (show Q ∈ s₁.procs.set _ _ from q) with a | rfl
      · exact (H.inv.stat Q (pr ▸ a)).grow E B.grow
      · exact sy.static
    · rcases List.mem_cons.1 a with a | a
      · cases a
      · rw [C.rest] at a; exact a
  have rw₁ : (erase s₁).rids = s.rids := by show s₁.rids = _; rw [C.rest]
  have I : Inv c (some { P' with sk := 0, round := P'.round + 1 }) (after s₁ h P' ρ.rid 0) y
      { σ with w := erase s₁, shown := early v.x.1 ρ.P P'.th r ρ.tl ++ σ.shown } v := by
    refine H.inv.frame B mv (.inl rfl) (erase s₁) rw₁ _ (fun k hk => ?_) (N.mono ?_)
    · obtain ⟨r0, e, he, rfl⟩ := (ea k).1 hk
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
      obtain ⟨w, a, _⟩ := t.2 (ρ.tl[n], tg[n]'(t.1 ▸ hn)) (List.mem_iff_getElem.2 ⟨n, by simp [t.1, hn], by simp⟩)
      rw [hr.2 r0 _ he] at a; dsimp only at a ⊢; rw [a]; rfl
    · rintro _ ⟨e, he, rfl⟩
      refine ⟨fun _ _ _ q => (by cases q), fun _ _ _ q => (by cases q), fun nm i j th w q => .inl ?_, fun _ _ _ q => (by cases q),
        fun _ _ _ q => (by cases q)⟩
      cases q
      refine ⟨_, _, _, _, .inr ⟨rfl, S, an⟩, rfl, rfl, he, rfl, rfl, fun q => List.mem_append_left _ ((ea _).2 ?_)⟩
      have r0 := hr.1 (by have : P'.round + 1 = 3 := q; omega)
      exact ⟨r0, e, he, by rw [hr.2 r0 e he]⟩
  exact hE c s₁ y _ v h P' _ _ ρ ph 0 lt (pr ▸ H.len) I S an hρ rfl (shape tg t.holder) fun h' Q _ a =>
    (H.procs Q (List.mem_of_getElem? (pr ▸ a))).frame H.inv.toInv0 B C.ext (erase s₁) (rw₁ ▸ List.prefix_rfl) _

end E2E.TR
