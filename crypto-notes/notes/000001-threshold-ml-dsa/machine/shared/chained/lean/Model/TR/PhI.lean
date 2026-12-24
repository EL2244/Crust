import Model.TR.PsC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid : Y} {cs : List Common} {k : Key} {cm : Common}

theorem pi_wrap (e1 : Q.pk = P.pk) (e2 : Q.i = P.i) : wrap Q = wrap P := by
  funext y w G m hs; unfold wrap; rw [e1, e2]
theorem begin_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hd : P.dead = false) (hr : P.rid = some rid) (hc : P.cs = some cs)
    (hk : P.hd.kh = some k) {nm : Y} (hn : P.name = some nm) (J : List Nat) (M : Bytes) :
    Tri c (Lost c.U) (rbegin c.U c.E s h P rid cs k nm J M) (sBegin c.cd c.U c.cap c.nk c.cm σ h (eraseP P) rid cs k nm J M) x z (Rel c) := by
  unfold rbegin sBegin
  refine radm_tri H fun o y z₁ H₁ fit => ?_
  by_cases ok : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9 ∧ o = true ∧ E2E.Shape J ∧ ∀ t ∈ J, t ∈ P.unused
  case neg =>
    rw [if_pos ok, if_pos (show ¬ ((eraseP P).hd.kind = .batch ∧ cs.length = (c.U.par (eraseP P).hd).k + 9 ∧ _ ∧ _ ∧ ∀ t ∈ J, t ∈ (eraseP P).unused) from ok)]
    exact Tri.ret ⟨rfl, H₁⟩
  rw [if_neg (not_not_intro ok),
    if_neg (not_not_intro (show (eraseP P).hd.kind = .batch ∧ cs.length = (c.U.par (eraseP P).hd).k + 9 ∧ _ ∧ _ ∧ ∀ t ∈ J, t ∈ (eraseP P).unused from ok))]
  refine rinv_loc H₁ (AllQ.liftB (fun _ => .inl ⟨_, rfl⟩) _) (Post.mu _ _) fun μ y₁ z₁' H₁' mu _ _ => ?_
  refine rinv_loc H₁' (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th y₂' z₂' H₂' hth g _ => ?_
  refine rinv_loc H₂' (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th' y₂ z₂ H₂ hth' g' _ => ?_
  have hth := hth.grow g'
  have mu := (mu.grow g).grow g'
  obtain ⟨Q, m, ρ, P', cm, He⟩ := here_of H₂ hP hd hr hc hk (.inl ⟨ok.1, ok.2.1⟩)
  obtain ⟨P₀, m₀, hs, ρ₀, a1, a2, a3, a4, a5⟩ := He.rdy
  have ⟨_, _, _, _, _, _, _, eP⟩ := a4
  have e1 : P₀.i = P.i ∧ P₀.name = P.name ∧ P₀.p = P.p ∧ P₀.hd = P.hd ∧ P₀.pk = P.pk ∧ P₀.out = P.out ∧ P₀.share = P.share := by
    rw [eP]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have nb : ∀ {p : Prop}, (P.cs.getD []).length ≠ (c.U.par P.hd).k + 9 ∨ P.hd.kind ≠ .batch → p := fun e => by
    rw [hc] at e; exact e.elim (fun e => absurd ok.2.1 e) fun e => absurd ok.1 e
  let P₁ : RProc K := { P with unused := P.unused.filter (· ∉ J) }
  let lg : List REv := .begun P.hd rid P.i P.th J M :: (if M.head? = some 255 then [.approved P.p ⟨nm, M, some P.hd.W⟩] else []) ++
    J.map (fun a => .started rid P.i a th) ++ s.log
  let σ₁ : Sh K := { σ with w := { σ.w.put h (eraseP P₁) with log := lg }, beg := ((rid, P.th, J, M), P.i) :: σ.beg }
  have hb : ((rid, P.th, J, M), P.i) ∈ σ₁.beg := List.mem_cons_self
  have rd : ∀ {W}, PStep s { s.put h P₁ with log := lg } σ σ₁ z₂.w.1 W → Sent c { s.put h P₁ with log := lg } y₂ P₀ m₀ hs ρ₀ ∧
      Ready c { s.put h P₁ with log := lg } y₂ σ₁ P₀ P rid := fun T => ⟨T.sent_eq ▸ a1, T.mono.ready H₂.inv.toInv0.ground a4 a2.lt⟩
  have H₃ : RInv c { s.put h P₁ with log := lg } y₂ σ₁ z₂ := by
    refine H₂.real (P₂ := P₁) hP rfl (fun e => e) nb lg _ (fun e he => by simp [lg, he])
      (fun e he => ?_) (fun a e => List.mem_cons_of_mem _ e) rfl (fun κ i e => ?_)
      fun _ => ⟨⟨fun a e => .inl (List.mem_filter.1 e).1,
        fun q => ⟨q.1, fun t φ e => let ⟨a, b, d⟩ := q.2 t φ e; ⟨a, b, d.1, d.2, d.3⟩⟩⟩, fun φ e => .inl e⟩
    · simp only [lg, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | (he | ⟨a, -, rfl⟩) | he
      · exact .inr ⟨nofun, nofun⟩
      · split at he
        · cases List.mem_singleton.1 he; exact .inr ⟨nofun, nofun⟩
        · cases he
      · exact .inr ⟨nofun, nofun⟩
      · exact .inl he
    · refine (List.mem_cons.1 e).symm.imp id fun e T => ?_
      cases e
      refine ⟨P₀, P, m₀, hs, ρ₀, nm, th, (rd T).1, a2, a3, (rd T).2, e1.1, rfl, e1.2.1.trans hn,
        e1.2.2.1 ▸ T.mono.fits (x := y₂) (fit ok.2.2.1), hth, ok.2.2.2.1,
        fun a e => by rw [e1.2.2.2.1, a5]; exact He.unused a (ok.2.2.2.2 a e), by rw [e1.2.2.2.1]; exact List.mem_cons_self, fun a e => ?_⟩
      simp only [lg, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inl (.inr ⟨a, e, rfl⟩))
  have hP₁ : ({ s.put h P₁ with log := lg } : RWorld K).procs[h]? = some P₁ :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1
  obtain ⟨_, _, _, _, _, He₁⟩ := here_of H₃ hP₁ hd hr hc hk (.inl ⟨ok.1, ok.2.1⟩)
  obtain ⟨P₂, m₂, hs₂, ρ₂, b1, b2, b3, b4, -⟩ := He₁.rdy
  have ⟨_, _, _, _, _, _, _, eP₂⟩ := b4
  have e2 : P₂.i = P.i ∧ P₂.name = P.name ∧ P₂.hd = P.hd ∧ P₂.pk = P.pk ∧ P₂.out = P.out ∧ P₂.share = P.share := by
    have : P₂.i = P₁.i ∧ P₂.name = P₁.name ∧ P₂.hd = P₁.hd ∧ P₂.pk = P₁.pk ∧ P₂.out = P₁.out ∧ P₂.share = P₁.share := by
      rw [eP₂]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact this
  have el : σ.w.log = s.log := by rw [H.shadow]; rfl
  have tf : tagsFor c.U P th' .wListed (fun _ => form c.E P.out P.share.sec (.psi J M)) = RO.mkTags P₂.pk P₂.i th'
      ((toG c.U P₂ .wListed).map fun e => (e.1, e.2, tval (P₂.at c.U).f e.1 (form c.E P.out P.share.sec (.psi J M)) e.2)) := by
    rw [← tagsFor_eq c.U P₂ th' .wListed (form c.E P.out P.share.sec (.psi J M)) (fun _ => form c.E P.out P.share.sec (.psi J M)) fun _ => rfl]
    unfold tagsFor RProc.at; rw [e2.1, e2.2.2.1, e2.2.2.2.1]
  dsimp only
  rw [el, tf]
  refine Tri.bindL (Tri.mkTags H₃.inv.same H₃.inv.sound) fun tg y₃ z₃ ⟨B, _, _, en, tg1, np⟩ => ?_
  have G := H₃.inv.toInv0.ground
  have Mo := B.mono (σ := σ₁) (.refl { s.put h P₁ with log := lg }) σ₁.w List.prefix_rfl []
  obtain ⟨_, co₂⟩ := b1.core'
  have ps : PSent c { s.put h P₁ with log := lg } y₃ σ₁ P₂ (rid, P.th, J, M) k nm th th' ({ ent := form c.E P.out P.share.sec (.psi J M) }, tg) :=
    ⟨⟨m₂, hs₂, ρ₂, P₁, b1.grow Mo.ext Mo.grow, Mo.sealed G co₂ b2, b3, Mo.ready G b4 b2.lt, rfl⟩, ⟨e2.2.2.1 ▸ hk, e2.2.1.trans hn⟩,
      e2.1 ▸ hb, ⟨μ, mu.grow B.grow⟩, hth.grow B.grow, hth'.grow B.grow, by rw [e2.2.2.2.2.1, e2.2.2.2.2.2], tg1⟩
  have H₄ : RInv c { s.put h P₁ with log := lg } y₃ σ₁ z₃ := H₃.phBox B [] nofun (np.mono fun a ⟨e, he, ea⟩ => by
    subst ea
    obtain ⟨t1, t2⟩ := toG_pG he
    exact ⟨nofun, nofun, fun _ _ _ _ _ q => by
      cases q; exact .inr (.inr ⟨t1, P₂, _, _, _, _, _, ps, rfl, t2, rfl, by rw [t1]; rfl⟩), nofun, nofun⟩)
  let P₃ : Nat → RProc K := fun u => { P with
    unused := P.unused.filter (· ∉ J), phases := P.phases ++ [{ I := J, M := M, μ := μ, th := th' }], psk := P.psk ++ [u] }
  have := ps_tail (Pe := eraseP P) (F := Lost c.U) (S := Rel c)
    (f := fun r => (.sealed r.1 [] r.2.2, { s.put h (P₃ r.2.1) with log := lg }))
    (g := fun vt u σ' a => (.sealed vt [] a, { σ' with w := σ'.w.put h (eraseP (P₃ u)) })) H₄ ps ⟨e2.2.2.2.1.symm, e2.1.symm, e2.2.2.1.symm⟩
    (fun d _ _ => d.mono fun _ a => a) fun vt u a y₅ σ₅ z₅ H₅ ps₅ sl g₅ => ⟨rfl, ?_⟩
  · rw [pG_eq e2.2.2.1 e2.1, toG_eq e2.2.2.1 e2.1, pi_wrap e2.2.2.2.1 e2.1, e2.2.2.2.1, e2.1] at this
    exact this
  have g₂ := B.grow.trans g₅
  have R := H₅.real (P₂ := P₃ u) (σ' := { σ₅ with w := σ₅.w.put h (eraseP (P₃ u)) }) hP₁ rfl id nb lg σ₅.beg (fun _ a => a)
    (fun _ a => .inl a) (fun _ a => a) (by rw [H₅.shadow]; rfl) (fun _ _ a => .inl a) fun _ => ⟨⟨fun _ a => .inl a, fun q => ?_⟩, fun φ e => ?_⟩
  · simpa only [RWorld.put, List.set_set] using R
  · refine ⟨by show (P.psk ++ [u]).length = (P.phases ++ [_]).length; simp [show P.psk.length = P.phases.length from q.1], fun t φ e => ?_⟩
    have ql : P.psk.length = P.phases.length := q.1
    have e : (P.phases ++ [_])[t]? = some φ := e
    show ∃ t₁, Hs y₅ (.sign P.th φ.I φ.M) t₁ ∧ SealedAt y₅ (P₃ u) t₁ none (pG c.U P) ((P.psk ++ [u]).getD t 0)
    by_cases lt : t < P.phases.length
    · rw [List.getElem?_append_left lt] at e
      obtain ⟨t₁, d1, d2⟩ := q.2 t φ e
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (ql ▸ lt), ← List.getD_eq_getElem?_getD]
      exact ⟨t₁, d1, d2.1, d2.2, d2.3⟩
    · have l2 := (List.getElem?_eq_some_iff.1 e).1
      have et : t = P.psk.length := by simp at l2; omega
      rw [List.getElem?_append_right (by omega)] at e
      cases List.mem_singleton.1 (List.mem_of_getElem? e)
      rw [et, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rw [pG_eq e2.2.2.1 e2.1] at sl
      obtain ⟨s1, s2, s3⟩ := sl
      rw [e2.2.2.2.1, e2.1] at s2 s3
      exact ⟨th, hth.grow g₂, s1, s2, s3⟩
  · refine (List.mem_append.1 e).imp id fun e r k' q1 q2 => ?_
    cases List.mem_singleton.1 e; cases hr.symm.trans q1; cases hk.symm.trans q2
    refine ⟨e2.1 ▸ ps₅.beg, fun _ => ⟨[.nil], rfl, ⟨Nat.le_refl _, (by decide : 1 ≤ 3)⟩, ps₅.chain, ⟨mu.grow g₂, fun t a e => ?_, rfl⟩,
      fun e => absurd rfl e⟩⟩
    match t, e with
    | 0, e =>
      cases e
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, (0, 0), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem keeps_request' (c : Cx) (h : Nat) (J : List Nat) (M : Bytes) : Keeps (K := K) c (.request h J M) := fun s x σ z H => by
  unfold rstep sstep0; dsimp only
  have e : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; exact List.getElem?_map
  rw [e]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    show Tri c _ (match P.dead, P.rid, P.cs, P.hd.kh, P.name with
      | false, some rid, some cs, some k, some nm => _ | _, _, _, _, _ => _) (match P.dead, P.rid, P.cs, P.hd.kh, P.name with
      | false, some rid, some cs, some k, some nm => _ | _, _, _, _, _ => _) x z _
    cases hd : P.dead <;> cases hr : P.rid <;> cases hc : P.cs <;> cases hk : P.hd.kh <;> cases hn : P.name <;>
      first | exact begin_tri H hP hd hr hc hk hn J M | exact Tri.ret ⟨rfl, H⟩

end E2E.TR
