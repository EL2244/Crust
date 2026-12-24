import Model.TR.PhM
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {S : γ → SB K → δ → RW K → Prop} {φ : RPhase}
  {pcs : List Common} {a : Common} {prv : Priv} {v : Vec}

theorem Here.tag (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) (ch : PChain x P.th φ.I φ.M pcs φ.th)
    (lau : (rid, P.th, φ.I, φ.M) ∈ σ.lau)
    (sd : pcs.length = 1 → ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, (look σ.pm ((rid, P.th, φ.I, φ.M), j, 0)).isSome) {tn j v}
    (ne : j ≠ P.i) (e : ∃ key, (look x.1.priv (key, .echo tn j P.i φ.th v)).isSome) :
      (∃ u, PEnt σ (rid, P.th, φ.I, φ.M) j pcs.length u ∧ v = tval (c.U.par P.hd).f tn u P.i) ∧
      (⟨σ.num rid, tn, j, P.i, (cs, some (φ.I, φ.M, pcs)), v⟩ : PTag) ∈ z.w.1.tags := by
  obtain ⟨key, e⟩ := e
  rcases ph_org H ch e with ⟨-, R, a, b, cm', ⟨r, t, J, M⟩, p, u, a1, a2, a3, a4, a5, a6, -, -, -, b1, b2, b3, b4, -, -, b7⟩ | pe
  case inr =>
    obtain ⟨rfl, rfl, hj, q⟩ := He.pecho H ch pe
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (sd rfl j hj)
    obtain ⟨q1, q2⟩ := q lau u hu
    exact ⟨⟨v, ⟨u, hu, q1⟩, rfl⟩, q2 (by have := (tw_mem_hon.1 (He.partySlot.place H.inv)).1; rwa [He.eqs.1, He.eqs.2.1] at this) ne.symm⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := b1.inj H.inv.sound ch
  obtain ⟨P₁, P₂, _, _, _, _, _, -, -, -, ⟨-, -, -, -, _, -, d1, -⟩, -, d2, -⟩ := H.inv.beg _ _ b2
  obtain ⟨P₀, _, _, _, -, -, -, ⟨-, -, -, -, _, -, d3, -⟩, -⟩ := He.rdy
  have er : r = rid := (ChainB.inj H.inv.sound (show ChainB x c.U r _ _ P.th from d2 ▸ d1) d3).1
  subst er
  have eh := (ph_task H.inv He.partySlot.top.1 a1 (a2.trans He.hrid.symm)).1
  have o := H.inv.toInv0.open_same a1 He.partySlot.top.1 (ph_r19 H.inv.toInv0.base (choose_spec a1.core) a5 a4).1 (a2.trans He.hrid.symm)
    (by rw [a4, He.partySlot.round, eh])
  have ec := (choose_spec a1.core).same_cs H.inv.sound (choose_spec He.partySlot.top.1.core) o.1
  cases last_unique H.inv.toInv0 He.partySlot.ok He.partySlot.last (by rw [He.hrid, ← eh]; exact a6)
  rw [ec, ← He.hcs] at b7; rw [eh, He.eqs.2.1] at b4
  exact ⟨⟨u, b3, b4⟩, b7 lau⟩
theorem ph_nil {v : Vec} (h : v.Len (0, 0)) : v = .nil := by
  show v = ⟨[], []⟩; rw [← List.length_eq_zero_iff.1 h.1, ← List.length_eq_zero_iff.1 h.2]
theorem took_echo (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) (ch : PChain x P.th φ.I φ.M pcs φ.th)
    (len : pcs.length = φ.r ∧ (φ.r = 1 ∨ φ.r = 2)) (pub : PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ pcs φ.picks)
    (sent : PEnt σ (rid, P.th, φ.I, φ.M) P.i φ.r v) (lau : (rid, P.th, φ.I, φ.M) ∈ σ.lau) (beg : ((rid, P.th, φ.I, φ.M), P.i) ∈ σ.beg)
    (sd : pcs.length = 1 → ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, (look σ.pm ((rid, P.th, φ.I, φ.M), j, 0)).isSome)
    (cl : Clean (c.U.par P.hd).S a) (tk : (P.at c.U).echo [] (nmAt φ) v (lenAt φ) (· = .none) ⟨a, prv⟩ = .ok a.ents)
    (ent : Stand c x P φ.th (nmAt φ) a.ents) : PTook c s x σ z P rid cs k φ pcs (bare a) prv v := by
  obtain ⟨⟨t1, t2, t3, t4⟩, -, t5, -⟩ := ph_judge.1 tk
  obtain ⟨eG, ef⟩ := ph_atB (c := c) He.batch
  rw [eG] at t3 t5; rw [ef] at t5
  refine ⟨len, pub, sent, lau, beg, ⟨ph_nil t1, t2, rfl, cl, fun j hj => ?_, _, t3, t5⟩, tk,
    fun j hj ne => (He.tag H ch lau sd ne (ent j hj ne)).2⟩
  by_cases e : j = P.i
  · rw [e]; exact (show a.ents P.i = v from t4) ▸ sent
  · obtain ⟨u, u1, u2⟩ := (He.tag H ch lau sd e (ent j hj e)).1
    have : tval (c.U.par P.hd).f (nmAt φ) u P.i = u := by unfold nmAt; split <;> rfl
    show PEnt σ _ j φ.r (a.ents j)
    rw [u2, this, ← len.1]; exact u1

theorem online_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hd : P.dead = false) (hc : P.cs = some cs) (hk : P.hd.kh = some k)
    (hn : P.name = some nm) {t : Nat} (hφ : P.phases[t]? = some φ) (ho : φ.over = false) (r : RReply) (sum : Bytes) :
    Tri c (Lost c.U) (ronline c.U c.E s h P cs k nm t φ r sum)
      (sOnline c.cd c.U c.cap c.E c.nk c.cm σ h (eraseP P) cs k nm t φ r sum) x z (Rel c) := by
  have pi := H.procs P (List.mem_of_getElem? hP)
  have mem := List.mem_of_getElem? hφ
  obtain ⟨rid, hr⟩ : ∃ rid, P.rid = some rid := by
    cases e : P.rid with
    | some rid => exact ⟨rid, rfl⟩
    | none => rw [(pi.idle e hd).2.2.2.1] at hc; cases hc
  have ry : (P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9) ∨ P.phases ≠ [] := .inr (List.ne_nil_of_mem mem)
  have stop : ∀ {y z' σ'}, RInv c s y σ' z' → RInv c (s.put h { P with phases := P.phases.set t { φ with over := true } }) y
      { σ' with w := σ'.w.put h { eraseP P with phases := P.phases.set t { φ with over := true } } } z' := fun H' => by
    obtain ⟨_, _, _, _, _, He⟩ := here_of H' hP hd hr hc hk ry
    refine H'.setPh hP hc He.len hφ _ (by exact ⟨rfl, rfl⟩) _ (fun _ a => .inl a) fun r k' a1 a2 => ?_
    cases hr.symm.trans a1; exact ⟨(He.phases φ mem).1, nofun⟩
  have now : ∀ {y z' σ'}, RInv c s y σ' z' → ∃ Q m ρ P' cm pcs, Here c s y σ' z' P rid cs k Q m ρ P' cm ∧
      ((rid, P.th, φ.I, φ.M), P.i) ∈ σ'.beg ∧ (pcs.length = φ.r ∧ 1 ≤ φ.r) ∧ (φ.r ≤ 2 → PChain y P.th φ.I φ.M pcs φ.th) ∧
      PhPub c y σ' P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ pcs φ.picks ∧
      (φ.r ≠ 1 → PEnt σ' (rid, P.th, φ.I, φ.M) P.i φ.r φ.sent ∧ (rid, P.th, φ.I, φ.M) ∈ σ'.lau) := fun H' => by
    obtain ⟨Q, m, ρ, P', cm, He⟩ := here_of H' hP hd hr hc hk ry
    obtain ⟨a, b⟩ := He.phases φ mem
    obtain ⟨p, b1, b2, b3, b4⟩ := b ho
    exact ⟨Q, m, ρ, P', cm, p, He, a, ⟨b1, b2.1⟩, fun q => by rwa [List.take_of_length_le (by omega)] at b3, b4⟩
  unfold ronline sOnline
  have eκ : (eraseP P).rid.getD (fun _ => 0) = rid := by rw [show (eraseP P).rid = some rid from hr]; rfl
  dsimp only
  rw [eκ]
  by_cases r3 : 3 ≤ φ.r
  · rw [if_pos r3, if_pos r3]; exact Tri.ret ⟨rfl, H⟩
  rw [if_neg r3, if_neg r3]
  refine radm_tri H fun o y z₁ H₁ _ => ?_
  by_cases e0 : o = true
  case neg => rw [if_pos e0, if_pos e0]; exact Tri.ret ⟨rfl, stop H₁⟩
  rw [if_neg (not_not_intro e0), if_neg (not_not_intro e0)]
  obtain ⟨Q, m, ρ, P', cm, pcs, He, bg, len, ch, pub, sl⟩ := now H₁
  have ch := ch (by omega)
  obtain ⟨eG, ef⟩ := ph_atB (c := c) He.batch
  by_cases r1 : φ.r = 1
  · rw [if_pos r1, if_pos r1]
    refine Tri.bind (((Tri.dry (D := No) (AllQ.getBit (q := .sum (P.psk.getD t 0) sum) trivial) (AllQ.getBit (q := .sum (P.psk.getD t 0) sum) trivial)
      H₁.inv.same H₁.inv.sound).post (Post.sum _ _)).mono (fun _ _ _ _ q => q) nofun) fun ok y₂ ok' z₂ ⟨⟨e1, B, _, ep⟩, ey, op⟩ => ?_
    subst e1 ey
    have H₂ := H₁.both B (NewP.of_eq ep _)
    by_cases e2 : ok' = true
    case neg => rw [if_pos e2, if_pos e2]; exact Tri.ret ⟨rfl, H₂.drop hP⟩
    rw [if_neg (not_not_intro e2), if_neg (not_not_intro e2)]
    clear He ch pub sl bg len
    obtain ⟨Q, m, ρ, P', cm, pcs, He, bg, len, ch, pub, -⟩ := now H₂
    have ch := ch (by omega)
    obtain ⟨th₁, hs, se⟩ := He.psk.2 t φ hφ
    have all := se.allTags H₂.inv.sound (by rw [← se.bytes, op.1 e2]; rfl)
    have want : ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, ((rid, P.th, φ.I, φ.M), j) ∈ σ.beg ∧ (j ≠ P.i → ∃ R k' n th₁ u,
        PSent c s y₂ σ R (rid, P.th, φ.I, φ.M) k' n th₁ φ.th u ∧ R.i = j ∧ P.i ∈ pG c.U R ∧ y₂.1.name (R.pk P.i) = y₂.1.name (P.pk j)) :=
      fun j hj => by
      by_cases e : j = P.i
      · exact ⟨e ▸ bg, fun q => absurd e q⟩
      obtain ⟨j1, j2⟩ := tw_mem_hon.1 hj
      rcases all j (List.mem_filter.2 ⟨eG ▸ j1, by simpa using e⟩) with q | q
      · rw [(He.pk j j1 e).2 q] at j2; cases j2
      obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 q
      obtain ⟨R, ⟨r', t', J, M⟩, k', n, th', u, ps, g1, g2, g3⟩ := H₂.inv.ps.tag _ _ _ _ _ q
      have := Hs.inj H₂.inv.sound ps.sign hs
      injection this with u0 u1 u2
      dsimp only at u0 u1 u2; subst u0 u1 u2
      have er : r' = rid := (He.psent H₂ ps rfl).1
      subst er
      have ep : pcs = [.nil] := by
        match pcs, len.1.trans r1, pub with
        | [b], _, pub => rw [acc_unique (He.eqs.2.1 ▸ He.partySlot.ok) (pub.acc 0 b rfl) (acc_nil ..)]
      cases ps.chain.fn (ep ▸ ch)
      exact ⟨g1 ▸ ps.beg, fun _ => ⟨R, k', n, th₁, u, ps, g1, g2, g3⟩⟩
    have eh := He.eqs.2.1
    have := @launch_tri K _ c s y₂ σ z₂ Q m ρ P' nm φ.μ k cm
    rw [eh] at this
    refine this H₂ He.partySlot (He.eqs.2.2.2.1.trans hn) He.hrid.symm (fun j hj => (want j hj).1) pub.mu (fun d => ?_) fun σ' W H₃ l3 _ M₃ => ?_
    · unfold echoIn
      refine Post.bind (Post.triv _) fun _ _ _ => ?_
      split
      · exact Post.ret (d.mono fun _ a => a)
      · unfold ronOk; split
        · exact Post.ret (d.mono fun _ a => a)
        · exact Post.ret (d.mono fun _ a => a)
        · refine Post.bind (Post.triv _) fun o _ _ => ?_
          cases o with
          | none => exact Post.ret (d.mono fun _ a => a)
          | some L => exact Post.bind (Post.triv _) fun _ _ _ => (Post.triv _).map fun _ _ _ => d.mono fun _ a => a
    refine seeds_tri hP hd hr hc hk He.len _ _ _ H₃ l3 (fun j hj => let w := want j hj; ⟨M₃.beg _ w.1, fun ne =>
      let ⟨R, k', n, t₁, u, ps, g⟩ := w.2 ne; ⟨R, k', n, t₁, u, M₃.psent H₂.inv.toInv0.ground ps, g⟩⟩) fun σ₄ z₄ H₄ M₄ sd => ?_
    have l4 := M₄.lau.subset l3
    clear He ch pub bg len want all se hs this eh
    obtain ⟨Q, m, ρ, P', cm, pcs, He, bg, len, ch, pub, -⟩ := now H₄
    have ch := ch (by omega)
    have me : P.i ∈ (c.U.par P.hd).hon (c.U.par P.hd).S := by have := He.partySlot.place H₄.inv; rwa [He.eqs.1, He.eqs.2.1] at this
    obtain ⟨u, hu, -⟩ := sd _ me
    have eu : u.ent = form c.E P.out P.share.sec (.psi φ.I φ.M) := by
      obtain ⟨φ', -, b, -⟩ := He.partySlot.phase l4 He.hrid.symm
      rw [(b.vals 0 u (He.eqs.1 ▸ hu)).1 rfl, b.head.1, b.head.2.1, He.eqs.2.2.2.2.1, He.eqs.2.2.2.2.2]
    rw [show (eraseP P).i = P.i from rfl, show (eraseP P).th = P.th from rfl, hu, Option.getD_some, eu]
    refine echo_tri H₄ hP He ch (fun j w pe => ?_) fun ok y₅ z₅ H₅ cl tk ent => ?_
    · obtain ⟨-, -, hj, q⟩ := He.pecho H₄ ch pe
      obtain ⟨u', a1, a2⟩ := sd j hj
      rw [(q l4 u' a1).1]
      refine a2 fun e => ?_
      obtain ⟨-, R, _, _, _, _, _, -, g1, g2, -⟩ := pe
      exact absurd (List.mem_filter.1 g2).2 (by simp [g1, e])
    refine rinv_loc H₅ (AllQ.liftB (fun _ => .inl ⟨_, rfl⟩) _) (Post.picks _ _ _ _ _ _ _ _) fun o y₆ z₆ H₆ ag g _ => ?_
    cases o with
    | none => exact Tri.ret ⟨rfl, stop H₆⟩
    | some L =>
    obtain ⟨Q, m, ρ, P', cm, pcs, He, bg, len, ch, pub, -⟩ := now H₆
    have ch := ch (by omega)
    have T := took_echo (v := form c.E P.out P.share.sec (.psi φ.I φ.M)) H₆ He ch ⟨len.1, .inl r1⟩ pub (by rw [r1]; exact ⟨u, hu, eu.symm⟩) l4 bg
      (fun _ j hj => let ⟨u', a, _⟩ := sd j hj; by rw [a]; rfl) cl (by unfold nmAt lenAt; rw [if_pos r1, if_pos r1]; exact tk)
      (by unfold nmAt; rw [if_pos r1]; exact fun j hj ne => let ⟨key, e⟩ := ent j hj ne; ⟨key, twSome (g.priv _) e⟩)
    rw [eG] at ag
    exact go_tri H₆ hP hd hr hc hk He T ch r1 (T.next (L := L) (by
      rw [r1, ph_snoc (len.1.trans r1), if_pos (by decide), show cs.getLastD .nil = cm by rw [He.hcs]; simp, ← He.wh.2]; exact ag)) hφ rfl
  rw [if_neg r1, if_neg r1]
  have r2 : φ.r = 2 := by omega
  refine echo_tri H₁ hP He ch (fun j w pe => ?_) fun ok y₂ z₂ H₂ cl tk ent => ?_
  · cases (He.pecho H₁ ch pe).2.1
  clear He ch pub sl bg len
  obtain ⟨Q, m, ρ, P', cm, pcs, He, bg, len, ch, pub, sl⟩ := now H₂
  have ch := ch (by omega)
  have T := took_echo H₂ He ch ⟨len.1, .inr r2⟩ pub (sl r1).1 (sl r1).2 bg (fun q => by omega) cl
    (by unfold nmAt lenAt; rw [if_neg r1, if_neg r1]; exact tk) (by unfold nmAt; rw [if_neg r1]; exact ent)
  rw [rlocks_eq, eG, ef]
  refine gate_tri H₂ hP hd hr hc hk He T r2 fun u l y₃ z₃ H₃ nx g e1 e2 e3 => Tri.ret ⟨by rw [e3]; rfl,
    H₃.setPh hP hc He.len hφ _ (by exact ⟨rfl, rfl⟩) _ (fun _ a => .inl a) fun r' k' a1 a2 => ?_⟩
  cases hr.symm.trans a1; cases hk.symm.trans a2
  exact ⟨bg, fun _ => ⟨pcs ++ [bare r.x.com], by simp [len.1, r2], (by decide : 1 ≤ 3 ∧ 3 ≤ 3),
    by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; exact ch.grow g, nx,
    fun _ => ⟨⟨u, e1, e2.symm⟩, T.lau⟩⟩⟩

theorem keeps_phase' (c : Cx) (h t : Nat) (r : RReply) (sum : Bytes) : Keeps (K := K) c (.phase h t r sum) := fun s x σ z H => by
  unfold rstep sstep0; dsimp only
  have e : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; exact List.getElem?_map
  rw [e]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    show Tri c _ (match P.dead, P.cs, P.hd.kh, P.name, P.phases[t]? with
      | false, some cs, some k, some nm, some φ => _ | _, _, _, _, _ => _) (match P.dead, P.cs, P.hd.kh, P.name, P.phases[t]? with
      | false, some cs, some k, some nm, some φ => _ | _, _, _, _, _ => _) x z _
    have aux : ∀ {cs k nm φ}, P.dead = false → P.cs = some cs → P.hd.kh = some k → P.name = some nm → P.phases[t]? = some φ →
        Tri c (Lost c.U) (if φ.over then still s else ronline c.U c.E s h P cs k nm t φ r sum)
          (if φ.over then .ret (.quiet, σ) else sOnline c.cd c.U c.cap c.E c.nk c.cm σ h (eraseP P) cs k nm t φ r sum) x z (Rel c) :=
      fun {_ _ _ φ} hd hc hk hn hφ => by
        by_cases ho : φ.over = true
        · rw [if_pos ho, if_pos ho]; exact Tri.ret ⟨rfl, H⟩
        · rw [if_neg ho, if_neg ho]; exact online_tri H hP hd hc hk hn hφ (by simpa using ho) r sum
    cases hd : P.dead with
    | true => exact Tri.ret ⟨rfl, H⟩
    | false =>
    cases hc : P.cs with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some cs =>
    cases hk : P.hd.kh with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some k =>
    cases hn : P.name with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some nm =>
    cases hφ : P.phases[t]? with
    | none => exact Tri.ret ⟨rfl, H⟩
    | some φ => exact aux hd hc hk hn hφ

end E2E.TR
