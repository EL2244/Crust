import Model.TR.PhQ
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
  {φ : RPhase} {pcs : List Common} {a : Common} {prv : Priv} {v : Vec}

theorem RInv.setPh (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hc : P.cs = some cs)
    (ry : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9) {t : Nat} (hφ : P.phases[t]? = some φ) (ψ : RPhase)
    (e : ψ.I = φ.I ∧ ψ.M = φ.M) (u : List Nat) (hu : ∀ a ∈ u, a ∈ P.unused ∨ ∀ rid, P.rid = some rid → (rid, P.i, a) ∈ σ.ret)
    (hψ : ∀ rid k, P.rid = some rid → P.hd.kh = some k → PhReal c x σ P rid k cs ψ) :
    RInv c (s.put h { P with phases := P.phases.set t ψ, unused := u }) x
      { σ with w := σ.w.put h { eraseP P with phases := P.phases.set t ψ, unused := u } } z :=
  H.real (P₂ := { P with phases := P.phases.set t ψ, unused := u }) hP rfl id
    (fun e => by rw [hc] at e; exact e.elim (fun e => absurd ry.2 e) fun e => absurd ry.1 e) s.log σ.beg (fun _ a => a)
    (fun _ a => .inl a) (fun _ a => a) (by rw [H.shadow]; rfl) (fun _ _ a => .inl a) fun _ => ⟨⟨hu, fun p => ⟨p.1.trans List.length_set.symm,
      fun t' φ' q => by
        have q : (P.phases.set t ψ)[t']? = some φ' := q
        by_cases et : t = t'
        · subst et
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ).1] at q; cases q
          obtain ⟨th, a, b⟩ := p.2 t φ hφ
          exact ⟨th, by rw [e.1, e.2]; exact a, b.lt, b.name, b.sent⟩
        · rw [List.getElem?_set_ne et] at q
          obtain ⟨th, a, b⟩ := p.2 t' φ' q
          exact ⟨th, a, b.lt, b.name, b.sent⟩⟩⟩, fun φ e =>
      (List.mem_or_eq_of_mem_set e).imp id fun e a b e1 e2 => by
        rw [e, show csOf P = cs by simp only [csOf, hc]; rfl]
        exact let r := hψ a b e1 e2; ⟨r.1, fun o => let ⟨p, a1, a2, a3, a4, a5⟩ := r.2 o; ⟨p, a1, a2, a3, ⟨a4.1, a4.2, a4.3⟩, a5⟩⟩⟩
theorem ph_pubGrow {y : SB K} {hd κ μ p a} (u : PhPub c x σ hd k cs κ μ p a) (g : Grow x y) : PhPub c y σ hd k cs κ μ p a := by
  refine ⟨u.mu.grow g, u.acc, ?_⟩
  have := u.hpick; split
  · rename_i e; rw [if_pos e] at this; exact this.grow g
  · rename_i e; rwa [if_neg e] at this
theorem Here.len (He : Here c s x σ z P rid cs k Q m ρ P' cm) : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9 :=
  ⟨He.batch, by rw [← He.eqs.2.1]; simp [He.hcs, He.partySlot.hcs.2]⟩

theorem go_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (hd : P.dead = false) (hr : P.rid = some rid) (hc : P.cs = some cs)
    (hk : P.hd.kh = some k) (He : Here c s x σ z P rid cs k Q m ρ P' cm) (T : PTook c s x σ z P rid cs k φ pcs a prv v)
    (ch : PChain x P.th φ.I φ.M pcs φ.th) (r1 : φ.r = 1) {L} (nx : PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ (pcs ++ [a]) L) {t : Nat}
    (hφ : P.phases[t]? = some φ) {w : Vec}
    (hv : w = form c.E P.out P.share.sec (.v P.st φ.I (withKits φ.I ((c.U.par P.hd).kits cs φ.I) L))) :
    Tri c (Lost c.U) ((hashP (.view φ.th a)).bind fun th => (tagsFor c.U P th (.gv L) fun _ => w).map fun tg =>
        ((.msg { ent := w } tg [], s.put h { P with phases := P.phases.set t { φ with th := th, r := φ.r + 1, sent := w, picks := L } }) :
          RAns K × RWorld K))
      ((phaseMsg σ P.i (rid, P.th, φ.I, φ.M) φ.r ⟨a, prv⟩).bind fun u =>
        (loc c.cd c.nk c.cm u.2 (hashP (.view φ.th a))).bind fun th => (sTags c.U (eraseP P) th (toG c.U (eraseP P) (.gv L)) u.1.ent).bind fun tg =>
          (.ret (.msg { ent := u.1.ent } tg.1 [], { ({ u.2 with shown := tg.2 ++ u.2.shown } : Sh K) with
            w := u.2.w.put h { eraseP P with phases := P.phases.set t { φ with th := th, r := φ.r + 1, sent := u.1.ent, picks := L } } }) : SP K))
      x z (Rel c) := by
  refine msg_tri H He T r1 nx fun u l W H₁ M e1 e2 tg => ?_
  rw [← hv] at e2; rw [e2] at tg
  dsimp only; rw [e2]
  refine rinv_loc H₁ (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th y z₂ H₂ hth g ew => ?_
  obtain ⟨Q', m', ρ', P'', cm', He'⟩ := here_of H₂ hP hd hr hc hk (.inl He.len)
  have ch' : PChain y P.th φ.I φ.M (pcs ++ [a]) th := .view (ch.grow g) T.acc.2.2.1 hth
  have l1 : (pcs ++ [a]).length = φ.r + 1 := by simp [T.len.1]
  have pe : ∀ sh, PEnt { σ with pm := l, shown := sh } (rid, P.th, φ.I, φ.M) P.i (φ.r + 1) w := fun _ => ⟨u, e1, e2.symm⟩
  refine tags_tri H₂ He' (fun _ => rfl) ch' T.beg (l1 ▸ pe _) (fun e => by simp at e) (fun _ => T.lau) (fun _ => by rw [ew]; exact tg)
    fun tg y₃ z₃ l₃ H₃ g₃ => Tri.ret ⟨rfl, H₃.setPh hP hc He.len hφ _ (by exact ⟨rfl, rfl⟩) _ (fun _ a => .inl a) fun r k' a1 a2 => ?_⟩
  cases hr.symm.trans a1; cases hk.symm.trans a2
  have nx' := ph_pubGrow (ph_pubGrow (M.phPub nx) g) g₃
  exact ⟨T.beg, fun _ => ⟨pcs ++ [a], l1, by show 1 ≤ φ.r + 1 ∧ φ.r + 1 ≤ 3; omega,
    by rw [List.take_of_length_le (by omega)]; exact ch'.grow g₃, ⟨nx'.mu, nx'.acc, nx'.hpick⟩, fun _ => ⟨pe _, T.lau⟩⟩⟩

theorem Here.psent (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) {R κ k' n th th' u}
    (ps : PSent c s x σ R κ k' n th th' u) (e : κ.2.1 = P.th) : κ.1 = rid ∧ ∃ R₁ u₁ r₁ R', PPartySlot c s x σ z R₁ u₁ r₁ R' cm k ∧ r₁.rid = rid ∧
      R₁.i = R.i ∧ R₁.hd = P.hd ∧ csOf R₁ = csOf Q ∧ u.1.ent = form c.E R₁.out R₁.share.sec (.psi κ.2.2.1 κ.2.2.2) := by
  obtain ⟨_, _, _, R₂, -, -, -, ⟨-, -, -, -, _, -, d1, -⟩, d2⟩ := ps.rdy
  obtain ⟨P₀, _, _, _, -, -, -, ⟨-, -, -, -, _, -, d3, -⟩, -⟩ := He.rdy
  have er : κ.1 = rid := (ChainB.inj H.inv.sound (show ChainB x c.U κ.1 _ _ P.th from (d2.trans e) ▸ d1) d3).1
  obtain ⟨R₁, u₁, r₁, R', cm', St, e1, tw⟩ := ps.partySlot H.inv
  obtain ⟨-, a2, -, a4, rfl, rfl, -⟩ := He.partySlot.same H.inv St (e1.trans (er.trans He.hrid.symm))
  have q := tw.rest
  exact ⟨er, R₁, u₁, r₁, R', St, e1.trans er, by rw [q], a2.trans He.eqs.2.1, a4, by rw [ps.ent, q]⟩
theorem Here.pecho (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) {J M th} (ch : PChain x P.th J M pcs th)
    {key tn j i w} (pe : PEcho c s x σ key tn j i th w) : pcs = [.nil] ∧ tn = .wListed ∧ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S ∧
      ((rid, P.th, J, M) ∈ σ.lau → ∀ u, look σ.pm ((rid, P.th, J, M), j, 0) = some u → w = u.ent ∧ (i ∈ (c.U.par P.hd).S → i ≠ j →
        (⟨σ.num rid, .wListed, j, i, (cs, some (J, M, [.nil])), w⟩ : PTag) ∈ z.w.1.tags)) := by
  obtain ⟨e0, R, ⟨r, t, J', M'⟩, k', n, th₁, u, ps, rfl, -, -, ew⟩ := pe
  obtain ⟨e1, rfl, rfl, rfl⟩ := ps.chain.inj H.inv.sound ch
  obtain ⟨er, R₁, u₁, r₁, R', St, a1, a2, a3, a4, a5⟩ := He.psent H ps e1
  dsimp only at er e1 a5; subst er e1
  refine ⟨rfl, e0, by rw [← a3, ← a2]; exact St.place H.inv, fun l u' q => ?_⟩
  obtain ⟨φ₁, u1, u2, u3⟩ := St.phase l a1.symm
  rw [← a2] at q ⊢
  have ev : w = u'.ent := by rw [ew, a5, (u2.vals 0 u' q).1 rfl, u2.head.1, u2.head.2.1]
  have lt := (u2.kept 0).1 (by rw [q]; rfl)
  refine ⟨ev, fun hi ne => ?_⟩
  have := St.tag H.inv u1 u3 u2 (r := 1) ⟨lt, by decide⟩ (v := w) ⟨u', q, ev⟩ (a3 ▸ hi) ne
  have e1 : φ₁.cs.take 1 = [.nil] := by
    match e : φ₁.cs, lt with
    | b :: _, _ => rw [acc_unique St.ok (u2.pub.acc 0 b (by rw [e]; rfl)) (acc_nil ..)]; rfl
  rw [e1, a1, a4, ← He.hcs] at this; exact this

theorem ph_get_bind {α β : Type} (f : ISt K → TR.M K α) (k : α → TR.M K β) : (M.get f).bind k = M.get fun b => (f b).bind k := rfl
theorem seeds_tri (hP : s.procs[h]? = some P) (hd : P.dead = false) (hr : P.rid = some rid) (hc : P.cs = some cs) (hk : P.hd.kh = some k)
    (ry : P.hd.kind = .batch ∧ cs.length = (c.U.par P.hd).k + 9) {J M th} {T : BP K γ} {k' : Sh K → TR.M K δ} : ∀ (l : List Id) (σ : Sh K) (z : RW K), RInv c s x σ z →
    (rid, P.th, J, M) ∈ σ.lau → (∀ j ∈ l, ((rid, P.th, J, M), j) ∈ σ.beg ∧ (j ≠ P.i → ∃ R k' n th₁ u,
      PSent c s x σ R (rid, P.th, J, M) k' n th₁ th u ∧ R.i = j ∧ P.i ∈ pG c.U R ∧ x.1.name (R.pk P.i) = x.1.name (P.pk j))) →
    (∀ σ' z', RInv c s x σ' z' → Mono s x σ z s x σ' z' → (∀ j ∈ l, ∃ u, look σ'.pm ((rid, P.th, J, M), j, 0) = some u ∧
      (j ≠ P.i → (x.1.name (P.pk j), .echo .wListed j P.i th u.ent) ∈ σ'.shown)) → Tri c F T (k' σ') x z' S) →
    Tri c F T ((seedsOf (eraseP P) (rid, P.th, J, M) th l σ).bind k') x z S := by
  intro l
  induction l with
  | nil => exact fun σ z H _ _ hK => hK σ z H (.refl ..) nofun
  | cons j l ih =>
    intro σ z H hl w hK
    obtain ⟨Q, m, ρ, P', cm, He⟩ := here_of H hP hd hr hc hk (.inl ry)
    obtain ⟨b, w1⟩ := w j List.mem_cons_self
    have G := H.inv.toInv0.ground
    obtain ⟨R₁, u₁, r₁, R', St, a1, a2, a5⟩ : ∃ R₁ u₁ r₁ R', PPartySlot c s x σ z R₁ u₁ r₁ R' cm k ∧ r₁.rid = rid ∧ R₁.i = j ∧ (j ≠ P.i →
        (valAt x.1 (x.1.name (P.pk j)) (.echo .wListed j P.i th (form c.E R₁.out R₁.share.sec (.psi J M)))).isSome) := by
      by_cases e : j = P.i
      · exact ⟨Q, m, ρ, P', He.partySlot, He.hrid, He.eqs.1.trans e.symm, fun q => absurd e q⟩
      · obtain ⟨R, _, _, _, u, ps, rfl, g1, g2⟩ := w1 e
        obtain ⟨-, R₁, u₁, r₁, R', St, a1, a2, -, -, a5⟩ := He.psent H ps rfl
        refine ⟨R₁, u₁, r₁, R', St, a1, a2, fun _ => ?_⟩
        have mem : (Tn.wListed, P.i) ∈ toG c.U R .wListed := List.mem_map.2 ⟨P.i, g1, rfl⟩
        obtain ⟨tg, ht⟩ := zip_left ps.tags.1 _ mem
        obtain ⟨zz, q, -⟩ := ps.tags.2 _ ht
        rw [← g2, ← a5]; exact Option.isSome_iff_exists.2 ⟨zz, q⟩
    subst a2
    unfold seedsOf; rw [Ph.bind_assoc]
    refine seed_tri H St a1.symm hl b fun u pm W H₁ M₁ e1 e2 _ => ?_
    have en : (z.pw W).x.1.name = x.1.name := by rw [H₁.inv.same.rest]; rfl
    rw [ph_get_bind]
    refine Tri.get ?_
    rw [en, show (eraseP P).i = P.i from rfl, show (eraseP P).pk = P.pk from rfl]
    dsimp only
    generalize el : (if R₁.i = P.i then [] else [(x.1.name (P.pk R₁.i), KCall.echo .wListed R₁.i P.i th u.ent)] : List (GK K)) = sh
    have B := Both.refl H₁.inv.same H₁.inv.sound
    have H₂ := H₁.phBox B sh (fun a ha => by
      rw [← el] at ha; split at ha
      · cases ha
      · rename_i ne; cases List.mem_singleton.1 ha; rw [e2]; exact a5 ne) (NewP.of_eq rfl _)
    have M₂ := M₁.trans (B.mono (σ := { σ with pm := pm }) (.refl s) σ.w List.prefix_rfl sh)
    refine ih _ _ H₂ hl (fun j' hj => ?_) fun σ' z' H₃ M₃ q => hK σ' z' H₃ (M₂.trans M₃) fun j' hj => ?_
    · obtain ⟨b', w'⟩ := w j' (List.mem_cons_of_mem _ hj)
      exact ⟨b', fun ne => let ⟨R, k', n, t₁, u, ps, g⟩ := w' ne; ⟨R, k', n, t₁, u, M₂.psent G ps, g⟩⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨u, M₃.pm _ _ e1, fun ne => M₃.shown _ (List.mem_append_left _ (by rw [← el, if_neg ne]; exact List.mem_singleton.2 rfl))⟩
      · exact q j' hj

end E2E.TR
