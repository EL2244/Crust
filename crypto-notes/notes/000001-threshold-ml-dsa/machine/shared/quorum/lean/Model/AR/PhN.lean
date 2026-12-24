import Model.AR.PhF
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {κ : Kap} {φ : RPhase}
  {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K γ}

theorem seed_at {k' : Vec × Sh K → M K δ} (H : RInv c s x σ z) (h : PSent c s x σ Q κ th th' m) (b : Bound c s x σ κ) (nd : ¬ Doom c.U s)
    {i v M} (ei : Q.i = i) (ev : m.1.ent = v) (eM : κ.2.2.2.drop 32 = M) (hk : ∀ σ' z', RInv c s x σ' z' → Mono s x σ z s x σ' z' →
      (κ.1, i, .psi κ.2.2.1 M, v) ∈ σ'.said → Tri c F T (k' (v, σ')) x z' S) : Tri c F T ((seedOf σ κ i).bind k') x z S := by
  subst ei ev eM
  exact seed_tri H h b (absurd · nd) fun σ' W e a M => hk σ' _ a M (by rw [e]; exact List.mem_cons_self)
/-- The second message. -/
theorem go_tri (H : RInv c s x σ z) (A : InPh c s h t P rid cs k φ) (r : φ.r = 1) {a : Common} {L : List (Sig.NP Int)} {v : Vec}
    (hth : Hs x (.view φ.th (bare a)) th) (len : L.length = 2 * (nonces φ.I).length)
    (mem : (rid, P.i, .v P.st φ.I (withKits φ.I ((c.U.par P.hd).kits cs φ.I) L), v) ∈ σ.said) :
    Tri c (Lost c.U) ((tagsFor c.U P th (.gv L) fun _ => v).map fun tags => ((.msg { ent := v } tags [],
        s.put h { P with phases := P.phases.set t { φ with th := th, r := 2, sent := v, picks := L } }) : RAns K × RWorld K))
      ((sTags c.U (eraseP P) th (toG c.U P (.gv L)) v).bind fun tags => (.ret (.msg { ent := v } tags.1 [], { σ with
        w := σ.w.put h { eraseP P with phases := P.phases.set t { φ with th := th, r := 2, sent := v, picks := L } } }) : SP K)) x z (Rel c) := by
  obtain ⟨_, _, _, _, _, He, ph⟩ := A.here H
  have ch : PChain x P.th φ.I (φ.ms ++ φ.M) [.nil, bare a] th := .view (cs := [.nil]) (.view (cs := []) (.sign ph.sign) rfl (ph.one r)) rfl hth
  rw [tagsFor_eq c.U P th (.gv L) v (fun _ => v) fun _ => rfl]
  refine Tri.bindL (Tri.mkTags (P := P) (tl := toG c.U P (.gv L)) (v := v) H.inv.same H.inv.sound) fun tg y z₁ ⟨B, _, _, _, tgs, N⟩ => ?_
  have ph₁ := (Mono.box (s := s) (σ := σ) (z := z) B.grow rfl rfl rfl).phReal H.inv.toInv0.ground ph
  have H₁ : RInv c s y σ z₁ := H.allow B (N.mono fun _ ⟨e, he, q⟩ => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    obtain ⟨P₀, t', m₀, ps, ek, ei, eh, -⟩ := He.psent H.inv ph
    have pj : j ∈ pG c.U P₀ := by
      unfold RProc.at at hj; dsimp only at hj
      rw [if_neg (by rw [He.batch]; nofun)] at hj
      unfold pG mates; rw [eh, ei]; exact hj
    rw [q]; exact Allowed.aside ⟨_, _, _, ⟨P₀, _, _, _, (Mono.box (s := s) (σ := σ) (z := z) B.grow rfl rfl rfl).psent H.inv.toInv0.ground ps,
      ei, pj, by rw [ek]⟩, ch.grow B.grow, ⟨_, _, rfl⟩, mem⟩)
  refine Tri.bindR (Tri.sTagsR (P := P) H₁.inv.same ⟨rfl, rfl, rfl⟩ tgs) fun _ _ ⟨e1, e2⟩ => ?_
  subst e1 e2
  refine Tri.ret ⟨rfl, H₁.setPh A.hP A.hc He.len A.hφ _ (by exact ⟨rfl, rfl⟩) _ (fun _ a => .inl a) fun _ _ a1 a2 => ?_⟩
  cases A.hr.symm.trans a1; cases A.hk.symm.trans a2
  exact ⟨ph₁.beg, ph₁.len, ph₁.sign, ph₁.mu, fun q => absurd (show 2 = 1 from q) (by decide), fun _ => ⟨⟨_, ch.grow B.grow⟩, len, mem⟩⟩
theorem one_tri (H : RInv c s x σ z) (A : InPh c s h t P rid cs k φ) (r : φ.r = 1) (a : RReply) (sum : Bytes) (lk : Nat) :
    Tri c (Lost c.U) (ronline c.U c.E s h P cs k t φ a sum lk) (sOne c.cd c.U c.E c.nk c.cm σ h (eraseP P) rid cs k t φ a sum) x z (Rel c) := by
  unfold ronline sOne
  dsimp only
  rw [if_pos r]
  by_cases dm : Doom c.U s
  · refine Tri.doom ((Post.triv _).bind fun _ _ _ => ?_)
    split
    · exact Post.ret dm
    refine (Post.triv _).bind fun _ _ _ => ?_
    split
    · exact Post.ret dm
    refine (Post.triv _).bind fun o _ _ => ?_
    cases o with
    | none => exact Post.ret dm
    | some L => exact (Post.triv _).bind fun _ _ _ => (Post.triv _).map fun _ _ _ => dm.mono fun _ a => a
  refine Tri.bind (((Tri.dry (D := No) (AllQ.getBit (q := .sum (P.psk.getD t 0) sum) trivial) (AllQ.getBit (q := .sum (P.psk.getD t 0) sum) trivial)
    H.inv.same H.inv.sound).post (Post.sum _ _)).mono (fun _ _ _ _ q => q) nofun) fun ok y₂ ok' z₂ ⟨⟨e1, B, _, ep⟩, ey, op⟩ => ?_
  subst e1 ey
  have H₂ := H.both B (NewP.of_eq ep _)
  refine tri_ite (fun _ => Tri.ret ⟨rfl, H₂⟩) fun e2 => ?_
  obtain ⟨Q, m, ρ, P', cm, He, ph⟩ := A.here H₂
  obtain ⟨P₀, t', m₀, ps, ek, ei, eh, eo, es, et⟩ := He.psent H₂.inv ph
  cases et r
  have eM : (φ.ms ++ φ.M).drop 32 = φ.M := List.drop_left' ph.len
  have sl := He.psk.2 t φ A.hφ
  have b : Bound c s y₂ σ (rid, P.th, φ.I, φ.ms ++ φ.M) := by
    refine ps.opened H₂.inv (u := P.psk.getD t 0) ?_ (by rw [← sl.bytes, op.1 (Classical.not_not.1 e2)]; rfl)
    obtain ⟨s1, s2, s3⟩ := sl
    dsimp only
    rw [List.take_left' ph.len, eh, ei]
    rw [← ek] at s2 s3
    exact ⟨s1, ei ▸ s2, ei ▸ s3⟩
  refine checks_tri A H₂ (.inl rfl) fun tg y₃ z₃ H₃ g ni as => ?_
  have M₃ := Mono.box (s := s) (σ := σ) (z := z₂) g rfl rfl rfl
  have ps₃ := M₃.psent H₂.inv.toInv0.ground ps
  have b₃ := M₃.bound H₂.inv.toInv0.ground b
  have G₃ := H₃.inv.toInv0.ground
  refine seed_at (v := form c.E P.out P.share.sec (.psi φ.I φ.M)) H₃ ps₃ b₃ dm ei (by rw [ps.ent, eo, es]; dsimp only; rw [eM]) eM
    fun σ₄ z₄ H₄ M₄ own => tri_ite (fun _ => Tri.ret ⟨rfl, H₄⟩) fun ct => ?_
  refine seeds_tri (e := a.x.com.ents) (absurd · dm) _ σ₄ z₄ H₄ (M₄.bound G₃ b₃) (fun j hj => ?_) fun σ₅ z₅ H₅ M₅ sd => ?_
  · obtain ⟨_, R, κ', u, m', p, q⟩ := as j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2
    cases Hs.inj H₃.inv.sound p.view ps₃.view
    cases (ps₃.same H₃.inv p).1
    exact ⟨R, _, _, m', M₄.psent G₃ p, q.1, q.2.1⟩
  refine rinv_loc H₅ (AllQ.liftB (fun _ => .inl ⟨_, rfl⟩) _) (Post.picks _ _ _ _ _ _ _ _) fun o y₆ z₆ H₆ ag _ _ => ?_
  cases o with
  | none => exact Tri.ret ⟨rfl, H₆⟩
  | some L =>
    refine rinv_loc H₆ (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th y₇ z₇ H₇ hth g₇ _ => ?_
    obtain ⟨_, _, _, P₁, _, He₇, ph₇⟩ := A.here H₇
    obtain ⟨u1, u2, u3, u4, u5, -⟩ := He₇.up H₇.inv
    have sn := He₇.seen H₇.inv (ok := (· = .psi φ.I φ.M)) (Classical.not_not.1 ct) ni ⟨_, rfl, M₅.said _ own⟩ fun j hj q =>
      ⟨_, rfl, eM ▸ sd j (List.mem_filter.2 ⟨hj, q⟩)⟩
    have sp := speaks_v (u := z₇.w.2) u1 u2 u3 u4 ⟨ps.ok.1, sn⟩ (H₇.inv.same.tau ▸ ph₇.mu) (L := L)
      (by rw [He₇.wh.1, ← H₇.inv.same.tau]; exact ag.grow g₇)
    rw [u5, He₇.st] at sp
    refine He₇.speak H₇ sp nofun fun σ₈ W e₈ H₈ _ => ?_
    exact go_tri H₈ A r hth (picks_len ag) (by rw [e₈]; exact List.mem_cons_self)

end E2E.AR
