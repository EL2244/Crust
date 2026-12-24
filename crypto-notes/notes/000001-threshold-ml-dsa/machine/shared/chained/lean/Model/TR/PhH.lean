import Model.TR.PhG
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem Here.batch (He : Here c s x σ z P rid cs k Q m ρ P' cm) : P.hd.kind = .batch := He.eqs.2.1 ▸ He.partySlot.batch
theorem ph_atB (hb : P.hd.kind = .batch) : (P.at c.U).G = (c.U.par P.hd).S ∧ (P.at c.U).f = (c.U.par P.hd).f := by
  unfold RProc.at; rw [hb]; exact ⟨rfl, rfl⟩
theorem tags_tri (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) {J : List Nat} {M : Bytes} {th : Y} {pcs : List Common}
    {nm : Tn} {v : Vec} {w : Id → Vec} (hw : ∀ j, w j = tval (P.at c.U).f nm v j) (hc : PChain x P.th J M pcs th)
    (hb : ((rid, P.th, J, M), P.i) ∈ σ.beg) (hv : PEnt σ (rid, P.th, J, M) P.i pcs.length v) (h0 : pcs = [] → nm = .sign)
    (h1 : pcs ≠ [] → (rid, P.th, J, M) ∈ σ.lau)
    (h2 : (rid, P.th, J, M) ∈ σ.lau → ∀ j ∈ (c.U.par P.hd).S, j ≠ P.i →
      (⟨σ.num rid, nm, P.i, j, (cs, some (J, M, pcs)), tval (c.U.par P.hd).f nm v j⟩ : PTag) ∈ z.w.1.tags)
    {kk : List (Id × Bytes) → BP K γ} {k' : List (Id × Bytes) × List (GK K) → TR.M K δ}
    (hk : ∀ tg y z' l, RInv c s y { σ with shown := l ++ σ.shown } z' → Grow x y → Tri c F (kk tg) (k' (tg, l)) y z' S) :
    Tri c F ((tagsFor c.U P th nm w).bind kk) ((sTags c.U (eraseP P) th (toG c.U (eraseP P) nm) v).bind k') x z S := by
  obtain ⟨eG, ef⟩ := ph_atB (c := c) He.batch
  have ts : ∀ e ∈ toG c.U P nm, e.1 = nm ∧ e.2 ∈ (c.U.par P.hd).S ∧ e.2 ≠ P.i := fun e he => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, eG ▸ (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2⟩
  rw [tagsFor_eq c.U P th nm v w hw]
  refine Tri.bindL (Tri.mkTags H.inv.same H.inv.sound) fun tg y z' ⟨B, _, _, en, tg1, np⟩ => ?_
  have nn : y.1.name = x.1.name := by funext a; unfold ISt.name; rw [en]
  have ew : z'.w.1 = z.w.1 := by rw [B.w]
  refine Tri.bindR (R := fun u z'' => z'' = z' ∧ u = (tg, (toG c.U P nm).map fun e =>
    ((y.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)) : GK K)))
    (Tri.sTagsR (P := P) (Pe := eraseP P) (tl := toG c.U P nm) B.same ⟨rfl, rfl, rfl⟩ tg1) fun u z'' ⟨e1, e2⟩ => ?_
  rw [e1, e2]
  refine hk tg y z' _ (H.phBox B _ (fun a ha => ?_) (np.mono fun a ⟨e, he, ea⟩ => ?_)) B.grow
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj' : j < tg.length := tg1.1 ▸ hj
    obtain ⟨u, a, _⟩ := tg1.2 ((toG c.U P nm)[j], tg[j]) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
    rw [a]; rfl
  · subst ea
    refine ⟨nofun, nofun, fun nm' i j th' v' eq => .inr (.inl ⟨List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩), ?_⟩), nofun, nofun⟩
    cases eq
    obtain ⟨t1, t2, t3⟩ := ts e he
    obtain ⟨q1, q2, -⟩ := He.eqs
    have G := H.inv.toInv0.ground
    have Mo := B.mono (σ := σ) (.refl s) σ.w List.prefix_rfl ((toG c.U P nm).map fun e =>
      (y.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)))
    have er := He.hrid
    subst er
    exact ⟨Q, m, ρ, cm, (ρ.rid, P.th, J, M), pcs, v, Mo.opn G He.partySlot.top.1, rfl, q1, He.partySlot.round, He.partySlot.batch, Mo.last G He.partySlot.last,
      q2 ▸ t2, t3, nn ▸ (He.pk _ t2 t3).1, hc.grow B.grow, hb, hv, by rw [q2, ef], t1 ▸ h0, h1,
      fun e0 => by rw [ew, t1, ← He.hcs, ef]; exact h2 e0 _ t2 t3⟩

theorem ph_org (H : RInv c s x σ z) {t : Y} {J M pcs th} (hc : PChain x t J M pcs th) {key nm j i v}
    (e : (look x.1.priv (key, .echo nm j i th v)).isSome) :
    ((key, .echo nm j i th v) ∈ σ.shown ∧ PhTag c s x σ z key nm j i th v) ∨ PEcho c s x σ key nm j i th v := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 e
  refine (H.inv.echo _ _ _ _ _ _ _ e).resolve_left fun ⟨R, a, hs, b, kn, _, et, _⟩ => ?_
  have sn := kn.sent.1
  obtain ⟨_, co⟩ := sn.core'
  have sy := H.inv.toInv0.says co
  have ne : csOf R ≠ [] := fun q => by have := sy.round; have := sn.round; rw [q] at *; simp at *; omega
  have ch := sy.chain ne
  split at ch
  · exact ChainB.not_p H.inv.sound (et ▸ ch) hc
  · exact Chain.not_p H.inv.sound (et ▸ ch) hc
def Stand (c : Cx) (y : SB K) (P : RProc K) (th : Y) (nm : Tn) (e : Id → Vec) : Prop :=
  ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, j ≠ P.i → ∃ key, (look y.1.priv (key, .echo nm j P.i th (e j))).isSome
/-- The tags that were formed when a phase began are shown. -/
def Shows (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (P : RProc K) (th : Y) (nm : Tn) : Prop :=
  ∀ j v, PEcho c s x σ (x.1.name (P.pk j)) nm j P.i th v → (x.1.name (P.pk j), .echo nm j P.i th v) ∈ σ.shown
theorem checks_tri (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) {J M th pcs} (hc : PChain x P.th J M pcs th) {nm : Tn}
    (hs : Shows c s x σ P th nm) {e : Id → Vec} {tags : Id → Bytes} {kk : (Id → Bool) → BP K γ} {k' : (Id → Bool) → TR.M K δ}
    (hk : ∀ ok y z', RInv c s y σ z' → ((∀ j ∈ (c.U.par P.hd).S, j ≠ P.i → ok j = true) → Stand c y P th nm e) →
      Tri c F (kk ok) (k' ok) y z' S) :
    Tri c F ((checks P.pk P.i th nm (P.at c.U).G e tags).bind kk)
      ((loc c.cd c.nk c.cm σ (checks P.pk P.i th nm (P.at c.U).G e tags)).bind k') x z S := by
  refine Tri.bind ((Tri.checks (D := No) H.inv.same H.inv.sound H.inv.shown fun j _ _ e => (ph_org H hc e).elim (·.1) (hs _ _)).mono (fun _ _ _ _ a => a) nofun)
    fun ok y ok' z' ⟨e, B, _, ep, _, _, hq⟩ => ?_
  subst e
  refine hk ok' y z' (H.both B (NewP.of_eq ep _)) fun all j hj ne => ⟨x.1.name (P.pk j), ?_⟩
  obtain ⟨j1, j2⟩ := tw_mem_hon.1 hj
  rw [ep]
  refine hq j (all j j1 ne) ?_
  cases e : isVal (x.1.name (P.pk j)) with
  | false => rfl
  | true => rw [(He.pk j j1 ne).2 e] at j2; cases j2
theorem ok_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) {v : Verdict} {kk : (Id → Vec) → RP K} {k' : (Id → Vec) → SP K}
    (hk : ∀ e, v = .ok e → Tri c (Lost c.U) (kk e) (k' e) x z (Rel c)) :
    Tri c (Lost c.U) (ronOk s h P v kk) (sOk σ h (eraseP P) v k') x z (Rel c) := by
  cases v with
  | ok e => exact hk e rfl
  | drop => exact Tri.ret ⟨rfl, H.drop hP⟩
  | complain j => exact Tri.ret ⟨rfl, H.drop hP⟩
theorem echo_tri (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (He : Here c s x σ z P rid cs k Q m ρ P' cm) {J M th pcs}
    (hc : PChain x P.th J M pcs th) {nm : Tn} (hs : Shows c s x σ P th nm) {sent : Vec} {len : Nat × Nat} {r : RReply} {kk : (Id → Vec) → RP K}
    {k' : (Id → Vec) → Priv → SP K}
    (hk : ∀ ok y z', RInv c s y σ z' → Clean (c.U.par P.hd).S r.x.com →
      (P.at c.U).echo [] nm sent len (· = .none) ⟨r.x.com, { r.x.prv with ok := ok }⟩ = .ok r.x.com.ents → Stand c y P th nm r.x.com.ents →
      Tri c (Lost c.U) (kk r.x.com.ents) (k' r.x.com.ents { r.x.prv with ok := ok }) y z' (Rel c)) :
    Tri c (Lost c.U) (echoIn c.U s h P th nm sent len r kk) (sEcho c.cd c.U c.nk c.cm σ h (eraseP P) th nm sent len r k') x z (Rel c) := by
  have eG := (ph_atB (c := c) He.batch).1
  unfold echoIn sEcho
  refine checks_tri H He hc hs fun ok y z' H' st => ?_
  by_cases cl : Clean (P.at c.U).G r.x.com
  case neg => rw [if_pos cl, if_pos (show ¬ Clean ((eraseP P).at c.U).G _ from cl)]; exact Tri.ret ⟨rfl, H'.drop hP⟩
  rw [if_neg (not_not_intro cl), if_neg (not_not_intro (show Clean ((eraseP P).at c.U).G _ from cl))]
  refine ok_tri H' hP fun e v => ?_
  have j := ph_judge.1 v
  cases j.2.2.2
  exact hk ok y z' H' (eG ▸ cl) v (st fun a ha ne => (j.2.1 a (eG ▸ ha) ne).1)

theorem radm_tri (H : RInv c s x σ z) {nm : Y} {M : Bytes} {kk : Bool → BP K γ} {k' : Bool → TR.M K δ}
    (hk : ∀ o y z', RInv c s y σ z' → (o = true → Fits s P.p nm M) → Tri c F (kk o) (k' o) y z' S) :
    Tri c F ((radmits s P k nm M).bind kk) ((loc c.cd c.nk c.cm σ (radmits σ.w (eraseP P) k nm M)).bind k') x z S := by
  rw [H.shadow, show radmits (erase s) (eraseP P) k nm M = radmits s P k nm M from rfl]
  refine rinv_loc (R := fun o _ => o = true → Fits s P.p nm M) H ?_ ?_ fun o y z' a b _ _ => hk o y z' a b
  · unfold radmits; dsimp only; split
    · exact (AllQ.hashP (.inr ⟨_, rfl⟩)).map _
    · trivial
  · unfold radmits; dsimp only; split
    · rename_i e; exact fun _ _ _ => .inr e
    · refine Post.ret fun e => .inl ?_
      obtain ⟨a, a1, -, a2, -⟩ := _root_.of_decide_eq_true e
      exact a2 ▸ H.inv.appr _ a1

theorem PPartySlot.phase (St : PPartySlot c s x σ z Q m ρ P' cm k) {κ : Kap} (hl : κ ∈ σ.lau) (e : κ.1 = ρ.rid) :
    ∃ φ, P'.phases[(σ.lau.filter (·.1 = κ.1)).idxOf κ]? = some φ ∧ PhIdeal c x σ z Q P' k (csOf Q ++ [cm]) κ φ ∧
      (σ.lau.filter (·.1 = ρ.rid))[(σ.lau.filter (·.1 = κ.1)).idxOf κ]? = some κ := by
  have mem : κ ∈ σ.lau.filter (·.1 = κ.1) := List.mem_filter.2 ⟨hl, by simp⟩
  have lt := List.idxOf_lt_length_of_mem mem
  have l2 : (σ.lau.filter (·.1 = κ.1)).idxOf κ < P'.phases.length := by rw [St.phs.2.1, ← e]; exact lt
  have u : (σ.lau.filter (·.1 = ρ.rid))[(σ.lau.filter (·.1 = κ.1)).idxOf κ]? = some κ := by
    rw [← e, List.getElem?_eq_getElem lt, List.getElem_idxOf]
  exact ⟨_, List.getElem?_eq_getElem l2, St.phs.2.2 _ κ _ u (List.getElem?_eq_getElem l2), u⟩
theorem PPartySlot.tag (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) {κ : Kap} {φ : Phase} {t : Nat} (hφ : P'.phases[t]? = some φ)
    (hκ : (σ.lau.filter (·.1 = ρ.rid))[t]? = some κ) (ph : PhIdeal c x σ z Q P' k (csOf Q ++ [cm]) κ φ) {r : Nat} (hr : r ≤ φ.cs.length ∧ r ≤ 2)
    {v : Vec} (hv : PEnt σ κ Q.i r v) {j : Id} (hj : j ∈ (c.U.par Q.hd).S) (ne : j ≠ Q.i) :
    (⟨σ.num ρ.rid, phName φ r, Q.i, j, (csOf Q ++ [cm], some (κ.2.2.1, κ.2.2.2, φ.cs.take r)), tval (c.U.par Q.hd).f (phName φ r) v j⟩ : PTag) ∈
      z.w.1.tags := by
  have := I.ptags _ _ P' St.up.here St.hs t κ φ _ hκ hφ St.up.cs j (St.par ▸ hj) ne r v hr hv
  rwa [ph.head.1, ph.head.2.1, St.par] at this

end E2E.TR
