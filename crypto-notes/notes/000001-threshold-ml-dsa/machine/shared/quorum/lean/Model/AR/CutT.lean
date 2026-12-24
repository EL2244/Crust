import Model.AR.CutDefs
import Model.AR.CutTA
import Model.AR.PsA
import Model.AR.FiC
import Model.AR.JnC
import Model.AR.AvA
import Model.AR.Box
/-! The true messages under the waiting sums of the party that is corrupted. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c c' : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ : Sh K} {z v : RW K} {P Q : RProc K} {u : Msg} {ρ : Rec K} {rid : Y}
attribute [local irreducible] form valV syms Par.out Par.send Par.conv

theorem tm_plan (T : Taught c p s x σ z v) (t : Two σ Q rid) {e} (he : e ∈ planS c.U σ.alts x.1 Q rid ++ (look σ.blk (rid, Q.i)).getD [])
    (hj : Q.i ∈ e.2.ends) (hp : partyAt Q.hd Q.i = p) : e.1 ∈ v.known := by
  obtain ⟨j, ej⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun j => decide (partyAt Q.hd j = p)).2 ⟨_, hj, decide_eq_true hp⟩)
  refine T.plans ((σ.num rid, j), e) (List.mem_append_left _ (List.mem_flatMap.2 ⟨Q, t.1, ?_⟩))
  rw [t.2]
  exact List.mem_filterMap.2 ⟨e, he, by rw [ej]; rfl⟩
/-- A shadow of round 2 holds the plan of P. -/
def CtPartySlot (c : Cx) (x : SB K) (σ : Sh K) (P : RProc K) (rid : Y) : Prop :=
  ∃ Q, Two σ Q rid ∧ Q.hd = P.hd ∧ Q.i = P.i ∧ planS c.U σ.alts x.1 Q rid = planS c.U σ.alts x.1 P rid
theorem tm_anc (h : Core c s x P u ρ) (a : Anc σ P) : CtPartySlot c x σ P ρ.rid := by
  obtain ⟨Q, a0, _, a2, _, a4, a5, _, a7, a8, _⟩ := a
  exact ⟨Q, ⟨a0, a5.trans h.pr.rid.1⟩, a2, a4, by unfold planS kix; rw [a2, a4, a5, a7, a8]⟩
theorem tm_keys (I : Inv0 c none s x σ z) (T : Taught c p s x σ z v) (h : Core c s x P u ρ) (hp : P.p = p) (a : CtPartySlot c x σ P ρ.rid) :
    ∀ d ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk, ∀ m, let k := gkey x.1 (x.1.name d.1) (fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2)
      (valAt x.1 k.1 k.2).isSome ∧ (readable k = true ∨ (k ∈ v.used → k ∈ v.known)) := fun d hd m => by
  have sy := I.says h
  obtain ⟨J, _, _, _, j4, _⟩ := sy.join
  have nd := fcalls_nodup sy.static.ok P.pk P.rk sy.rk.1
  refine ⟨?_, ?_⟩
  · rw [gkey_snd]; cases m
    · obtain ⟨_, a, _⟩ := (jn_val j4 nd hd).1; exact Option.isSome_iff_exists.2 ⟨_, a⟩
    · obtain ⟨_, a, _⟩ := (jn_val j4 nd hd).2; exact Option.isSome_iff_exists.2 ⟨_, a⟩
  · cases hc : (c.U.par P.hd).C (far P.i d)
    · obtain ⟨Q, t, e1, e2, e3⟩ := a
      rw [gkey_sec _ ((jn_call sy hd).2.2.1 (av_nonval I h (jn_call sy hd).1 hc))]
      refine .inr fun _ => tm_plan T t (List.mem_append_left _ (e3 ▸ plan_mem.2 ⟨d, hd, hc, m, rfl⟩)) ?_ (by rw [e1, e2, ← sy.static.party, hp])
      rw [e2]; unfold slotOf
      rcases (jn_call sy hd).2.1 with q | q <;> split <;> simp [Sl.ends, q.1, q.2]
    · exact (jn_readable I h (List.mem_filter.2 ⟨hd, hc⟩) m).imp_right fun g q => g.elim (fun g => absurd (T.zz.1 ▸ q) g) (T.old _)
theorem tm_may (I : Inv0 c none s x σ z) (h : Core c s x P u ρ) (hp : P.p = p) {d} (hd : d ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk) (q : KCall K) :
    MayKnow c p s x z (gkey x.1 (x.1.name d.1) q) := by
  by_cases e : (gkey x.1 (x.1.name d.1) q).1 = x.1.name d.1
  · exact .inr (.inr (.inr ⟨P, u, ρ, h, hp, .inl ⟨d, hd, e⟩⟩))
  · refine .inr (.inr (.inl ?_))
    revert e; cases x.1.name d.1 <;> intro e <;> first | exact absurd rfl e | skip
    unfold gkey at e ⊢; dsimp only at e ⊢
    cases o : x.1.owner _ q with
    | none => rw [o] at e; exact absurd rfl e
    | some n => have := (I.sound.own _ (owner_some o).1).1; dsimp only at this ⊢; simp [this]
/-- Blocks stand under seeds of the own sv. -/
theorem tm_under (h : Core c s x P u ρ) {e} (he : e ∈ blocksOf x.1 ρ ∨ e ∈ planB x.1 ρ) : (∃ q, e.1.1 = .der (x.1.name P.sv) q) ∧
    (e.1.2 = .wide ∨ ∃ r b i n, e.1.2 = .dither r b i n) ∧ P.i ∈ e.2.ends := by
  have d : e ∈ planD x.1 ρ.P ρ.rid → (∃ q, e.1.1 = .der (x.1.name P.sv) q) ∧ (e.1.2 = .wide ∨ ∃ r b i n, e.1.2 = .dither r b i n) ∧
      P.i ∈ e.2.ends := fun he => by
    rw [h.pr.entry] at he
    obtain ⟨⟨d, a⟩, m, rfl⟩ := List.mem_map.1 he
    obtain ⟨P0, _, _, _, _, _, se, st, _⟩ := h.pr.root
    exact ⟨⟨_, st.2.2.2.2.2.2.1 ▸ (se.2 a d (List.mem_zipIdx_iff_getElem?.1 m)).2⟩, .inr ⟨_, _, _, _, rfl⟩, List.mem_cons_self⟩
  have b : e ∈ planB x.1 ρ → (∃ q, e.1.1 = .der (x.1.name P.sv) q) ∧ (e.1.2 = .wide ∨ ∃ r b i n, e.1.2 = .dither r b i n) ∧
      P.i ∈ e.2.ends := fun he => by
    unfold planB at he; split at he
    · rename_i a ea
      obtain ⟨_, ⟨_, q⟩, _⟩ := tm_wide h ea
      rw [List.mem_singleton.1 he, h.pr.entry]; exact ⟨⟨_, q⟩, .inl rfl, List.mem_cons_self⟩
    · split at he
      · exact d he
      · cases he
  refine he.elim (fun he => ?_) b
  unfold blocksOf at he; split at he
  · exact b he
  · split at he
    · exact d he
    · cases he
theorem tm_root (a : Static c s x P) (b : Static c s x Q) (e : x.1.name P.sv = x.1.name Q.sv) : P.p = Q.p := by
  obtain ⟨_, _, _, _, _, _, a, _⟩ := a.draw
  obtain ⟨_, _, _, _, _, _, b, _⟩ := b.draw
  rw [a, b] at e; injection e with e; injection e with e; injection e
theorem tm_blocks (I : Inv0 c none s x σ z) (T : Taught c p s x σ z v) (h : Core c s x P u ρ) (hp : P.p = p) {e} (he : e ∈ blocksOf x.1 ρ)
    (hu : e.1 ∈ v.used) : e.1 ∈ v.known := by
  obtain ⟨⟨q, e1⟩, e2, _⟩ := tm_under h (.inl he)
  have own : ∀ {Q u' ρ' d}, Core c s x Q u' ρ' → d ∈ planB x.1 ρ' → d.1 = e.1 → Q.p = p := fun g m r => by
    obtain ⟨⟨_, a⟩, _⟩ := tm_under g (.inr m)
    rw [r, e1] at a; injection a with a
    rw [← hp]; exact (tm_root h.static g.static a).symm
  rcases I.used _ (T.zz.1 ▸ hu) with g | ⟨Q, r, _, g⟩ | ⟨⟨r, i⟩, l, g1, g2⟩ | ⟨Q, m, ρ', o, sd, g⟩
  · exact T.old _ g.1
  · obtain ⟨d, hd, g⟩ := List.mem_map.1 g
    obtain ⟨d', _, _, m, rfl⟩ := plan_mem.1 hd
    rw [← g] at e2
    exact (e2.elim (fcall_ne _ _ _ _ _).1 fun ⟨_, _, _, _, a⟩ => (fcall_ne _ _ _ _ _).2 _ _ _ _ a).elim
  · obtain ⟨Q, m, ρ', ⟨⟨_, rg⟩, _⟩, rfl, rfl, _, rfl⟩ := (I.blk r i l g1).1
    obtain ⟨d, hd, g⟩ := List.mem_map.1 g2
    obtain ⟨_, co⟩ := rg.sent.core'
    obtain ⟨A, t, a1, a2, _⟩ := tm_anc co rg.anc
    rw [← g]
    exact tm_plan T t (List.mem_append_right _ (by rw [a2, g1]; exact hd)) (a2 ▸ (tm_under co (.inr hd)).2.2)
      (by rw [a1, a2, ← co.static.party, own co hd g])
  · obtain ⟨⟨_, rg⟩, ms⟩ := o
    obtain ⟨d, hd, g⟩ := List.mem_map.1 g
    obtain ⟨_, co⟩ := rg.sent.core'
    rw [← g]
    refine T.plans ((σ.num ρ'.rid, ρ'.P.i), d) (List.mem_append_right _ (List.mem_flatMap.2 ⟨(x.1.name Q.sk, ρ'), mem_firsts.2 rg.entry, ?_⟩))
    rw [if_pos ⟨by rw [co.pr.entry]; exact own (Q := Q) co hd g, sd, by rw [ms]; rfl⟩]
    exact List.mem_map.2 ⟨d, hd, rfl⟩
theorem tm_same (h : Same x v) (l : List (GK K)) : Same x { v with known := l } := ⟨h.tau, h.rest, h.pend, h.fail, h.gamE, h.early⟩
theorem tm_view (I : Inv0 c none s x σ z) (T : Taught c p s x σ z v) (h : Core c s x P u ρ) (hp : P.p = p) (a : CtPartySlot c x σ P ρ.rid)
    {l bs} (st : CtStand x l bs) (hl : ∀ e ∈ l, e ∈ blocksOf x.1 ρ) :
    Tri c' No (.ret ()) (viewOf c.U v.x.1 P ρ.rid l) x v fun _ y w v' => y = x ∧ ∃ kn, w = ctV c.U P kn (omOf bs) ∧
      Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) kn ∧
      ∃ kl, v' = { v with known := kl ++ v.known } ∧ ∀ k ∈ kl, MayKnow c p s x z k := by
  have gd : ∀ (n : Nat) (h1 : n < l.length), look v.Γ l[n].1 = some (bs[n]'(st.1 ▸ h1)) := fun n h1 => by
    obtain ⟨⟨_, e1⟩, e2, _⟩ := tm_under h (.inl (hl _ (List.getElem_mem h1)))
    rw [← st.2 n _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem (st.1 ▸ h1))]
    have := T.same.gam l[n].1.1 l[n].1.2 (by rcases e2 with q | ⟨_, _, _, _, q⟩ <;> rw [q] <;> rfl)
      (.inl (by rcases e2 with q | ⟨_, _, _, _, q⟩ <;> rw [q] <;> rfl))
    exact this.trans (valAt_sec _ (by rw [e1]; rfl) _)
  unfold viewOf
  refine Tri.bindR (Tri.readS T.same (tm_keys I T h hp a)) fun kn v₁ ⟨f, kl, ev, hk⟩ => ?_
  subst ev
  refine Tri.bindR (Tri.looks (fun e : GK K × Sl => e.1) l fun e he => ⟨?_, .inr fun q => List.mem_append_right _ (tm_blocks I T h hp (hl e he) q)⟩)
    fun zs v₂ ⟨lz, hz, kl', ev, hk'⟩ => Tri.ret ⟨rfl, kn, ?_, f, kl' ++ kl, by rw [ev, List.append_assoc], fun k m => ?_⟩
  · obtain ⟨n, h1, rfl⟩ := List.getElem_of_mem he
    show (look v.Γ _).isSome = true; rw [gd n h1]; rfl
  · have : zs = bs := List.ext_getElem (lz.trans st.1.symm) fun n h1 h2 => by
      have := hz (l[n]'(lz ▸ h1), zs[n]) (List.mem_iff_getElem.2 ⟨n, by simp; omega, by simp⟩)
      exact Option.some.inj (this.symm.trans (gd n (lz ▸ h1)))
    rw [this]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨_, e, he, rfl⟩ := hk' k m; exact .inr (.inr (.inr ⟨P, u, ρ, h, hp, .inr ⟨e, hl e he, rfl⟩⟩))
    · obtain ⟨_, d, hd, _, rfl⟩ := hk k m; exact tm_may I h hp hd _
theorem tm_share {o w w'} (C : CorOut c p s x σ w o w') (st : Static c s x P) (hp : P.p = p) : shareOf c.U c.cap σ o (eraseP P) = P.share := by
  have ld := st.load
  show (if P.hd.kind ≠ .keygen ∧ P.i ∈ (c.U.par P.hd).S then (look o.2 (holderOf c.cap σ P.p P.name)).getD .nil else .nil) = _
  by_cases k : Old P
  · obtain ⟨d, a1, a2, _, a4, _⟩ := (twIte.1 ld).1 k
    rw [a4, ← a2, hp, C.disk d (hp ▸ a1)]; simp only [k.1, ne_eq, not_false_eq_true, true_and]; rfl
  · rw [(twIte.1 ld).2 k, if_neg fun q => k ⟨q.1, st.ok.S_old _ q.2⟩]

theorem true_msg_tri (K : Kem1) : StTrueMsg K := fun c p s x σ z o w v n P m hs ρ R _ C T rg hp _ => by
  obtain ⟨u, co, em, _⟩ := rg.sent.core
  obtain ⟨J, _, _, _, j4, _⟩ := co.pr.join
  obtain ⟨bs, st, e⟩ := tm_msg co rg.sent.round j4
  have eb : blocksOf v.x.1 ρ = blocksOf x.1 ρ := by unfold blocksOf planB planD; rw [jn_name T.same]
  unfold trueMsg
  refine Tri.get ?_
  rw [eb, co.pr.entry, tm_share C co.static hp]
  refine Tri.bindR (tm_view R.inv.toInv0 T co hp (tm_anc co rg.anc) st fun _ q => q) fun w v₁ ⟨kn, ew, f, kl, ev, hk⟩ => ?_
  rw [ew, f.fn rfl j4, e, ← em]
  refine Tri.bindR (Tri.sTagsR (c := c.add p) (P := P) (Pe := eraseP P) (ev ▸ tm_same T.same _) ⟨rfl, rfl, rfl⟩ rg.sent.tags)
    fun t v₂ ⟨e1, e2⟩ => Tri.ret ⟨rfl, by rw [e2], kl, e1.trans ev, hk⟩
theorem true_psi_tri (K : Kem1) : StTruePsi K := fun c p s x σ z v n ρ m R _ T rg hp => by
  obtain ⟨P, th, sk, ps, ⟨e1, e2, e3⟩, _, _, _, e4, e5, e6⟩ := rg
  obtain ⟨Q, _, ρ', _, _, _, St, er, tw⟩ := ps_partySlot R.inv ps
  obtain ⟨_, _, ρ₀, _, a, _, e0, ⟨kb, rd, _⟩, _⟩ := ps.rdy
  obtain ⟨_, co⟩ := a.core'
  obtain ⟨⟨_, rq⟩, _⟩ := St.top.1
  obtain ⟨_, cq⟩ := rq.sent.core'
  obtain ⟨A, t, a1, a2, a3⟩ := tm_anc cq rq.anc
  have q1 : Q.hd = P.hd := by rw [tw.rest]
  have q2 : Q.i = P.i := by rw [tw.rest]
  have partySlot : CtPartySlot c x σ P ρ₀.rid := by
    rw [e0, ← er]
    exact ⟨A, t, a1.trans q1, a2.trans q2, a3.trans (tw.toKin.planS q1 q2 (by rw [tw.rest]) (R.inv.toInv0.says co).rk.1 _ _)⟩
  obtain ⟨cs, ec⟩ := Option.ne_none_iff_exists'.1 fun q : P.cs = none => by have := co.pre_ba kb q; omega
  have ev : ∀ b, viewOf c.U b ρ.P ρ.κ.1 [] = viewOf c.U b P ρ₀.rid [] := fun b => by unfold viewOf; rw [e0, e1, e2, e3, e5]
  have et : toG c.U ρ.P .wListed = toG c.U P .wListed := by unfold toG RProc.at; rw [e2, e3]
  unfold truePsi
  refine Tri.get ?_
  rw [ev, et, e2, e3, e6, alone_out]
  refine Tri.bindR (tm_view (bs := []) R.inv.toInv0 T co (e4 ▸ hp) partySlot ⟨rfl, fun _ _ _ q => nomatch q⟩ fun _ q => nomatch q)
    fun w v₁ ⟨kn, ew, f, kl, ev, hk⟩ => ?_
  have ey : form c.E P.out Vec.nil.sec (.psi ρ.κ.2.2.1 (ρ.κ.2.2.2.drop 32)) = m.1.ent := by rw [ps.ent]; unfold form; rfl
  dsimp only
  rw [ew, ← (tm_post co f cs ec).1, ey]
  refine Tri.bindR (Tri.sTagsR (c := c.add p) (P := P) (Pe := ρ.P) (ev ▸ tm_same T.same _) ⟨e1, e2, e3⟩ ps.tags)
    fun t v₂ ⟨g1, g2⟩ => Tri.ret ⟨rfl, Prod.ext (by rw [ps.ent]) (by rw [g2]), kl, g1.trans ev, hk⟩

end E2E.AR
