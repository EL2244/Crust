import Model.AR.TwH
import Model.AR.TwI
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {u u' : Msg}
  {m m' : Inner} {hs hs' : List Nat} {ρ ρ' : Rec K} {cur : Option (RProc K)}

theorem twOnePlace (B : Base c s x) (h : Core c s x P u ρ) (h' : Core c s x Q u' ρ') (e : ρ.rid = ρ'.rid) (ei : P.i = Q.i) :
    P.share = Q.share ∧ P.old = Q.old ∧ x.1.name P.sv = x.1.name Q.sv ∧
      (∀ j ∈ others c.U P, j ∉ keyPlaces (c.U.par P.hd) P.i → x.1.name (P.pk j) = x.1.name (Q.pk j)) ∧
      (P.hd.kind = .batch → Kin c.U x.1 P Q) := by
  obtain ⟨e1, e2, e3⟩ := twRid B.sound h h' e
  obtain ⟨_, ⟨a1, a2⟩, a3, _, a5⟩ := h.pr.static.one_draw B.sound (fun _ => B.one) h'.pr.static e1 e2 ei (e3 ei).1
  refine ⟨a1, a2, a3, a5, fun k => ?_⟩
  have pk : ∀ j ∈ others c.U P, x.1.name (P.pk j) = x.1.name (Q.pk j) := fun j hj => a5 j hj (by
    unfold keyPlaces; rw [show (c.U.par P.hd).kind = .batch from k]; nofun)
  have r := h.pr.rk; have r' := h'.pr.rk
  rw [← e1, ← ei, ← e] at r'
  exact ⟨pk, a3, rk_names r.1 r'.1 (fun e he => (r.2 e he).2) (fun e he => (r'.2 e he).2) fun j hj => pk j (partners_others hj)⟩
theorem others_swap (h : Static c s x P) (e : Q.hd = P.hd) (hj : Q.i ∈ others c.U P) : P.i ∈ others c.U Q :=
  List.mem_filter.2 ⟨e ▸ h.place, by have := (List.mem_filter.1 hj).2; simpa using fun a => by simp [a] at this⟩
theorem twOldPair (B : Base c s x) (h : Static c s x P) (h' : Static c s x Q) (e : P.hd = Q.hd) (en : P.name = Q.name)
    (hj : Q.i ∈ others c.U P) (hk : Q.i ∉ keyPlaces (c.U.par P.hd) P.i) : x.1.name (P.pk Q.i) = x.1.name (Q.pk P.i) := by
  obtain ⟨o, p1, p2, j0, e0, _, ne, _⟩ := old_case h hj hk
  have hi := others_swap h e.symm hj
  have hk' : P.i ∉ keyPlaces (c.U.par Q.hd) Q.i := by
    have lt : Q.i.val < 128 := by rw [e0]; exact j0.isLt
    unfold keyPlaces; rw [← e]
    cases k : (c.U.par P.hd).kind
    · exact absurd k o.1
    · nofun
    · have n := (h.ok.N_ok k).2.2.1
      have qs : Q.i ∈ (c.U.par P.hd).S := (List.mem_append.1 (List.mem_filter.1 hj).1).resolve_right fun q => by have := n _ q; omega
      dsimp only; rw [if_pos qs]; exact fun q => by have := n _ q; have := o.2; omega
  obtain ⟨o', q1, q2, _⟩ := old_case h' hi hk'
  obtain ⟨d, d1, d2, _, _, _, d5⟩ := (twIte.1 h.load).1 o
  obtain ⟨d', g1, g2, _, _, _, g5⟩ := (twIte.1 h'.load).1 o'
  rw [d5 _ hk, g5 _ hk', ← p2, ← q2]
  refine B.pair _ _ h.stands h'.stands d d1 d' g1 (Option.some.inj (d2.trans (en.trans g2.symm))) (by rw [p1, q1, e]) fun q => ?_
  have := (List.mem_filter.1 hj).2
  rw [← p2, ← q2, q] at this; simp at this
theorem Open.sent (h : Open c s x σ P m ρ) : ∃ hs, Sent c s x P m hs ρ ∧ Sealed c.U x P ∧ Anc σ P :=
  let ⟨hs, r⟩ := h.1; ⟨hs, r.sent, r.sealed, r.anc⟩
theorem Open.core' (h : Open c s x σ P m ρ) : ∃ u, Core c s x P u ρ := let ⟨_, a, _⟩ := h.sent; a.core'
theorem Known.reg (h : Known c cur s x σ Q m hs ρ) (hc : ∀ C, cur = some C → C.th ≠ P.th) (e : Q.th = P.th) :
    Reg c s x σ (x.1.name Q.sk) Q m hs ρ := h.resolve_right fun a => hc _ a.1 e
theorem Static.mate (h : Static c s x P) (r : Nat) : ∃ j ∈ peers c.U P.hd P.i r, (c.U.par P.hd).C j = false := hon_peer h.ok P.i r
/-- The sum of an honest place has a cold key. -/
theorem Base.not_gone (B : Base c s x) (h : Core c s x P u ρ) (sl : Sealed c.U x P) : ¬ Gone x (x.1.name P.sk) :=
  let ⟨j, a, b⟩ := hon_peer h.pr.static.ok P.i P.round; SealedAt.not_gone sl a ((twSays B h).cold j (peers_others a) b)
theorem Reg.not_gone {n} (B : Base c s x) (r : Reg c s x σ n Q m hs ρ) : ¬ Gone x n :=
  let ⟨_, co⟩ := r.sent.core'; r.name ▸ B.not_gone co r.sealed
theorem Reg.open (I : Inv0 c cur s x σ z) (r : Reg c s x σ (x.1.name Q.sk) Q m hs ρ) (h : (look σ.msgs (x.1.name Q.sk)).isSome) :
    Open c s x σ Q m ρ := by
  obtain ⟨m', hm⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨Q', _, ρ', r'⟩ := (I.true_msg _ _ hm).resolve_right (r.not_gone (twBase I))
  cases r.entry.symm.trans r'.entry
  exact ⟨⟨_, r⟩, by rw [(twOne (twBase I) r.sent r'.sent).2.1]; exact hm⟩
theorem Inv0.reg_of (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (sl : Sealed c.U x P) :
    ∃ Q m hs ρ', Reg c s x σ (x.1.name Q.sk) Q m hs ρ' ∧ x.1.name Q.sk = x.1.name P.sk ∧ Q.i = P.i ∧ Q.th = P.th := by
  obtain ⟨ids, l, e, mem⟩ := sl.isVk
  obtain ⟨ρ', hr⟩ := Option.isSome_iff_exists.1 (I.vk _ _ _ _ (e ▸ mem))
  obtain ⟨Q, m, hs, r⟩ := (I.recs _ _ hr).resolve_right fun q => (twBase I).not_gone h sl (e ▸ q.1)
  obtain ⟨_, _, e', _⟩ := r.sealed.isVk
  have := KN.vk.inj (r.name.symm.trans e')
  exact ⟨Q, m, hs, ρ', r.name ▸ r, r.name.trans e.symm, this.2.1.symm, this.1.symm⟩
theorem Core.round_le (h : Core c s x P u ρ) : P.round ≤ 28 := by
  have l := last_mid (c.U.par P.hd)
  rcases h.pr.shape with a | a | a <;> omega
theorem Open.to_top (h : Open c s x σ P m ρ) (hx : ρ.x ≠ none) : ∃ Q m' ρ', Top c s x σ Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i := by
  have go : ∀ n (P : RProc K) m ρ, Open c s x σ P m ρ → ρ.x ≠ none → 28 - P.round ≤ n →
      ∃ Q m' ρ', Top c s x σ Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i := by
    intro n
    induction n with
    | zero =>
      refine fun P m ρ h hx l => ⟨P, m, ρ, ⟨h, hx, fun Q _ _ o _ _ _ => ?_⟩, rfl, rfl⟩
      obtain ⟨_, a⟩ := o.core'
      have := a.round_le; omega
    | succ n ih =>
      intro P m ρ h hx l
      by_cases t : Top c s x σ P m ρ
      · exact ⟨P, m, ρ, t, rfl, rfl⟩
      · have : ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ ρ'.x ≠ none ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ P.round < Q.round := byContradiction fun q =>
          t ⟨h, hx, fun Q m' ρ' a w b d => Nat.le_of_not_lt fun e => q ⟨Q, m', ρ', a, w, b, d, e⟩⟩
        obtain ⟨Q, m', ρ', a, w, b, d, e⟩ := this
        obtain ⟨Q', m'', ρ'', f, g, k⟩ := ih Q m' ρ' a w (by omega)
        exact ⟨Q', m'', ρ'', f, g.trans b, k.trans d⟩
  exact go _ P m ρ h hx (Nat.le_refl _)
theorem Inv0.two_of (_ : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (a : Anc σ P) : ∃ Q, Two σ Q ρ.rid ∧ Q.p = P.p ∧ Q.hd = P.hd ∧
    Q.name = P.name ∧ Q.i = P.i ∧ Q.sv = P.sv ∧ Q.pk = P.pk ∧ Q.rk = P.rk ∧ Q.seeds = P.seeds :=
  let ⟨Q, a0, a1, a2, a3, a4, a5, a6⟩ := a; ⟨Q, ⟨a0, a5.trans h.pr.rid.1⟩, a1, a2, a3, a4, a6⟩
theorem Inv0.two_core (I : Inv0 c cur s x σ z) {rid} (h : Two σ Q rid) : ∃ P u ρ, Core c s x P u ρ ∧ P.round = 2 ∧ ρ.rid = rid ∧
    Q = { eraseP P with sk := Q.sk } := by
  obtain ⟨P, u, ρ, a, b, e⟩ := I.two Q h.1
  refine ⟨P, u, ρ, a, b, ?_, e⟩
  have := h.2; rw [e] at this
  exact Option.some.inj (a.pr.rid.1.symm.trans this)
theorem Inv0.engAt (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) : RunAt c s σ z ρ.rid P.hd P.name ∧
    ∃ ω p t, z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, p, t)) := by
  obtain ⟨_, _, _, ω, p, t, a, b, d⟩ := I.ridok _ h.pr.rid.2
  obtain ⟨_, _, e, _⟩ := h.pr.hrid
  cases e.inj I.sound a
  exact ⟨b, ω, p, t, d⟩
theorem Inv0.runAt (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) : RunAt c s σ z ρ.rid P.hd P.name := by
  exact (I.engAt h).1
theorem Inv0.partners (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (hk : AllTags x P P.th false (peers c.U P.hd P.i P.round)) :
    ∀ j ∈ peers c.U P.hd P.i P.round, if (c.U.par P.hd).C j then Hot x (x.1.name (P.pk j)) else
      ∃ Q m' hs' ρ', Known c cur s x σ Q m' hs' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j) := by
  intro j hj
  have B := twBase I
  have a := twSender I hk hj
  refine twIte.2 ⟨fun o => a.resolve_right fun ⟨Q, _, _, _, b, e, t, _⟩ => ?_,
    fun o => a.resolve_left fun v => v.not_cold ((twSays B h).cold j (peers_others hj) (Bool.eq_false_iff.2 o))⟩
  obtain ⟨_, b⟩ := b.sent.1.core'
  have := b.pr.static.hon
  rw [(twSame B.sound b h t).2.1, e, o] at this; cases this
theorem peers_mem {U : Setup} {hd : Head} {i i' j : Id} {r : Nat} (h : j ∈ peers U hd i r) (ne : j ≠ i') : j ∈ peers U hd i' r :=
  List.mem_filter.2 ⟨(List.mem_filter.1 h).1, by simpa using ne⟩
theorem peers_ne {U : Setup} {hd : Head} {i j : Id} {r : Nat} (h : j ∈ peers U hd i r) : j ≠ i := by simpa using (List.mem_filter.1 h).2
theorem Core.under (h : Core c s x P u ρ) (hr : 4 ≤ P.round) : ∃ P0 u0 ρ0 r sum rc, Core c s x P0 u0 ρ0 ∧ Got c x P0 r sum rc P.th ∧
    Sealed c.U x P0 ∧ (look x.1.opened (x.1.name P0.sk)).isSome ∧ ((∀ j ∈ peers c.U P.hd P.i P.round, j ∈ peers c.U P0.hd P0.i P0.round) ∧
      (¬ (P.hd.kind = .batch ∧ (c.U.par P.hd).k + 9 < P.round) → peers c.U P0.hd P0.i P0.round = others c.U P)) ∧ ρ0.x ≠ none ∧
    ρ0.rid = ρ.rid ∧ P0.i = P.i ∧ P0.hd = P.hd ∧ P0.sv = P.sv ∧ P0.pk = P.pk ∧ P0.rk = P.rk ∧ P0.seeds = P.seeds ∧
    P0.round + 1 = P.round := by
  obtain ⟨P0, u0, ρ0, r, sum, rc, c0, g, a1, a2, a3, _, _, a6, a7, a8, a9, b1, _⟩ := twBefore h (by omega)
  obtain ⟨sl, op⟩ := g.sum.resolve_left (by omega)
  have le : P0.round ≤ lastRound (c.U.par P0.hd) := by rw [a3]; rcases h.pr.shape with q | q | q <;> omega
  refine ⟨P0, u0, ρ0, r, sum, rc, c0, g, sl, op, ?_, ?_, a1, a2, a3, a6, a7, a8, a9, b1⟩
  · have n7 : ¬ (P0.hd.kind = .reshare ∧ P0.round = 7) := fun q => by rw [last_rs (R := c.U.par P0.hd) q.1] at le; omega
    refine ⟨fun j hj => (peers_listed n7).2 ⟨?_, a2 ▸ peers_ne hj⟩, fun n => ?_⟩
    · rw [a3]
      by_cases w : P.hd.kind = .reshare ∧ P.round = 7
      · rw [listed_eq fun q => by have := q.1.symm.trans w.1; cases this]; exact (List.mem_filter.1 (peers_others hj)).1
      · exact listed_anti (by omega) ((peers_listed w).1 hj).1
    · rw [peers_eq n7 fun q => n ⟨a3 ▸ q.1, by have := q.2; rw [a3] at this; omega⟩]; unfold others; rw [a2, a3]
  · rcases c0.pr.shape with q | q | q
    · omega
    · exact q.2.2.1
    · omega
theorem Inv0.all_openC (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (aw : WarmAt x P.th (some false)) (sl : Sealed c.U x P)
    (ho : (look x.1.opened (x.1.name P.sk)).isSome) (hr : 4 ≤ P.round ∨ P.hd.kind = .batch) (hc : ∀ C, cur = some C → C.th ≠ P.th)
    (hm : ∀ i ids l, (look x.1.opened (.vk P.th i false ids l)).isSome → (look σ.msgs (.vk P.th i false ids l)).isSome) {j : Id}
    (hj : j ∈ peers c.U P.hd P.i P.round) (hC : (c.U.par P.hd).C j = false) :
    ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j) := by
  have B := twBase I; have so := B.sound
  have pa := I.partners h (sl.allTags so ho)
  obtain ⟨Q, m', hs', ρ', k, rfl, et, en⟩ := (twIte.1 (pa j hj)).2 (by rw [hC]; decide)
  have r := k.reg hc et
  obtain ⟨_, cq⟩ := r.sent.core'
  have sm := twSame so cq h et
  have ak : AllTags x Q Q.th false (peers c.U Q.hd Q.i Q.round) := fun k hk => by
    by_cases ek : k = P.i
    · have nv : isVal (x.1.name (P.pk Q.i)) = false := by
        cases q : isVal (x.1.name (P.pk Q.i)); rfl; have := (h.pr.keyAt B (peers_others hj)).2.1 q; rw [hC] at this; cases this
      refine .inr ?_
      rw [ek, en, et, ← valAt_sec _ nv]; exact sl.sent _ hj
    have hk' : k ∈ peers c.U P.hd P.i P.round := peers_mem (by rw [← sm.2.1, ← sm.2.2.2.1]; exact hk) ek
    have sent : ∀ {K1 m1 h1 ρ1}, Known c cur s x σ K1 m1 h1 ρ1 → K1.i = k → K1.th = P.th → x.1.name (K1.pk Q.i) = x.1.name (Q.pk k) →
        (c.U.par Q.hd).C k = false → (look x.1.priv (x.1.name (Q.pk k), .vtag k Q.i Q.th false)).isSome := fun {K1 _ _ _} kk i1 t1 n1 o => by
      have rk := kk.reg hc t1
      obtain ⟨_, ck⟩ := rk.sent.core'
      have s1 := twSame so ck h t1
      have nv : isVal (x.1.name (Q.pk k)) = false := by
        cases q : isVal (x.1.name (Q.pk k)); rfl; have := (cq.pr.keyAt B (peers_others hk)).2.1 q; rw [o] at this; cases this
      have := rk.sealed.sent Q.i (by rw [s1.2.1, s1.2.2.2.1, i1]; exact peers_mem hj (peers_ne hk).symm)
      rwa [n1, i1, t1, ← et, valAt_sec _ nv] at this
    rcases hr with hr | hr
    · obtain ⟨Q0, _, _, _, _, _, c0, g0, l0, o0, pe, _, _, e2, e3, _, e4, _⟩ := cq.under (sm.2.2.2.1 ▸ hr)
      have p0 := I.partners c0 (l0.allTags so o0) k (pe.1 _ hk)
      rw [e4, e3, e2] at p0
      cases o : (c.U.par Q.hd).C k
      · obtain ⟨K0, _, _, _, k0, i0, t0, n0⟩ := (twIte.1 p0).2 (by rw [o]; decide)
        obtain ⟨K1, _, _, _, kk, i1, t1, _⟩ := (twIte.1 (pa k hk')).2 (by rw [← sm.2.1, o]; decide)
        obtain ⟨_, ck⟩ := kk.sent.1.core'; obtain ⟨_, c1⟩ := k0.sent.1.core'
        obtain ⟨K2, _, _, _, _, _, c2, g2, _, _, _, _, _, f2, f3, _, f4, _⟩ := ck.under ((twSame so ck h t1).2.2.2.1 ▸ hr)
        rw [t1, ← et] at g2
        have tw := (twTwinC' so c2 (fun _ => B.one) c1 (f2.trans (i1.trans i0.symm)) ((g2.prev so g0).trans t0.symm)).1
        have hq : Q.i ∈ others c.U K2 := List.mem_filter.2 ⟨by rw [f3, (twSame so ck cq (t1.trans et.symm)).2.1]; exact cq.pr.static.place,
          by rw [f2, i1]; simpa using (peers_ne hk).symm⟩
        exact .inr (sent kk i1 t1 (by rw [← f4, tw.pk _ hq, n0]) o)
      · exact SealedAt.warm r.sealed (et ▸ aw) hk ((twIte.1 p0).1 o)
    · have kb : ∀ i, keyPlaces (c.U.par P.hd) i = [] := fun i => by unfold keyPlaces; rw [show (c.U.par P.hd).kind = .batch from hr]
      cases o : (c.U.par Q.hd).C k
      · obtain ⟨K1, _, _, _, kk, i1, t1, _⟩ := (twIte.1 (pa k hk')).2 (by rw [← sm.2.1, o]; decide)
        obtain ⟨_, ck⟩ := kk.sent.1.core'
        have s1 := twSame so cq ck (et.trans t1.symm)
        exact .inr (sent kk i1 t1 (i1 ▸ (twOldPair B cq.pr.static ck.pr.static s1.2.1 s1.2.2.1 (i1 ▸ peers_others hk)
          (by rw [sm.2.1, kb]; nofun)).symm) o)
      · exact SealedAt.warm r.sealed (et ▸ aw) hk (B.known cq.pr.static (peers_others hk) (by rw [sm.2.1, kb]; nofun) o)
  obtain ⟨ids, l, e, _⟩ := r.sealed.isVk
  refine ⟨Q, m', ρ', r.open I ?_, rfl, et, en⟩
  have := r.sealed.opens so ak
  rw [e, et] at this ⊢; exact hm _ _ _ this

end E2E.AR
