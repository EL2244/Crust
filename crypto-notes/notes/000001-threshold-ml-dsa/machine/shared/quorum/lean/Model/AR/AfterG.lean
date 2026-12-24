import Model.AR.AfterI
/-! Plans and planned answers after a corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {p : Party} {s : RWorld K} {x w : SB K} {L : AK.LSt K} {σ : Sh K} {z v : RW K} {o : Shown}
  {ms : List (KN K × Inner)} {P Q : RProc K} {u : Msg} {ρ : Rec K} {m : Inner}

namespace Carry
variable (F : Carry c p s x L σ z o ms v)
include F
theorem sub {hd : Head} {l j} (a : j ∈ ((c.U.add p).par hd).hon l) : j ∈ (c.U.par hd).hon l :=
  tw_mem_hon.2 ⟨(tw_mem_hon.1 a).1, C_less F.can (tw_mem_hon.1 a).2⟩
theorem alts {rid j} (t : Two (purge (c.U.add p) σ x.1 p ms) Q rid) (hj : j ∈ others c.U Q) (h : ((c.U.add p).par Q.hd).C j = false) :
    ((rid, x.1.name (Q.pk j)) ∈ (purge (c.U.add p) σ x.1 p ms).alts ↔ (rid, x.1.name (Q.pk j)) ∈ σ.alts) ∧
      kix (purge (c.U.add p) σ x.1 p ms).alts x.1 Q j = kix σ.alts x.1 Q j := by
  obtain ⟨t0, n⟩ := two' t
  have nv : isVal (x.1.name (Q.pk j)) = false := by
    obtain ⟨P, _, _, co, _, _, e⟩ := F.inv.two_core t0
    rw [e] at hj h ⊢
    exact Bool.eq_false_iff.2 fun q => Bool.eq_false_iff.1 (C_less F.can h) (((F.inv.says co).pk j hj).2.1 q)
  have := idx_map (fun e : Y × KN K => if ∃ Q ∈ σ.two, Q.p ≠ p ∧ Q.rid = some e.1 ∧ ∃ j ∈ keyPlaces ((c.U.add p).par Q.hd) Q.i,
      ((c.U.add p).par Q.hd).C j = false ∧ e.2 = x.1.name (Q.pk j) then e else (e.1, .val [])) (rid, x.1.name (Q.pk j)) σ.alts fun e he => by
    split <;> rename_i q
    · exact Iff.rfl
    · refine ⟨fun k => ?_, fun k => absurd ⟨Q, t0.1, n, by rw [k]; exact t0.2, j,
        ((F.inv.alts.2.2 Q rid t0 j hj (C_less F.can h)).1 (k ▸ he)).1, h, by rw [k]⟩ q⟩
      rw [← show KN.val [] = x.1.name (Q.pk j) from congrArg Prod.snd k] at nv; cases nv
  refine ⟨this.1, ?_⟩
  unfold kix; rw [t0.2]; dsimp only [Option.getD_some, purge]
  rw [this.2]; simp only [this.1]
theorem reads {rid y} (t : Two (purge (c.U.add p) σ x.1 p ms) Q rid) (a : y.2.2.1 ∈ ((c.U.add p).par Q.hd).hon (c.U.par Q.hd).places)
    (b : y.2.2.2 ∈ ((c.U.add p).par Q.hd).hon (c.U.par Q.hd).places) (n : y.2.2.1 ≠ y.2.2.2) :
    Reads Q.i (kix (purge (c.U.add p) σ x.1 p ms).alts x.1 Q) y ↔ Reads Q.i (kix σ.alts x.1 Q) y := by
  refine and_congr_right fun r => ?_
  split <;> rename_i q
  · rw [(F.alts t (List.mem_filter.2 ⟨(tw_mem_hon.1 b).1, by simpa [← q] using n.symm⟩) (tw_mem_hon.1 b).2).2]
  · rw [(F.alts t (List.mem_filter.2 ⟨(tw_mem_hon.1 a).1, by simpa using q⟩) (tw_mem_hon.1 a).2).2]
theorem callHot (co : Core c s x P u ρ) (e : P.p = p) {d} (hd : d ∈ calls c.U P) : Hot (setL x L) (x.1.name d.1) := by
  obtain ⟨a1, _, a3, a4⟩ := call_name (P := P) (F.inv.says co).rk hd
  have h := F.keyHot co e a1
  cases k : isVal (x.1.name (P.pk (far P.i d)))
  · rw [a4 k]; unfold keyN; split <;> exact h
  · exact .ofVal (a3.trans k)
theorem rkQ {rid} (t : Two σ Q rid) : ∃ P u ρ, Core c s x P u ρ ∧ ρ.rid = rid ∧ P.p = Q.p ∧ P.hd = Q.hd ∧ P.i = Q.i ∧ ∀ d ∈ calls c.U Q,
    far Q.i d ∈ others c.U Q ∧ ((d.2.2.1 = Q.i ∧ d.2.2.2 = far Q.i d) ∨ (d.2.2.1 = far Q.i d ∧ d.2.2.2 = Q.i)) ∧
      (Q.p = p → Hot (setL x L) (x.1.name d.1)) := by
  obtain ⟨P, u, ρ, co, _, rfl, e⟩ := F.inv.two_core t
  rw [e]
  refine ⟨P, u, ρ, co, rfl, rfl, rfl, rfl, fun d hd => ?_⟩
  obtain ⟨a1, a2, _⟩ := call_name (P := P) (F.inv.says co).rk hd
  exact ⟨a1, a2, fun k => F.callHot co k hd⟩
theorem plan {rid e} (t : Two (purge (c.U.add p) σ x.1 p ms) Q rid) :
    e ∈ planS (c.U.add p) (purge (c.U.add p) σ x.1 p ms).alts x.1 Q rid ↔ ∃ d ∈ calls c.U Q, ((c.U.add p).par Q.hd).C (far Q.i d) = false ∧
    ∃ m, e = (keyOfC x.1 rid m d, slotOf m (kix σ.alts x.1 Q (far Q.i d)) d) := by
  obtain ⟨_, _, _, _, _, _, _, _, f⟩ := F.rkQ (two' t).1
  exact plan_mem.trans (exists_congr fun d => and_congr_right fun hd => and_congr_right fun g => by rw [(F.alts t (f d hd).1 g).2])
theorem planU (co : Core c s x P u ρ) (e : P.p = p) {k} (hk : k ∈ planB x.1 ρ ∨ k ∈ planD x.1 ρ.P ρ.rid) : Hot (setL x L) k.1.1 := by
  have sv := F.svHot co.static e
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := (F.inv.says co).rid
  rcases hk with hk | hk
  · rcases av_planB F.inv.base co hk with ⟨d, a, rfl⟩ | ⟨_, _, _, a, d, _, b, rfl⟩
    · dsimp only; rw [(av_seedN co a).1]; exact sv
    · dsimp only; rw [(sd.2 _ _ b).2]; exact sv
  · rw [(F.inv.says co).entry] at hk
    obtain ⟨a, d, b, rfl⟩ := av_planD.1 hk
    dsimp only; rw [(sd.2 _ _ b).2]; exact sv
theorem taughtQ {rid e j} (t : Two σ Q rid) (he : e ∈ planS c.U σ.alts x.1 Q rid ∨ ∃ l, look σ.blk (rid, Q.i) = some l ∧ e ∈ l)
    (hj : j ∈ e.2.ends) (h : partyAt Q.hd j = p) : e.1 ∈ v.known := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun j => decide (partyAt Q.hd j = p)).2 ⟨j, hj, decide_eq_true h⟩)
  refine F.cut.known.2.1 ((σ.num rid, a), e) (List.mem_append_left _ (List.mem_flatMap.2 ⟨Q, t.1, ?_⟩))
  rw [t.2]; dsimp only [Option.getD_some]
  exact List.mem_filterMap.2 ⟨e, List.mem_append.2 (he.imp_right fun ⟨l, b, d⟩ => by rw [b]; exact d), by rw [ha]; rfl⟩
theorem taughtW (g : Open c s x σ P m ρ) (q : P.p = p) (sd : ρ.seed ≠ none) {e} (he : e ∈ planB x.1 ρ) : e.1 ∈ v.known := by
  obtain ⟨_, co⟩ := g.core'; obtain ⟨_, r⟩ := g.1
  refine F.cut.known.2.1 ((σ.num ρ.rid, ρ.P.i), e) (List.mem_append_right _ (List.mem_flatMap.2 ⟨(x.1.name P.sk, ρ), mem_firsts.2 r.entry, ?_⟩))
  rw [if_pos ⟨by rw [(F.inv.says co).entry]; exact q, sd, by rw [g.2]; rfl⟩]
  exact List.mem_map_of_mem he
theorem invG : InvG (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) { v with x := w } := by
  have I := F.inv; obtain ⟨u1, u2⟩ := F.cut.zz; obtain ⟨k1, -, k2⟩ := F.cut.known
  have bad : ∀ {k : GK K}, (∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ calls c.U Q, (Q.p = p ∨ ((c.U.add p).par Q.hd).C (far Q.i e) = true) ∧
      k = keyOfC x.1 rid m e) → Hot (setL x L) k.1 ∨ ∃ Q rid m, Two (purge (c.U.add p) σ x.1 p ms) Q rid ∧ ∃ e ∈ calls c.U Q,
      ((c.U.add p).par Q.hd).C (far Q.i e) = true ∧ k = keyOfC x.1 rid m e :=
    fun ⟨Q, rid, m, t, e, a, b, d⟩ => (Classical.em (Q.p = p)).imp
      (fun q => let ⟨_, _, _, _, _, _, _, _, f⟩ := F.rkQ t; d ▸ (f e a).2.2 q) fun q => ⟨Q, rid, m, twoF t q, e, a, b.resolve_left q, d⟩
  have up : ∀ {hd j}, (c.U.par hd).C j = true → ((c.U.add p).par hd).C j = true := fun a => (C_add F.can).2 (.inl a)
  have slot : ∀ {P u ρ R ω' q' t'}, Core c s x P u ρ → P.p ≠ p → v.w.2.2.2[σ.num ρ.rid]? = some (some (R, ω', q', t')) → ∀ e ∈ planB x.1 ρ,
      (∀ R ω q t, z.w.2.2.2[σ.num ρ.rid]? = some (some (R, ω, q, t)) →
        q.b P.i = true ∧ ∃ y, look z.Γ e.1 = some y ∧ Has e.2 ω y ∧ look σ.rest e.1 = some (blank e.2 y)) →
      q'.b P.i = true ∧ ∃ y, look v.Γ e.1 = some y ∧ Has e.2 ω' y ∧ look σ.rest e.1 = some (blank e.2 y) := fun co n a e he f => by
    obtain ⟨hd, _, _, ω, q, t, r, rfl, b, E⟩ := F.engB co.pr.rid.2 a
    obtain ⟨f1, y, f2, f3, f4⟩ := f _ _ _ _ b
    obtain rfl := F.head co r
    refine ⟨(E.b _ ((co.static.lasts F.can).2 n)).trans f1, y, u2 ▸ f2, E.has _ _ ?_ f3, f4⟩
    rcases av_planB I.base co he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> exact f1
  refine { alts := ⟨Nat.le_trans (Nat.le_of_eq (List.length_map _)) I.alts.1, fun e he => ?_, fun Q rid t j hj g =>
             (F.alts t hj g).1.trans (I.alts.2.2 Q rid (two' t).1 j hj (C_less F.can g))⟩
           eng := fun Q rid t => ?_, pins := fun rid hr R ω' q' t' e => ?_, blk := fun rid i l a => ?_, blk_of := fun P m ρ g r b => ?_
           wides := fun P m ρ g r e he => ?_, used := fun k a => ?_, known := fun k a => ?_
           taught := ⟨fun rid b k a g => k1 _ (I.taught.1 rid b k (u1 ▸ a) g), fun rid i a l ⟨P, m, ρ, g, r⟩ b e he q =>
             k1 _ (I.taught.2 rid i a l ⟨P, m, ρ, (F.opn' g).1, r⟩ (purge_blk.1 b).1 e he q)⟩ }
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
    split <;> rename_i q
    · obtain ⟨Q, q1, q2, q3, j, q4, q5, q6⟩ := q
      exact .inr ⟨Q, j, twoF ⟨q1, q3⟩ q2, q6, q4, q5⟩
    · exact .inl rfl
  · obtain ⟨t0, n⟩ := two' t
    obtain ⟨a, ω, q, t₁, b, d, f⟩ := I.eng Q rid t0
    obtain ⟨P, _, _, co, rfl, e1, e2, e3, cl⟩ := F.rkQ t0
    obtain ⟨ω', q', t', b', E⟩ := F.engC co (e2 ▸ b)
    have me : Q.i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places := by rw [← e2, ← e3]; exact tw_mem_hon.2 ⟨co.static.place, co.static.hon⟩
    refine ⟨F.runAt a, ω', q', t', by rw [← e2]; exact b', fun y r a1 a2 a3 =>
      (E.s y).1 (d y ((F.reads t a1 a2 a3).1 r) (F.sub a1) (F.sub a2) a3), fun e he => ?_⟩
    obtain ⟨k, hw, g, m, rfl⟩ := (F.plan t).1 he
    obtain ⟨f1, y, f2, f3, f4⟩ := f _ (plan_mem.2 ⟨k, hw, C_less F.can g, m, rfl⟩)
    refine ⟨u1 ▸ f1, y, u2 ▸ f2, E.has _ _ ?_ f3, f4⟩
    obtain ⟨c1, c2, _⟩ := cl k hw
    have fa := tw_mem_hon.2 ⟨(List.mem_filter.1 c1).1, C_less F.can g⟩
    have ne : far Q.i k ≠ Q.i := by simpa using (List.mem_filter.1 c1).2
    have : q.s (kix σ.alts x.1 Q (far Q.i k), k.2.1, k.2.2.1, k.2.2.2) = true := d _ ⟨c2.imp And.left And.right, rfl⟩
      (c2.elim (fun r => r.1 ▸ me) fun r => r.1 ▸ fa) (c2.elim (fun r => r.2 ▸ fa) fun r => r.2 ▸ me)
      (c2.elim (fun r h => ne (r.2.symm.trans (h.symm.trans r.1))) fun r h => ne (r.1.symm.trans (h.trans r.2)))
    cases m <;> exact this
  · obtain ⟨hd, _, _, ω, q, t, r, rfl, b, E⟩ := F.engB hr e
    obtain ⟨p1, p2⟩ := I.pins rid hr _ _ _ _ b
    have key : ∀ {Q}, Two σ Q rid → Q.hd = hd ∧ (c.U.par hd).C Q.i = false ∧ (((c.U.add p).par hd).C Q.i = false ↔ Q.p ≠ p) := fun t => by
      obtain ⟨P, _, _, co, rfl, e1, e2, e3, _⟩ := F.rkQ t
      obtain rfl := F.head co r
      rw [← e1, ← e2, ← e3]; exact ⟨rfl, co.static.hon, co.static.lasts F.can⟩
    refine ⟨fun y a a1 a2 a3 => ?_, fun i => ?_⟩
    · obtain ⟨Q, t, rd⟩ := p1 y ((E.s y).2 a (tw_mem_hon.1 a1).2 (tw_mem_hon.1 a2).2) (F.sub a1) (F.sub a2) a3
      obtain ⟨rfl, -, k⟩ := key t
      have t' := twoF (U := c.U.add p) (b := x.1) (ms := ms) t (k.1 (rd.1.elim (· ▸ (tw_mem_hon.1 a1).2) (· ▸ (tw_mem_hon.1 a2).2)))
      exact ⟨Q, t', (F.reads t' a1 a2 a3).2 rd⟩
    · cases g : ((c.U.add p).par hd).C i
      · obtain ⟨d1, d2, d3, _⟩ := E.stay i g
        have nl : ¬ Left σ p (rid, i) := fun ⟨Q, t, t', a, b⟩ => (key ⟨t, t'⟩).2.2.1 (a ▸ g) b
        refine ⟨(not_congr d3).trans ((p2 i).1.trans ?_), fun a _ => by rw [E.b i g, d1, d2]; exact (p2 i).2 (d3.1 a) (C_less F.can g)⟩
        simp only [Option.isSome_iff_exists, purge_hs, and_iff_left nl]
      · refine ⟨⟨fun a => absurd ?_ a, fun a => ?_⟩, fun _ a => nomatch a⟩
        · refine byContradiction fun k => k (E.out i g ?_)
          obtain ⟨n, a⟩ := Option.isSome_iff_exists.1 ((p2 i).1.1 fun j => k (E.old i j))
          obtain ⟨Q, _, t, rfl, _⟩ := I.hs rid i n a
          exact (key t).2.1
        obtain ⟨n, a⟩ := Option.isSome_iff_exists.1 a
        obtain ⟨a, nl⟩ := purge_hs.1 a
        obtain ⟨Q, _, t, rfl, _⟩ := I.hs rid i n a
        rw [(key t).2.2.2 fun k => nl ⟨Q, t.1, t.2, rfl, k⟩] at g; cases g
  · obtain ⟨a, nl⟩ := purge_blk.1 a
    obtain ⟨⟨P, m, ρ, g, rfl, rfl, r, rfl⟩, f⟩ := I.blk rid i l a
    obtain ⟨_, co⟩ := g.core'; obtain ⟨_, rg⟩ := g.1
    have n := co.ofLeft rg.anc nl
    refine ⟨⟨P, m, ρ, F.opn g n, rfl, rfl, r, rfl⟩, fun R ω q t e d hd => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, b, _⟩ := F.engB co.pr.rid.2 e
    exact ⟨u1 ▸ (f _ _ _ _ b d hd).1, slot co n e d hd fun _ _ _ _ k => (f _ _ _ _ k d hd).2⟩
  · obtain ⟨o', n⟩ := F.opn' g; obtain ⟨_, co⟩ := o'.core'
    exact purge_blk.2 ⟨I.blk_of P m ρ o' r b, I.notLeft co n⟩
  · obtain ⟨o', n⟩ := F.opn' g; obtain ⟨_, co⟩ := o'.core'
    have k := I.wides P m ρ o' r e he
    exact ⟨u1 ▸ k.1, fun _ _ _ _ a => slot co n a e he k.2⟩
  · rcases I.used k (u1 ▸ a) with ⟨b, d⟩ | ⟨Q, rid, t, b⟩ | ⟨e, l, b, d⟩ | ⟨P, m, ρ, g, b, d⟩
    · exact .inl ⟨k1 _ b, d.elim (fun q => .inl (F.hot q)) fun ⟨Q, r, m, t, e, f1, f2, f3⟩ => bad ⟨Q, r, m, t, e, f1, .inr (up f2), f3⟩⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 b
      obtain ⟨y, hw, g, m, rfl⟩ := plan_mem.1 he
      by_cases q : Q.p = p ∨ ((c.U.add p).par Q.hd).C (far Q.i y) = true
      · refine .inl ⟨?_, bad ⟨Q, rid, m, t, y, hw, q, rfl⟩⟩
        obtain ⟨P, _, _, co, _, e1, e2, e3, cl⟩ := F.rkQ t
        have en : Q.i ∈ [y.2.2.1, y.2.2.2] ∧ far Q.i y ∈ [y.2.2.1, y.2.2.2] := by
          rcases (cl y hw).2.1 with r | r <;> rw [r.1, r.2] <;> simp
        rcases q with q | q
        · exact F.taughtQ t (.inl he) (j := Q.i) (by cases m <;> exact en.1) (by rw [← e2, ← e3, ← co.static.party, e1, q])
        · exact F.taughtQ t (.inl he) (by cases m <;> exact en.2) (((C_add F.can).1 q).resolve_left (Bool.eq_false_iff.1 g))
      · have t' := twoF (U := c.U.add p) (b := x.1) (ms := ms) t fun h => q (.inl h)
        exact .inr (.inl ⟨Q, rid, t', List.mem_map_of_mem ((F.plan t').2 ⟨y, hw, Bool.eq_false_iff.2 fun h => q (.inr h), m, rfl⟩)⟩)
    · obtain ⟨rid, i⟩ := e
      obtain ⟨⟨P, m, ρ, g, rfl, rfl, _, rfl⟩, _⟩ := I.blk rid i l b
      obtain ⟨_, co⟩ := g.core'
      refine (Classical.em (P.p = p)).imp (fun q => ?_) fun q => .inr (.inl ⟨_, _, purge_blk.2 ⟨b, I.notLeft co q⟩, d⟩)
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 d
      obtain ⟨_, rg⟩ := g.1; obtain ⟨Q, t, _, e2, _, e3, e4, _⟩ := rg.anc
      obtain ⟨n, en⟩ := av_planB_slot he
      exact ⟨F.taughtQ ⟨t, e4.trans co.pr.rid.1⟩ (.inr ⟨_, e3 ▸ b, he⟩) (j := P.i) (by rw [en, (I.says co).entry]; exact List.mem_singleton.2 rfl)
        (by rw [e2, ← co.static.party, q]), .inl (F.planU co q (.inl he))⟩
    · refine (Classical.em (P.p = p)).imp (fun q => ?_) fun q => .inr (.inr ⟨P, m, ρ, F.opn g q, b, d⟩)
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 d; obtain ⟨_, co⟩ := g.core'
      exact ⟨F.taughtW g q b he, .inl (F.planU co q (.inl he))⟩
  · rcases k2 k a with b | b | b | ⟨P, _, ρ, co, q, ⟨e, he, b⟩ | ⟨e, he, rfl⟩⟩
    · rcases I.known k b with d | d | d | ⟨Q, r, m, t, e, f1, f2, f3⟩
      · exact .inl (u1 ▸ d)
      · exact .inr (.inl (d.imp_right F.hot))
      · exact .inr (.inr (.inl d))
      · exact .inr ((bad ⟨Q, r, m, t, e, f1, .inr (up f2), f3⟩).imp .inr .inr)
    · exact .inl (u1 ▸ b)
    · exact .inr (.inl (.inl b))
    · exact .inr (.inl (.inr (b ▸ F.callHot co q he)))
    · refine .inr (.inl (.inr (F.planU co q ?_)))
      unfold blocksOf at he; split at he
      · exact .inl he
      · split at he
        · exact .inr he
        · cases he
end Carry

end E2E.AR
