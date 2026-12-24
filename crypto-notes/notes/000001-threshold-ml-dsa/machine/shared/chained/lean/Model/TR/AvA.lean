import Model.TR.Mono
import Model.TR.Join
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg}

theorem av_others {U : Setup} {j : Id} : j ∈ others U P ↔ j ∈ (U.par P.hd).places ∧ j ≠ P.i := by simp [others]
theorem av_num_inj (I : Inv0 c cur s x σ z) {a b : Y} (ha : a ∈ s.rids) (hb : b ∈ s.rids) (e : σ.num a = σ.num b) : a = b := by
  unfold Sh.num at e; rw [I.rids] at e
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)]; simp only [e]
theorem av_num_lt (I : Inv0 c cur s x σ z) {a : Y} (ha : a ∈ s.rids) : σ.num a < s.rids.length := by
  unfold Sh.num; rw [I.rids]; exact List.idxOf_lt_length_of_mem ha
theorem av_parI (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) :
    (wide c.U c.cap).par (σ.rid c.cap P.hd P.name ρ.rid).hd = c.U.par P.hd := by
  have sy := I.says h
  have l := I.runs.2.2.2.2
  refine av_par (by have := av_num_lt I sy.rid.2.1; omega) ?_
  cases e : P.name with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (I.ground.known sy.static a e)
    obtain ⟨_, _, _, _, _, _, r, q, _⟩ := I.names a v.1 v.2 hv
    have := av_num_lt I r.1
    simp only [idxOf, hv, Option.map_some, Option.getD_some]; omega
theorem av_hs_inj (I : Inv0 c cur s x σ z) {a b : Y × Id} {h : Nat} (ha : look σ.hs a = some h) (hb : look σ.hs b = some h) : a = b := by
  obtain ⟨Q, P', q1, q2, q3, q4, _⟩ := I.hs a.1 a.2 h ha
  obtain ⟨Q', P'', r1, r2, r3, r4, _⟩ := I.hs b.1 b.2 h hb
  cases q3.symm.trans r3
  have e := q4.2.2.2.2.2.1.symm.trans r4.2.2.2.2.2.1
  injection e with e; injection e with e _
  exact Prod.ext (av_num_inj I ((I.ground.two_lt q1.1).2.2.2.1 _ q1.2) ((I.ground.two_lt r1.1).2.2.2.1 _ r1.2) e)
    (q2.symm.trans (q4.2.2.1.symm.trans (r4.2.2.1.trans r2)))
theorem Due.core (D : Due c cur s x σ z P m hs ρ) : ∃ u, Core c s x P u ρ ∧ m.1 = { u with seeds := [] } :=
  let ⟨u, a, b, _⟩ := D.reg.sent.core; ⟨u, a, b⟩
theorem Due.taken (D : Due c cur s x σ z P m hs ρ) : ∀ th i ids l, th ≠ P.th → (look x.1.opened (.vk th i false ids l)).isSome →
    (look σ.msgs (.vk th i false ids l)).isSome := fun th i ids l ne o => D.done th i ids l o fun e => by
  obtain ⟨_, _, a, _⟩ := SealedAt.isVk D.reg.sealed; rw [a] at e; injection e with e; exact ne e
theorem Due.down_to (D : Due c cur s x σ z P m hs ρ) {r : Nat} (h3 : 3 ≤ r) : ∀ (k : Nat) Q m' ρ', Open c s x σ Q m' ρ' → ρ'.x ≠ none →
    Q.round = r + k → ∃ Q₁ m₁ ρ₁, Open c s x σ Q₁ m₁ ρ₁ ∧ ρ₁.x ≠ none ∧ ρ₁.rid = ρ'.rid ∧ Q₁.i = Q.i ∧ Q₁.round = r
  | 0, Q, m', ρ', o, n, e => ⟨Q, m', ρ', o, n, rfl, rfl, e⟩
  | k + 1, Q, m', ρ', o, _, e => by
    obtain ⟨Q₀, m₀, ρ₀, o₀, n₀, a, b, d⟩ := D.down Q m' ρ' o (by omega)
    obtain ⟨Q₁, m₁, ρ₁, o₁, n₁, c1, c2, c3⟩ := D.down_to h3 k Q₀ m₀ ρ₀ o₀ n₀ (by omega)
    exact ⟨Q₁, m₁, ρ₁, o₁, n₁, c1.trans a, c2.trans b, c3⟩
theorem Due.on_line (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (o : Open c s x σ Q m' ρ') (n : ρ'.x ≠ none) (e1 : ρ'.rid = ρ.rid)
    (e2 : Q.round = P.round) : Q.th = P.th := (D.line hx).1 _ ((D.inv.line _ _ _).2 ⟨Q, m', ρ', o, n, e1, e2, rfl⟩)
theorem Due.below (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (o : Open c s x σ Q m' ρ') (n : ρ'.x ≠ none) (e1 : ρ'.rid = ρ.rid)
    (e2 : Q.i = P.i) : Q.round < P.round := Nat.lt_of_not_le fun le => by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨Q₁, m₁, ρ₁, o₁, n₁, a, b, d⟩ := D.down_to D.reg.sent.round k Q m' ρ' o n hk
  have t := D.on_line hx o₁ n₁ (a.trans e1) d
  obtain ⟨_, g, sl, _⟩ := o₁.sent
  have := (D.inv.base.twin g D.reg.sent (b.trans e2) t).2.2.2.2.2.2.2 sl D.reg.sealed
  have h := o₁.2; rw [this, D.new] at h; cases h
theorem Due.nofin (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) : (ρ.rid, P.i) ∉ σ.fin := fun h => by
  obtain ⟨_, Q, m', ρ', t, a, b, d, _⟩ := D.inv.fin _ _ h
  obtain ⟨_, g⟩ := t.1.core; obtain ⟨_, co, _⟩ := D.core
  have := D.below hx t.1 t.2.1 a b
  have e := (co.same_rid D.inv.sound g a.symm).1
  rcases co.shape with q | q | q
  · exact hx q.2.1
  · rw [e] at q; omega
  · exact hx q.2.1
theorem Due.not7 (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) : ¬ (P.hd.kind = .reshare ∧ P.round = 7) := fun e => by
  obtain ⟨_, co, _⟩ := D.core
  rcases co.shape with q | q | q
  · exact hx q.2.1
  · rw [last_rs e.1] at q; omega
  · exact hx q.2.1
theorem Due.unjoined (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (r : P.round = 3) (nb : ρ.rid ∉ σ.burnt) :
    look σ.hs (ρ.rid, P.i) = none := by
  cases e : look σ.hs (ρ.rid, P.i) with
  | none => rfl
  | some h =>
    obtain ⟨_, _, _, _, _, _, q⟩ := D.inv.hs _ _ _ e
    obtain ⟨Q, m', ρ', o, n, a, b⟩ := q.resolve_left nb
    obtain ⟨_, g, _⟩ := o.sent
    have := D.below hx o n a b; have := g.round; omega
theorem Due.noblk (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (r : P.round = 3) : look σ.blk (ρ.rid, P.i) = none := by
  cases e : look σ.blk (ρ.rid, P.i) with
  | none => rfl
  | some l =>
    obtain ⟨Q, m', ρ', o, a, b, d, _⟩ := (D.inv.blk _ _ _ e).1
    obtain ⟨_, g⟩ := o.core
    have n : ρ'.x ≠ none := by
      rcases g.shape with q | q | q
      · omega
      · exact q.2.2.1
      · have := q.1; have := last_mid (c.U.par Q.hd); omega
    have := D.below hx o n a b; omega
theorem av_nonval (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) {j} (hj : j ∈ others c.U P) (hc : (c.U.par P.hd).C j = false) :
    isVal (x.1.name (P.pk j)) = false := by
  cases e : isVal (x.1.name (P.pk j)); rfl; rw [((I.says h).pk j hj).2.1 e] at hc; cases hc

structure Prev (c : Cx) (s : RWorld K) (x : SB K) (P₀ : RProc K) (u₀ : Msg) (ρ₀ : Rec K) (P : RProc K) (ρ : Rec K) : Prop where
  core : Core c s x P₀ u₀ ρ₀
  got : ∃ y sum rc, Got c x P₀ y sum rc P.th
  rid : ρ₀.rid = ρ.rid
  same : P₀.i = P.i ∧ P₀.hd = P.hd ∧ P₀.name = P.name ∧ P₀.pk = P.pk
  round : P₀.round + 1 = P.round
theorem av_got_th (so : Sound x) {y y' sum sum' rc rc' th} (g : Got c x P y sum rc th) (g' : Got c x Q y' sum' rc' th) : P.th = Q.th := by
  have := Hs.inj so g.hth g'.hth; injection this
theorem Due.peer_prev (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (V : Prev c s x P₀ u₀ ρ₀ P ρ) (h4 : 4 ≤ P.round) {j}
    (hj : j ∈ listed c.U P.hd P₀.round) (hc : (c.U.par P.hd).C j = false) :
    ∃ T mT ρT, Open c s x σ T mT ρT ∧ ρT.x ≠ none ∧ ρT.rid = ρ.rid ∧ T.i = j ∧ T.th = P₀.th := by
  have I := D.inv
  obtain ⟨_, co, _⟩ := D.core; obtain ⟨_, _, _, g⟩ := V.got
  have key : ∀ {Q u' ρ'}, Core c s x Q u' ρ' → Q.i = j → Q.th = P.th →
      ∃ T mT ρT, Open c s x σ T mT ρT ∧ ρT.x ≠ none ∧ ρT.rid = ρ.rid ∧ T.i = j ∧ T.th = P₀.th := fun cq a b => by
    have st := cq.same_th I.sound co b
    obtain ⟨T, mT, ρT, _, _, _, o, n, e1, e2, _, g', _⟩ := I.prev cq (by omega) (b ▸ D.taken)
    exact ⟨T, mT, ρT, o, n, e1.trans st.1, e2.trans a, av_got_th I.sound (b ▸ g') g⟩
  by_cases e : j = P.i
  · exact key co e.symm rfl
  by_cases l : j ∈ listed c.U P.hd P.round
  · have := D.peers j ((peers_listed (D.not7 hx)).2 ⟨l, e⟩)
    rw [if_neg (by simp [hc])] at this
    obtain ⟨Q, _, _, _, a, _, b, d, _⟩ := this
    obtain ⟨_, cq⟩ := a.core'; exact key cq b d
  · have kb : P.hd.kind = .batch := byContradiction fun n => l (by rw [listed_eq fun q => n q.1]; exact listed_sub hj)
    obtain ⟨e1, e2, _⟩ := V.same
    have rd := V.round
    have ne : P₀.th ≠ P.th := fun q => by have := (V.core.same_th I.sound co q).2.2.2.1; omega
    obtain ⟨sl, op⟩ := g.sum.resolve_left (by omega)
    obtain ⟨T, mT, ρT, o, t1, t2, _⟩ := I.all_openC V.core sl op (.inr (e2 ▸ kb)) (fun C q w => ne (w.symm.trans (D.cur C q)))
      (fun i ids l => D.taken _ i ids l ne) (j := j)
      ((peers_listed fun q => by rw [e2, kb] at q; cases q.1).2 ⟨e2 ▸ hj, e1 ▸ e⟩) (e2 ▸ hc)
    obtain ⟨_, cT⟩ := o.core
    have st := cT.same_th I.sound V.core t2
    refine ⟨T, mT, ρT, o, fun n => ?_, st.1.trans V.rid, t1, t2⟩
    rcases cT.shape with q | q | q
    · have := st.2.2.2.1; omega
    · exact q.2.2.1 n
    · exact q.2.2.1 (by rw [st.2.1, e2]; exact kb)
theorem Due.logged (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ) (h4 : 4 ≤ P.round)
    {nm j v} (_hj : j ∈ others c.U P₀) (hc : (c.U.par P₀.hd).C j = false)
    (hp : (look x.1.priv (x.1.name (P₀.pk j), .echo nm j P₀.i P₀.th v)).isSome) : Logged z (σ.num ρ.rid) nm j P₀.i (csOf P₀) v := by
  have I := D.inv
  obtain ⟨_, co, _⟩ := D.core
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hp
  have ne : P₀.th ≠ P.th := fun e => by have := (V.core.same_th I.sound co e).2.2.2.1; have := V.round; omega
  rcases I.echo _ _ _ _ _ _ _ ha with ⟨Q, m', hs', ρ', kn, a1, a2, a3, a4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pc, _⟩ |
    ⟨_, _, _, _, _, _, _, ps, _⟩
  · rcases kn with kn | ⟨e, _⟩
    · obtain ⟨_, cQ⟩ := kn.sent.core'
      have sq := cQ.same_th I.sound V.core a2
      obtain ⟨T, mT, ρT, oT, nT, t0, t1, t2⟩ := D.peer_prev hx V h4 (j := j)
        (by have := cQ.listed; rwa [sq.2.1, sq.2.2.2.1, a1, V.same.2.1] at this) (V.same.2.1 ▸ hc)
      obtain ⟨_, gT, _⟩ := oT.sent; obtain ⟨_, cT⟩ := gT.core'
      have tw := I.base.twin kn.sent gT (a1.trans t1.symm) (a2.trans t2.symm)
      have := ((I.logged T mT ρT oT (nm, P₀.i) (tw.2.2.2.2.1 ▸ a3)).2 nT (t0 ▸ nb))
      have ef : (T.at c.U).f = (Q.at c.U).f := by rw [tw.1.rest]; rfl
      rw [t0, t1, cT.same_cs I.sound V.core t2, ← tw.2.1, ef, ← a4] at this; exact this
    · exact absurd (a2.symm.trans (D.cur Q e)) ne
  · have sy := I.says V.core
    have ch := sy.chain fun e => by have := sy.round; rw [e] at this; have := V.round; simp at *; omega
    split at ch
    · exact (ch.not_p I.sound pc).elim
    · exact (ch.not_p I.sound pc).elim
  · have pc := PChain.view (c := .nil) (.sign ps.sign) rfl ps.view
    have sy := I.says V.core
    have ch := sy.chain fun e => by have := sy.round; rw [e] at this; have := V.round; simp at *; omega
    split at ch
    · exact (ch.not_p I.sound pc).elim
    · exact (ch.not_p I.sound pc).elim

end E2E.TR
