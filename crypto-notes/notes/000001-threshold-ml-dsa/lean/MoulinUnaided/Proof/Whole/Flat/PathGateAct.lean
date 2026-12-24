import MoulinUnaided.Proof.EngineWitness.MoreAct
import MoulinUnaided.Proof.Whole.Flat.PathGateStart
open Moulin.Proof.Late.Wit MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk hiding Shows st does acts_reply below mid
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.DigestLayer.Lines (wide widen)
open MoulinUnaided.Whole.Pairwise.OnHosts.Path (walk_keyed)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown Shows)
open MoulinUnaided.Whole.ProtocolView.Path.Flat (does acts_reply acts_gate)
open Moulin.Proof.Late.Wit (At E task T op Halt waits sends Others old_new mem_all keyed_iff place at_head mem_of_lookup blind index)
variable {G : Box.Setup} {π : Plan G} {sl : Slots π} {OK : (z : (V G).Z) → (V G).V z} {OG : Point (E G) → Val (E G)} {X : Board π}
  {z : (V G).σ} {c : ℕ} {j h : Box.Party G} {cs : List (Common (E G))} {r : Box.Party G → Moulin.Proof.Late.Wit.Halt G} {y : Box.Party G → Said π.k}

variable (OK OG X z c j cs) in
def Acted (giv' off : Moulin.Engine.Dealt) (r' : Moulin.Proof.Late.Wit.Halt G) (b : Common (E G)) (held : Fin 192 → Cell → Moulin.Fp)
    (a : Moulin.Engine.Run (E G)) (uc : CrsLayer.Book (E G) (ComKeys (E G))) (w : World (E G)) : Prop :=
  Acting π OK OG (π.B.act (.reply c b held off)) (st _ X.c X.w z)
    (some (.inl (((sentOf r').body, fun i => if i ∈ π.t.new ∩ G.C then (sentOf r').dealing (some i) else 0), opened r')))
    (st _ uc w z) ∧ a.party = j ∧ a.dg = (π.t, b :: cs) ∧ a.rest = none ∧ a.given = giv' ∧
  w.runs = X.w.runs.set c (landed a r') ∧ w.passed = [] ∧
  (uc.notes.kept ⊆ X.c.notes.kept ∧ ∀ x ∈ X.c.notes.kept, (∀ e ∈ waits r', x.1 ≠ (c, LatticeCommit.number e)) → x ∈ uc.notes.kept) ∧
  (uc.notes.made = X.c.notes.made ∧ uc.rings = X.c.rings) ∧
  (∀ e ds i σ, i ≠ j ∨ ds.length ≠ cs.length + 1 → At X.w e (π.t, ds) i σ → At w e (π.t, ds) i σ) ∧
  (∀ e, (r'.isLeft ∧ e = .final) ∨ waits r' = some e → At w e (π.t, b :: cs) j (sentOf r').dealing) ∧
  uc.notes.sent = (waits r').toList.map (fun e => ((j, e, (π.t, b :: cs)), op)) ++ X.c.notes.sent
theorem act_reply {giv giv' m k' r' b held v off} (hh : (honest π.t.old).head? = some h)
    (B : Glob π sl X (b :: cs)) (hc : π.hon[c]? = some j)
    (P : Pos π sl X cs giv j (.inr (m, k')) c)
    (M : ∀ e ∈ m.echo, ∀ i ∈ π.t.old, (i ∉ G.C → At X.w e (π.t, cs) i (sentOf (r i)).dealing ∧
      X.c.notes.sent.lookup (i, e, (π.t, cs)) = some op) ∧ b.aux i = op ∧ cs.getLast?.elim [] (·.aux i) = listing (π.K i) 0)
    (h2 : cs = [] → b.aux j = listing (π.K j) 0 ∧ b.nonces = fun i => if i ∈ π.hon then .inl (π.hon.idxOf i) else .inr 0)
    (hO : ∀ e ∈ m.echo, ∀ a x, OG (a, e, x) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ π.t.old, (sentOf (r i)).dealing (some j) else giv)
    (hf : m.echo = some .one → off = ∑ i ∈ π.t.old ∩ G.C, (sentOf (r i)).dealing (some j))
    (hk : ∀ y, (∀ e ∈ m.echo, y = v.1) →
      Enter.Hops (k' ⟨b.body, held, giv', y, if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none)
    (hp : ∀ e ∈ waits r', place e = cs.length + 1) :
    ∃ a uc w, Acted OK OG X z c j cs giv' off r' b held a uc w := by
  obtain ⟨a, ha, rfl, hd, h3, rfl⟩ := P.run
  have ho := seat_old hc
  have hh' := mem_sdiff.1 (seat_hon (head_zero hh))
  have pc (e : Echo) : e.pieces π.t = π.t.old := by cases e <;> rfl
  let w₁ := m.echo.elim X.w fun n => X.w.fix n (π.t, cs) v
  have same : w₁.runs = X.w.runs ∧ w₁.passed = X.w.passed ∧ ∀ e d i σ, At X.w e d i σ → At w₁ e d i σ := by
    unfold w₁; cases m.echo; exacts [⟨rfl, rfl, fun _ _ _ _ => id⟩, ⟨rfl, rfl, fun _ _ _ _ h => h.fix v⟩]
  let a₁ := landed a (.inr (m, k'))
  have mv := More.replies (off := off) (K := V G) (O := OK) (ρ := π.law) (s := Engine.Shared.noStr) (w := w₁) (z := z) (c := c) (a := a₁) (b := b)
    (held := held) (r := r') (g := v.2) (giv := giv') (same.1 ▸ ha) rfl h3 (fun e => by
      have e : cs = [] := (congrArg Prod.snd hd).symm.trans e
      obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 hc
      refine ⟨by
        have := (show π.hon.Nodup from More.cast_nodup π.t).idxOf_getElem c l1
        simp [(h2 e).2, a₁, landed, ← l2, this], fun i n hi => ?_⟩
      rw [(h2 e).2] at hi
      dsimp only at hi
      split at hi
      · cases hi; rw [same.1, B.len]; exact List.idxOf_lt_length_iff.2 ‹_›
      · cases hi) (fun n hn i hi => by
      obtain ⟨τ, e, -⟩ := same.2.2 _ _ _ _ ((M n hn i (mem_all.1 (Enter.senders_sub _ n (hd ▸ (mem_sdiff.1 hi).1 :)))).1 (mem_sdiff.1 hi).2).1
      exact (show a₁.dg = _ from hd) ▸ e ▸ rfl) (fun e => by
      simp only [w₁, e, Option.elim_some, World.fix, if_true, show a₁.dg = _ from hd, List.lookup_cons_self]) (by
      rw [hg, show a₁.dg = _ from hd]
      refine ite_congr rfl (fun e => ?_) fun _ => rfl
      rw [hf e, ← sum_inter_add_sum_sdiff π.t.old G.C]
      refine congrArg _ (sum_congr rfl fun i hi => ?_)
      obtain ⟨τ, -, e', q, -⟩ := same.2.2 _ _ _ _ ((M _ e i (mem_sdiff.1 hi).1).1 (mem_sdiff.1 hi).2).1
      rw [e', ← q]; rfl) (hk _ fun e he => by
      simp only [w₁, Option.mem_def.1 he, Option.elim_some, Option.getD_some, show a₁.dg = _ from hd]
      exact ((M e he h hh'.1).1 hh'.2).1.coin hh v) hne
  have lt : c < w₁.runs.length := (List.getElem?_eq_some_iff.1 (same.1 ▸ ha)).1
  have dg : (replied a₁ b giv').dg = (π.t, b :: cs) := by simp [replied, a₁, landed, hd]
  obtain ⟨uc, sh, q1, q2, q3⟩ : ∃ uc, Shows X.c.notes c a.party (π.t, b :: cs) (waits r') (opened r') uc ∧
      (uc.kept ⊆ X.c.notes.kept ∧ ∀ x ∈ X.c.notes.kept, (∀ e ∈ waits r', x.1 ≠ (c, LatticeCommit.number e)) → x ∈ uc.kept) ∧
      uc.made = X.c.notes.made ∧ uc.sent = (waits r').toList.map (fun e => ((a.party, e, (π.t, b :: cs)), op)) ++ X.c.notes.sent := by
    rcases hw : waits r' with _ | e
    · exact ⟨X.c.notes, .inl ⟨rfl, by simp [opened, hw], rfl⟩, ⟨fun _ => id, fun _ h _ => h⟩, rfl, rfl⟩
    refine ⟨_, .inr ⟨e, rfl, (0, 0), pc e ▸ ho, by unfold Digest.under; split <;> rfl, ?_, ?_, by simp [opened, hw, op], rfl⟩,
      ⟨fun x hx => (List.mem_filter.1 hx).1, fun x hx q => List.mem_filter.2 ⟨hx, decide_eq_true (q e rfl)⟩⟩, rfl, rfl⟩
    · refine List.lookup_eq_none_iff.2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      refine bne_iff_ne.2 fun e => ?_
      have := P.fresh x hx (congrArg Prod.fst e).symm
      rw [← e] at this
      exact Nat.not_succ_le_self _ this
    · rcases hl : X.c.notes.kept.lookup (c, LatticeCommit.number e) with _ | y
      · exact absurd (List.lookup_eq_none_iff.1 hl _ (P.kept e (by rw [hp e hw]; omega))) (by simp)
      · exact congrArg some (B.kept (_, y) (mem_of_lookup hl))
  have sn := looks_of ha
  rw [show a.dg = _ from hd] at sn
  obtain ⟨u', act, c1, c2⟩ := acts_reply (τ := π.τ) (name := sidOf) (gate := fun no => (recOf no).run) (V := V G) (ρ := π.law)
    (OK := OK) (z := z) (held := held) (OG := OG) (u := X.c) (off := off) (w' := { w₁ with
      runs := w₁.runs.set c (landed (replied a₁ b giv') r'), tags := Enter.tagged (replied a₁ b giv') r' ++ w₁.tags }) (y := Walk.sight (replied a₁ b giv') r') (e' := waits r')
    (d' := (π.t, b :: cs)) sn (B.made c _ hc).2 (fun e => (B.made c _ hc).1.trans (congrArg some (h2 e).1.symm)) (fun n hn =>
      (tests.2.1 _ π.K X.c.notes a.party n (π.t, cs) b (fun _ _ => (0, 0)) (fun i hi => ⟨(M n hn i (pc n ▸ hi)).2.2.trans
        (have o : i ∈ π.t.old := pc n ▸ hi; own_both o o _).symm, (M n hn i (pc n ▸ hi)).2.1⟩)
        fun i hi => by
          rw [show Digest.under (π.t, cs) n = (π.t, cs) by unfold Digest.under; split <;> rfl]
          exact ((M n hn i (pc n ▸ (mem_sdiff.1 hi).1)).1 (mem_sdiff.1 hi).2).2).1) ho (by
      have : ((waits (.inr (m, k'))).elim X.w fun n => X.w.fix n (π.t, cs)
          (OG (sidOf (Digest.near (π.t, cs)), n, ∑ i ∈ n.pieces π.t, piece (b.aux i)))) = w₁ := by
        show m.echo.elim _ _ = m.echo.elim _ _
        rcases he : m.echo with _ | n
        exacts [rfl, by simp only [Option.elim_some, hO n he]]
      erw [this]
      exact mv) (by
      rw [ProtocolView.looks, List.getElem?_map, List.getElem?_set_self lt, ← dg]
      rcases r' with _ | _ <;> rfl) sh
  have act' := (does act).cmap (flown (V G) (ProtocolLayer.side π.k.pk))
  simp only [Walk.sight, dg] at act'
  refine ⟨replied a₁ b giv', u', _, act', rfl, dg, rfl, rfl,
    congrArg (List.set · _ _) same.1, same.2.1.trans B.passed, c1 ▸ q1, ⟨c1 ▸ q2, c2⟩, fun e ds i σ ne h => (same.2.2 _ _ _ _ h).other (a := replied a₁ b giv')
      (ne.imp id fun ne e => ne (by rw [dg] at e; exact Digest.length_of_near e)) _, fun e he => ?_, c1 ▸ q3⟩
  rw [← dg]
  rcases r' with o | ⟨m', k''⟩
  · obtain rfl : e = .final := he.elim (·.2) nofun
    exact at_head (τ := ⟨a.party, .final, _, 0, none⟩) rfl
  · have he : m'.echo = some e := he.resolve_left (by simp)
    refine at_head (τ := ⟨a.party, e, _, m'.dealing, m'.coin⟩) (l := w₁.tags) ?_
    have : a.party ∈ e.senders π.t := by cases e <;> first | exact mem_all.2 ho | exact ho
    simp [Enter.tagged, he, Option.filter, dg, show (replied a₁ b giv').party = a.party from rfl, this]
end MoulinUnaided.Whole.Committees.Wit.Even
