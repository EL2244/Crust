import MoulinUnaided.Proof.Whole.Channels.LateWitReply
import MoulinUnaided.Proof.Whole.Channels.LateWitSignRun
open MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {p : Plan k} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {X₀ X : Board k}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {z : (W G).K.σ}
  {c : ℕ} {j : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {giv giv' : Engine.Dealt} {m : Sent (E G)}
  {k' : Got (E G) → PartyProg (E G) (Option (Engine.Kept (E G)))} {r' : Halt G} {b : Common (E G)}
  {held : Fin 192 → Cell → Fp} {a : Engine.Run (E G)} {uc : MoulinUnaided.Whole.LatticeCommit.Notes (E G)} {w : World (E G)}

theorem pieces_sub (t : Engine.Task (E G)) (e : Echo) : e.pieces t ⊆ e.senders t := by cases e <;> simp [Echo.senders, Echo.pieces]
variable (p K OK OG s z X c j cs b held giv' r' a uc w) in
def Acted : Prop := (∃ y, Does (ρ k) OK OG ((stack k idle).act (.reply (p.o + c) b held 0)) (st s K X.c X.w z)
    (some (.inl (y, p.said j r'))) (st s K uc w z)) ∧ a.party = j ∧ a.dg = (p.t, b :: cs) ∧ a.rest = none ∧ a.given = giv' ∧
  w.runs = X.w.runs.set (p.o + c) (landed a r') ∧ w.passed = X.w.passed ∧ (∀ x ∈ uc.kept, x ∈ X.c.kept) ∧ uc.made = X.c.made ∧
  (∀ e ds i σ, i ≠ j ∨ ds.length ≠ cs.length + 1 → At X.w e (p.t, ds) i σ → At w e (p.t, ds) i σ) ∧
  (∀ e, (r'.isLeft ∧ e = .final) ∨ (waits r' = some e ∧ j ∈ e.senders p.t) → At w e (p.t, b :: cs) j (sentOf r').dealing) ∧
  uc.sent = (p.opens j r').toList.map (fun e => ((j, e, Digest.under (p.t, b :: cs) e), MoulinUnaided.Whole.LatticeCommit.opening p.pv)) ++ X.c.sent
theorem act_reply {v} (B : Base p dr X₀) (N : Glob p K X₀ X (b :: cs)) (hc : p.seats[c]? = some j)
    (P : Pos p X cs giv j (.inr (m, k')) c)
    (M : ∀ e ∈ m.echo, (∀ i ∈ e.senders p.t, At X.w e (p.t, cs) i (sentOf (r i)).dealing) ∧ ∀ i ∈ e.pieces p.t,
      X.c.sent.lookup (i, e, Digest.under (p.t, cs) e) = some (MoulinUnaided.Whole.LatticeCommit.opening p.pv) ∧ b.aux i = MoulinUnaided.Whole.LatticeCommit.opening p.pv ∧
        cs.getLast?.elim [] (·.aux i) = p.lists K i)
    (h2 : cs = [] → b.aux j = p.lists K j ∧
      b.nonces = fun i => if i ∈ p.seats then .inl (p.o + p.seats.idxOf i) else .inr 0)
    (hO : ∀ e ∈ m.echo, e = .four ∨ j ∈ p.t.old → ∀ a, OG (a, e, ∑ _i ∈ e.pieces p.t, p.pv.1) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ p.t.old, (sentOf (r i)).dealing (some j) else giv)
    (hk : ∀ y, (∀ e ∈ m.echo, e ≠ .four → j ∈ p.t.old → y = v.1) →
      Enter.Hops (k' ⟨b.body, held, giv', y, if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none) :
    ∃ a uc w, Acted p K X OK OG s z c j cs giv' r' b held a uc w := by
  obtain ⟨a, ha, rfl, hd, h3, rfl⟩ := P.run
  have hj := seat_all hc
  have old := Enter.honest_old B.honest
  let w₁ := fixed X.w a.party (p.t, cs) m.echo v
  have same : w₁.runs = X.w.runs ∧ w₁.passed = X.w.passed ∧ ∀ e d i σ, At X.w e d i σ → At w₁ e d i σ := by
    unfold w₁ fixed; cases m.echo
    · exact ⟨rfl, rfl, fun _ _ _ _ => id⟩
    · dsimp only [Option.elim]; split
      exacts [⟨rfl, rfl, fun _ _ _ _ h => h.fix v⟩, ⟨rfl, rfl, fun _ _ _ _ => id⟩]
  let a₁ := landed a (.inr (m, k'))
  have mv := replies (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) (w := w₁) (z := z) (c := p.o + c) (a := a₁) (b := b)
    (held := held) (r := r') (g := v.2) (giv := giv') (same.1 ▸ ha) rfl h3 (fun e => by
      have e : cs = [] := (congrArg Prod.snd hd).symm.trans e
      obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 hc
      refine ⟨by
        have := (show p.seats.Nodup from Enter.seats_nodup p.t).idxOf_getElem c l1
        simp [(h2 e).2, a₁, landed, ← l2, this], fun i n hi => ?_⟩
      rw [(h2 e).2] at hi
      dsimp only at hi
      split at hi
      · cases hi; rw [same.1, N.len]; exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 ‹_›) _
      · cases hi) (fun n hn i hi => by
      obtain ⟨τ, e, -⟩ := same.2.2 _ _ _ _ ((M n hn).1 i (hd ▸ (mem_sdiff.1 hi).1 :))
      exact (show a₁.dg = _ from hd) ▸ e ▸ rfl) (fun e => by
      simp only [w₁, fixed, e, Option.elim_some, true_or, World.fix, if_true, show a₁.dg = _ from hd, List.lookup_cons_self]) (by
      rw [hg, show a₁.dg = _ from hd]
      refine ite_congr rfl (fun e => ?_) fun _ => rfl
      rw [show (p.t, cs).1.old \ (E G).C = _ from old]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨τ, -, e', q, -⟩ := same.2.2 _ _ _ _ ((M _ e).1 i (mem_union_left _ hi))
      rw [e', ← q]; rfl) (hk _ fun e he h4 ho => by
      obtain ⟨h, hh⟩ : ∃ h, (p.t.old.sort (· ≤ ·)).head? = some h :=
        Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 ho)))
      have hh' : h ∈ p.t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
      simp only [w₁, fixed, Option.mem_def.1 he, Option.elim_some, Option.getD_some, show a₁.dg = _ from hd, ho, or_true, if_true]
      exact ((M e he).1 h (pieces_sub _ _ (by cases e <;> first | exact hh' | exact absurd rfl h4))).coin
        (by rw [honest]; exact old.symm ▸ hh) v) hne
  have lt : p.o + c < w₁.runs.length := (List.getElem?_eq_some_iff.1 (same.1 ▸ ha)).1
  have dg : (replied a₁ b giv').dg = (p.t, b :: cs) := by simp [replied, a₁, landed, hd]
  obtain ⟨uc, sh, q1, q2, q3⟩ : ∃ uc, Walk.Opens X.c (p.o + c) a.party (p.t, b :: cs) (waits r') p.pv (p.said a.party r') uc ∧
      (∀ x ∈ uc.kept, x ∈ X.c.kept) ∧ uc.made = X.c.made ∧
      uc.sent = (p.opens a.party r').toList.map (fun e => ((a.party, e, Digest.under (p.t, b :: cs) e), MoulinUnaided.Whole.LatticeCommit.opening p.pv)) ++ X.c.sent := by
    rcases hw : p.opens a.party r' with _ | e
    · refine ⟨X.c, .inl ⟨fun n hn hp => ?_, by simp [Plan.said, hw], rfl⟩, fun _ => id, rfl, rfl⟩
      simp [Plan.opens, Option.mem_def.1 hn, Option.filter, show a.party ∈ n.pieces p.t from hp] at hw
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hw
    refine ⟨_, .inr ⟨e, h1, of_decide_eq_true h2, ?_, ?_, by simp [Plan.said, hw], rfl⟩,
      fun x hx => (List.mem_filter.1 hx).1, rfl, rfl⟩
    · refine List.lookup_eq_none_iff.2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      refine bne_iff_ne.2 fun e => ?_
      have := P.fresh x hx (congrArg Prod.fst e).symm ((congrArg (·.2.2.1) e).symm.trans (under_task _ _))
      rw [← e, under_len] at this
      exact Nat.not_succ_le_self _ this
    · rcases hl : X.c.kept.lookup (p.o + c, MoulinUnaided.Whole.LatticeCommit.number e) with _ | y
      · exact .inl rfl
      · exact .inr (congrArg some (N.kept (_, y) (mem_of_lookup hl) (Nat.le_add_right _ _)))
  have sn := seen_of (X := X) ha
  rw [show a.dg = _ from hd] at sn
  have T (n) (hn : n ∈ m.echo) := tests.2.1 _ K X.c a.party n (p.t, cs) b (fun _ _ => p.pv)
    (fun i hi => ⟨((M n hn).2 i hi).2.2, ((M n hn).2 i hi).2.1⟩) fun i hi => ((M n hn).2 i (mem_sdiff.1 hi).1).1
  have act := acts_reply_at (name := sidOf) (W := W G) (ρ := ρ k) (OK := OK) (s := s) (z := z) (held := held) (OG := OG) (K := K)
    (u := X.c) (off := 0) (v := v) (w' := { w₁ with
      runs := w₁.runs.set (p.o + c) (landed (replied a₁ b giv') r'), tags := Enter.tagged (replied a₁ b giv') r' ++ w₁.tags })
    (y := Walk.sight (replied a₁ b giv') r') (e' := waits r') (d' := (p.t, b :: cs)) sn
    (fun e => (N.made c _ hc).trans (congrArg some (h2 e).1.symm)) (fun n hn => (T n hn).1)
    (fun n hn h => by rw [(T n hn).2]; exact hO n hn h _) mv (by
      rw [seenOf, List.getElem?_map, List.getElem?_set_self lt, ← dg]
      rcases r' with _ | _ <;> rfl) sh
  refine ⟨replied a₁ b giv', uc, _, ⟨_, (does act).cmap (flown (W G) (side k.pk))⟩, rfl, dg, rfl, rfl,
    congrArg (List.set · _ _) same.1, same.2.1, q1, q2, fun e ds i σ ne h => (same.2.2 _ _ _ _ h).other (a := replied a₁ b giv')
      (ne.imp id fun ne e => ne (by rw [dg] at e; exact Digest.length_of_near e)) _, fun e he => ?_, q3⟩
  rw [← dg]
  rcases r' with o | ⟨m', k''⟩
  · obtain rfl : e = .final := he.elim (·.2) nofun
    exact at_head (τ := ⟨a.party, .final, _, 0, none⟩) rfl
  · obtain ⟨he, this⟩ := he.resolve_left (by simp)
    refine at_head (τ := ⟨a.party, e, _, m'.dealing, m'.coin⟩) (l := w₁.tags) ?_
    simp [Enter.tagged, show m'.echo = some e from he, Option.filter, dg, show (replied a₁ b giv').party = a.party from rfl, this]
variable (p K X₀ X c j giv' r') in
def Moved (d : List (Common (E G))) (X' : Board k) : Prop :=
  Glob p K X₀ X' d ∧ Frame p X X' c j d.length ∧ Pos p X' d giv' j r' c ∧ Mark p X' d j r'
variable (B : Base p dr X₀) (N : Glob p K X₀ X (p.read cs b :: cs)) (hc : p.seats[c]? = some j) (P : Pos p X cs giv j (.inr (m, k')) c)
  (one' : waits r' = some .one ↔ cs = []) (last : cs.length + 1 = p.len ↔ r'.isLeft)
  (A : Acted p K X OK OG s z c j cs giv' r' (p.read cs b) held a uc w)
include N hc P last A
theorem finish {b' : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G)} {u' : MoulinUnaided.Whole.Pairwise.Notes k.N (T G)} {v' : Vault (E G) (T G)}
    (b1 : b'.runs = X.b.runs ∧ b'.gates = X.b.gates ∧ b'.names = X.b.names ∧ b'.listed = [])
    (b2 : b'.held = p.hld j (p.read cs b :: cs) :: X.b.held)
    (b3 : b'.sent = (p.sends j (p.read cs b :: cs) r').toList.map (fun e => ⟨j, .inl e, p.hld j (p.read cs b :: cs), p.said j r'⟩) ++ X.b.sent)
    (b4 : b'.rid = Function.update X.b.rid (p.o + c) (some p.rd)) (b5 : X.b.met ⊆ b'.met ∧ (cs ≠ [] → p.o + c ∈ b'.met))
    (u1 : u'.rid = Function.update X.u.rid (p.o + c) (some p.rd) ∧ u'.out = X.u.out ∧ u'.own = X.u.own)
    (u2 : ∀ w, w ≠ (.inl p.rd, j) → u'.rings w = X.u.rings w) (u3 : v'.lost = X.v.lost ∧ X.v.keys <+: v'.keys)
    (u4 : MoulinUnaided.Whole.Pairwise.Holds (T := T G) u' v' p.rd j (fun i : MoulinUnaided.Box.Party G => i ∈ p.all.erase j) (p.κ j)) :
    Moved p K X₀ X c j giv' r' (p.read cs b :: cs) ⟨u', b', uc, w, v'⟩ := by
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := p.read cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[p.o + c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  let X' : Board k := ⟨u', b', uc, w, v'⟩
  have G' : Glob p K X₀ X' d := ⟨by simp [X', w1, N.len], fun c' l => by
      simp only [X', w1, b4, List.getElem?_set_ne (show p.o + c ≠ c' by omega), Function.update_of_ne (show c' ≠ p.o + c by omega)]
      exact N.low c' l,
    w2.trans N.passed, fun x hx => N.kept x (c1 x hx), c2 ▸ N.made, b1.1.trans N.runs,
    ⟨b1.2.1.trans N.same.1, b1.2.2.1.trans N.same.2.1, b1.2.2.2⟩, fun x hx => (List.mem_cons.1 (b2 ▸ hx)).elim
      (fun e => .inr ⟨j, seat_all hc, d, List.suffix_rfl, e⟩) (N.held x), ⟨u1.2.1.trans N.out.1, u3.1.trans N.out.2⟩,
    fun c' i hi hr => by
      by_cases e : c' = c
      · subst e; obtain rfl := Option.some.inj (hc.symm.trans hi); exact u4
      intro i' hi'
      have q := N.keys c' i hi (by simpa [X', u1.1, Function.update_of_ne (show p.o + c' ≠ p.o + c by omega)] using hr) i' hi'
      have ek : u'.key (.inl p.rd) i i' = X.u.key (.inl p.rd) i i' := by
        rw [Notes.key, u2 _ fun h => Enter.seat_ne hc hi e (congrArg Prod.snd h), Notes.key]
      obtain ⟨t, et⟩ := u3.2
      exact ⟨ek ▸ q.1.trans_le u3.2.length_le, by
        simp only [X', ek, Vault.key, ← et, List.getD_append _ _ _ _ q.1]; exact q.2⟩,
    ⟨N.store.1.trans u3.2, fun no i => (u2 (.inr no, i) nofun).trans (N.store.2 no i)⟩, N.handled⟩
  have M' : Mark p X' d j r' := ⟨fun e he => t2 e (by
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 he
      split at h1
      · next h => exact .inl ⟨last.1 h, (Option.some.inj h1).symm⟩
      · exact .inr ⟨h1, of_decide_eq_true h2⟩), fun e he => by simp [X', c3, Option.mem_def.1 he, d],
    fun e he => by simp [X', b3, Option.mem_def.1 he]⟩
  refine ⟨G', ⟨fun c' ne => ⟨by simp [w1, List.getElem?_set_ne ne.symm], by simp [b4, Function.update_of_ne ne],
      by simp [u1.1, Function.update_of_ne ne], congrFun u1.2.2 c'⟩, b5.1, fun i hi => u2 _ fun h => hi (congrArg Prod.snd h), t1, ?_,
      fun x hx => b3 ▸ List.mem_append_right _ hx⟩,
    ⟨⟨a, run', a1, a2, a3, a4⟩, by simp [b4, u1.1, d], fun l => b5.2 fun e => by simp [d, e] at l, nofun, fun x hx e t => ?_⟩, M'⟩
  · rcases hw' : p.opens j r' with _ | e
    exacts [.inl (by simp [c3, hw']), .inr ⟨e, Digest.under (p.t, d) e, under_len _ _, by simp [c3, hw', d]⟩]
  · rcases List.mem_append.1 (c3 ▸ hx) with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact (under_len _ _).le
    · exact (P.fresh x h e t).trans (Nat.le_succ _)
include B one'
theorem play_first (h0 : cs = []) : ∃ X', Go K dr OK OG s z X X' ∧ Moved p K X₀ X c j giv' r' (p.read cs b :: cs) X' := by
  have A₀ := A
  have hj := seat_all hc
  obtain ⟨⟨y, act⟩, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := p.read cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[p.o + c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 : X.b.sees (sees (W G) view (st s K X.c X.w z)) (p.o + c) = some (p.beg j, (p.t, cs), m.echo) :=
    N.sees B hc (by show (seenOf X.w)[_]? = _; rw [seen_of ha₀, e1, e2]; rfl)
  have v1 : X.b.sees (sees (W G) view (st s K uc w z)) (p.o + c) = some (p.beg j, (p.t, d), waits r') :=
    N.sees B hc (by show (seenOf w)[_]? = _; rw [seen_of (X := { X with w := w }) run', a1, a2])
  have hs : p.sends j d r' = some .one := by
    have := B.long
    rw [Plan.sends, echoed, if_neg (by show d.length ≠ p.len; simp only [d, h0, List.length_cons, List.length_nil]; omega), one'.2 h0]
    exact if_pos (decide_eq_true hj)
  have D := below_at (A := k.A) (nb := k.nb) (b := X.b) (x := .reply (p.o + c) { b with handle := p.handle cs b } (fun _ => 1) held)
    (a := ⟨p.o + c, j, p.t, .first p.rd p.label⟩) (done := .echo (.inl .one) ((p.hld j d).chain k.A (stack k idle)) (p.said j r'))
    (b' := (X.b.first k.A (stack k idle) (p.o + c) (p.beg j) (fun _ => 1) (p.t, d) (p.said j r')).2) views 0
    (by rw [Book.aim, v0, Option.map_some]; dsimp only; erw [if_pos h0]; rfl)
    (by rw [Book.deed, v0, Option.map_some, N.rewrite B]) act (by
      simp only [Book.note, v0, v1, Option.bind_some, show echoed _ _ _ _ = _ from hs, h0, P.rid.1, if_true]
      rw [if_pos ⟨trivial, rfl, trivial, List.cons_ne_nil _ _⟩]
      rfl)
  obtain ⟨sh, u', v', q, q1, q2, q3, q5, q6, q7, q8⟩ := Path.firsts_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (e := ⟨fun _ => [], fun i => (dr.table (p.sl i j)).1, 0, 0, 0⟩) (u := X.u) (v := X.v) (κ := p.κ j)
    D (B.lt hc) (by simp [N.out.1]) rfl ⟨_, _, _, rfl⟩ (P.own h0).1 (fun i hi => by
      have q := B.pairs j hj i hi
      by_cases e : MoulinUnaided.Whole.Pairwise.Keyed p.t j i
      · rw [if_pos e] at q; exact .inl ⟨_, ((P.own h0).2 i).trans (if_pos e), q.2⟩
      · rw [if_neg e] at q
        obtain ⟨no, hn, q1, q2⟩ := q
        obtain ⟨t, et⟩ := N.store.1
        have ek : X.u.key (.inr no) j i = X₀.u.key (.inr no) j i := by rw [Notes.key, N.store.2, Notes.key]
        exact .inr ⟨((P.own h0).2 i).trans (if_neg e), no, hn, ek ▸ q1.trans_le N.store.1.length_le, by
          simp only [ek, Vault.key, ← et, List.getD_append _ _ _ _ q1]; exact q2⟩) fun i _ => B.key.2 _
  refine ⟨⟨u', _, uc, w, v'⟩, .single ⟨_, _, walk_keyed q⟩, finish N hc P last A₀ ⟨rfl, rfl, rfl, ?_⟩ rfl
    (by simp only [Book.first, Book.echo]; erw [hs]; rfl) rfl ⟨fun _ => id, fun h => absurd h0 h⟩ ⟨q5, q6, q7⟩ q8 ⟨q1, q2⟩ q3⟩
  simp only [Book.first, Book.echo, N.same.2.2, List.append_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun i hi => by simp [N.write B hi]
theorem play_later (h0 : cs ≠ []) (M : ∀ e ∈ m.echo, ∀ i ∈ e.senders p.t, ⟨i, .inl e, p.hld i cs, p.said i (r i)⟩ ∈ X.b.sent ∧
      (if i ∈ e.pieces p.t then b.aux i else []) = p.said i (r i)) (one : m.echo = some .one ↔ cs.length = 1)
    (rids : ∀ c (j : MoulinUnaided.Box.Party G), p.seats[c]? = some j → X.u.rid (p.o + c) ≠ none) :
    ∃ X', Go K dr OK OG s z X X' ∧ Moved p K X₀ X c j giv' r' (p.read cs b :: cs) X' := by
  have A₀ := A
  have hj := seat_all hc
  obtain ⟨⟨y, act⟩, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := p.read cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[p.o + c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 : X.b.sees (sees (W G) view (st s K X.c X.w z)) (p.o + c) = some (p.beg j, (p.t, cs), m.echo) :=
    N.sees B hc (by show (seenOf X.w)[_]? = _; rw [seen_of ha₀, e1, e2]; rfl)
  have v1 : X.b.sees (sees (W G) view (st s K uc w z)) (p.o + c) = some (p.beg j, (p.t, d), waits r') :=
    N.sees B hc (by show (seenOf w)[_]? = _; rw [seen_of (X := { X with w := w }) run', a1, a2])
  have r1 : X.b.rid (p.o + c) = some p.rd := P.rid.1.trans (if_neg h0)
  have r2 : X.u.rid (p.o + c) = some p.rd := P.rid.2.trans (if_neg h0)
  have pos : 0 < cs.length := List.length_pos_iff.2 h0
  have met : m.echo = some .one ∨ p.o + c ∈ X.b.met := (Nat.eq_or_lt_of_le pos).imp (fun e => one.2 e.symm) P.met
  let b₁ : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G) := { X.b with met := if m.echo = some .one then (p.o + c) :: X.b.met else X.b.met }
  have met₁ : p.o + c ∈ b₁.met := by unfold b₁; dsimp only; split; exacts [List.mem_cons_self .., met.resolve_left ‹_›]
  have keep : (p.sends j d r').filter (fun n => n ≠ .one ∧ p.o + c ∈ b₁.met) = p.sends j d r' :=
    filter_self fun n hn => decide_eq_true ⟨fun e => by
      subst e
      have hn := (Option.filter_eq_some_iff.1 hn).1
      split at hn
      · cases hn
      · exact h0 (one'.1 hn), met₁⟩
  let n := Book.next k.A (stack k idle) b₁ (p.o + c) j (p.sends j d r') (p.hld j d) (p.said j r')
  have D := below_at (A := k.A) (nb := k.nb) (b := X.b) (x := .reply (p.o + c) { b with handle := p.handle cs b } (fun _ => 1) held)
    (a := ⟨p.o + c, j, p.t, m.echo.elim .other fun e => .test (.inl e) ((p.hld j cs).chain k.A (stack k idle))
      fun i => if i ∈ e.pieces p.t then b.aux i else []⟩) (done := n.1) (b' := n.2) views 0 (by
      rw [Book.aim, v0, Option.map_some]
      dsimp only
      erw [if_neg h0]
      rcases he : m.echo with _ | n
      · rfl
      · simp only [Option.filter, decide_eq_true (met.imp (fun h => Option.some.inj (he.symm.trans h)) id), if_true, r1]
        rfl) (by rw [Book.deed, v0, Option.map_some, N.rewrite B]) act (by
      simp only [Book.note, v0, v1, Option.bind_some, h0, r1, if_false, Option.map_some, Option.getD_some]
      rfl)
  have eN : n = ((p.sends j d r').elim .nothing fun e => .echo (.inl e) ((p.hld j d).chain k.A (stack k idle)) (p.said j r'), { b₁ with
      sent := (p.sends j d r').toList.map (fun e => ⟨j, .inl e, p.hld j d, p.said j r'⟩) ++ X.b.sent
      held := p.hld j d :: X.b.held }) := by
    unfold n Book.next
    rw [keep]
    cases p.sends j d r' <;> rfl
  rw [eN] at D
  have all (a) (ha : a ∈ p.all) := (Enter.place_of ha).elim fun c' h => N.keys c' a h (rids c' a h)
  have hd := N.handled.of (List.suffix_cons _ _)
  obtain ⟨r₁, sh, u', z', v', q, q1, q2, -, -, -, q3⟩ := Path.goes_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (u := X.u) (v := X.v) D (B.lt hc) (by simp [N.out.1]) B.honest r2 B.sym all hj (by
      rcases he : m.echo with _ | e
      · exact .inl rfl
      refine .inr ⟨_, _, _, rfl, fun i hi => ⟨_, (M e he i (mem_erase.1 hi).2).1, rfl, rfl, ?_, (M e he i (mem_erase.1 hi).2).2.symm⟩⟩
      rw [hld_chain hd hj, hld_chain hd (Enter.senders_sub _ _ (mem_erase.1 hi).2)]) (by cases p.sends j d r' <;> nofun)
  obtain ⟨e3, rfl⟩ := q3.plain (by cases p.sends j d r'; exacts [.inl rfl, .inr ⟨_, _, _, rfl⟩])
  cases e3
  refine ⟨⟨X.u, _, uc, w, v'⟩, .single ⟨_, _, walk_keyed q⟩, finish N hc P last A₀ ⟨rfl, rfl, rfl, N.same.2.2⟩ rfl rfl
    (Function.update_eq_self_iff.2 r1.symm).symm ⟨fun x hx => ?_, fun _ => met₁⟩ ⟨(Function.update_eq_self_iff.2 r2.symm).symm, rfl, rfl⟩
    (fun _ _ => rfl) ⟨q2, q1 ▸ List.prefix_rfl⟩
    fun i hi => ⟨q1 ▸ (all j hj i hi).1, Eq.trans (by rw [Vault.key, q1]; rfl) (all j hj i hi).2⟩⟩
  unfold b₁; dsimp only; split
  exacts [List.mem_cons_of_mem _ hx, hx]
omit A in
theorem play_reply {v} (M : ∀ i ∈ p.all, Mark p X cs i (r i)) (hw : ∀ e ∈ m.echo, ∀ i ∈ e.senders p.t, waits (r i) = some e)
    (lt : cs.length < p.len) (one : m.echo = some .one ↔ cs.length = 1) (nil : cs = [] → m.echo = none)
    (hb : b.aux = fun i => if cs = [] then p.lists K i else p.said i (r i))
    (first : cs ≠ [] → ∀ i ∈ p.all, cs.getLast?.elim [] (·.aux i) = p.lists K i)
    (rids : cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), p.seats[c]? = some j → X.u.rid (p.o + c) ≠ none)
    (hO : ∀ e ∈ m.echo, e = .four ∨ j ∈ p.t.old → ∀ a, OG (a, e, ∑ _i ∈ e.pieces p.t, p.pv.1) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ p.t.old, (sentOf (r i)).dealing (some j) else giv)
    (hk : ∀ x, (∀ e ∈ m.echo, e ≠ .four → j ∈ p.t.old → x = v.1) → Enter.Hops (k' ⟨(p.read cs b).body, held, giv', x,
      if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none) :
    ∃ X', Go K dr OK OG s z X X' ∧ Moved p K X₀ X c j giv' r' (p.read cs b :: cs) X' := by
  have snd (e) (he : e ∈ m.echo) (i) (hi : i ∈ e.senders p.t) : p.sends i cs (r i) = some e := by
    rw [Plan.sends, echoed, if_neg (by exact lt.ne), hw e he i hi]; exact if_pos (decide_eq_true hi)
  have opn (e) (he : e ∈ m.echo) (i) (hi : i ∈ e.senders p.t) : p.opens i (r i) = if i ∈ e.pieces p.t then some e else none := by
    rw [Plan.opens, hw e he i hi]; simp [Option.filter]
  obtain ⟨a, uc, w, A⟩ := act_reply (OK := OK) (OG := OG) (s := s) (z := z) (held := held) B N hc P (r := r) (v := v)
    (fun e he => have ne : cs ≠ [] := fun h => by simp [nil h] at he
      ⟨fun i hi => (M i (Enter.senders_sub _ _ hi)).tag e (snd e he i hi), fun i hi =>
        have o := (opn e he i (pieces_sub _ _ hi)).trans (if_pos hi)
        have hi' := Enter.senders_sub _ _ (pieces_sub _ _ hi)
        ⟨(M i hi').com e o, by simp [Plan.read, hb, ne, Plan.said, o], first ne i hi'⟩⟩)
    (fun h => ⟨by simp [Plan.read, hb, h], by simp [Plan.read, h]⟩) hO hg hk hne
  by_cases h0 : cs = []
  · exact play_first B N hc P one' last A h0
  refine play_later (r := r) B N hc P one' last A h0 (fun e he i hi => ⟨(M i (Enter.senders_sub _ _ hi)).book e (snd e he i hi), ?_⟩) one (rids h0)
  rw [hb, Plan.said, opn e he i hi]
  split_ifs with h <;> simp [h0, Plan.said, opn e he i hi, h]
end Moulin.Proof.Late.Wit.Later
