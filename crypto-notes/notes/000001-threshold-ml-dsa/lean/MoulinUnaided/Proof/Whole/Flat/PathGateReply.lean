import MoulinUnaided.Proof.Whole.Channels.LateWitReply
import MoulinUnaided.Proof.Whole.Flat.PathGateAct
open Moulin.Proof.Late.Wit MoulinUnaided.Box MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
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
open Moulin.Proof.Late.Wit (At E task T op Halt waits sends Others old_new mem_all keyed_iff place at_head mem_of_lookup all_old filter_self blind index)
variable {G : Box.Setup} {π : Plan G} {sl : Slots π} {OK : (z : (V G).Z) → (V G).V z} {OG : Point (E G) → Val (E G)} {X : Board π}
  {z : (V G).σ} {c : ℕ} {j h : Box.Party G} {cs : List (Common (E G))} {r : Box.Party G → Moulin.Proof.Late.Wit.Halt G} {y : Box.Party G → Said π.k}
  (g : Good π)

theorem echoed_eq (hj : j ∈ π.t.old) (r : Moulin.Proof.Late.Wit.Halt G) : echoed π.B (began π j) (π.t, cs) (waits r) = sends cs.length r := by
  refine filter_self fun e _ => decide_eq_true ?_
  exact (show e.senders π.t = _ from (all_old e).1) ▸ mem_all.2 hj
variable (π sl j cs r) in
def gift : Given (E G) := ⟨π.listed, fun _ => π.ct, 0, fun i => π.f (kx π sl j i)
  (.echo ⟨.inl ((sends cs.length (r i)).getD .final), i, j, chain π cs, opened (r i)⟩), fun i => (sentOf (r i)).dealing (some j)⟩
variable (π sl j cs r y) in
abbrev got : Given (E G) := mingled y (gift π sl j cs r) j
variable (π sl j cs r y) in
def vector (e : Option Echo) : Moulin.Engine.Dealt := e.elim 0 fun e => ∑ i, (got π sl j cs r y).opened (.inl e) π.t j i
theorem vector_one (hj : j ∈ π.t.old) :
    vector π sl j cs r y (some .one) = ∑ i ∈ π.t.old ∩ G.C, (sentOf (r i)).dealing (some j) := by
  simp only [vector, Option.elim_some, Given.opened, show j ∈ π.t.new from hj, true_and]
  rw [sum_ite_mem, univ_inter]
  exact sum_congr rfl fun i hi => if_pos (mem_inter.1 hi).2
include g in
theorem relayed {ds} (B : Glob π sl X ds) (sf : cs <:+ ds)
    (M : ∀ i ∈ π.Crew, Mark π X cs i (r i) ∧ Told π sl cs i (r i) (y i)) (hj : j ∈ π.Crew) {e}
    (he : ∀ i ∈ π.t.old, sends cs.length (r i) = some e) {x : Box.Party G → List ℕ}
    (hx : ∀ i ∈ π.t.old, x i = opened (r i)) (ne : cs ≠ []) (h1 : e = .one → cs.length ≠ 21)
    (all : ∀ a ∈ π.Crew, Path.Holds X.u X.v (rid π) a (· ∈ Others π.ρ a) (kx π sl a)) :
    Path.Fits (Λ := OneWorld.digests π.k π.Φ) (OneWorld.seen π.k π.Φ) π.f
      ⟨c, j, π.t, .test (.inl e) (chain π cs) x⟩ (got π sl j cs r y) X.u (rid π) π.dr.pk
      (rows π X.born X.b (st _ X.c X.w z)) X.v
      (vector π sl j cs r y (some e)) (kx π sl j) := by
  have other {i} (h : i ≠ j) : j ∈ Others π.ρ i := mem_erase.2 ⟨h.symm, mem_all.2 (mem_sdiff.1 hj).1⟩
  refine .inr ⟨_, _, _, rfl, fun i hi => ?_, fun e1 i hi => ?_, fun _ a ha b hb ne => ?_, rfl⟩
  · rw [(all_old e).1] at hi
    have ho := mem_all.1 (mem_erase.1 hi).2
    rw [hx i ho]
    by_cases q : i ∈ G.C
    · refine ⟨(if_pos q).trans ?_, fun h => absurd q h⟩
      simp only [gift]
      erw [he i ho]
      rfl
    have hc := mem_sdiff.2 ⟨ho, q⟩
    refine ⟨?_, fun _ => logged ((M i hc).1.book e (he i ho))⟩
    rw [g.sym hj hc (mem_erase.1 hi).1.symm]
    exact (if_neg q).trans ((M i hc).2.tags e (he i ho) j (other (mem_erase.1 hi).1))
  · cases e1
    have hc := (mem_erase.1 hi).2
    have ho := (mem_sdiff.1 hc).1
    erw [B.sealed sf (M i hc).1 (he i ho), g.sym hj hc (mem_erase.1 hi).1.symm]
    exact (if_neg (mem_sdiff.1 hc).2).trans
      ((M i hc).2.seals (by simpa [sends, h1 rfl] using he i ho) ne j (other (mem_erase.1 hi).1) (mem_sdiff.1 hj).2)
  · have ha' : a ∈ π.Crew := mem_sdiff.2 ⟨mem_all.1 (mem_sdiff.1 ha).1, (mem_sdiff.1 ha).2⟩
    have hb' : b ∈ π.Crew := mem_sdiff.2 ⟨mem_all.1 (mem_sdiff.1 hb).1, (mem_sdiff.1 hb).2⟩
    rw [(all a ha' b (mem_erase.2 ⟨ne.symm, (mem_sdiff.1 hb).1⟩)).2, (all b hb' a (mem_erase.2 ⟨ne, (mem_sdiff.1 ha).1⟩)).2, g.sym ha' hb' ne]
variable {giv giv' off : Moulin.Engine.Dealt} {m : Sent (E G)} {k' : Got (E G) → PartyProg (E G) (Option (Moulin.Engine.Kept (E G)))} {r' : Moulin.Proof.Late.Wit.Halt G} {b : Common (E G)}
  {held : Fin 192 → Cell → Moulin.Fp} {a : Moulin.Engine.Run (E G)}
  {uc : CrsLayer.Book (E G) (ComKeys (E G))} {w : World (E G)}
variable (sl X c j giv' r') in
def Moved (d : List (Common (E G))) (y' : Said π.k) (X' : Board π) : Prop := Glob π sl X' d ∧ Frame X X' c j d.length ∧
  Pos π sl X' d giv' j r' c ∧ Mark π X' d j r' ∧ Told π sl d j r' y'
variable (B : Glob π sl X (read π cs b :: cs)) (hc : π.hon[c]? = some j) (P : Pos π sl X cs giv j (.inr (m, k')) c)
  (one' : waits r' = some .one ↔ cs = []) (last : cs.length + 1 = 21 ↔ r'.isLeft) (hp : ∀ e ∈ waits r', Moulin.Proof.Late.Wit.place e = cs.length + 1)
  (A : Acted OK OG X z c j cs giv' off r' (read π cs b) held a uc w)
include B hc P one' last hp A
theorem finish {b' : DigestLayer.Book (E G) (Item G)} {u' v' sh} (b1 : b'.runs = X.b.runs ∧ b'.gates = X.b.gates ∧ b'.names = X.b.names ∧ ∀ x ∈ b'.listed, x.1 ∈ G.C)
      (b2 : b'.held = hold π (read π cs b :: cs) :: X.b.held)
      (b3 : b'.sent = (sends (read π cs b :: cs).length r').toList.map (fun e => ⟨j, .inl e, hold π (read π cs b :: cs), opened r'⟩) ++ X.b.sent)
      (b4 : b'.rid = Function.update X.b.rid c (some (rid π))) (b5 : X.b.met ⊆ b'.met ∧ (cs ≠ [] → c ∈ b'.met))
      (u1 : u'.rid = Function.update X.u.rid (wide π.l c) (some (rid π)) ∧ u'.out = X.u.out ∧ u'.own = X.u.own)
      (u2 : ∀ i ≠ j, u'.rings (.inl (rid π), i) = X.u.rings (.inl (rid π), i)) (u3 : v'.mark = X.v.mark ∧ X.v.keys <+: v'.keys)
      (u4 : Path.Holds u' v' (rid π) j (· ∈ Others π.ρ j) (kx π sl j))
      (ec : OnHosts.Path.Echoes π.f ⟨c, j, π.t, .other⟩ (kx π sl j) (rid π)
        ((OneWorld.seen π.k π.Φ).sealed (rows π X.born b' (st _ uc w z)))
        ((sends (read π cs b :: cs).length r').elim .nothing fun e => .echo (.inl e) (chain π (read π cs b :: cs)) (opened r')) sh) :
    Moved sl X c j giv' r' (read π cs b :: cs) (some ((some (.inl (((sentOf r').body,
      fun i => if i ∈ π.t.new ∩ G.C then (sentOf r').dealing (some i) else 0), opened r')), b'), sh)) ⟨u', b', uc, w, v', X.born⟩ := by
  have ho := seat_old hc
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read π cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  let X' : Board π := ⟨u', b', uc, w, v', X.born⟩
  have G' : Glob π sl X' d := ⟨by simp [X', w1, B.len], w2, fun x hx => B.kept x (c1.1 hx), c2.1 ▸ c2.2 ▸ B.made, b1.1.trans B.runs,
    ⟨b1.2.1.trans B.bare.1, b1.2.2.1.trans B.bare.2.1, b1.2.2.2⟩, fun x hx => (List.mem_cons.1 (b2 ▸ hx)).elim
      (fun e => ⟨d, List.suffix_rfl, e⟩) (B.held x), fun x hx => (List.mem_append.1 (b3 ▸ hx)).elim
      (fun h => let ⟨_, _, e⟩ := List.mem_map.1 h; ⟨d, List.suffix_rfl, e ▸ rfl⟩) (B.sent x), ⟨u1.2.1.trans B.out.1, u3.1.trans B.out.2⟩,
    fun c' i hi hr => by
      by_cases e : c' = c
      · subst e; obtain rfl := Option.some.inj (hc.symm.trans hi); exact u4
      intro i' hi'
      have q := B.keys c' i hi (by simpa [X', u1.1, Function.update_of_ne (wide_ne e)] using hr) i' hi'
      have ek : u'.key (.inl (rid π)) i i' = X.u.key (.inl (rid π)) i i' := by
        rw [OnHosts.Notes.key, u2 i (More.cast_ne hc hi e), OnHosts.Notes.key]
      obtain ⟨t, et⟩ := u3.2
      exact ⟨ek ▸ q.1.trans_le u3.2.length_le, by
        simp only [X', ek, OnHosts.Vault.key, ← et, List.getD_append _ _ _ _ q.1]; exact q.2⟩⟩
  have M' : Mark π X' d j r' := ⟨fun e he => t2 e (by
      unfold sends at he
      split at he
      · next h => exact .inl ⟨last.1 h, (Option.some.inj he).symm⟩
      · exact .inr he), fun e he => by simp [X', c3, Option.mem_def.1 he, d],
    fun e he => by simp [X', b3, Option.mem_def.1 he]⟩
  refine ⟨G', ⟨fun c' ne => ⟨by simp [X', w1, List.getElem?_set_ne ne.symm], by simp [X', b4, Function.update_of_ne ne],
      by simp [X', u1.1, Function.update_of_ne (wide_ne ne)], congrFun u1.2.2 _⟩, b5.1, u2, t1, ?_,
      fun x hx => b3 ▸ List.mem_append_right _ hx, fun x hx ne => c1.2 x hx fun _ _ e => ne (congrArg Prod.fst e)⟩,
    ⟨⟨a, run', a1, a2, a3, a4⟩, by simp [X', b4, u1.1, d], fun l => b5.2 fun e => by simp [d, e] at l, nofun, fun x hx e => ?_,
      fun e l => c1.2 _ (P.kept e (Nat.lt_of_succ_lt l)) fun e' he q => ?_⟩, M',
    ⟨rfl, rfl, nofun, fun e he i hi => ?_, fun he _ i hi q => ?_⟩⟩
  · rcases hw' : waits r' with _ | e
    exacts [.inl (by simp [X', c3, hw']), .inr ⟨e, (π.t, d), rfl, by simp [X', c3, hw', d]⟩]
  · rcases List.mem_append.1 (c3 ▸ hx) with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact le_rfl
    · exact (P.fresh x h e).trans (Nat.le_succ _)
  · have : Moulin.Proof.Late.Wit.place e = Moulin.Proof.Late.Wit.place e' := by
      have := congrArg Prod.snd q
      cases e <;> cases e' <;> first | rfl | cases this
    exact absurd (this.trans (hp e' he)) l.ne'
  · exact (ec _ _ _ (by rw [Option.mem_def.1 he]; rfl)).1 i ((all_old e).2.1 ▸ hi)
  · have hs : sends d.length r' = some .one := by rw [sends, if_neg (by simp [d, one'.1 he]), he]
    rw [← G'.sealed List.suffix_rfl M' hs z]
    exact (ec _ _ _ (by rw [hs]; rfl)).2 i (mem_erase.2 ⟨(mem_erase.1 hi).1, mem_sdiff.2
      ⟨mem_all.1 (mem_erase.1 hi).2, q⟩⟩) rfl ho
variable (M : ∀ i ∈ π.Crew, Mark π X cs i (r i) ∧ Told π sl cs i (r i) (y i))
include g M
theorem play_first (h0 : cs = []) (hf : off = 0) : ∃ y' X', Plays OK OG z (Wit.go (.reply c b 0 held) (got π sl j cs r y)) X y' X' ∧
    Moved sl X c j giv' r' (read π cs b :: cs) y' X' := by
  have A₀ := A
  have ho := seat_old hc
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read π cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 {v : View (E G) (Item G)} (e : v.runs = ProtocolView.Path.shown X.w) :
      X.b.sees v c = some (began π j, (π.t, cs), m.echo) := B.sees hc (by rw [e, shown_of ha₀ e2, e1]; rfl)
  have v1 {v : View (E G) (Item G)} (e : v.runs = ProtocolView.Path.shown w) : X.b.sees v c = some (began π j, (π.t, d), waits r') :=
    B.sees hc (by rw [e, shown_of run' a2, a1])
  have dec (i : Decidable (j ∈ π.t.old)) : @decide _ i = true := decide_eq_true ho
  have deed (v : View (E G) (Item G)) (e : v.runs = ProtocolView.Path.shown X.w) :
      X.b.deed π.A π.B π.k.nb v off (.reply c b 0 held) = some (.reply c (read π cs b) held off) := by
    rw [Book.deed, v0 e, Option.map_some, B.rewrite]
  have ech := echoed_eq (cs := d) ho r'
  have w1 := one'.2 h0
  have hs : sends d.length r' = some .one := by rw [sends, if_neg (by simp [d, h0]), w1]
  have D := below (X := X) (off := off) (c := c) (j := j) (x := .reply c b 0 held)
    (step := .first (rid π) (.inl (rid π).1.roster)) (done := .echo (.inl .one) (chain π d) (opened r'))
    (b' := (X.b.first π.A π.B c (began π j) 0 (π.t, d) (opened r')).2)
    (fun v e => by rw [Book.aim, v0 e, Option.map_some]; dsimp only; erw [if_pos h0, if_neg (show ¬ Reshares π.t from nofun)]; rfl) deed act (fun v v' e e' => by
      simp only [Book.note, v0 e, v1 e', Option.bind_some, ech, hs, h0, P.rid.1, if_true]
      rw [if_pos ⟨trivial, rfl, trivial, List.cons_ne_nil _ _⟩]
      simp only [Book.first, Book.echo, began, Option.getD_some]
      erw [dec]
      rfl) trivial
  have other {i} (hi : i ∈ Others π.ρ j) : j ∈ Others π.ρ i := mem_erase.2 ⟨(mem_erase.1 hi).1.symm, mem_all.2 ho⟩
  have crew {i} (hi : i ∈ Others π.ρ j) (q : i ∉ G.C) : i ∈ π.Crew := mem_sdiff.2 ⟨mem_all.1 (mem_erase.1 hi).2, q⟩
  have ct (i) (hi : i ∈ Others π.ρ j) : (got π sl j cs r y).ct i = if i ∈ G.C then π.ct else (π.dr.table (π.H j, sl i j)).1 :=
    ite_congr rfl (fun _ => rfl) fun q => ((M i (crew hi q)).2.first h0).2 j (other hi) (free hc)
  have host {i} (hi : i ∈ π.Crew) : X.v.host i = some (π.H i) := (congrFun (congrArg Prod.snd B.out.2) i).trans (g.host i hi).1
  obtain ⟨sh, u', v', p, q1, q2, q3, q4, q5, q6, q7, q8⟩ := Path.derives (S := OneWorld.seen π.k π.Φ) (K := π.k.K)
    (f := π.f) (k := π.dr) (e := got π sl j cs r y) (u := X.u) (v := X.v) (κ := kx π sl j) D (g.room hc)
    ⟨by simp [B.out.1], g.small⟩ hf rfl ⟨_, _, _, rfl⟩ (P.own h0).1 (host (seat_hon hc)) (fun i hi => ⟨(keyed_iff ho).2 hi, by
      by_cases q : i ∈ G.C
      · exact .inl ⟨q, _, ((P.own h0).2 i hi).1 q, by rw [ct i hi, kx, if_pos q]⟩
      · obtain ⟨U, a1, a2, a3, a4⟩ := ((P.own h0).2 i hi).2 q
        exact .inr ⟨U, a1, a2, a3, a4 ▸ host (crew hi q), by rw [ct i hi, kx, if_neg q, a4]⟩⟩) fun i hi => by
      rw [ct i ((keyed_iff ho).1 hi)]
      split
      exacts [g.any, (g.ct _).1]
  refine ⟨_, ⟨u', _, uc, w, v', X.born⟩, passes rfl (walk_keyed p), finish (sh := sh) B hc P one' last hp A₀ ⟨rfl, rfl, rfl, ?_⟩ (by simp only [Book.first, Book.echo, began]; erw [dec]; rfl)
    (by simp only [Book.first, Book.echo, began]; erw [dec, hs]; rfl) rfl ⟨fun _ => id, fun h => absurd h0 h⟩ ⟨q5, q6, q7⟩
    (fun i hi => q8 _ fun e => hi (congrArg Prod.snd e)) ⟨q1, q2⟩ q3 fun n d' x e => ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i1, i2⟩ := List.mem_filter.1 hi
      by_contra q
      have := B.write (More.mem_cast.2 (mem_sdiff.2 ⟨Enter.mem_seats.1 i1, q⟩))
      simp [this] at i2
    · exact B.bare.2.2 x hx
  · erw [hs] at e
    exact q4 n d' x e
theorem play_later (h0 : cs ≠ []) (hw : ∀ i ∈ π.t.old, waits (r i) = m.echo) (lt : cs.length < 21)
    (one : m.echo = some .one ↔ cs.length = 1) (hb : ∀ i ∈ π.t.old, b.aux i = opened (r i))
    (hf : off = vector π sl j cs r y m.echo) (rids : cs ≠ [] → ∀ c (j : Box.Party G), π.hon[c]? = some j → X.u.rid (wide π.l c) ≠ none) :
    ∃ y' X', Plays OK OG z (Wit.go (.reply c b 0 held) (got π sl j cs r y)) X y' X' ∧
      Moved sl X c j giv' r' (read π cs b :: cs) y' X' := by
  have A₀ := A
  have snd (i) (hi : i ∈ π.t.old) : sends cs.length (r i) = m.echo := by rw [sends, if_neg lt.ne, hw i hi]
  have ho := seat_old hc
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read π cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 {v : View (E G) (Item G)} (e : v.runs = ProtocolView.Path.shown X.w) :
      X.b.sees v c = some (began π j, (π.t, cs), m.echo) := B.sees hc (by rw [e, shown_of ha₀ e2, e1]; rfl)
  have v1 {v : View (E G) (Item G)} (e : v.runs = ProtocolView.Path.shown w) : X.b.sees v c = some (began π j, (π.t, d), waits r') :=
    B.sees hc (by rw [e, shown_of run' a2, a1])
  have dec (i : Decidable (j ∈ π.t.old)) : @decide _ i = true := decide_eq_true ho
  have deed (v : View (E G) (Item G)) (e : v.runs = ProtocolView.Path.shown X.w) :
      X.b.deed π.A π.B π.k.nb v off (.reply c b 0 held) = some (.reply c (read π cs b) held off) := by
    rw [Book.deed, v0 e, Option.map_some, B.rewrite]
  have ech := echoed_eq (cs := d) ho r'
  have r1 : X.b.rid c = some (rid π) := P.rid.1.trans (if_neg h0)
  have r2 : X.u.rid (wide π.l c) = some (rid π) := P.rid.2.trans (if_neg h0)
  have pos : 0 < cs.length := List.length_pos_iff.2 h0
  have met : m.echo = some .one ∨ c ∈ X.b.met := (Nat.eq_or_lt_of_le pos).imp (fun e => one.2 e.symm) P.met
  let b₁ : DigestLayer.Book (E G) (Item G) := { X.b with met := if m.echo = some .one then c :: X.b.met else X.b.met }
  have met₁ : c ∈ b₁.met := by unfold b₁; dsimp only; split; exacts [List.mem_cons_self .., met.resolve_left ‹_›]
  have keep : (sends d.length r').filter (fun n => n ≠ .one ∧ c ∈ b₁.met) = sends d.length r' :=
    filter_self fun n hn => decide_eq_true ⟨fun e => by
      subst e
      unfold sends at hn
      split at hn
      · cases hn
      · exact h0 (one'.1 hn), met₁⟩
  let N := Book.next π.A π.B b₁ c j (sends d.length r') (hold π d) (opened r')
  have D := below (X := X) (off := off) (c := c) (j := j) (x := .reply c b 0 held)
    (step := m.echo.elim .other fun e => .test (.inl e) (chain π cs) fun i => if i ∈ e.pieces π.t then b.aux i else [])
    (done := N.1) (b' := N.2) (fun v e => by
      rw [Book.aim, v0 e, Option.map_some]
      dsimp only
      erw [if_neg h0]
      rcases he : m.echo with _ | n
      · rfl
      · simp only [Option.filter, decide_eq_true (met.imp (fun h => Option.some.inj (he.symm.trans h)) id), if_true, r1, began]
        erw [dec]
        rfl) deed act (fun v v' e e' => by
      simp only [Book.note, v0 e, v1 e', Option.bind_some, ech, h0, r1, if_false, Option.map_some, Option.getD_some]
      simp only [began]
      erw [dec]
      rfl) trivial
  have eN : N = ((sends d.length r').elim .nothing fun e => .echo (.inl e) (chain π d) (opened r'), { b₁ with
      sent := (sends d.length r').toList.map (fun e => ⟨j, .inl e, hold π d, opened r'⟩) ++ X.b.sent
      held := hold π d :: X.b.held }) := by
    unfold N Book.next
    rw [keep]
    cases sends d.length r' <;> rfl
  rw [eN, show ∀ o : Option Echo, widen (T := T G) π.l (o.elim .nothing fun e => .echo (.inl e) (chain π d) (opened r')) =
    o.elim .nothing fun e => .echo (.inl e) (chain π d) (opened r') by rintro (_ | _) <;> rfl] at D
  have all (a) (ha : a ∈ π.Crew) :=
    (place_of ha).elim fun c' h => B.keys c' a h (rids h0 c' a h)
  obtain ⟨sh, v', p, q1, q2, q3⟩ := Path.goes_on (S := OneWorld.seen π.k π.Φ) (K := π.k.K)
    (f := π.f) (k := π.dr) (e := got π sl j cs r y) (u := X.u) (v := X.v) D (g.room hc) ⟨by simp [B.out.1], g.small⟩ r2
    (all j (seat_hon hc)) (by
      rw [hf]
      rcases he : m.echo with _ | n
      · exact .inl ⟨rfl, rfl⟩
      · exact relayed g B (List.suffix_cons _ _) M (seat_hon hc) (fun i hi => (snd i hi).trans he)
          (fun i hi => by rw [if_pos ((all_old n).2.2 ▸ hi), hb i hi]) h0 (fun _ => lt.ne) all)
    (by cases sends d.length r'; exacts [.inl rfl, .inr ⟨_, _, _, rfl⟩])
  refine ⟨_, ⟨X.u, _, uc, w, v', X.born⟩, passes rfl (walk_keyed p), finish (sh := sh) B hc P one' last hp A₀ ⟨rfl, rfl, rfl, B.bare.2.2⟩ rfl rfl (Function.update_eq_self_iff.2 r1.symm).symm
    ⟨fun x hx => ?_, fun _ => met₁⟩ ⟨(Function.update_eq_self_iff.2 r2.symm).symm, rfl, rfl⟩ (fun _ _ => rfl) ⟨q2, q1 ▸ List.prefix_rfl⟩
    (fun i hi => ⟨q1 ▸ (all j (seat_hon hc) i hi).1, Eq.trans (by rw [OnHosts.Vault.key, q1]; rfl) (all j (seat_hon hc) i hi).2⟩) q3⟩
  unfold b₁; dsimp only; split
  exacts [List.mem_cons_of_mem _ hx, hx]
omit A in
theorem play_reply {v} (hh : (honest π.t.old).head? = some h)
    (hw : ∀ i ∈ π.t.old, waits (r i) = m.echo) (lt : cs.length < 21)
    (one : m.echo = some .one ↔ cs.length = 1) (nil : cs = [] → m.echo = none)
    (hb : ∀ i ∈ π.t.old, b.aux i = if cs = [] then listing (π.K i) 0 else opened (r i))
    (first : cs ≠ [] → ∀ i ∈ π.t.old, cs.getLast?.elim [] (·.aux i) = listing (π.K i) 0)
    (rids : cs ≠ [] → ∀ c (j : Box.Party G), π.hon[c]? = some j → X.u.rid (wide π.l c) ≠ none) (hO : ∀ e ∈ m.echo, ∀ a x, OG (a, e, x) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ π.t.old, (sentOf (r i)).dealing (some j) else giv)
    (hk : ∀ x, (∀ e ∈ m.echo, x = v.1) → Enter.Hops (k' ⟨(read π cs b).body, held, giv', x,
      if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none) :
    ∃ y' X', Plays OK OG z (Wit.go (.reply c b 0 held) (got π sl j cs r y)) X y' X' ∧
      Moved sl X c j giv' r' (read π cs b :: cs) y' X' := by
  have ho := seat_old hc
  have snd (i) (hi : i ∈ π.t.old) : sends cs.length (r i) = m.echo := by rw [sends, if_neg lt.ne, hw i hi]
  obtain ⟨a, uc, w, A⟩ := act_reply (OK := OK) (OG := OG) (z := z) (off := vector π sl j cs r y m.echo) hh B hc P
    (r := r) (v := v) (fun e he i hi => have ne : cs ≠ [] := fun h => by simp [nil h] at he
      ⟨fun q => ⟨(M i (mem_sdiff.2 ⟨hi, q⟩)).1.tag e (snd i hi ▸ he), (M i (mem_sdiff.2 ⟨hi, q⟩)).1.com e (hw i hi ▸ he)⟩,
        by simp [read, hb i hi, ne, opened, hw i hi, Option.mem_def.1 he], first ne i hi⟩)
    (fun h => ⟨by simp [read, hb j ho, h], by simp [read, h]⟩) hO hg (fun e => e ▸ vector_one ho) hk hne hp
  by_cases h0 : cs = []
  · exact play_first g B hc P one' last hp A M h0 (by rw [nil h0]; rfl)
  · exact play_later g B hc P one' last hp A M h0 hw lt one (fun i hi => (hb i hi).trans (if_neg h0)) rfl rids
end MoulinUnaided.Whole.Committees.Wit.Even
