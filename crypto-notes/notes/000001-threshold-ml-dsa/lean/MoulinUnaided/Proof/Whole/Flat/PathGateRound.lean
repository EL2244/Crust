import MoulinUnaided.Proof.EngineWitness.EnterLoop
import MoulinUnaided.Proof.Whole.Channels.LateWitRound
import MoulinUnaided.Proof.Whole.Flat.PathGateReply
open Moulin.Proof.Late.Wit MoulinUnaided.Box MoulinUnaided.Engine.Witness.Enter MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk hiding Shows st does acts_reply below mid
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew Ahead echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.DigestLayer.Lines (wide widen)
open MoulinUnaided.Whole.Pairwise.OnHosts.Path (walk_keyed)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown Shows)
open MoulinUnaided.Whole.ProtocolView.Path.Flat (does acts_reply acts_gate)
open Moulin.Proof.Late.Wit (At E task T op Halt waits sends Others old_new mem_all keyed_iff place at_head mem_of_lookup all_old filter_self echo_old Blind blind index)
variable {G : Box.Setup} {π : Plan G} {sl : Slots π} {OK : (z : (V G).Z) → (V G).V z} {OG : Point (E G) → Val (E G)} {X : Board π}
  {z : (V G).σ} {c : ℕ} {j h : Box.Party G} {cs : List (Common (E G))} {r : Box.Party G → Moulin.Proof.Late.Wit.Halt G} {y : Box.Party G → Said π.k}

theorem play_roll (f : ℕ → Box.Party G → Wit.Hub π.s π.k (Said π.k)) (I : ℕ → Board π → Prop) (Q : ℕ → Said π.k → Board π → Prop)
    (step : ∀ c j X, π.hon[c]? = some j → I c X → ∃ y X', Plays OK OG z (f c j) X y X' ∧
      I (c + 1) X' ∧ Q c y X' ∧ ∀ c' < c, ∀ y', Q c' y' X → Q c' y' X') (h0 : I 0 X) :
    ∃ y X', Plays OK OG z (Wit.turns π.t f) X y X' ∧ I π.hon.length X' ∧
      (∀ c j, π.hon[c]? = some j → Q c (y j) X') ∧ ∀ j ∉ π.hon, y j = none := by
  have aux : ∀ (l : List (Box.Party G)) n X, (∀ i, l[i]? = π.hon[n + i]?) → n + l.length = π.hon.length → I n X →
      ∃ ys X', Plays OK OG z ((l.zipIdx n).mapM fun x => f x.2 x.1) X ys X' ∧ I π.hon.length X' ∧
        ys.length = l.length ∧ (∀ i y, ys[i]? = some y → Q (n + i) y X') ∧ ∀ c' < n, ∀ y', Q c' y' X → Q c' y' X' := by
    intro l
    induction l with
    | nil => exact fun n X _ e h => ⟨[], X, Under.pure _, e ▸ h, rfl, nofun, fun _ _ _ => id⟩
    | cons a l ih =>
      intro n X hl e h
      obtain ⟨y, X₁, p, i₁, q, kp⟩ := step n a X (hl 0).symm h
      obtain ⟨ys, X₂, p', i₂, len, q', kp'⟩ := ih (n + 1) X₁ (fun i => (hl (i + 1)).trans (by congr 1; omega)) (by simp at e; omega) i₁
      refine ⟨y :: ys, X₂, ?_, i₂, by simp [len], fun i y' hi => ?_, fun c' l y' h => kp' c' (by omega) y' (kp c' l y' h)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact Under.bind p (Under.bind p' (Under.pure _))
      · rcases i with _ | i
        · cases hi; exact kp' n (by omega) _ q
        · exact (by omega : n + 1 + i = n + (i + 1)) ▸ q' i y' hi
  obtain ⟨ys, X', p, i, len, q, -⟩ := aux _ 0 X (fun i => by rw [Nat.zero_add]) (Nat.zero_add _) h0
  refine ⟨_, X', Under.map _ p, i, fun c j hc => ?_, fun j hj =>
    List.getD_eq_default _ _ (len.trans_le (List.idxOf_eq_length_iff.2 hj).ge)⟩
  obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 hc
  have e := (show π.hon.Nodup from More.cast_nodup π.t).idxOf_getElem c l1
  rw [l2] at e
  have := q c _ (List.getElem?_eq_getElem (len ▸ l1))
  rw [Nat.zero_add] at this
  erw [e, List.getD_eq_getElem _ _ (len ▸ l1)]
  exact this
variable (sl) in
structure Rest (cs : List (Common (E G))) (giv : Box.Party G → Moulin.Engine.Dealt) (r : Box.Party G → Moulin.Proof.Late.Wit.Halt G) (y : Box.Party G → Said π.k)
    (X : Board π) : Prop where
  glob : Glob π sl X cs
  seat : ∀ c j, π.hon[c]? = some j → Pos π sl X cs (giv j) j (r j) c ∧ Mark π X cs j (r j) ∧ Told π sl cs j (r j) (y j)
  first : cs ≠ [] → ∀ i ∈ π.t.old, cs.getLast?.elim [] (·.aux i) = listing (π.K i) 0
theorem Rest.all {giv} (B : Rest sl cs giv r y X) (i) (hi : i ∈ π.Crew) :
    Mark π X cs i (r i) ∧ Told π sl cs i (r i) (y i) := (place_of hi).elim fun c h => (B.seat c i h).2
variable (π sl cs r) in
def line : Flight G := ⟨fun i => (sentOf (r i)).body, fun i => if cs = [] then listing (π.K i) 0 else opened (r i),
  fun j => gift π sl j cs r⟩
variable (π r) in
def toss : Coins (E G) := ((π.t.old.sort (· ≤ ·)).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0)
variable (g : Good π) (hh : (honest π.t.old).head? = some h)
include g hh
theorem play_round {L giv r' g₀ ns} (hn : ns = 0) (B : Rest sl cs giv r y X) (lt : cs.length < 21)
    (hr : ∀ j ∈ π.t.old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt π.t 14 j cs.length ∧ Enter.Deaf True m.echo k' ∧
      (cs = [] → Moulin.Proof.Late.Wit.Blind k') ∧ Enter.Hops (k' (relay π.t L g₀ (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none ∧
      (cs.length + 1 = 21 ↔ (r' j).isLeft) ∧ (waits (r' j) = some .one ↔ cs = []) ∧ ∀ e ∈ waits (r' j), place e = cs.length + 1)
    (hO : ∀ e ∈ echoAt π.t 14 h cs.length, ∀ a x, OG (a, e, x) = (toss π r, g₀)) :
    ∃ b y' X', Plays OK OG z (Wit.stage π.t L ns y (line π sl cs r)) X y' X' ∧ Rest sl (b :: cs)
      (fun j => if cs.length = 1 then (relay π.t L g₀ (fun i => sentOf (r i)) j).given else giv j) r' y' X' := by
  subst hn
  have ho : h ∈ π.t.old := seat_old (head_zero hh)
  let bd (j : Box.Party G) := if j ∈ G.C then (sentOf (r j)).body else body (y j)
  have hb : ∀ j ∈ π.t.old ∪ π.t.new, bd j = (sentOf (r j)).body := fun j hj => by
    by_cases q : j ∈ G.C
    exacts [if_pos q, (if_neg q).trans (B.all j (mem_sdiff.2 ⟨mem_all.1 hj, q⟩)).2.body]
  let b : Common (E G) := ⟨common π.t L bd, fun _ => .inr 0,
    fun i => if i ∈ G.C then (line π sl cs r).aux i else aux (y i), 0⟩
  have ha (i) (hi : i ∈ π.t.old) : b.aux i = if cs = [] then listing (π.K i) 0 else opened (r i) := by
    by_cases q : i ∈ G.C
    exacts [if_pos q, (if_neg q).trans (B.all i (mem_sdiff.2 ⟨hi, q⟩)).2.aux]
  obtain ⟨y', X', p, inv, q, -⟩ := play_roll (OK := OK) (OG := OG) (z := z) (X := X)
    (fun c j => Wit.go (.reply c b 0 (Engine.Witness.held π.t L bd j)) (got π sl j cs r y))
    (fun c X => Glob π sl X (read π cs b :: cs) ∧ (∀ c' ≥ c, ∀ j, π.hon[c']? = some j → Pos π sl X cs (giv j) j (r j) c') ∧
      (∀ i ∈ π.Crew, Mark π X cs i (r i)) ∧ (cs ≠ [] → ∀ c (j : Box.Party G), π.hon[c]? = some j → X.u.rid (wide π.l c) ≠ none))
    (fun c y' X => ∀ j, π.hon[c]? = some j → Pos π sl X (read π cs b :: cs)
      (if cs.length = 1 then (relay π.t L g₀ (fun i => sentOf (r i)) j).given else giv j) j (r' j) c ∧
      Mark π X (read π cs b :: cs) j (r' j) ∧ Told π sl (read π cs b :: cs) j (r' j) y') (fun c j X₁ hc ⟨i1, i2, i3, i4⟩ => by
      have hj := seat_old hc
      obtain ⟨m, k', e, hm, hd, hl, hk, hne, last, one', hp⟩ := hr j hj
      obtain ⟨y', X', p, m1, m2, m3⟩ := play_reply (OK := OK) (OG := OG) (z := z) (held := Engine.Witness.held π.t L bd j)
        (giv' := if cs.length = 1 then (relay π.t L g₀ (fun i => sentOf (r i)) j).given else giv j) g i1 hc (e ▸ i2 c le_rfl j hc)
        one' last hp (fun i hi => ⟨i3 i hi, (B.all i hi).2⟩) (v := (toss π r, g₀)) hh (fun i hi => by
          obtain ⟨m', _, e', hm', -⟩ := hr i hi
          rw [e', hm, echo_old hj hi]; exact hm') lt (hm ▸ Enter.echoAt_one) (fun h => by rw [hm, h]; simp [echoAt]) ha B.first i4
        (fun e he => hO e (echo_old hj ho _ ▸ hm ▸ he)) (by simp only [hm, Enter.echoAt_one]; rfl) (fun x hx => by
          have := hd.apply (relay π.t L g₀ (fun i => sentOf (r i)) j) (c := x)
            (x := if cs.length = 1 then (relay π.t L g₀ (fun i => sentOf (r i)) j).given else giv j)
            (fun h => if_pos (Enter.echoAt_one.1 (hm ▸ h))) fun _ h2 _ => by
              obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
              simp [hx e' hn, relay, e, hn, toss, show (sentOf (.inr (m, k'))).echo = m.echo from rfl]
          rw [← this] at hk
          by_cases h0 : cs = []
          · rw [← hl h0 _ (DigestLayer.digits (π.A.of (π.A.sid (rid π))))] at hk
            refine (congrArg (fun x => Enter.Hops (k' x) (r' j)) ?_).mpr hk
            rw [Got.mk.injEq]
            exact ⟨by simp only [read, if_pos h0, b, Enter.common_congr hb]; rfl, congrFun (Enter.held_congr hb) _, rfl, rfl,
              by simp [relay, e, sentOf], rfl⟩
          · refine (congrArg (fun x => Enter.Hops (k' x) (r' j)) ?_).mpr hk
            rw [Got.mk.injEq]
            exact ⟨by simp only [read, if_neg h0, b, Enter.common_congr hb]; rfl, congrFun (Enter.held_congr hb) _, rfl, rfl,
              by simp [relay, e, sentOf], rfl⟩) hne
      refine ⟨y', X', p, ⟨m1, fun c' l i hi => (i2 c' (by omega) i hi).keep m2 (by omega) (More.cast_ne hc hi (by omega)),
        fun i hi => (i3 i hi).keep m2 (.inr (by simp)), fun ne c' i hi => ?_⟩, fun i hi => ?_, fun c' l y' q i hi =>
          ⟨(q i hi).1.keep m2 l.ne (More.cast_ne hc hi l.ne), (q i hi).2.1.keep m2 (.inl (More.cast_ne hc hi l.ne)), (q i hi).2.2⟩⟩
      · by_cases e : c' = c
        · rw [e, m3.1.rid.2]; simp
        · rw [(m2.runs c' e).2.2.1]; exact i4 ne c' i hi
      · obtain rfl := Option.some.inj (hc.symm.trans hi); exact m3)
    ⟨B.glob.more _, fun c _ j hc => (B.seat c j hc).1, fun i hi => (B.all i hi).1, fun ne c j hc => by
      rw [(B.seat c j hc).1.rid.2, if_neg ne]; simp⟩
  refine ⟨_, y', X', p, inv.1, fun c j hc => q c j hc j hc, fun _ i hi => ?_⟩
  rcases cs with _ | ⟨a, cs⟩
  · exact ha i hi
  · exact B.first (List.cons_ne_nil _ _) i hi
theorem play_loop {L g₀ ns kp} (hn : ns = 0) (hk : ∀ j ∈ π.t.old ∪ π.t.new, (kp j).isSome) (ls : List ℕ) :
    ∀ p r, p + ls.length = 21 → Ahead π.t L g₀ kp r →
    (∀ j ∈ π.t.old, ∃ Post, (r j).Obeys True ((List.range' p ls.length).map (echoAt π.t 14 j)) Post) →
    (p = 0 → ∀ j ∈ π.t.old, ∀ m k', r j = .inr (m, k') → Moulin.Proof.Late.Wit.Blind k') →
    ∃ vals : ℕ → Val (E G), ∀ OG : Point (E G) → Val (E G),
      (∀ i ≥ p, ∀ e ∈ echoAt π.t 14 h i, ∀ a x, OG (a, e, x) = vals i) → ∀ (sl : Slots π) cs giv y X, cs.length = p → Rest sl cs giv r y X →
      ∃ (script : List (Flight G)), script.length = ls.length ∧ ∃ y' X' cs' giv' r',
        Plays OK OG z (script.foldlM (Wit.stage π.t L ns) y) X y' X' ∧ Rest sl cs' giv' r' y' X' ∧
        cs'.length = 21 ∧ ∀ j ∈ π.t.old, r' j = .inl (kp j) := by
  have ho : h ∈ π.t.old := seat_old (head_zero hh)
  induction ls with
  | nil =>
    intro p r len hA hO _
    refine ⟨fun _ => ((0, 0, 1, 0), 0), fun _ _ _ cs giv y X e B => ⟨[], rfl, y, X, cs, giv, r, Under.pure _, B, e.trans len, fun j hj => ?_⟩⟩
    refine hA.elim (· j (mem_all.2 hj)) fun hA => ?_
    have h1 := hA.1 j (mem_all.2 hj)
    obtain ⟨_, h2⟩ := hO j hj
    rcases e : r j with o | ⟨m, k'⟩ <;> rw [e] at h1 h2
    · cases h1
    · obtain ⟨_, e, -⟩ := h2; cases e
  | cons n ls ih =>
    intro p r len hA hO hB
    obtain ⟨hS, n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h (mem_all.2 ho))
      obtain ⟨_, this⟩ := hO h ho
      rw [hA h (mem_all.2 ho)] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, mem_all.2 ho⟩ hn' hk
    have h3 : ∀ j ∈ π.t.old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt π.t 14 j p ∧ Enter.Deaf True m.echo k' ∧
        Enter.Hops (k' (relay π.t L g₀ (fun i => sentOf (r i)) j)) (r' j) ∧
        ∃ Post, (r' j).Obeys True ((List.range' (p + 1) ls.length).map (echoAt π.t 14 j)) Post := by
      intro j hj
      have g1 := hS j (mem_all.2 hj)
      obtain ⟨_, g2⟩ := hO j hj
      have g3 := h1 j (mem_all.2 hj)
      rcases e : r j with o | ⟨m, k'⟩
      · simp [e] at g1
      rw [e] at g2
      simp only [e, Sum.elim_inr] at g3
      obtain ⟨es, e', hd, ho⟩ := g2
      obtain ⟨e1, rfl⟩ := List.cons.inj e'
      exact ⟨m, k', rfl, e1.symm, hd, g3, _, (ho _).hops g3⟩
    simp only [List.length_cons] at len
    obtain ⟨vals, hv⟩ := ih (p + 1) r' (by omega) h2 (fun j hj => let ⟨_, _, q⟩ := h3 j hj; q.2.2.2.2) nofun
    refine ⟨Function.update vals p (toss π r, g₀), fun OG hO' sl cs giv y X e B => ?_⟩
    subst e
    obtain ⟨b, y', X', p1, B'⟩ := play_round (OK := OK) (OG := OG) (z := z) (r' := r') g hh hn B (by omega) (fun j hj => by
      obtain ⟨m, k', e, a1, a2, a3, Post, a4⟩ := h3 j hj
      have ne := Enter.Ahead.ne h2 hk (mem_all.2 hj)
      refine ⟨m, k', e, a1, a2, fun h0 => hB (congrArg _ h0) j hj m k' e, a3, ne, ?_⟩
      rcases e' : r' j with (_ | a) | ⟨m', k''⟩ <;> rw [e'] at a4
      · exact absurd e' ne
      · have := (a4 a rfl).1
        simp only [List.map_eq_nil_iff, List.range'_eq_nil_iff] at this
        exact ⟨by simp; omega, by simp [waits]; rintro rfl; simp at len; omega, nofun⟩
      · obtain ⟨es, e₁, -⟩ := a4
        rcases ls with _ | ⟨_, ls⟩
        · cases e₁
        simp only [List.length_cons] at len
        rw [show waits (.inr (m', k'')) = _ from (List.cons.inj e₁).1.symm]
        refine ⟨by simp; omega, ?_, fun e he => (index hj he).symm⟩
        rw [Enter.echoAt_one, ← List.length_eq_zero_iff]
        omega) fun e he a x => (hO' _ le_rfl e he a x).trans (Function.update_self ..)
    obtain ⟨script, sl₂, y₂, X₂, cs₂, giv₂, r₂, p2, q⟩ := hv OG (fun i hi e he a x => (hO' i (by omega) e he a x).trans
      (Function.update_of_ne (by omega) ..)) sl _ _ y' X' rfl B'
    exact ⟨_ :: script, congrArg (· + 1) sl₂, y₂, X₂, cs₂, giv₂, r₂, by rw [List.foldlM_cons]; exact Under.bind p1 p2, q⟩
end MoulinUnaided.Whole.Committees.Wit.Even
