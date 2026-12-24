import MoulinUnaided.Proof.EngineWitness.EnterLoop
import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Channels.LateWitRound
import MoulinUnaided.Proof.Whole.Channels.LateWitSignReply
open MoulinUnaided.Box MoulinUnaided.Engine.Witness.Enter
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
open MoulinUnaided.Engine.Witness.Enter (Ahead echoAt Deaf Keeps together_round)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {p : Plan k} {K : MoulinUnaided.Whole.LatticeCommit.ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {X₀ X : Board k}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {z : (W G).K.σ}
  {c n : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r r' : MoulinUnaided.Box.Party G → Halt G} {giv : MoulinUnaided.Box.Party G → Engine.Dealt}
  {L : Layout (E G)} {g : Engine.Coin}

theorem Rest.all (R : Rest p K X₀ cs giv r X) (i) (hi : i ∈ p.all) : Mark p X cs i (r i) :=
  (Enter.place_of hi).elim fun c h => (R.seat c i h).2
variable (p K L cs r) in
def reply : Common (E G) := ⟨common p.t L fun i => (sentOf (r i)).body, fun _ => .inr 0,
  fun i => if cs = [] then p.lists K i else p.said i (r i), 0⟩
variable (p L g n cs r) in
def Next (j : MoulinUnaided.Box.Party G) (y : Halt G) : Prop := ∃ m k', r j = .inr (m, k') ∧ Enter.Deaf (j ∈ p.t.old) m.echo k' ∧
  (cs = [] → Blind k') ∧ Enter.Hops (k' (relay p.t L g (fun i => sentOf (r i)) j)) y ∧ y ≠ .inl none ∧
  (cs.length + 1 = p.len ↔ y.isLeft) ∧ (waits y = some .one ↔ cs = [])
variable (p L g cs r giv) in
abbrev given (j : MoulinUnaided.Box.Party G) : Engine.Dealt := if cs.length = 1 then (relay p.t L g (fun i => sentOf (r i)) j).given else giv j
theorem play_seat {y} (B : Base p dr X₀) (hh : (p.t.old.sort (· ≤ ·)).head? = some h)
    (N : Glob p K X₀ X (p.read cs (reply p K cs r L) :: cs)) (hc : p.seats[c]? = some j) (P : Pos p X cs (giv j) j (r j) c)
    (M : ∀ i ∈ p.all, Mark p X cs i (r i)) (hw : ∀ i ∈ p.all, waits (r i) = echoAt p.t n i cs.length) (lt : cs.length < p.len)
    (first : cs ≠ [] → ∀ i ∈ p.all, cs.getLast?.elim [] (·.aux i) = p.lists K i)
    (rids : cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), p.seats[c]? = some j → X.u.rid (p.o + c) ≠ none) (hn : Next p cs r L g j y)
    (hO : ∀ e ∈ echoAt p.t n j cs.length, e = .four ∨ j ∈ p.t.old →
      ∀ a, OG (a, e, ∑ _i ∈ e.pieces p.t, p.pv.1) = ((sentOf (r h)).coin.getD (0, 0, 1, 0), g)) :
    ∃ X', Go K dr OK OG s z X X' ∧ Moved p K X₀ X c j (given p cs r giv L g j) y (p.read cs (reply p K cs r L) :: cs) X' := by
  have hj := seat_all hc
  obtain ⟨m, k', e, hd, hl, hk, hne, last, one'⟩ := hn
  have hm : m.echo = echoAt p.t n j cs.length := by have := hw j hj; rwa [e] at this
  refine play_reply (held := held p.t L (fun i => (sentOf (r i)).body) j) B N hc (e ▸ P) one' last M (fun e he i hi =>
      (hw i (Enter.senders_sub _ _ hi)).trans (Enter.echoAt_spec (hm ▸ he) i hi)) lt (hm ▸ Enter.echoAt_one)
    (fun h => by rw [hm, h]; simp [echoAt]) rfl first rids (fun e he => hO e (hm ▸ he))
    (by simp only [hm, Enter.echoAt_one]; rfl) (fun x hx => ?_) hne
  have := hd.apply (relay p.t L g (fun i => sentOf (r i)) j) (c := x) (x := given p cs r giv L g j)
    (fun h => if_pos (Enter.echoAt_one.1 (hm ▸ h))) fun ho h2 h4 => by
      obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
      simp [hx e' hn (fun c => h4 (c ▸ hn)) ho, relay, e, hn, hh, show (sentOf (.inr (m, k'))).echo = m.echo from rfl]
  rw [← this] at hk
  by_cases h0 : cs = []
  · rw [← hl h0 _ (MoulinUnaided.Whole.DigestLayer.digits (k.A.of (k.A.sid p.rd)))] at hk
    refine (congrArg (fun x => Enter.Hops (k' x) y) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨by simp only [Plan.read, if_pos h0]; rfl, rfl, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
  · refine (congrArg (fun x => Enter.Hops (k' x) y) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨by simp only [Plan.read, if_neg h0]; rfl, rfl, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
theorem Rest.rids (R : Rest p K X₀ cs giv r X) (ne : cs ≠ []) (c) (j : MoulinUnaided.Box.Party G) (hc : p.seats[c]? = some j) : X.u.rid (p.o + c) ≠ none := by
  rw [(R.seat c j hc).1.rid.2, if_neg ne]; simp
theorem play_round (B : Base p dr X₀) (hh : (p.t.old.sort (· ≤ ·)).head? = some h) (R : Rest p K X₀ cs giv r X)
    (hw : ∀ i ∈ p.all, waits (r i) = echoAt p.t n i cs.length) (lt : cs.length < p.len) (hn : ∀ j ∈ p.all, Next p cs r L g j (r' j))
    (hO : ∀ j ∈ p.all, ∀ e ∈ echoAt p.t n j cs.length, e = .four ∨ j ∈ p.t.old →
      ∀ a, OG (a, e, ∑ _i ∈ e.pieces p.t, p.pv.1) = ((sentOf (r h)).coin.getD (0, 0, 1, 0), g)) :
    ∃ b X', Go K dr OK OG s z X X' ∧ Rest p K X₀ (b :: cs) (given p cs r giv L g) r' X' := by
  set d := p.read cs (reply p K cs r L) :: cs
  obtain ⟨X', go, i1, -, -, -, q⟩ := roll (K := K) (dr := dr) (OK := OK) (OG := OG) (s := s) (z := z) (p := p) (X := X)
    (fun c X => Glob p K X₀ X d ∧ (∀ c' ≥ c, ∀ j, p.seats[c']? = some j → Pos p X cs (giv j) j (r j) c') ∧
      (∀ i ∈ p.all, Mark p X cs i (r i)) ∧ (cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), p.seats[c]? = some j → X.u.rid (p.o + c) ≠ none) ∧
      ∀ c' < c, ∀ j, p.seats[c']? = some j → Pos p X d (given p cs r giv L g j) j (r' j) c' ∧ Mark p X d j (r' j))
    (fun c j X₁ hc ⟨i1, i2, i3, i4, i5⟩ => by
      obtain ⟨X', go, m1, m2, m3⟩ := play_seat (OK := OK) (s := s) (z := z) B hh i1 hc (i2 c le_rfl j hc) i3 hw lt R.first i4
        (hn j (seat_all hc)) (hO j (seat_all hc))
      refine ⟨X', go, m1, fun c' l i hi => (i2 c' (by omega) i hi).keep m2 (by omega) (Enter.seat_ne hc hi (by omega)),
        fun i hi => (i3 i hi).keep m2 (.inr (by simp)), fun ne c' i hi => ?_, fun c' l i hi => ?_⟩
      · by_cases e : c' = c
        · rw [e, m3.1.rid.2]; simp
        · rw [(m2.runs _ (by omega)).2.2.1]; exact i4 ne c' i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      · exact ⟨(i5 c' l i hi).1.keep m2 l.ne (Enter.seat_ne hc hi l.ne), (i5 c' l i hi).2.keep m2 (.inl (Enter.seat_ne hc hi l.ne))⟩
      · obtain rfl := Option.some.inj (hc.symm.trans hi); exact m3)
    ⟨R.glob.more _, fun c _ j hc => (R.seat c j hc).1, R.all, R.rids, nofun⟩
  refine ⟨_, X', go, i1, fun c j hc => q c (List.getElem?_eq_some_iff.1 hc).1 j hc, fun _ i hi => ?_⟩
  rcases cs with _ | ⟨a, cs⟩
  · rfl
  · exact R.first (List.cons_ne_nil _ _) i hi
theorem next_stops {kp i l} (ne : p.all.Nonempty) (hk : ∀ j ∈ p.all, (kp j).isSome) (len : i + (l + 1) = p.len) (long : 2 < p.len)
    (hA : Ahead p.t L g kp r) (hO : ∀ j ∈ p.all, ∃ Post, (r j).Obeys (j ∈ p.t.old) ((List.range' i (l + 1)).map (echoAt p.t n j)) Post)
    (hB : i = 0 → ∀ j ∈ p.all, ∀ m k', r j = .inr (m, k') → Blind k') : ∃ r', Ahead p.t L g kp r' ∧
      (∀ j ∈ p.all, ∃ Post, (r' j).Obeys (j ∈ p.t.old) ((List.range' (i + 1) l).map (echoAt p.t n j)) Post) ∧
      (∀ j ∈ p.all, waits (r j) = echoAt p.t n j i) ∧ ∀ cs : List (Common (E G)), cs.length = i → ∀ j ∈ p.all, Next p cs r L g j (r' j) := by
  obtain ⟨h, ho⟩ := ne
  obtain ⟨hS, n', hn'⟩ := hA.resolve_left fun hA => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h ho)
    obtain ⟨_, this⟩ := hO h ho
    rw [hA h ho] at this
    simpa [List.range'] using (this a ha).1
  obtain ⟨r', h1, h2⟩ := together_round ⟨h, ho⟩ hn' hk
  have h3 : ∀ j ∈ p.all, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt p.t n j i ∧ Enter.Deaf (j ∈ p.t.old) m.echo k' ∧
      Enter.Hops (k' (relay p.t L g (fun i => sentOf (r i)) j)) (r' j) ∧
      ∃ Post, (r' j).Obeys (j ∈ p.t.old) ((List.range' (i + 1) l).map (echoAt p.t n j)) Post := by
    intro j hj
    have g1 := hS j hj
    obtain ⟨_, g2⟩ := hO j hj
    have g3 := h1 j hj
    rcases e : r j with o | ⟨m, k'⟩
    · simp [e] at g1
    rw [e] at g2
    simp only [e, Sum.elim_inr] at g3
    obtain ⟨es, e', hd, ho⟩ := g2
    obtain ⟨e1, rfl⟩ := List.cons.inj e'
    exact ⟨m, k', rfl, e1.symm, hd, g3, _, (ho _).hops g3⟩
  refine ⟨r', h2, fun j hj => let ⟨_, _, q⟩ := h3 j hj; q.2.2.2.2, fun j hj => let ⟨_, _, e, q, _⟩ := h3 j hj; e ▸ q,
    fun cs e₀ j hj => ?_⟩
  subst e₀
  obtain ⟨m, k', e, a1, a2, a3, Post, a4⟩ := h3 j hj
  have ne := Enter.Ahead.ne h2 hk hj
  refine ⟨m, k', e, a2, fun h0 => hB (congrArg _ h0) j hj m k' e, a3, ne, ?_⟩
  rcases e' : r' j with (_ | a) | ⟨m', k''⟩ <;> rw [e'] at a4
  · exact absurd e' ne
  · have := (a4 a rfl).1
    simp only [List.map_eq_nil_iff, List.range'_eq_nil_iff] at this
    exact ⟨by simp; omega, by simp [waits]; rintro rfl; simp at len; omega⟩
  · obtain ⟨es, e₁, -⟩ := a4
    rcases l with _ | l
    · cases e₁
    refine ⟨by simp; omega, ?_⟩
    rw [show waits (.inr (m', k'')) = _ from (List.cons.inj e₁).1.symm, Enter.echoAt_one, ← List.length_eq_zero_iff]
    omega
theorem play_loop {kp} (long : 2 < p.len) (hh : (p.t.old.sort (· ≤ ·)).head? = some h) (hk : ∀ j ∈ p.all, (kp j).isSome) (l : ℕ) :
    ∀ i r, i + l = p.len → Ahead p.t L g kp r →
    (∀ j ∈ p.all, ∃ Post, (r j).Obeys (j ∈ p.t.old) ((List.range' i l).map (echoAt p.t n j)) Post) →
    (i = 0 → ∀ j ∈ p.all, ∀ m k', r j = .inr (m, k') → Blind k') →
    ∃ vals : ℕ → Val (E G), ∀ OG : Point (E G) → Val (E G),
      (∀ i' ≥ i, ∀ j, ∀ e ∈ echoAt p.t n j i', ∀ a, OG (a, e, ∑ _i ∈ e.pieces p.t, p.pv.1) = vals i') →
      ∀ name o κ sl X₀ z, Base ⟨p.t, name, o, p.pv, κ, sl⟩ dr X₀ → ∀ cs giv X, cs.length = i →
      Rest ⟨p.t, name, o, p.pv, κ, sl⟩ K X₀ cs giv r X → ∃ X' cs' giv' r', Go K dr OK OG s z X X' ∧
        Rest ⟨p.t, name, o, p.pv, κ, sl⟩ K X₀ cs' giv' r' X' ∧ cs'.length = p.len ∧ ∀ j ∈ p.all, r' j = .inl (kp j) := by
  have ho : h ∈ p.all := mem_union_left _ ((mem_sort _).1 (List.mem_of_mem_head? hh))
  induction l with
  | zero =>
    intro i r len hA hO _
    refine ⟨fun _ => ((0, 0, 1, 0), 0), fun _ _ _ _ _ _ _ _ _ cs giv X e R => ⟨X, cs, giv, r, .refl, R, e.trans len, fun j hj => ?_⟩⟩
    refine hA.elim (· j hj) fun hA => ?_
    have h1 := hA.1 j hj
    obtain ⟨_, h2⟩ := hO j hj
    rcases e : r j with o | ⟨m, k'⟩ <;> rw [e] at h1 h2
    · cases h1
    · obtain ⟨_, e, -⟩ := h2; cases e
  | succ l ih =>
    intro i r len hA hO hB
    obtain ⟨r', a1, a2, a3, a4⟩ := next_stops ⟨h, ho⟩ hk len long hA hO hB
    obtain ⟨vals, hv⟩ := ih (i + 1) r' (by omega) a1 a2 nofun
    refine ⟨Function.update vals i ((sentOf (r h)).coin.getD (0, 0, 1, 0), g), fun OG hO' name o κ sl X₀ z B cs giv X e R => ?_⟩
    subst e
    obtain ⟨b, X', p1, R'⟩ := play_round (p := ⟨p.t, name, o, p.pv, κ, sl⟩) (OK := OK) (OG := OG) (s := s) (z := z) B hh R a3 (by show _ < p.len; omega) (a4 cs rfl)
      fun j _ e he _ a => (hO' _ le_rfl j e he a).trans (Function.update_self ..)
    obtain ⟨X₂, cs₂, giv₂, r₂, p2, q⟩ := hv OG (fun i hi j e he a => (hO' i (by omega) j e he a).trans
      (Function.update_of_ne (by omega) ..)) name o κ sl X₀ z B _ _ X' rfl R'
    exact ⟨X₂, cs₂, giv₂, r₂, p1.trans p2, q⟩
theorem first_stops {kp} (ne : p.all.Nonempty) (hk : ∀ j ∈ p.all, (kp j).isSome) (len : n + 7 = p.len)
    (hF : ((ρ k).lay p.t).Fits p.t) (hP : Plain p.t ((ρ k).lay p.t) n)
    (mem : kp ∈ (honestRun (scene (ρ k) s p.t) g fun j => do (scene (ρ k) s p.t).party j (← drawn j)).support) :
    ∃ r : MoulinUnaided.Box.Party G → Halt G, (∀ j ∈ p.all, Enter.Hops (crew (scene (ρ k) s p.t) j) (r j) ∧ r j ≠ .inl none ∧ waits (r j) = none) ∧
      Ahead p.t ((ρ k).lay p.t) g kp r ∧
      (∀ j ∈ p.all, ∃ Post, (r j).Obeys (j ∈ p.t.old) ((List.range' 0 p.len).map (echoAt p.t n j)) Post) ∧
      ∀ j ∈ p.all, ∀ m k', r j = .inr (m, k') → Blind k' := by
  obtain ⟨r, h1, h2⟩ := together_round (p := crew (scene (ρ k) s p.t)) ne mem hk
  have h3 (j) (hj : j ∈ p.all) := (Enter.obeys_crew (D := scene (ρ k) s p.t) hF hP hj).hops (h1 j hj)
  refine ⟨r, fun j hj => ⟨h1 j hj, Enter.Ahead.ne h2 hk hj, ?_⟩, h2, fun j hj => ⟨_, len ▸ h3 j hj⟩, fun j hj m k' e => ?_⟩
  · have := h3 j hj
    rcases e : r j with _ | ⟨m, k'⟩
    · rfl
    · rw [e] at this
      obtain ⟨_, e', -⟩ := this
      exact (List.cons.inj e').1.symm.trans (by simp [echoAt])
  by_cases ho : j ∈ p.t.old
  · exact blind ho (e ▸ h1 j hj)
  · have := e ▸ h1 j hj
    rw [crew, if_neg (show j ∉ (scene (ρ k) s p.t).t.old from ho), newcomer] at this
    simp only [liftM_eq, run_lift_bind] at this
    cases this
    exact fun _ _ => rfl
end Moulin.Proof.Late.Wit.Later
