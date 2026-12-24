import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterRound
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.PathPlan
-- A copy of `MoulinUnaided.Proof.EngineWitness.PathMove`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter.At
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {H : Bytes → Out} {U : Moulin.Engine.Upper F} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G} {z : U.σ}
  {w w₀ : Moulin.Engine.World G} {base : U.σ → Moulin.Engine.Tossed G} {coins : U.σ → Moulin.Engine.Tossed G → U.σ} {l : Moulin.Engine.Tossed G}

theorem play_start {t : Moulin.Engine.Task G} {j r} (ht : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (hc : w.runs.length < ρ.nb)
    (hR : (Moulin.Engine.honest t.old).head? = some j → j ∈ t.old ∧ (t.to.isSome →
      w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R))
    (h : Hops (crew (Moulin.Engine.scene ρ s t) j) r) (hr : r ≠ .inl none) : ∃ y x, let a : Moulin.Engine.Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
    (y : Moulin.Engine.Seen G).elim {} (·.1) = (sentOf r).body ∧
    Can H U base coins ρ s (Coin.call (Moulin.Engine.Move.start j t)) (w, l) y
      ({ w with runs := w.runs ++ [landed a r], tags := tagged a r ++ w.tags }, l) := by
  obtain ⟨x, hx, hp⟩ : ∃ x, Hops (Moulin.Engine.drawn j) (.inl x) ∧ Hops (if (Moulin.Engine.honest t.old).head? = some j then (Moulin.Engine.scene ρ s t).party j x
      else if j ∈ t.old then (Moulin.Engine.scene ρ s t).party j x else Moulin.Engine.newcomer j (t.to.getD 0)).run r := by
    by_cases ho : j ∈ t.old
    · rw [crew, if_pos (show j ∈ (Moulin.Engine.scene ρ s t).t.old from ho), Moulin.Engine.liftM_eq, Moulin.Engine.run_lift_bind] at h
      obtain ⟨x, hx, h⟩ := h.quiet_bind (Moulin.Engine.Quiet.drawn j)
      exact ⟨x, hx, by rwa [if_pos ho, ite_self]⟩
    · obtain ⟨x, hx⟩ := exists_hops (Moulin.Engine.Quiet.drawn j)
      rw [crew, if_neg (show j ∉ (Moulin.Engine.scene ρ s t).t.old from ho)] at h
      exact ⟨x, hx, by rwa [if_neg ho, if_neg fun h => ho (hR h).1]⟩
  obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := w.runs.length)
    (w := { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] }) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) hp hr
  refine ⟨y, x, hy, can_call fun z _ => ?_⟩
  rw [Moulin.Engine.answer, if_pos ⟨ht, hj, hc, fun h => (hR h.1).2 h.2⟩]
  refine mid_bind (b := .inl x) ?_ (by simpa [Moulin.Engine.real] using hm (coins z (l ++ base z)))
  rw [show (Moulin.Engine.real (F := F) ρ s).exact w.runs.length = false from rfl, Bool.and_false]
  exact hx.advance

section
variable {c : ℕ} {a : Moulin.Engine.Run G} {e : Option Moulin.Engine.Echo} {k : Moulin.Engine.Got G → Moulin.Engine.Steps G (Moulin.Engine.Kept G)} {b : Moulin.Engine.Common G}
  {held : Fin 192 → Moulin.Engine.Cell → Moulin.Engine.Fq} {r : Stop G (Option (Moulin.Engine.Kept G))}
variable (hU : Tosses H U base coins)
include hU in
theorem mid_four {d : Moulin.Engine.Digest G} {g} (h4 : w.fours.lookup d.near = none ∧ l = [] ∨ w.fours.lookup d.near = some g) :
    ∃ f l', (f.lookup d.near = some g ∧ (f = w.fours ∧ l' = l ∨ f = (d.near, g) :: w.fours ∧ l = [] ∧ l'.length = 1)) ∧ ∀ z₀, (base z₀).length < G.R →
      ((g, { w with fours := f }), coins z₀ (l' ++ base z₀)) ∈ (mid H U (w.four (Moulin.Engine.real ρ s) d) (coins z₀ (l ++ base z₀))).support := by
  rcases h4 with ⟨h1, rfl⟩ | h
  · refine ⟨(d.near, g) :: w.fours, [(d.1.to.getD 0, 0, g)], ⟨by simp, .inr ⟨rfl, rfl, rfl⟩⟩, fun z₀ hR => ?_⟩
    rw [Moulin.Engine.World.four, h1]
    refine mid_map (b := some g) _ ?_
    show _ ∈ (Moulin.Engine.lawU H U _ _).support
    rw [Moulin.Engine.lawU_inTop, hU.toss, (hU.set z₀ _).1, if_pos (by exact hR)]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨g, Moulin.Base.mem_support_flat g, congrArg _ ((hU.set z₀ _).2.1 _)⟩
  · exact ⟨w.fours, l, ⟨h, .inl ⟨rfl, rfl⟩⟩, fun _ _ => by rw [Moulin.Engine.World.four, h]; exact mid_pure _⟩
include hU in
theorem play_reply (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, ∀ j ∈ n.senders a.dg.1 \ G.C, (sealsAt w n a.dg j).isSome) {g}
    (h4 : e = some .four → w.fours.lookup a.dg.near = none ∧ l = [] ∨ w.fours.lookup a.dg.near = some g) {giv}
    (hg : giv = if e = some .one then ∑ i ∈ a.dg.1.old \ G.C, (sealsAt w .one a.dg i).elim 0 (·.1 a.party) else a.given)
    (hk : Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r)
    (hne : r ≠ .inl none) : ∃ (y : Moulin.Engine.Seen G) (f l' : _), y.elim {} (·.1) = (sentOf r).body ∧
      (if e = some .four then f.lookup a.dg.near = some g ∧
        (f = w.fours ∧ l' = l ∨ f = (a.dg.near, g) :: w.fours ∧ l = [] ∧ l'.length = 1) else f = w.fours ∧ l' = l) ∧
      Can H U base coins ρ s (Coin.call (Moulin.Engine.Move.reply c b held 0)) (w, l) y ({ w with
        runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags, fours := f }, l') := by
  have e1 : (if e = some Moulin.Engine.Echo.one then (0 : Moulin.Engine.Dealt) + ∑ i ∈ a.dg.1.old \ G.C,
      (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given) = giv := by
    rw [hg, zero_add]
    refine ite_congr rfl (fun he => sum_congr rfl fun i hi => ?_) fun _ => rfl
    rw [← sealsAt_near (hT .one he i (sdiff_subset_sdiff subset_union_left subset_rfl hi))]
    cases w.nearTag .one a.dg i <;> rfl
  have e2 : (if a.dg.2 = [] then (Moulin.Engine.real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have pass : (a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length) ∧
      ∀ n ∈ e, w.Tests a.party n a.dg := ⟨hn, fun n he => Moulin.Engine.World.Tagged.tests (fun j hj => sealsAt_tag (hT n he j hj)) _⟩
  by_cases h : e = some .four
  · obtain ⟨f, l', hf, p⟩ := mid_four (ρ := ρ) (s := s) hU (h4 h)
    obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := { w with fours := f })
      (a := replied a b giv) hk hne
    refine ⟨y, f, l', hy, by rwa [if_pos h], can_call fun z₀ hz => ?_⟩
    replace hm := hm (coins z₀ (l' ++ base z₀))
    simp only [Moulin.Engine.answer, ha, hw]
    rw [if_pos pass, if_pos h]
    refine mid_bind (p z₀ hz) ?_
    rw [if_pos h] at hm
    subst h
    simp only [reduceCtorEq, Option.some.injEq, if_false] at e1 ⊢
    have e3 : (if a.dg.2 = [] then (Moulin.Engine.real (F := F) ρ s).read { w with fours := f } a b else a.rest) = none := e2
    rw [e3, e1]
    exact hw ▸ hm
  · obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := w) (a := replied a b giv) hk hne
    refine ⟨y, w.fours, l, hy, by rw [if_neg h]; exact ⟨rfl, rfl⟩, can_call fun z₀ _ => ?_⟩
    replace hm := hm (coins z₀ (l ++ base z₀))
    simp only [Moulin.Engine.answer, ha, hw]
    rw [if_pos pass, if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, e1, e2]
    exact hw ▸ hm
theorem play_gate (ha : w.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : c ∉ w.passed)
    (hT : w.Tagged .final a.dg) {e v y z'} (he : w.entry ρ s a = some e) (hz : (y, z') ∈ (Moulin.Engine.distM H (U.enter v e z)).support) :
    ((y, if y.isSome then { w with passed := c :: w.passed } else w), z') ∈ (mid H U ((Coin.call (Moulin.Engine.Move.pass c v) : Relay F _).serve (Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s)) w) z).support := by
  refine mid_bind (b := (y, _)) ?_ (mid_pure _)
  simp only [Moulin.Engine.answer, ha]
  rw [if_pos ⟨hl, hk, hp, hT⟩]
  refine mid_map (b := y) _ ?_
  show _ ∈ (mid H U ((w.entry ρ s a).elim (pure none) fun e => Coin.call (Moulin.Engine.Top.enter v e)) z).support
  rw [he]
  exact (congrArg (fun p => _ ∈ (Moulin.Engine.distM H p).support) (bind_pure _)).mpr hz
end
structure Grown (w₀ : Moulin.Engine.World G) (t : Moulin.Engine.Task G) (k : ℕ) (w : Moulin.Engine.World G) (l : Moulin.Engine.Tossed G) : Prop where
  len : w.runs.length = w₀.runs.length + k
  low : ∀ c < w₀.runs.length, w.runs[c]? = w₀.runs[c]?
  passed : w.passed = w₀.passed
  fours : ∀ x ∈ w.fours, x ∈ w₀.fours ∨ x.1.1 = t
  few : l.length ≤ if t.to.isSome then 1 else 0
structure Board (w₀ : Moulin.Engine.World G) (t : Moulin.Engine.Task G) (cs : List (Moulin.Engine.Common G)) (giv : Moulin.Engine.Party G → Moulin.Engine.Dealt) (r : Moulin.Engine.Party G → Stop G (Option (Moulin.Engine.Kept G)))
    (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) (l : Moulin.Engine.Tossed G) (w : Moulin.Engine.World G) : Prop where
  grown : Grown w₀ t (seats t).length w l
  fresh : cs.length ≤ 2 → w.fours = w₀.fours ∧ l = []
  seat : ∀ c j, (seats t)[c]? = some j → Placed (t, cs) (giv j) (r j) (y j) w (w₀.runs.length + c) j
def reply (o : ℕ) (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) : Moulin.Engine.Common G := ⟨common t L fun j => (y j).elim {} (·.1),
  fun i => if i ∈ seats t then .inl (o + (seats t).idxOf i) else .inr 0, fun _ => [], 0⟩
theorem near_task (d : Moulin.Engine.Digest G) : d.near.1 = d.1 := by unfold Moulin.Engine.Digest.near; split <;> rfl
variable (hU : Tosses H U base coins)
include hU in
theorem play_round {t : Moulin.Engine.Task G} {L n cs giv r r' y l w g h} (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h) (h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ t) (B : Board w₀ t cs giv r y l w)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt t n j cs.length ∧ Deaf (j ∈ t.old) m.echo k ∧
      Hops (k (relay t L g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) :
    ∃ y' l' w', Can H U base coins ρ s
        (roll (seats t) none fun c j => Coin.call (Moulin.Engine.Move.reply (w₀.runs.length + c) (reply w₀.runs.length t L y) (held t L (fun j => (y j).elim {} (·.1)) j) 0))
        (w, l) y' (w', l') ∧
      Board w₀ t (reply w₀.runs.length t L y :: cs) (fun j => if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j)
        r' y' l' w' := by
  have hb : ∀ j ∈ t.old ∪ t.new, (y j).elim {} (·.1) = (sentOf (r j)).body := fun j hj =>
    (place_of hj).elim fun c hc => (B.seat c j hc).2.1
  have mark : ∀ e j j', echoAt t n j cs.length = some e → j' ∈ e.senders t →
      sealsAt w e (t, cs) j' = some ((sentOf (r j')).dealing, (sentOf (r j')).coin) := by
    intro e j j' hn hj'
    obtain ⟨c, hc⟩ := place_of (senders_sub t e hj')
    obtain ⟨m, k, e', hm, -⟩ := hr j' (senders_sub t e hj')
    obtain ⟨-, -, h1⟩ := B.seat c j' hc
    rw [echoAt_spec hn j' hj'] at hm
    rw [e'] at h1 ⊢
    exact h1 e hm hj'
  have hh' : h ∈ t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have none0 : w₀.fours.lookup (Moulin.Engine.Digest.near (t, cs)) = none := List.lookup_eq_none_iff.2 fun x hx => by
    simpa using fun e : Moulin.Engine.Digest.near (t, cs) = x.1 => h₀ x hx (e ▸ near_task _)
  set o := w₀.runs.length
  set b := reply o t L y
  refine Exists.elim (play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s)
    (seats_nodup t) none (fun c j => Coin.call (Moulin.Engine.Move.reply (o + c) b (held t L (fun j => (y j).elim {} (·.1)) j) 0))
    (fun c st => Grown w₀ t (seats t).length st.1 st.2 ∧ True ∧
      (∀ c' ≥ o + c, st.1.runs[c']? = w.runs[c']?) ∧ (∀ e j, sealsAt st.1 e (t, cs) j = sealsAt w e (t, cs) j) ∧
      (cs.length < 2 → st.1.fours = w₀.fours ∧ st.2 = []) ∧ (cs.length = 2 → st.1.fours = w₀.fours ∧ st.2 = [] ∨
        st.1.fours.lookup (Moulin.Engine.Digest.near (t, cs)) = some g))
    (fun c y' st => ∀ j, (seats t)[c]? = some j → Placed (t, b :: cs)
      (if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st.1 (o + c) j)
    (st := (w, l)) ?_ ⟨B.grown, trivial, fun _ _ => rfl, fun _ _ => rfl, fun h => B.fresh h.le,
      fun h => .inl (B.fresh h.le)⟩) ?_
  rotate_right
  · rintro y' ⟨⟨w', l'⟩, h1, ⟨i1, i2, -, -, i3, -⟩, h3⟩
    exact ⟨y', l', w', h1, i1, fun hl => i3 (by simpa using hl), fun c j hc => h3 c j hc j hc⟩
  rintro c j ⟨w₁, l₁⟩ hc ⟨i1, i2, i3, i4, i5, i6⟩
  have hj := mem_seats.1 (List.mem_of_getElem? hc)
  obtain ⟨m, k, e, hm, hd, hk, hne⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hrest, hgiv⟩, -⟩ := B.seat c _ hc
  have hlen : Moulin.Engine.Digest.near (t, cs) ≠ Moulin.Engine.Digest.near (t, b :: cs) := fun h => by simpa using Moulin.Engine.Digest.length_of_near h
  rw [e, ← i3 (o + c) le_rfl] at ha
  obtain ⟨seat, dg, x, first, rest, given, wait, kept⟩ := a
  dsimp only at *
  subst hdg hrest hgiv
  refine Exists.elim (play_reply (ρ := ρ) (s := s) hU (l := l₁) (g := g)
    (b := b) (held := held t L (fun j => (y j).elim {} (·.1)) seat) (r := r' seat)
    (giv := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat) ha rfl rfl
    (fun _ => ⟨?_, fun j i hi => ?_⟩) (fun n hn j hj => ?_) (fun h4 => (i6 (echoAt_four (hm ▸ h4))).imp_left
      fun q => ⟨(congrArg (List.lookup _) q.1).trans none0, q.2⟩) ?_ ?_ hne) ?_
  rotate_right
  · rintro y' ⟨f, l', p2, p4, p1⟩
    have hcl : o + c < w₁.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨y', _, p1, ⟨⟨by simp [i1.len], fun c' hc' => ?_, i1.passed, fun x hx => ?_, ?_⟩, i2, fun c' hc' => ?_, fun e j => (sealsAt_other (.inr hlen) _ _).trans (i4 e j),
      fun h => ?_, fun h => ?_⟩, fun j hj => ?_, fun c' hc' y' hq j hj => (hq j hj).keep ?_
        fun e => sealsAt_other (.inl (seat_ne hc hj hc'.ne)) _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega), i1.low c' hc']
    · split_ifs at p4
      · rcases p4.2 with q | q <;> rw [q.1] at hx
        · exact i1.fours x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          exacts [.inr (near_task _), i1.fours x hx]
      · exact i1.fours x (p4.1 ▸ hx)
    · by_cases h4 : m.echo = some .four
      · rw [if_pos h4] at p4
        rcases p4.2 with q | q
        · exact q.2 ▸ i1.few
        · have : t.to.isSome := by rw [hm, echoAt] at h4; split_ifs at h4 <;> simp_all
          exact q.2.2.trans_le (if_pos this).ge
      · rw [if_neg h4] at p4; exact p4.2 ▸ i1.few
    · dsimp only; rw [List.getElem?_set_ne (by omega), i3 c' (by omega)]
    · rw [if_neg fun h4 => by have := echoAt_four (hm ▸ h4); omega] at p4
      exact p4.1 ▸ p4.2 ▸ i5 h
    · split_ifs at p4
      · exact .inr p4.1
      · exact p4.1 ▸ p4.2 ▸ i6 h
    · obtain rfl := Option.some.inj (hc.symm.trans hj)
      exact ⟨⟨_, by dsimp only; rw [List.getElem?_set_self hcl], rfl, rfl, rfl, rfl⟩, p2, marks_tagged _ _ _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega)]
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
    simp [b, reply, landed, ← h2, (seats_nodup t).idxOf_getElem]
  · simp only [b, reply] at hi
    split at hi
    · cases hi; rw [i1.len]; exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 ‹_›) _
    · cases hi
  · show (sealsAt w₁ n (t, cs) j).isSome
    rw [i4, mark n seat j (hm ▸ hn) (mem_sdiff.1 hj).1]; rfl
  · show _ = if m.echo = some .one then ∑ i ∈ t.old \ G.C, (sealsAt w₁ .one (t, cs) i).elim 0 (·.1 seat) else giv seat
    simp only [hm, echoAt_one, honest_old hC]
    split
    · exact sum_congr rfl fun i hi => by
        rw [i4, mark .one seat i (echoAt_one.2 ‹_›) (mem_union_left _ hi)]; rfl
    · rfl
  · have := hd.apply (relay t L g (fun i => sentOf (r i)) seat) (c := w₁.coin (m.echo.getD .final) (t, cs))
      (x := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat)
      (fun h => if_pos (echoAt_one.1 (hm ▸ h))) fun h1 h2 h3 => by
        obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
        have q := sealsAt_some ((i4 e' h).trans (mark e' seat h (hm ▸ hn) (old_senders (fun x => h3 (x ▸ hn)) hh')))
        obtain ⟨τ, hτ, q⟩ := Option.map_eq_some_iff.1 q
        have q' : τ.coin = (sentOf (r h)).coin := congrArg Prod.snd q
        simp [Moulin.Engine.World.coin, Moulin.Engine.honest, honest_old hC, hh, relay, e, hn, hτ, q', show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' seat)) ?_).mpr hk
    rw [Moulin.Engine.Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
end MoulinUnaided.Engine.Witness.Enter.At
