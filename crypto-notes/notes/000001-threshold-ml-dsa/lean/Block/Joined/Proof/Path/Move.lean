import Block.Joined.Proof.Path.Plan
/-! # The moves of a relayed session -/
open _root_.Common Common.Coin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Witness.Enter.At
open Classical Finset
variable {G : Setup} {F : Face G} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G} {z : U.σ}
  {w w₀ : World G} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ} {l : Tossed G}

theorem play_start {t : Task G} {j r} (ht : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (hc : w.runs.length < ρ.nb)
    (hR : (honest t.old).head? = some j → j ∈ t.old ∧ (t.to.isSome →
      w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R))
    (h : Hops (crew (scene ρ s t) j) r) (hr : r ≠ .inl none) : ∃ y x, let a : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
    (y : Seen G).elim {} (·.1) = (sentOf r).body ∧
    Can H U base coins ρ s (Coin.call (Move.start j t)) (w, l) y
      ({ w with runs := w.runs ++ [landed a r], tags := tagged a r ++ w.tags }, l) := by
  obtain ⟨x, hx, hp⟩ : ∃ x, Hops (drawn j (ρ.lay t).block) (.inl x) ∧ Hops (if (honest t.old).head? = some j then (scene ρ s t).party j x
      else if j ∈ t.old then (scene ρ s t).party j x else newcomer j (t.to.getD 0)).run r := by
    by_cases ho : j ∈ t.old
    · rw [crew, if_pos (show j ∈ (scene ρ s t).t.old from ho), liftM_eq, run_lift_bind] at h
      obtain ⟨x, hx, h⟩ := h.quiet_bind (Quiet.drawn j)
      exact ⟨x, hx, by rwa [if_pos ho, ite_self]⟩
    · obtain ⟨x, hx⟩ := exists_hops (Quiet.drawn j (b := (ρ.lay t).block))
      rw [crew, if_neg (show j ∉ (scene ρ s t).t.old from ho)] at h
      exact ⟨x, hx, by rwa [if_neg ho, if_neg fun h => ho (hR h).1]⟩
  obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := w.runs.length)
    (w := { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] }) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) hp hr
  refine ⟨y, x, hy, can_call fun z _ => ?_⟩
  rw [answer, if_pos ⟨ht, hj, hc, fun h => (hR h.1).2 h.2⟩]
  refine mid_bind (b := .inl x) ?_ (by simpa [real] using hm (coins z (l ++ base z)))
  rw [show (real (F := F) ρ s).exact w.runs.length = false from rfl, Bool.and_false]
  exact hx.advance

section
variable {c : ℕ} {a : Run G} {e : Option Echo} {k : Got G → Steps G (Kept G)} {b : Common G}
  {held : Fin 728 → Cell → Moulin.Engine.Fq} {r : Stop G (Option (Kept G))}
variable (hU : Tosses H U base coins)
include hU in
theorem mid_four {d : Digest G} {g} (h4 : w.fours.lookup d.near = none ∧ l = [] ∨ w.fours.lookup d.near = some g) :
    ∃ f l', (f.lookup d.near = some g ∧ (f = w.fours ∧ l' = l ∨ f = (d.near, g) :: w.fours ∧ l = [] ∧ l'.length = 1)) ∧ ∀ z₀, (base z₀).length < G.R →
      ((g, { w with fours := f }), coins z₀ (l' ++ base z₀)) ∈ (mid H U (w.four (real ρ s) d) (coins z₀ (l ++ base z₀))).support := by
  rcases h4 with ⟨h1, rfl⟩ | h
  · refine ⟨(d.near, g) :: w.fours, [(d.1.to.getD 0, 0, g)], ⟨by simp, .inr ⟨rfl, rfl, rfl⟩⟩, fun z₀ hR => ?_⟩
    rw [World.four, h1]
    refine mid_map (b := some g) _ ?_
    show _ ∈ (lawU H U _ _).support
    rw [lawU_inTop, hU.toss, (hU.set z₀ _).1, if_pos (by exact hR)]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨g, Moulin.Base.mem_support_flat g, congrArg _ ((hU.set z₀ _).2 _)⟩
  · exact ⟨w.fours, l, ⟨h, .inl ⟨rfl, rfl⟩⟩, fun _ _ => by rw [World.four, h]; exact mid_pure _⟩
include hU in
theorem play_reply (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (hr : a.rest = none)
    (hn : a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ n ∈ e, ∀ j ∈ n.senders a.dg.1 \ G.C, (sealsAt w n a.dg j).isSome) {g}
    (h4 : e = some .four → w.fours.lookup a.dg.near = none ∧ l = [] ∨ w.fours.lookup a.dg.near = some g) {giv}
    (hg : giv = if e = some .one then ∑ i ∈ a.dg.1.old \ G.C, (sealsAt w .one a.dg i).elim 0 (·.1 a.party) else a.given)
    (hk : Hops (k ⟨b.body, held, giv, w.coin (e.getD .final) a.dg, if e = some .four then g else 0, none⟩).run r)
    (hne : r ≠ .inl none) : ∃ (y : Seen G) (f l' : _), y.elim {} (·.1) = (sentOf r).body ∧
      (if e = some .four then f.lookup a.dg.near = some g ∧
        (f = w.fours ∧ l' = l ∨ f = (a.dg.near, g) :: w.fours ∧ l = [] ∧ l'.length = 1) else f = w.fours ∧ l' = l) ∧
      Can H U base coins ρ s (Coin.call (Move.reply c b held 0)) (w, l) y ({ w with
        runs := w.runs.set c (landed (replied a b giv) r), tags := tagged (replied a b giv) r ++ w.tags, fours := f }, l') := by
  have e1 : (if e = some Echo.one then (0 : Dealt) + ∑ i ∈ a.dg.1.old \ G.C,
      (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else a.given) = giv := by
    rw [hg, zero_add]
    refine ite_congr rfl (fun he => sum_congr rfl fun i hi => ?_) fun _ => rfl
    rw [← sealsAt_near (hT .one he i (sdiff_subset_sdiff subset_union_left subset_rfl hi))]
    cases w.nearTag .one a.dg i <;> rfl
  have e2 : (if a.dg.2 = [] then (real (F := F) ρ s).read w a b else a.rest) = none := by
    rw [hr]; exact ite_self _
  have pass : (a.dg.2 = [] → b.nonces a.party = .inl c ∧ ∀ j i, b.nonces j = .inl i → i < w.runs.length) ∧
      ∀ n ∈ e, w.Tests a.party n a.dg := ⟨hn, fun n he => World.Tagged.tests (fun j hj => sealsAt_tag (hT n he j hj)) _⟩
  by_cases h : e = some .four
  · obtain ⟨f, l', hf, p⟩ := mid_four (ρ := ρ) (s := s) hU (h4 h)
    obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := { w with fours := f })
      (a := replied a b giv) hk hne
    refine ⟨y, f, l', hy, by rwa [if_pos h], can_call fun z₀ hz => ?_⟩
    replace hm := hm (coins z₀ (l' ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_pos h]
    refine mid_bind (p z₀ hz) ?_
    rw [if_pos h] at hm
    subst h
    simp only [reduceCtorEq, Option.some.injEq, if_false] at e1 ⊢
    have e3 : (if a.dg.2 = [] then (real (F := F) ρ s).read { w with fours := f } a b else a.rest) = none := e2
    rw [e3, e1]
    exact hw ▸ hm
  · obtain ⟨y, hy, hm⟩ := mid_settle (H := H) (U := U) (ρ := ρ) (s := s) (c := c) (w := w) (a := replied a b giv) hk hne
    refine ⟨y, w.fours, l, hy, by rw [if_neg h]; exact ⟨rfl, rfl⟩, can_call fun z₀ _ => ?_⟩
    replace hm := hm (coins z₀ (l ++ base z₀))
    simp only [answer, ha, hw]
    rw [if_pos pass, if_neg h]
    rw [if_neg h] at hm
    simp only [pure_bind, e1, e2]
    exact hw ▸ hm
theorem play_gate (ha : w.runs[c]? = some a) (hl : a.Leads) (hk : a.kept.isSome) (hp : c ∉ w.passed)
    (hT : w.Tagged .final a.dg) {e v y z'} (he : w.entry ρ s a = some e) (hz : (y, z') ∈ (distM H (U.enter v e z)).support) :
    ((y, if y.isSome then { w with passed := c :: w.passed } else w), z') ∈ (mid H U (answer ρ s (real ρ s) (.pass c v) w) z).support := by
  simp only [answer, ha]
  rw [if_pos ⟨hl, hk, hp, hT⟩]
  refine mid_map (b := y) _ ?_
  show _ ∈ (mid H U ((w.entry ρ s a).elim (pure none) fun e => Coin.call (Top.enter v e)) z).support
  rw [he]
  exact (congrArg (fun p => _ ∈ (distM H p).support) (bind_pure _)).mpr hz
end
theorem play_roll {ok : Move F → World G → World G → Prop} {β : Type} {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Relay F β) (I : ℕ → World G × Tossed G → Prop)
    (Q : ℕ → β → World G × Tossed G → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', Trace H U base coins ρ s ok (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', Trace H U base coins ρ s ok (roll l d f) st r st' ∧ I l.length st' ∧ ∀ c j, l[c]? = some j → Q c (r j) st' := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      Trace H U base coins ρ s ok ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, .ret _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (.ret _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (.ret _ _), h2, fun c j hj => ?_⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

structure Grown (w₀ : World G) (t : Task G) (k : ℕ) (w : World G) (l : Tossed G) : Prop where
  len : w.runs.length = w₀.runs.length + k
  low : ∀ c < w₀.runs.length, w.runs[c]? = w₀.runs[c]?
  passed : w.passed = w₀.passed
  fours : ∀ x ∈ w.fours, x ∈ w₀.fours ∨ x.1.1 = t
  few : l.length ≤ if t.to.isSome then 1 else 0
structure Board (w₀ : World G) (t : Task G) (cs : List (Common G)) (giv : Party G → Dealt) (r : Party G → Stop G (Option (Kept G)))
    (y : Party G → Seen G) (l : Tossed G) (w : World G) : Prop where
  grown : Grown w₀ t (seats t).length w l
  fresh : cs.length ≤ 2 → w.fours = w₀.fours ∧ l = []
  seat : ∀ c j, (seats t)[c]? = some j → Placed (t, cs) (giv j) (r j) (y j) w (w₀.runs.length + c) j
def reply (o : ℕ) (t : Task G) (L : Layout G) (y : Party G → Seen G) : Common G := ⟨common t L fun j => (y j).elim {} (·.1),
  fun i => if i ∈ seats t then .inl (o + (seats t).idxOf i) else .inr 0, fun _ => [], 0⟩
theorem landed_eq (a : Run G) (r) : (landed a r).party = a.party ∧ (landed a r).dg = a.dg := by
  rcases r with _ | _ <;> exact ⟨rfl, rfl⟩
theorem near_task (d : Digest G) : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
variable (hU : Tosses H U base coins)
include hU in
theorem play_round {t : Task G} {L n cs giv r r' y l w g h} (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h) (h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ t) (B : Board w₀ t cs giv r y l w)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt t n j cs.length ∧ Deaf (j ∈ t.old) m.echo k ∧
      Hops (k (relay t L g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) :
    ∃ y' l' w', Trace H U base coins ρ s (Step w₀.runs.length t)
        (roll (seats t) none fun c j => Coin.call (Move.reply (w₀.runs.length + c) (reply w₀.runs.length t L y) (held t L (fun j => (y j).elim {} (·.1)) j) 0))
        (w, l) y' (w', l') ∧
      Board w₀ t (reply w₀.runs.length t L y :: cs) (fun j => if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j)
        r' y' l' w' ∧ ∀ e (d : Digest G) j, d.2.length ≤ cs.length → sealsAt w' e d j = sealsAt w e d j := by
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
  have none0 : w₀.fours.lookup (Digest.near (t, cs)) = none := List.lookup_eq_none_iff.2 fun x hx => by
    simpa using fun e : Digest.near (t, cs) = x.1 => h₀ x hx (e ▸ near_task _)
  set o := w₀.runs.length
  set b := reply o t L y
  refine Exists.elim (play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (ok := Step o t)
    (seats_nodup t) none (fun c j => Coin.call (Move.reply (o + c) b (held t L (fun j => (y j).elim {} (·.1)) j) 0))
    (fun c st => Grown w₀ t (seats t).length st.1 st.2 ∧ True ∧
      (∀ c' ≥ o + c, st.1.runs[c']? = w.runs[c']?) ∧ (∀ e (d : Digest G) j, d.2.length ≤ cs.length → sealsAt st.1 e d j = sealsAt w e d j) ∧
      (cs.length < 2 → st.1.fours = w₀.fours ∧ st.2 = []) ∧ (cs.length = 2 → st.1.fours = w₀.fours ∧ st.2 = [] ∨
        st.1.fours.lookup (Digest.near (t, cs)) = some g))
    (fun c y' st => ∀ j, (seats t)[c]? = some j → Placed (t, b :: cs)
      (if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st.1 (o + c) j)
    (st := (w, l)) ?_ ⟨B.grown, trivial, fun _ _ => rfl, fun _ _ _ _ => rfl, fun h => B.fresh h.le,
      fun h => .inl (B.fresh h.le)⟩) ?_
  rotate_right
  · rintro y' ⟨⟨w', l'⟩, h1, ⟨i1, i2, -, i4, i3, -⟩, h3⟩
    exact ⟨y', l', w', h1, ⟨i1, fun hl => i3 (by simpa using hl), fun c j hc => h3 c j hc j hc⟩, i4⟩
  rintro c j ⟨w₁, l₁⟩ hc ⟨i1, i2, i3, i4', i5, i6⟩
  have i4 (e j) := i4' e (t, cs) j le_rfl
  have hj := mem_seats.1 (List.mem_of_getElem? hc)
  obtain ⟨m, k, e, hm, hd, hk, hne⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hrest, hgiv⟩, -⟩ := B.seat c _ hc
  have hlen (d : Digest G) (hd : d.2.length ≤ cs.length) : d.near ≠ Digest.near (t, b :: cs) := fun h => by
    have := Digest.length_of_near h; simp only [List.length_cons] at this; omega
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
    refine ⟨y', _, .call ⟨c, _, _, rfl, ha, hc, rfl, rfl, by rw [(landed_eq ..).2]; exact nofun⟩ p1, ⟨⟨by simp [i1.len], fun c' hc' => ?_, i1.passed, fun x hx => ?_, ?_⟩, i2, fun c' hc' => ?_, fun e d j hd => (sealsAt_other (.inr (hlen d hd)) _ _).trans (i4' e d j hd),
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
        simp [World.coin, honest, honest_old hC, hh, relay, e, hn, hτ, q', show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' seat)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
end MoulinBlock.Engine.Witness.Enter.At
