import MoulinUnaided.Proof.Played.Engine
/-! # The rounds of a session whose task may have run before, under other nonces -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played.Again
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness.Enter (Hops landed tagged sentOf crew echoAt echoAt_one echoAt_spec Deaf Ahead Keeps together_round obeys_crew common_congr
  held_congr Says tells_crew bodies_cons)
open MoulinUnaided.Engine.Witness.Enter.At (landed_eq)
open Witness (echoOf view' entryFor entryFor_map bodies tagsFor sumFor takes)
variable {G : Setup} {F : Face G} {Γ : Suite G} (W : Way F Γ) (w₀ : Spot Γ) (ts : Set (Name G)) (t : Task G) {α β : Type}
attribute [local irreducible] ZMod
structure Board (n : ℕ) (h : Party G) (giv : Party G → Dealt) (r : Party G → Stop G) (z : Stage Γ) (st : Spot Γ) : Prop where
  grown : Grown w₀ (crowd t).length (crowd t).length st
  flat : Flat st.u fun s _ => s.1 ∈ ts ∨ s.1 = (t, nonces t w₀.len) ∧ Past t n h z.cs.length s.2
  zero : Zero (t, z.cs)
  name : z.cs ≠ [] → nameOf (t, z.cs) = (t, nonces t w₀.len)
  first : z.cs = [] → ∀ j, listedOf (z.y j) = if j ∈ t.old ∪ t.new then List.replicate 8 0 else []
  said : ∀ j ∈ t.old ∪ t.new, z.y j = some (expected W (t, z.cs) j (r j) (listedOf (z.y j))) ∧
    (outEcho t j (r j) = some .final → listedOf (z.y j) = [])
  own : ∀ j, z.own j = if j ∈ (t.old ∪ t.new) ∩ G.C then r j else .inl none
  seat : ∀ c j, (crowd t)[c]? = some j → Placed w₀ t z.cs (giv j) (r j) (listedOf (z.y j)) st c j
  seed : Past t n h z.cs.length .two → ∀ ρ ∈ t.to, st.D.seeded (ρ, earlier (view' w₀.h) + 1) = some 0
variable {W w₀ ts t}
theorem Board.tags {n h giv r z st} (B : Board W w₀ ts t n h giv r z st) {i j e} (hi : i ∈ t.old ∪ t.new) (hj : j ∈ (t.old ∪ t.new).erase i)
    (he : outEcho t j (r j) = some e) : tagsFor t z.y i j = (fl W (.inl (e, j, i, between j i (t, z.cs), listedOf (z.y j)))).1 ∧
      (e = .one → j ∈ t.old → i ∈ t.new → (z.y j).elim 0 (fun m => entryFor t.new j i m.sealed 0) =
        (sentOf (r j)).dealing i + (fl W (.inr (nameOf (t, z.cs), j, i))).2) := by
  have e' := (B.said j (mem_of_mem_erase hj)).1
  have ne := (ne_of_mem_erase hj).symm
  generalize listedOf (z.y j) = x at e' ⊢
  simp only [tagsFor, e', Option.elim_some, expected, he]
  exact ⟨entryFor_map (mem_erase.2 ⟨ne, hi⟩) _ _, fun q o n => by rw [if_pos ⟨q, o⟩]; exact entryFor_map (mem_erase.2 ⟨ne, n⟩) _ _⟩
theorem play_round {Ly n h giv r r' z st} {H : Party G → Fin 192 → Cell → Moulin.Fp} (new : (t, nonces t w₀.len) ∉ ts) (hS : #(t.old ∪ t.new) ≤ 256)
    (hh : (honest t.old).head? = some h) (hok : Keys W t w₀.len) (B : Board W w₀ ts t n h giv r z st)
    (hH : ∀ j ∈ t.old ∪ t.new, H j = if z.cs = [] ∧ j ∈ t.old then cells (share W (t, [bare (reply w₀ t Ly z)]) j)
      else Engine.Witness.held t Ly (bodies z.y) j)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m q, r j = .inr (m, q) ∧ m.echo = echoAt t n j z.cs.length ∧ Deaf (j ∈ t.old) m.echo q ∧
      Hops (q (got t (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j) (H j) j)) (r' j) ∧ r' j ≠ .inl none) (i₀) :
    ∃ z' st', Mv W (round W.Φ t w₀.len F Ly z i₀) st z' st' ∧ z'.cs = reply w₀ t Ly z :: z.cs ∧ Board W w₀ ts t n h (fun j =>
      if z.cs.length = 1 then (got t (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j) (H j) j).given else giv j) r' z' st' := by
  obtain ⟨cs, y, own⟩ := z
  dsimp only at hH hr ⊢
  have ho := head_old hh
  have hb : ∀ j ∈ t.old ∪ t.new, bodies y j = (sentOf (r j)).body := fun j hj => by
    rw [bodies, show y j = _ from (B.said j hj).1]; exact (expected_body ..).1
  let v : Coins G × Coin := (((t.old.sort (· ≤ ·)).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0), 0)
  let P (s : Name G × Echo) (v' : Coins G × Coin) : Prop :=
    s.1 ∈ ts ∨ s.1 = (t, nonces t w₀.len) ∧ (Past t n h cs.length s.2 ∨ echoAt t n h cs.length = some s.2 ∧ v' = v)
  set b := reply w₀ t Ly ⟨cs, y, own⟩ with eb
  set R := Engine.Witness.relay t Ly 0 fun i => sentOf (r i) with eR
  have nm : nameOf (t, b :: cs) = (t, nonces t w₀.len) := by
    rcases cs with _ | ⟨c₀, cs⟩; exacts [rfl, B.name nofun]
  have eo {i e} (he : echoAt t n i cs.length = some e) (j) (hj : j ∈ e.senders t) : outEcho t j (r j) = some e := by
    obtain ⟨m', k', e', hm', -⟩ := hr j (sender_mem hj)
    rw [e', outEcho, hm', echoAt_spec he j hj]; exact if_pos (decide_eq_true hj)
  have hv {i} (e) (he : echoAt t n i cs.length = some e) : (∀ v', P (nameOf (t, cs), e) v' → v' = v) ∧ P (nameOf (t, cs), e) v :=
    have nc : nameOf (t, cs) = (t, nonces t w₀.len) := B.name (by rintro rfl; simp [echoAt] at he)
    ⟨fun v' q => q.elim (fun q => (new (nc ▸ q)).elim) fun q => q.2.elim (fun ⟨i, hi, q⟩ => absurd (echo_once q (echo_head ho he)) hi.ne) (·.2),
      .inr ⟨nc, .inr ⟨echo_head ho he, rfl⟩⟩⟩
  have hop (j) (hj : j ∈ t.old ∪ t.new) {m q} (e : r j = .inr (m, q)) (x c) (hx : m.echo = some .one → x = (got t (R j) (H j) j).given)
      (hc : j ∈ t.old → m.echo ≠ none → m.echo ≠ some .four → c = v.1) :
      Hops (q ⟨b.body, H j, x, c, if m.echo = some .four then v.2 else 0, none⟩) (r' j) := by
    obtain ⟨m', q', e', -, hd, hk, -⟩ := hr j hj
    cases e.symm.trans e'
    rw [← hd.apply (got t (R j) (H j) j) (c := c) hx fun h1 h2 h3 => by
      obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
      rw [hc h1 h2 h3]; simp [got, eR, Engine.Witness.relay, e, he, v, show (sentOf (.inr (m, q))).echo = m.echo from rfl]] at hk
    refine (congrArg (fun x => Hops (q x) (r' j)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, rfl, rfl, rfl, by simp [got, eR, Engine.Witness.relay, v], rfl⟩
  have sums {j} (hj : j ∈ t.old ∪ t.new) (n' : j ∈ t.new) (q : echoAt t n j cs.length = some .one) :
      sumFor t y j = ∑ i ∈ t.old.erase j, ((sentOf (r i)).dealing j + (fl W (.inr (nameOf (t, cs), i, j))).2) :=
    sum_congr rfl fun i hi => have o := mem_union_left t.new (mem_of_mem_erase hi)
      (B.tags hj (mem_erase.2 ⟨ne_of_mem_erase hi, o⟩) (eo q i o)).2 rfl (mem_of_mem_erase hi) n'
  have whole (j) {x : Dealt} (hx : j ∈ t.old → x = (sentOf (r j)).dealing j) :
      ∑ i ∈ t.old.erase j, (sentOf (r i)).dealing j + (if j ∈ t.old then x else 0) = (R j).given := by
    split_ifs with o
    · rw [hx o, sum_erase_add _ _ o]; rfl
    · rw [erase_eq_of_notMem o, add_zero]; rfl
  refine Exists.elim (play_turn (W := W) (l := crowd t) crowd_nodup none (fun c i => move (.reply (w₀.len + c) b
      (Engine.Witness.held t Ly (bodies y) i) (sumFor t y i) (tagsFor t y i)))
    (fun c st' => Grown w₀ (crowd t).length (crowd t).length st' ∧ Flat st'.u P ∧
      (∀ c' ≥ c, ∀ j, (crowd t)[c']? = some j → Placed w₀ t cs (giv j) (r j) (listedOf (y j)) st' c' j) ∧
      (Past t n h cs.length .two ∨ 0 < c ∧ echoAt t n h cs.length = some .two → ∀ ρ ∈ t.to, st'.D.seeded (ρ, earlier (view' w₀.h) + 1) = some 0))
    (fun c y' st' => ∀ j, (crowd t)[c]? = some j → (y' = some (expected W (t, b :: cs) j (r' j) (listedOf y')) ∧
      (outEcho t j (r' j) = some .final → listedOf y' = [])) ∧
      Placed w₀ t (b :: cs) (if cs.length = 1 then (got t (R j) (H j) j).given else giv j) (r' j) (listedOf y') st' c j)
    (st := st) ?_ ⟨B.grown, B.flat.mono fun s _ q => q.imp_right fun q => ⟨q.1, .inl q.2⟩, fun c _ => B.seat c,
      fun q => B.seed (q.resolve_right fun q => q.1.false)⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨i1, i2, i3, i4⟩
    have hj' := mem_crowd.1 (List.mem_of_getElem? hc)
    have hj := (mem_sdiff.1 hj').1
    obtain ⟨m, q, e, hm, -, -, hne⟩ := hr j hj
    obtain ⟨⟨a, ha, rfl, hdg, hgiv⟩, hn, hown, hx, hbk, hrd⟩ := i3 c le_rfl _ hc
    dsimp only at ha hn hown hx hbk hrd
    rw [e] at ha
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    have cl := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x', D', y₁, u', p1, p2, p3, p4, p5, p6, p7, p8⟩ := play_reply (W := W) (D := D) (h := p) (r := b) (cs := cs) (held := H a.party)
      (sum := sumFor t y a.party) (tags := tagsFor t y a.party) (r' := r' a.party)
      (giv := if cs.length = 1 then (got t (R a.party) (H a.party) a.party).given else giv a.party) i2 hS ha rfl hdg hj'
      (fun c => fine hok (B.name (by rintro rfl; exact c (hm.trans (by simp [echoAt]))))) (fine hok nm) hn rfl rfl hx.symm
      (fun i => (sentOf (r i)).dealing a.party) v
      (fun e' he i hi => (B.tags hj (mem_erase.2 ⟨ne_of_mem_erase hi, sender_mem (mem_of_mem_erase hi)⟩) (eo (hm ▸ he) i (mem_of_mem_erase hi))).1)
      (fun q n => sums hj n (hm ▸ q)) B.zero (fun e' he => hv e' (hm ▸ he))
      (by
        simp only [landed, hm, echoAt_one, hgiv, got]
        exact ite_congr rfl (fun q => ite_congr rfl (fun _ => (whole _ fun _ => hown (eo (echoAt_one.2 q : echoAt t n h _ = _) _ hj)).symm)
          fun _ => rfl) fun _ => rfl)
      (hop _ hj e _ _ (fun q => if_pos (echoAt_one.1 (hm ▸ q))) fun h1 h2 h3 => by
        obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
        have : e' ≠ .final := by rintro rfl; rw [hm, echoAt] at he; split_ifs at he <;> cases he
        exact if_pos ⟨h1, by rw [he] at h3 ⊢; revert this h3; cases e' <;> simp⟩) hne
    let bk' : Book Γ := { bk with ready := if cs = [] ∧ a.party ∈ t.old then bk.ready.filter (·.1 ≠ w₀.len + c) else bk.ready }
    have rd (c') (ne : c' ≠ w₀.len + c) : bk'.ready.lookup c' = bk.ready.lookup c' := by
      simp only [bk']; split_ifs; exacts [(lookup_filter ..).trans (if_neg ne), rfl]
    let a' : Run G := { landed a (.inr (m, q)) with
      dg := (t, b :: cs), given := if cs.length = 1 then (got t (R a.party) (H a.party) a.party).given else giv a.party }
    refine ⟨some (expected W (t, b :: cs) a.party (r' a.party) x'), ⟨bk', D', ⟨p.runs.set (w₀.len + c) (landed a' (r' a.party)), p.passed,
      update p.own (w₀.len + c) y₁⟩, u'⟩, mv_move ?_, ⟨⟨(List.length_set ..).trans i1.len, fun c' hc' => (List.getElem?_set_ne (i := w₀.len + c) (by omega)).trans (i1.low c' hc'),
        i1.passed, i1.book, i1.named, fun c' hc' => ⟨by rw [rd _ (by omega)]; exact (i1.high c' hc').1, p2 ▸ (i1.high c' hc').2⟩⟩, p4,
        fun c' hc' i hi => (i3 c' (by omega) i hi).keep ?_ (by rw [p2]) ?_ ?_ rfl ?_, fun q ρ hρ => ?_⟩, fun j hj' => ?_,
      fun c' hc' y' hq j hj => ⟨(hq j hj).1, (hq j hj).2.keep ?_ (by rw [p2]) ?_ ?_ rfl ?_⟩⟩
    any_goals first | exact List.getElem?_set_ne (by omega) | exact update_of_ne (by omega) .. | exact rd _ (by omega) |
      exact (congrFun p3 _).trans (update_of_ne (by omega) ..)
    · rw [hH _ hj] at p8
      simp only [padding, hbk, bk']
      by_cases q : cs = [] ∧ a.party ∈ t.old
      · obtain ⟨rfl, o⟩ := q
        rw [if_pos ⟨rfl, o⟩] at p8
        simp only [hrd o, if_true, true_and, if_pos o]
        rw [if_pos ⟨o, rfl, hS⟩, show bk.named = N₀ from i1.named]
        exact (pd_share (d := (t, [bare b])) (fine hok rfl) (mem_sdiff.2 ⟨o, (mem_sdiff.1 hj').2⟩)).bind ((pd_pass (b := ⟨_, D', _, u'⟩) p8).map _)
      · rw [if_neg q] at p8
        simp only [if_neg q]
        rcases l : bk.ready.lookup (w₀.len + c) with _ | ⟨ns, x⟩
        · exact (pd_pass (b := ⟨_, D', _, u'⟩) p8).map _
        · dsimp only
          have no : a.party ∉ t.old := fun o => q ⟨by_contra fun ne => Option.some_ne_none _ (l.symm.trans ((hrd o).trans (if_neg ne))), o⟩
          rw [if_neg fun o => no o.1]
          exact (pd_pass (b := ⟨_, D', _, u'⟩) p8).map _
    · by_cases s : Past t n h cs.length .two ∨ 0 < c ∧ echoAt t n h cs.length = some .two
      · exact p6 _ (i4 s ρ hρ)
      · have two := (q.resolve_left fun q => s (.inl q)).2
        obtain rfl : c = 0 := Nat.eq_zero_of_not_pos fun l => s (.inr ⟨l, two⟩)
        obtain rfl : h = a.party := Option.some.inj ((crowd_head hh).symm.trans hc)
        have := p7 (hm.trans two) hh ρ hρ
        rwa [view', ← List.map_take, show p.runs.take (w₀.len + 0) = _ from i1.take] at this
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      simp only [listedOf, Option.elim_some, (expected_body ..).2]
      refine ⟨⟨trivial, p1⟩, ⟨_, List.getElem?_set_self lt, rfl, rfl, rfl⟩, p2 ▸ hn, fun q => (update_self ..).trans (p5 q),
        (congrFun p3 _).trans (update_self ..), hbk, fun o => ?_⟩
      refine Eq.trans ?_ (if_neg (List.cons_ne_nil _ _)).symm
      by_cases q : cs = []
      exacts [by simp only [bk', if_pos (And.intro q o)]; exact (lookup_filter ..).trans (if_pos rfl),
        by simp only [bk', q, false_and, if_false]; exact (hrd o).trans (if_neg q)]
  rintro y' ⟨st₁, g1, ⟨i1, i2, -, i4⟩, q1, -⟩
  refine Exists.elim (play_turn (W := W) (l := bought t) (sort_nodup ..) (.inl none) (fun _ j => match own j with
    | .inr (m, κ) => do
      let v ← m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b
      let given := if j ∈ t.new then sumFor t y j - ∑ i ∈ t.old.erase j, (known (Γ := Γ) (.inr (nameOf (t, cs), i, j))).2 +
        if j ∈ t.old then m.dealing j else 0 else 0
      onward (κ ⟨b.body, if cs = [] ∧ j ∈ t.old then cells (ownPad W.Φ j (t, [bare b])) else Engine.Witness.held t Ly (bodies y) j, given, v.1,
        if m.echo = some .four then v.2 else 0, none⟩)
    | done => pure done) (fun _ st' => ∃ u, st' = { st₁ with u := u } ∧ Flat u P)
    (fun c x _ => ∀ j, (bought t)[c]? = some j → x = r' j) (st := st₁) ?_ ⟨_, rfl, i2⟩) ?_
  · rintro c j _ hc ⟨u, rfl, f⟩
    have hj' := mem_bought.1 (List.mem_of_getElem? hc)
    obtain ⟨hj, hC⟩ := mem_inter.1 hj'
    obtain ⟨m, q, e, hm, -⟩ := hr j hj
    obtain ⟨v', u', g, f', ev⟩ : ∃ v' u', Mv W (m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b) { st₁ with u := u } v'
        { st₁ with u := u' } ∧ Flat u' P ∧ (m.echo ≠ none → v' = v) := by
      rcases ee : m.echo with _ | e'
      · exact ⟨_, u, .pure _ _, f, fun c => absurd rfl c⟩
      · obtain ⟨u', g, f'⟩ := mv_tossed (W := W) (a := { st₁ with u := u }) f e' (t, cs) b v (hv e' (hm ▸ ee)).1 (hv e' (hm ▸ ee)).2
        exact ⟨v, u', g, f', fun _ => rfl⟩
    refine ⟨r' j, _, ?_, ⟨u', rfl, f'⟩, fun j' hj' => Option.some.inj (hc.symm.trans hj') ▸ rfl, fun _ _ _ => id⟩
    rw [show own j = _ from (B.own j).trans (if_pos hj'), e]
    refine g.bind (mv_onward ?_)
    rw [ownPad_eq hC, ← hH j hj, show (if m.echo = some .four then v'.2 else 0) = if m.echo = some .four then v.2 else 0 by
      split_ifs with c; exacts [by rw [ev (by simp [c])], rfl]]
    refine hop j hj e _ _ (fun c => ite_congr rfl (fun n => ?_) fun _ => rfl) fun _ c _ => by rw [ev c]
    rw [sums hj n (hm ▸ c), sum_add_distrib,
      sum_congr rfl fun i _ => congrArg Prod.snd (show fl W (.inr (nameOf (t, cs), i, j)) = known _ from if_pos (.inr hC)), add_sub_cancel_right]
    exact whole j fun _ => by rw [e]; rfl
  rintro own' ⟨_, g2, ⟨u, rfl, f⟩, q2, q3⟩
  have eo' (j) : own' j = if j ∈ (t.old ∪ t.new) ∩ G.C then r' j else .inl none := by
    split_ifs with c
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_bought.2 c); exact q2 i j hi j hi
    · exact q3 j fun m => c (mem_bought.1 m)
  refine ⟨_, _, g1.bind (g2.bind (.pure _ _)), rfl, ⟨i1.len, i1.low, i1.passed, i1.book, i1.named, i1.high⟩, f.mono fun s _ q => q.imp_right fun q => ⟨q.1, ?_⟩,
    fun j i => ?_, fun _ => nm, nofun, fun j hj => ?_, eo', fun c j hc => ?_, fun ⟨i, hi, e⟩ => i4 ?_⟩
  · rcases q.2 with ⟨i, hi, e⟩ | ⟨e, -⟩
    exacts [⟨i, by simp; omega, e⟩, ⟨_, by simp, e⟩]
  · rcases cs with _ | ⟨c₀, cs⟩
    · show (listedOf (y j)).getD i 0 = 0
      rw [B.first rfl j]; split_ifs; swap; · rfl
      rw [List.getD, List.getElem?_replicate]; split_ifs <;> rfl
    · simpa [List.getLast?_cons_cons] using B.zero j i
  · dsimp only
    by_cases c : j ∈ G.C
    · obtain ⟨x, hx, e⟩ := speak_eq (W := W) (d := (t, b :: cs)) c hj (r' j)
      rw [if_pos c, eo' j, if_pos (mem_inter.2 ⟨hj, c⟩)]
      show some (speak j (t, b :: cs) _) = some (expected W (t, b :: cs) j _ (speak j (t, b :: cs) _).listed) ∧ (_ → (speak j (t, b :: cs) _).listed = [])
      rw [e, (expected_body ..).2]
      exact ⟨rfl, hx⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 (mem_sdiff.2 ⟨hj, c⟩))
      rw [if_neg c]; exact (q1 i j hi j hi).1
  · dsimp only
    rw [if_neg (mem_sdiff.1 (mem_crowd.1 (List.mem_of_getElem? hc))).2]
    exact (q1 c j hc j hc).2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    exacts [.inl ⟨i, l, e⟩, .inr ⟨(List.getElem?_eq_some_iff.1 (crowd_head hh)).1, e⟩]
theorem play_loop {Ly n k h giv} {f : Party G → Kept G → Kept G} {Post : Party G → Kept G → Prop} {I : List (Body G) → Kept G → Prop} {lit : Prop} (new : (t, nonces t w₀.len) ∉ ts) (hS : #(t.old ∪ t.new) ≤ 256) (hh : (honest t.old).head? = some h)
    (hok : Keys W t w₀.len) (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) (ls : List ℕ) : ∀ r z st, 2 ≤ z.cs.length →
    Board W w₀ ts t n h giv (fun j => turned (f j) (r j)) z st → Ahead t Ly 0 k r →
    (∀ j ∈ t.old ∪ t.new, Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r j) ((List.range' z.cs.length ls.length).map (echoAt t n j))
      fun _ => Post j) → (lit → Engine.Witness.Enter.Stop.Heeds I (z.cs.reverse.map (·.body)) (r h)) →
    ∃ z' st' r', Mv W (ls.foldlM (round W.Φ t w₀.len F Ly) z) st z' st' ∧ Board W w₀ ts t n h giv r' z' st' ∧
      z'.cs.length = z.cs.length + ls.length ∧ (lit → ∀ a ∈ k h, I (z'.cs.reverse.map (·.body)) a) ∧ ∀ j ∈ t.old ∪ t.new, r' j = .inl ((k j).map (f j)) ∧ ∀ a ∈ k j, Post j a := by
  have ho := mem_union_left t.new (head_old hh)
  induction ls with
  | nil =>
    intro r z st _ B hA hO hI
    rcases hA with hA | hA
    · refine ⟨z, st, _, .pure _ _, B, rfl, fun o => by have := hI o; rwa [hA h ho] at this, fun j hj => ⟨by rw [hA j hj]; rfl, fun a ha => ?_⟩⟩
      have := hO j hj
      rw [hA j hj] at this
      exact (this a ha).2
    · have h1 := hA.1 h ho
      have h2 := hO h ho
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro r z st two B hA hO hI
    obtain ⟨r', h2, h3⟩ := next_stops ho hk hA hO
    have body (i) (hi : i ∈ t.old ∪ t.new) : (sentOf (r i)).body = bodies z.y i := by
      rw [bodies, (B.said i hi).1]; exact ((expected_body ..).1.trans (by rw [sent_turned])).symm
    obtain ⟨z', st', p1, ez, B'⟩ := play_round (H := fun j => (Engine.Witness.relay t Ly 0 (fun i => sentOf (r i)) j).held)
      (r' := fun j => turned (f j) (r' j)) new hS hh hok B (fun j _ => by
        rw [if_neg fun c => by rw [c.1] at two; cases two]
        exact congrFun (held_congr body) j)
      (fun j hj => by
        obtain ⟨m, q, e, hm, hd, p, -⟩ := h3 j hj
        refine ⟨m, _, by rw [e]; rfl, hm, hd.comp (Option.map (f j) <$> ·), hops_map _ ?_,
          turned_ne (Ahead.ne h2 hk hj)⟩
        simp only [sent_turned]
        rwa [← hd.1 (fun c => by have := Engine.Witness.Enter.echoAt_one.1 (hm ▸ c); omega)] at p) i
    have len : z'.cs.length = z.cs.length + 1 := by rw [ez]; rfl
    simp only [show z.cs.length ≠ 1 by omega, if_false] at B'
    obtain ⟨z₂, st₂, r₂, p2, B₂, l₂, q⟩ := ih r' z' st' (by omega) B' h2 (fun j hj => by
      obtain ⟨_, _, -, -, -, -, o⟩ := h3 j hj
      rwa [len]) fun o => by
        obtain ⟨m, q, e, -, -, p, -⟩ := h3 h ho
        rw [ez, bodies_cons, show (reply w₀ t Ly z).body = _ from (common_congr body).symm]
        exact heeds_next (e ▸ hI o) (ite_self _) p
    exact ⟨z₂, st₂, r₂, by rw [List.foldlM_cons]; exact p1.bind p2, B₂, by rw [l₂, len, List.length_cons]; omega, q⟩
/-- The state between sessions. -/
structure Calm (w : Spot Γ) (ts : Set (Name G)) (κ : ℕ) : Prop where
  grown : Grown w 0 0 w
  tasks : ∀ a ∈ w.h.runs, nameOf a.dg ∈ ts
  passed : ∀ c ∈ w.h.passed, c < w.len
  count : earlier (view' w.h) = κ
  flat : Flat w.u fun s _ => s.1 ∈ ts
theorem play_open {n h κ} {r : Party G → Stop G} (I : Calm w₀ ts κ) (ht : t.Ok) (hh : (honest t.old).head? = some h)
    (hR : t.to.isSome → κ < G.R ∧ κ < W.L.tries) (hn : w₀.len + (crowd t).length ≤ W.ρ.nb) (hm : w₀.D.matrices W.L W.s.W t = some W.s.W)
    (hr : ∀ j ∈ t.old ∪ t.new, Hops (crew (scene W.ρ W.s t) j) (r j) ∧ r j ≠ .inl none ∧ echoOf (r j) = none) :
    ∃ a st₁ y st₂ own st, Mv W (turn (crowd t) false fun _ j => move (.start j t)) w₀ a st₁ ∧
      Mv W (turn (crowd t) none fun c _ => move (.begin (w₀.len + c) (nonces t w₀.len))) st₁ y st₂ ∧
      Mv W (turn (bought t) (.inl none, []) fun _ j => do
        pure (← onward (if j ∈ t.old then (do (scene W.ρ W.s t).party j (← drawn j)) else newcomer j (t.to.getD 0) : Steps G _).run, ← vows (t, nonces t w₀.len) j)) st₂ own st ∧
      Board W w₀ ts t n h (fun _ => 0) r ⟨[], fun j => if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j,
        fun j => (own j).1⟩ st := by
  have nd : (crowd t).Nodup := crowd_nodup
  have oe (j) (hj : j ∈ t.old ∪ t.new) : outEcho t j (r j) = none := by
    have := (hr j hj).2.2
    rcases e : r j with _ | ⟨m, _⟩ <;> rw [e] at this
    · cases this
    · rw [outEcho, show m.echo = none from this]; rfl
  have mem {c j} (hc : (crowd t)[c]? = some j) : j ∈ (t.old ∪ t.new) \ G.C := mem_crowd.1 (List.mem_of_getElem? hc)
  let Q (c : ℕ) (st : Spot Γ) := ∀ j, (crowd t)[c]? = some j → (∃ a, st.h.runs[w₀.len + c]? = some (landed a (r j)) ∧ a.party = j ∧
    a.dg = (t, []) ∧ a.given = 0) ∧ st.D.first (w₀.len + c) = (sentOf (r j)).body ∧ st.b.runs[w₀.len + c]? = some (j, t)
  refine Exists.elim (play_turn (W := W) nd false (fun _ j => move (.start j t))
    (fun c st => Grown w₀ c 0 st ∧ st.u = w₀.u ∧ st.D.seeded = w₀.D.seeded) (fun c _ => Q c) (st := w₀) ?_ ⟨I.grown, rfl, rfl⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨i1, i2, i3⟩
    have len : p.runs.length = w₀.len + c := i1.len
    have bl : bk.runs.length = w₀.len + c := i1.book
    have lt := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨x, own, g⟩ := play_start (W := W) (h := p) (u := u) (D := D) ht (mem hc) (by omega)
      (by rw [← hm]; simp only [Desk.matrices, show D.seeded = _ from i3]) (fun e => by
        obtain rfl := Option.some.inj (hh.symm.trans e.1)
        obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 (crowd_head hh)
        obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.1 hc
        obtain rfl : c = 0 := nd.getElem_inj_iff.1 (e2.trans e1.symm)
        rw [view', show p.runs = w₀.h.runs by rw [← i1.take]; exact (List.take_of_length_le len.le).symm, ← view', I.count]
        exact hR e.2) (hr j (mem_sdiff.1 (mem hc)).1).1 (hr j (mem_sdiff.1 (mem hc)).1).2.1
    refine ⟨true, ⟨{ bk with runs := bk.runs ++ [(j, t)] }, { D with first := update D.first p.runs.length (sentOf (r j)).body },
      ⟨p.runs ++ [landed ⟨j, (t, []), x, 0, none, 0, none, none⟩ (r j)], p.passed, own⟩, u⟩, mv_move ((pd_pass (b := ⟨bk, _, _, u⟩) g).map _),
      ⟨⟨by simp [Spot.len, len, add_assoc], fun c' hc' => (List.getElem?_append_left (by omega)).trans (i1.low c' hc'), i1.passed,
        by simp [bl, add_assoc], i1.named, i1.high⟩, i2, i3⟩, fun j' hj' => ?_, fun c' hc' _ hq j' hj' => ?_⟩
    · obtain rfl := Option.some.inj (hc.symm.trans hj')
      exact ⟨⟨_, by simp [← len]; rfl, rfl, rfl, rfl⟩, by simp [← len], by simp [← bl]⟩
    · dsimp only
      rw [List.getElem?_append_left (by omega), update_of_ne (by omega), List.getElem?_append_left (by omega)]
      exact hq j' hj'
  rintro a ⟨st₁, g1, ⟨i1, i2, -⟩, q1, -⟩
  refine Exists.elim (play_turn (W := W) nd none (fun c _ => move (.begin (w₀.len + c) (nonces t w₀.len)))
    (fun c st => Grown w₀ (crowd t).length c st ∧ st.h = st₁.h ∧ st.b.runs = st₁.b.runs ∧ Flat st.u (fun s _ => s.1 ∈ ts) ∧
      st.D.first = st₁.D.first) (fun c y st => ∀ j, (crowd t)[c]? = some j → y = some (expected W (t, []) j (r j) (List.replicate 8 0)) ∧
        Placed w₀ t [] 0 (r j) (List.replicate 8 0) st c j) (st := st₁) ?_ ⟨i1, rfl, rfl, i2 ▸ I.flat, rfl⟩) ?_
  · rintro c j ⟨bk, D, p, u⟩ hc ⟨j1, rfl, j2, j3, j4⟩
    obtain ⟨⟨b, hb, pb, db, gb⟩, fb, kb⟩ := q1 c j hc j hc
    have land : (landed b (r j)).party = j ∧ (landed b (r j)).dg = (t, []) := by rcases r j with _ | _ <;> exact ⟨pb, db⟩
    obtain ⟨u', hz', g⟩ := play_begin (W := W) (D := D) (ns := nonces t w₀.len) j3 hb land.2 ⟨(j1.high _ le_rfl).2, by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hc
      rw [land.1, nonces, if_pos (mem hc), ← e, nd.idxOf_getElem], fun i k e => by
        unfold nonces at e; split_ifs at e with o; cases e
        exact (Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 (mem_crowd.2 o)) _).trans_eq i1.len.symm⟩
    have rd (c') (hc' : c' ≠ w₀.len + c) : List.lookup c' ((w₀.len + c, nonces t w₀.len, List.replicate 8 0) :: bk.ready) = bk.ready.lookup c' := by
      rw [List.lookup_cons, beq_false_of_ne hc']
    refine ⟨some ⟨D.first (w₀.len + c), List.replicate 8 0, [], []⟩, ⟨{ bk with ready := (w₀.len + c, nonces t w₀.len, List.replicate 8 0) :: bk.ready },
      ⟨update D.nonces (w₀.len + c) (some (nonces t w₀.len)), D.first, update D.listed (w₀.len + c) (List.replicate 8 0), D.seeded⟩, st₁.h, u'⟩,
      mv_move ((pd_pass (b := ⟨bk, _, _, u'⟩) g).map _), ⟨⟨j1.len, j1.low, j1.passed, j1.book, j1.named, fun c' hc' =>
        ⟨(rd c' (by omega)).trans (j1.high c' (by omega)).1, (update_of_ne (by omega) ..).trans (j1.high c' (by omega)).2⟩⟩, rfl, j2, hz', j4⟩,
      fun j' hj' => ?_, fun c' hc' y hq j' hj' => ⟨(hq j' hj').1,
        (hq j' hj').2.keep rfl (update_of_ne (by omega) ..) rfl (update_of_ne (by omega) ..) rfl (rd _ (by omega))⟩⟩
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    have e0 := oe j (mem_sdiff.1 (mem hc)).1
    refine ⟨?_, ⟨b, hb, pb, db, gb⟩, update_self .., by simp [e0], update_self .., j2 ▸ kb, by simp⟩
    simp only [expected, e0]; rw [show D.first = _ from j4, fb]
  rintro y ⟨st₂, g2, ⟨j1, -, -, j3, -⟩, q2, q2'⟩
  refine Exists.elim (play_turn (W := W) (l := bought t) (sort_nodup ..) (.inl none, []) (fun _ j => do
      pure (← onward (if j ∈ t.old then (do (scene W.ρ W.s t).party j (← drawn j)) else newcomer j (t.to.getD 0) : Steps G _).run, ← vows (t, nonces t w₀.len) j))
    (fun _ st' => ∃ u, st' = { st₂ with u := u } ∧ Flat u fun s _ => s.1 ∈ ts)
    (fun c x _ => ∀ j, (bought t)[c]? = some j → x = (r j, List.replicate 8 0)) (st := st₂) ?_ ⟨_, rfl, j3⟩) ?_
  · rintro c j _ hc ⟨u, rfl, f⟩
    have hj := (mem_inter.1 (mem_bought.1 (List.mem_of_getElem? hc))).1
    obtain ⟨u', g, f'⟩ := mv_vows (W := W) (a := { st₂ with u := u }) f (t, nonces t w₀.len) j
    exact ⟨_, _, (mv_onward (hr j hj).1).bind (g.bind (.pure _ _)), ⟨u', rfl, f'⟩, fun j' hj' => Option.some.inj (hc.symm.trans hj') ▸ rfl, fun _ _ _ => id⟩
  rintro own ⟨_, g3, ⟨u, rfl, f⟩, q3, q3'⟩
  have eo (j) : own j = if j ∈ (t.old ∪ t.new) ∩ G.C then (r j, List.replicate 8 0) else (.inl none, []) := by
    split_ifs with c
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_bought.2 c); exact q3 i j hi j hi
    · exact q3' j fun m => c (mem_bought.1 m)
  have ey (j) (hj : j ∈ t.old ∪ t.new) : (if j ∈ G.C then some { speak j (t, []) (own j).1 with listed := (own j).2 } else y j) =
      some (expected W (t, []) j (r j) (List.replicate 8 0)) := by
    split_ifs with c
    · obtain ⟨x, -, e⟩ := speak_eq (W := W) (d := (t, [])) c hj (r j)
      rw [eo j, if_pos (mem_inter.2 ⟨hj, c⟩), e]
      simp only [expected, oe j hj]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 (mem_sdiff.2 ⟨hj, c⟩)); exact (q2 i j hi j hi).1
  refine ⟨a, st₁, y, st₂, own, _, g1, g2, g3, ⟨j1.len, j1.low, j1.passed, j1.book, j1.named, j1.high⟩, f.mono fun _ _ => .inl, fun _ _ => rfl,
    fun c => absurd rfl c, fun _ j => ?_, fun j hj => ?_, fun j => by dsimp only; rw [eo j]; split_ifs <;> rfl, fun c j hc => ?_,
    fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)⟩
  · dsimp only
    by_cases hj : j ∈ t.old ∪ t.new
    · rw [ey j hj, if_pos hj]; exact (expected_body ..).2
    · rw [if_neg hj]; split_ifs with c
      · rw [eo j, if_neg fun q => hj (mem_inter.1 q).1]; rfl
      · rw [q2' j fun m => hj (mem_sdiff.1 (mem_crowd.1 m)).1]; rfl
  · dsimp only
    rw [ey j hj, listedOf, Option.elim_some, (expected_body ..).2, oe j hj]
    exact ⟨rfl, nofun⟩
  · dsimp only
    rw [ey j (mem_sdiff.1 (mem hc)).1, listedOf, Option.elim_some, (expected_body ..).2]
    exact (q2 c j hc j hc).2
end MoulinUnaided.EngineWire.Played.Again
