import MoulinUnaided.Carries.Proof.Honest.EnterRoll
import MoulinUnaided.Carries.Proof.Played.EngineLayer
import MoulinUnaided.Carries.Proof.Played.EngineWire
import MoulinUnaided.Carries.Witness.EnginePlayed
import MoulinUnaided.Proof.Played.EngineRound
/-! # One round of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness.Enter (Hops landed tagged sentOf crewC echoAt echoAt_one echoAt_spec Deaf common_congrC)
open Witness (echoOf view' entryFor entryFor_map bodies tagsFor sumFor)
variable {G : Setup} {F : Face G} {Γ : Suite G} (W : Way F Γ) (w₀ : Spot Γ) (ts : Set (Task G)) (t : Task G)
attribute [local irreducible] ZMod

/-- The common part of the relay's reply. -/
def replyC (Ly : Layout G) (z : Stage Γ) : Common G :=
  Γ.fill t ⟨Engine.Witness.commonC t Ly (bodies z.y), nonces t w₀.len, fun j => listedOf (z.y j), 0⟩
variable {W w₀ ts t}
theorem play_roundC {Ly n h giv r r' z st} {H : Party G → Fin 192 → Cell → Moulin.Fp} (new : t ∉ ts) (hS : #(t.old ∪ t.new) ≤ 256)
    (hh : (honest t.old).head? = some h) (hok : Keys W t w₀.len) (B : Board W w₀ ts t n h giv r z st)
    (hH : ∀ j ∈ t.old ∪ t.new, H j = if z.cs = [] ∧ j ∈ t.old then cells (share W (t, [bare (replyC w₀ t Ly z)]) j)
      else Engine.Witness.heldC t Ly (bodies z.y) j)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m q, r j = .inr (m, q) ∧ m.echo = echoAt t n j z.cs.length ∧ Deaf (j ∈ t.old) m.echo q ∧
      Hops (q (got t (Engine.Witness.relayC t Ly 0 (fun i => sentOf (r i)) j) (H j) j)) (r' j) ∧ r' j ≠ .inl none) (i₀) :
    ∃ z' st', MvC W (roundC W.Φ t w₀.len F Ly z i₀) st z' st' ∧ z'.cs = replyC w₀ t Ly z :: z.cs ∧ Board W w₀ ts t n h (fun j =>
      if z.cs.length = 1 then (got t (Engine.Witness.relayC t Ly 0 (fun i => sentOf (r i)) j) (H j) j).given else giv j) r' z' st' := by
  obtain ⟨cs, y, own⟩ := z
  dsimp only at hH hr ⊢
  have ho := head_old hh
  have hb : ∀ j ∈ t.old ∪ t.new, bodies y j = (sentOf (r j)).body := fun j hj => by
    rw [bodies, show y j = _ from (B.said j hj).1]; exact (expected_body ..).1
  let v : Coins G × Coin := (((t.old.sort (· ≤ ·)).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0), 0)
  let P (s : Name G × Echo) (v' : Coins G × Coin) : Prop :=
    s.1.1 ∈ ts ∨ s.1.1 = t ∧ (Past t n h cs.length s.2 ∨ echoAt t n h cs.length = some s.2 ∧ v' = v)
  set b := replyC w₀ t Ly ⟨cs, y, own⟩ with eb
  set R := Engine.Witness.relayC t Ly 0 fun i => sentOf (r i) with eR
  have nm : nameOf (t, b :: cs) = (t, nonces t w₀.len) := by
    rcases cs with _ | ⟨c₀, cs⟩; exacts [rfl, B.name nofun]
  have eo {i e} (he : echoAt t n i cs.length = some e) (j) (hj : j ∈ e.senders t) : outEcho t j (r j) = some e := by
    obtain ⟨m', k', e', hm', -⟩ := hr j (sender_mem hj)
    rw [e', outEcho, hm', echoAt_spec he j hj]; exact if_pos (decide_eq_true hj)
  have hv {i} (e) (he : echoAt t n i cs.length = some e) : (∀ v', P (nameOf (t, cs), e) v' → v' = v) ∧ P (nameOf (t, cs), e) v :=
    ⟨fun v' q => q.elim (fun q => (new q).elim) fun q => q.2.elim (fun ⟨i, hi, q⟩ => absurd (echo_once q (echo_head ho he)) hi.ne) (·.2),
      .inr ⟨rfl, .inr ⟨echo_head ho he, rfl⟩⟩⟩
  have hop (j) (hj : j ∈ t.old ∪ t.new) {m q} (e : r j = .inr (m, q)) (x c) (hx : m.echo = some .one → x = (got t (R j) (H j) j).given)
      (hc : j ∈ t.old → m.echo ≠ none → m.echo ≠ some .four → c = v.1) :
      Hops (q ⟨b.body, H j, x, c, if m.echo = some .four then v.2 else 0, none⟩) (r' j) := by
    obtain ⟨m', q', e', -, hd, hk, -⟩ := hr j hj
    cases e.symm.trans e'
    rw [← hd.apply (got t (R j) (H j) j) (c := c) hx fun h1 h2 h3 => by
      obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
      rw [hc h1 h2 h3]; simp [got, eR, Engine.Witness.relayC, e, he, v, show (sentOf (.inr (m, q))).echo = m.echo from rfl]] at hk
    refine (congrArg (fun x => Hops (q x) (r' j)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congrC hb, rfl, rfl, rfl, by simp [got, eR, Engine.Witness.relayC, v], rfl⟩
  have sums {j} (hj : j ∈ t.old ∪ t.new) (n' : j ∈ t.new) (q : echoAt t n j cs.length = some .one) :
      sumFor t y j = ∑ i ∈ t.old.erase j, ((sentOf (r i)).dealing j + (fl W (.inr (nameOf (t, cs), i, j))).2) :=
    sum_congr rfl fun i hi => have o := mem_union_left t.new (mem_of_mem_erase hi)
      (B.tags hj (mem_erase.2 ⟨ne_of_mem_erase hi, o⟩) (eo q i o)).2 rfl (mem_of_mem_erase hi) n'
  have whole (j) {x : Dealt} (hx : j ∈ t.old → x = (sentOf (r j)).dealing j) :
      ∑ i ∈ t.old.erase j, (sentOf (r i)).dealing j + (if j ∈ t.old then x else 0) = (R j).given := by
    split_ifs with o
    · rw [hx o, sum_erase_add _ _ o]; rfl
    · rw [erase_eq_of_notMem o, add_zero]; rfl
  refine Exists.elim (play_turnC (W := W) (l := crowd t) crowd_nodup none (fun c i => move (.reply (w₀.len + c) b
      (Engine.Witness.heldC t Ly (bodies y) i) (sumFor t y i) (tagsFor t y i)))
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
    obtain ⟨x', D', y₁, u', p1, p2, p3, p4, p5, p6, p7, p8⟩ := play_replyC (W := W) (D := D) (h := p) (r := b) (cs := cs) (held := H a.party)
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
      update p.own (w₀.len + c) y₁⟩, u'⟩, mv_moveC ?_, ⟨⟨(List.length_set ..).trans i1.len, fun c' hc' => (List.getElem?_set_ne (i := w₀.len + c) (by omega)).trans (i1.low c' hc'),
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
        exact (pd_shareC (d := (t, [bare b])) (fine hok rfl) (mem_sdiff.2 ⟨o, (mem_sdiff.1 hj').2⟩)).bind ((pd_passC (b := ⟨_, D', _, u'⟩) p8).map _)
      · rw [if_neg q] at p8
        simp only [if_neg q]
        rcases l : bk.ready.lookup (w₀.len + c) with _ | ⟨ns, x⟩
        · exact (pd_passC (b := ⟨_, D', _, u'⟩) p8).map _
        · dsimp only
          have no : a.party ∉ t.old := fun o => q ⟨by_contra fun ne => Option.some_ne_none _ (l.symm.trans ((hrd o).trans (if_neg ne))), o⟩
          rw [if_neg fun o => no o.1]
          exact (pd_passC (b := ⟨_, D', _, u'⟩) p8).map _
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
  refine Exists.elim (play_turnC (W := W) (l := bought t) (sort_nodup ..) (.inl none) (fun _ j => match own j with
    | .inr (m, κ) => do
      let v ← m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b
      let given := if j ∈ t.new then sumFor t y j - ∑ i ∈ t.old.erase j, (known (Γ := Γ) (.inr (nameOf (t, cs), i, j))).2 +
        if j ∈ t.old then m.dealing j else 0 else 0
      onward (κ ⟨b.body, if cs = [] ∧ j ∈ t.old then cells (ownPad W.Φ j (t, [bare b])) else Engine.Witness.heldC t Ly (bodies y) j, given, v.1,
        if m.echo = some .four then v.2 else 0, none⟩)
    | done => pure done) (fun _ st' => ∃ u, st' = { st₁ with u := u } ∧ Flat u P)
    (fun c x _ => ∀ j, (bought t)[c]? = some j → x = r' j) (st := st₁) ?_ ⟨_, rfl, i2⟩) ?_
  · rintro c j _ hc ⟨u, rfl, f⟩
    have hj' := mem_bought.1 (List.mem_of_getElem? hc)
    obtain ⟨hj, hC⟩ := mem_inter.1 hj'
    obtain ⟨m, q, e, hm, -⟩ := hr j hj
    obtain ⟨v', u', g, f', ev⟩ : ∃ v' u', MvC W (m.echo.elim (pure Value.none.1) fun e => tossed e (t, cs) b) { st₁ with u := u } v'
        { st₁ with u := u' } ∧ Flat u' P ∧ (m.echo ≠ none → v' = v) := by
      rcases ee : m.echo with _ | e'
      · exact ⟨_, u, .pure _ _, f, fun c => absurd rfl c⟩
      · obtain ⟨u', g, f'⟩ := mv_tossedC (W := W) (a := { st₁ with u := u }) f e' (t, cs) b v (hv e' (hm ▸ ee)).1 (hv e' (hm ▸ ee)).2
        exact ⟨v, u', g, f', fun _ => rfl⟩
    refine ⟨r' j, _, ?_, ⟨u', rfl, f'⟩, fun j' hj' => Option.some.inj (hc.symm.trans hj') ▸ rfl, fun _ _ _ => id⟩
    rw [show own j = _ from (B.own j).trans (if_pos hj'), e]
    refine g.bind (mv_onwardC ?_)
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
end MoulinUnaided.EngineWire.Played
