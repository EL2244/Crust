import SeedEngine.Proof.Game.MidStartShape
import SeedEngine.Proof.Game.MidStruct
/-! The record and track of a name before an honest target has joined it. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {x : G.Name} {priv : G.Priv} {y : G.Request} {rid : G.Dg}

namespace Start

theorem addr_eq (hs : Inv X M m Γ none) (i : G.H) :
    (fun g k o => (Γ.mem i g k o).bind (·.address)) = addr m.2.1.F i := by
  funext g k o
  have hh := hs.holds i g
  unfold addr
  split_ifs at hh ⊢ with hg
  · obtain ⟨rid, B, ys, hB, hf⟩ := hs.made g hh
    obtain ⟨T, -, hn⟩ := hs.name rid B hB
    obtain ⟨v, -, -, -, -, -, -, -, -, hm, -, hmem⟩ := hn.first g ys hf
    rw [hmem i hg, hm]
    simp only [heldOf, Option.bind_some]
    cases B.req.prog.out k o <;> rfl
  · rw [hh]; rfl

theorem repin_self (hs : Inv X M m Γ none) : repin M m.2.1 m.2.1.F = m.2.1 := by
  obtain ⟨s, V, T⟩ := m
  have : (fun rid => (V.pin rid).or ((V.F.records rid).map fun B => (M B.req.prog).rest (V.F.streams B.req.prog rid))) = V.pin := by
    funext rid
    cases hB : V.F.records rid with
    | none => simp
    | some B =>
      obtain ⟨T', -, hn⟩ := hs.name rid B hB
      have := hn.pin
      simp only at this
      simp [this]
  simp only [repin, this, not_true_eq_false, or_false]

theorem fill_congr {H R : Type} [CommRing R] (π : Points H R) (a : R) (B : Finset H) (v : R) {y y' : H → R}
    (h : ∀ l ∈ B, y l = y' l) (j : H) : π.fill a B v y j = π.fill a B v y' j := by
  unfold Points.fill
  congr 1
  exact sum_congr rfl fun l hl => by rw [h l hl]

/-- What a party that passes the tests of a request holds of a carried wire. -/
theorem held_of (hX : X.Ok M) (hs : Inv X M m Γ none) {s : G.S} {g : G.Dg} {o : G.Out s} {a : G.Address}
    (ha : addr m.2.1.F i g s o = some a) : ∃ (val : (G.kind s).P) (ys : G.H → (G.kind s).P),
    Γ.mem i g s o = some ⟨some a, (G.kind s).pts.fill ((G.kind s).slot a.slot) G.plus.1 val ys i,
      if i ∈ a.knows then some val else none⟩ ∧
    (∃ w, m.2.1.F.made g = some w ∧ w s o = some (some a, val)) ∧ (∀ l ∈ G.plus.1, (m.1.made g s o).1 l = ys l) ∧
    ((m.1.made g s o).2 = if ∃ l ∈ G.plus.1, l ∈ a.knows then some val else none) ∧ val ∈ (G.kind s).W ∧
    ∃ (x' : G.Name) (y' : G.Request) (car' : G.Cars) (v' : G.View), Carries X m.2.2.tab m.2.1.streams x' y' v'.rid car' ∧
      Leads X m.2.2.tab y'.prog v'.rid v' ∧ v'.len = y'.prog.last ∧ v'.now = g ∧ ∃ u, y'.prog.out s o = some u ∧
        val = y'.prog.wire u.wire none (values m.2.1.streams y'.prog v'.rid car').toHand (y'.prog.replies v'.seen) := by
  have hh := hs.holds i g
  unfold addr at ha
  split_ifs at hh ha with hg
  obtain ⟨rid, B, ys, hB, hf⟩ := hs.made g hh
  obtain ⟨T, -, hn⟩ := hs.name rid B hB
  obtain ⟨v, rfl, hl, hlen, hnow, -, -, -, -, hm, hsim, hmem⟩ := hn.first g ys hf
  rw [hm] at ha
  simp only [Option.bind_some] at ha
  cases hu : B.req.prog.out s o with
  | none => simp [hu] at ha
  | some u =>
    simp only [hu, Option.map_some, Option.bind_some] at ha
    obtain ⟨tag, ht, rfl⟩ := Option.map_eq_some_iff.1 ha
    refine ⟨_, ys s o, ?_, ⟨_, hm, by simp only [hu, ht, Option.map_some]⟩, (hsim s o u hu).1, (hsim s o u hu).2,
      wire_mem hn.values _ _, B.x, B.req, B.car, v, hn.carries, hl, hlen, hnow, u, hu, ?_⟩
    · rw [hmem i hg]
      simp only [heldOf, hu, ht, Option.map_some]
    · have hp := ((hs.good hX hB).shape.outputs s o u hu).1
      exact ((Near.las B.req.prog none (m.2.1.world v.rid B).toHand 0).wire hp False.elim _).symm

/-- A record and track on which nothing has happened. -/
structure Blank (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (i : G.H) (x : G.Name) (y : G.Request)
    (rid : G.Dg) (B : G.Record) (T : G.Track) : Prop where
  name : B.x = x ∧ B.req = y
  free : B.priv i = none ∧ T.macs i = none
  main : T.main = ⟨rid, []⟩
  calm : ¬ T.doomed
  spoil : T.spoil = none ∧ ¬ B.spoiled ∧ m.2.1.opened rid = none
  record : ∀ z, T.record z = none
  log : ∀ z, m.2.1.log rid z = none
  stage : B.stage = 0 ∧ T.stage = 0 ∧ B.named = 0 ∧ T.named = 0
  first : B.first = none
  terms : ∀ p j, B.terms p j = none
  own : ∀ p, B.own p = none
  carries : Carries X m.2.2.tab m.2.1.streams x y rid B.car
  values : y.prog.Values (m.2.1.world rid B).toHand
  started : ∀ j, ((B.priv j).isSome ↔ ∃ n h, Γ.hist j n = some h ∧ h.rid = rid) ∧ ((T.macs j).isSome ↔ (B.priv j).isSome)
  track : (∀ l s c, y.prog.reads s c = none → T.car l s c = 0) ∧ T.vals = y.prog.open' (m.2.1.world rid B).vals
  source : ∀ s c, (y.prog.reads s c).isSome → (∃ o a, m.2.1.F.made (y.source s c).1 = some o ∧
      o s (y.source s c).2 = some (a, B.car s c)) ∧
    ∀ l ∈ G.plus.1, T.car l s c = (m.1.made (y.source s c).1 s (y.source s c).2).1 l
  pin : (m.2.1.pin rid).or (some ((M y.prog).rest (m.2.1.F.streams y.prog rid))) = some ((M y.prog).rest (m.2.1.F.streams y.prog rid))
  las : ∀ s l, y.prog.needs s l → ∃ w, m.2.1.F.store s l = some (B.las s l, w)
  quiet : ∀ j n h, Γ.hist j n = some h → h.rid = rid → h.sent = 0 ∧ h.v = ⟨rid, []⟩ ∧ m.2.1.F.records rid = some B ∧
    m.1.tracks rid = some T
  unborn : ∀ j, B.given j 0 = none

theorem blank_new (hX : X.Ok M) (hs : Inv X M m Γ none) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) (hB : m.2.1.F.records rid = none) :
    Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid) := by
  obtain ⟨hT, hlog, hpin, hop⟩ := hs.blank rid hB
  have nohist : ∀ j n h, Γ.hist j n = some h → h.rid ≠ rid := fun j n h hh e => by
    obtain ⟨B, T, hB', -⟩ := hs.run j n h hh
    rw [e, hB] at hB'; cases hB'
  have held := fun s c a (ha : y.prog.reads s c = some a) => held_of hX hs (hf.2.2.2.2.1 s c a ha)
  have car : ∀ s c a (ha : y.prog.reads s c = some a), (recordOf m.2.1.F x y rid).car s c = (held s c a ha).choose := by
    intro s c a ha
    obtain ⟨ys, -, ⟨w, hw, hw'⟩, -⟩ := (held s c a ha).choose_spec
    simp only [recordOf, hB, Option.getD_none, ha, Option.bind_some, hw, hw', Option.map_some, Option.getD_some]
  have car0 : ∀ s c, y.prog.reads s c = none → (recordOf m.2.1.F x y rid).car s c = 0 := fun s c ha => by
    simp only [recordOf, hB, Option.getD_none, ha, Option.bind_none]
  have req : (recordOf m.2.1.F x y rid).req = y := by simp only [recordOf, hB, Option.getD_none]
  refine ⟨by simp [recordOf, hB], by simp [recordOf, trackOf, hB, hT], by simp [trackOf, hT], by simp [trackOf, hT],
    by simp [recordOf, trackOf, hB, hT, hop], by simp [trackOf, hT], hlog, by simp [recordOf, trackOf, hB, hT],
    by simp [recordOf, hB], by simp [recordOf, hB], by simp [recordOf, hB], ?_, ?_, ?_, ?_, ?_, by simp [hpin], ?_,
    fun j n h hh e => absurd e (nohist j n h hh), by simp [recordOf, hB]⟩
  · have ex : ∀ s c, ∃ q : G.Name × G.Request × G.Cars × G.View, (y.prog.reads s c).isSome →
        Carries X m.2.2.tab m.2.1.streams q.1 q.2.1 q.2.2.2.rid q.2.2.1 ∧ Leads X m.2.2.tab q.2.1.prog q.2.2.2.rid q.2.2.2 ∧
        q.2.2.2.len = q.2.1.prog.last ∧ q.2.2.2.now = (y.source s c).1 ∧ ∃ u, q.2.1.prog.out s (y.source s c).2 = some u ∧
          (recordOf m.2.1.F x y rid).car s c = q.2.1.prog.wire u.wire none
            (values m.2.1.streams q.2.1.prog q.2.2.2.rid q.2.2.1).toHand (q.2.1.prog.replies q.2.2.2.seen) := by
      intro s c
      cases ha : y.prog.reads s c with
      | none => exact ⟨(x, y, 0, ⟨rid, []⟩), fun h => nomatch h⟩
      | some a =>
        obtain ⟨ys, -, -, -, -, -, x', y', car', v', h1, h2, h3, h4, u, h5, h6⟩ := (held s c a ha).choose_spec
        exact ⟨(x', y', car', v'), fun _ => ⟨h1, h2, h3, h4, u, h5, (car s c a ha).trans h6⟩⟩
    choose q hq using ex
    exact .mk (fun s c => (q s c).1) (fun s c => (q s c).2.1) (fun s c => (q s c).2.2.1) (fun s c => (q s c).2.2.2) hy hr car0
      (fun s c h => (hq s c h).1) fun s c h => (hq s c h).2
  · refine ⟨fun s c => ⟨?_, by simp only [Vault.world, Record.hand, req]⟩, fun s l => ?_⟩
    · show (recordOf m.2.1.F x y rid).car s c ∈ _
      cases ha : y.prog.reads s c with
      | none => rw [car0 s c ha]; exact zero_mem _
      | some a =>
        obtain ⟨ys, -, -, -, -, hw, -⟩ := (held s c a ha).choose_spec
        rw [car s c a ha]; exact hw
    · show (recordOf m.2.1.F x y rid).las s l ∈ _
      simp only [recordOf, hB, Option.getD_none, Store.at]
      cases hst : m.2.1.F.store s l with
      | none => exact zero_mem _
      | some w => exact (hs.base.store s l w.1 w.2 hst).1
  · intro j
    simp only [recordOf, trackOf, hB, hT, Option.getD_none, Option.isSome_none, Bool.false_eq_true, false_iff, and_true]
    rintro ⟨n, h, hh, e⟩
    exact nohist j n h hh e
  · refine ⟨fun l s c ha => by simp [trackOf, hT, ha], ?_⟩
    funext s c
    simp only [trackOf, hT, Option.getD_none, Program.open', Vault.world, Record.hand, req, Program.knows]
    cases ha : y.prog.reads s c with
    | none => simp
    | some a =>
      obtain ⟨ys, -, -, -, h2, -⟩ := (held s c a ha).choose_spec
      simp only [Option.map_some, Option.bind_some, Option.getD_some]
      rw [h2, car s c a ha]
  · intro s c hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨ys, -, ⟨w, hw, hw'⟩, -⟩ := (held s c a ha).choose_spec
    exact ⟨⟨w, _, hw, by rw [hw', car s c a ha]⟩, fun l _ => by simp [trackOf, hT, ha]⟩
  · intro s l hl
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hf.2.2.2.1 s l hl)
    exact ⟨w.2, by simp [recordOf, hB, Store.at, (hs.base.stood i s l w hw).1]⟩

theorem fresh (hs : Inv X M m Γ none) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) {B : G.Record} (hB : m.2.1.F.records rid = some B) :
    B.x = x ∧ B.req = y ∧ B.priv i = none := by
  obtain ⟨T, -, hn⟩ := hs.name rid B hB
  have ex : B.x = x := (hs.base.fit.tidy hs.base.good).name_eq hn.carries.name hr
  have ey : B.req = y := Option.some.inj (hn.carries.parse.symm.trans (ex ▸ hy))
  refine ⟨ex, ey, ?_⟩
  by_contra hp
  obtain ⟨n, h, hh, e⟩ := (hn.started i).1.1 (Option.isSome_iff_ne_none.2 hp)
  obtain ⟨B', T', hB', -, hr'⟩ := hs.run i n h hh
  rw [e, hB] at hB'; cases hB'
  exact (hs.base.salt i _ hf.2.1).2.2.2.2.2 n h hh (by rw [← hr'.record.2.1, ey])

theorem formed_round {P : G.Program} (hP : P.Shape X) {p : G.Place} (hp : P.Formed p) : 1 ≤ P.round p := by
  have := (hP.places p).1
  unfold Program.Formed at hp
  unfold Program.Fitted at this
  split at hp <;> simp_all

theorem sum_round {P : G.Program} (hP : P.Shape X) {p : G.Place} (hp : P.IsSum (.prog p)) : 1 ≤ P.round p := by
  obtain ⟨p', S, a, w, c, b, e, hr⟩ := hp
  cases e
  have := (hP.places p).1
  unfold Program.Fitted at this
  rw [hr] at this
  exact this.1

theorem blank_old (hX : X.Ok M) (hs : Inv X M m Γ none) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) {B : G.Record} (hB : m.2.1.F.records rid = some B) :
    Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid) := by
  obtain ⟨T, hT, hn⟩ := hs.name rid B hB
  obtain ⟨ex, ey, hp⟩ := fresh hs hy hr hf hB
  have eB : recordOf m.2.1.F x y rid = B := by simp [recordOf, hB]
  have eT : trackOf m.1 y rid = T := by simp [trackOf, hT]
  rw [eB, eT]
  subst ex ey
  have hP := (hs.good hX hB).shape
  have nj : ¬ B.Joined := fun hj => by
    have := hj i hf.1 (hs.base.salt i _ hf.2.1).1
    rw [hp] at this; cases this
  have run : ∀ j n h, Γ.hist j n = some h → h.rid = rid → RunOk X m none j n h B T := fun j n h hh e => by
    obtain ⟨B', T', hB', hT', hr'⟩ := hs.run j n h hh
    rw [e, hB] at hB'; rw [e, hT] at hT'; cases hB'; cases hT'; exact hr'
  have quiet : ∀ j n h, Γ.hist j n = some h → h.rid = rid → h.sent = 0 ∧ h.v = ⟨rid, []⟩ := fun j n h hh e => by
    have hr' := run j n h hh e
    have s0 : h.sent = 0 := by by_contra c; exact nj (hr'.joined (.inl c))
    have hc := hr'.count
    rw [if_neg (by simp)] at hc
    have l0 : h.v.len = 0 := by omega
    refine ⟨s0, ?_⟩
    have : h.v.steps = [] := List.length_eq_zero_iff.1 l0
    rw [← e, ← this]
  have main : T.main = ⟨rid, []⟩ := by
    rcases hn.main with e | ⟨j, n, h, hh, e, -, e1, -⟩
    · exact e
    · rw [e1, (quiet j n h hh e).2]; simp [View.upto]
  have len : T.main.len = 0 := by rw [main]; rfl
  have calm : ¬ T.doomed := fun hd => by
    rcases hn.doom hd with ⟨j, n, h, r, hh, e, -, -, -, ne⟩ | ⟨p, hp, hl, -⟩
    · exact ne (by rw [(quiet j n h hh e).2, main])
    · have := formed_round hP hp; omega
  have record : ∀ z, T.record z = none := fun z => by
    by_contra c
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 c
    rcases (hn.recorded z b hb).2 with ⟨j, n, h, hh, e, -, h1, h2, -⟩ | ⟨p, -, -, hp, hl⟩
    · have := (quiet j n h hh e).1; omega
    · have := formed_round hP hp; omega
  have spoil : T.spoil = none ∧ ¬ B.spoiled ∧ m.2.1.opened rid = none := by
    have := hn.spoil
    cases e : T.spoil with
    | none => rw [e] at this; exact ⟨rfl, this.1, this.2.1⟩
    | some W => rw [e] at this; exact absurd this.2.2.2.1 nj
  have st : B.stage = 0 := by have := (hn.calm calm).1; omega
  have nm : B.named = 0 := funext fun p => hn.stage.2.2.2.1 p (by omega)
  refine ⟨⟨rfl, rfl⟩, ⟨hp, ?_⟩, main, calm, spoil, record, fun z => ?_, ⟨st, hn.stage.1.trans st, nm, hn.stage.2.1.trans nm⟩, ?_,
    fun p j => ?_, fun p => ?_, hn.carries, hn.values, hn.started, hn.track, hn.source, by simp [hn.pin], fun s l hl => ?_,
    fun j n h hh e => ⟨(quiet j n h hh e).1, (quiet j n h hh e).2, hB, hT⟩, hn.unborn⟩
  · have := (hn.started i).2
    rw [hp] at this
    simpa using this
  · by_contra c
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 c
    have := (hn.logged z l hl).2
    rw [record z] at this; cases this
  · by_contra c
    obtain ⟨⟨g, ys⟩, hg⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨v, -, -, -, -, hj, -⟩ := hn.first g ys hg
    exact nj hj
  · by_contra c
    obtain ⟨h1, h2, h3, h4⟩ := hn.quiet p j (Option.isSome_iff_ne_none.2 c)
    obtain ⟨n, h, hh, e⟩ := (hn.started j).1.1 h1
    have hr' := run j n h hh e
    have eP : h.P = B.req.prog := by rw [hr'.record.2.1]
    have := hr'.terms (eP ▸ h2) p (eP ▸ h4) (eP ▸ h3)
    have h5 := sum_round hP h4
    rw [if_neg (by rw [eP, (quiet j n h hh e).1]; omega)] at this
    exact c this
  · by_contra c
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨h1, j, h2, h3⟩ := hn.owned p (by rw [hb]; rfl)
    obtain ⟨n, h, hh, e⟩ := (hn.started j).1.1 h3
    have hr' := run j n h hh e
    have eP : h.P = B.req.prog := by rw [hr'.record.2.1]
    have h4 := (hr'.own p b (eP ▸ h2) hb).1
    rw [eP, (quiet j n h hh e).1] at h4
    have := (hP.places p).1
    obtain ⟨p', e', hg⟩ := h1
    cases e'
    unfold Program.Fitted at this
    rcases hg with ⟨j', a, hg⟩ | ⟨j', a, hg, -⟩ <;> rw [hg] at this <;> omega
  · obtain ⟨j, x', hj⟩ := hn.one
    obtain ⟨n, h, hh, e⟩ := (hn.started j).1.1 (by rw [hj]; rfl)
    have hr' := run j n h hh e
    have eP : h.P = B.req.prog := by rw [hr'.record.2.1]
    obtain ⟨w, hw, -⟩ := hr'.las s l (eP ▸ hl)
    exact ⟨w, hw⟩

theorem blank (hX : X.Ok M) (hs : Inv X M m Γ none) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) :
    Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid) := by
  cases hB : m.2.1.F.records rid with
  | none => exact blank_new hX hs hy hr hf hB
  | some B => exact blank_old hX hs hy hr hf hB

end Start

end SeedEngine.Proof.Game
