import SeedEngine.Proof.Game.SwapKeeps
/-! The helper takes the known streams of link and check, or gives a stream after a spoil. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace Opened
variable {s : Vault G} {rid : G.Dg} {B : G.Record}

theorem host_sides (mode : Bool) (ω : Omega G) (k) (z : Vault G × Tape G) :
    pubHost X M mode ω (.inr (.sides k)) z = .pure ((), plug { z.1 with kside := some (z.1.kside.getD k) } blankΩ,
      wipe (if z.2.marked.isSome then z.2 else
        { z.2 with marked := some (Classical.arbitrary _), early := fun x => z.2.tab (.name x) ≠ none })) := by
  simp only [pubHost, vault₀, lawWith_map, lawWith_call, tape', tape, PMF.pure_map]
  split_ifs <;> rfl

theorem host_world (mode : Bool) (ω : Omega G) (rid test) (z : Vault G × Tape G) :
    pubHost X M mode ω (.inr (.world rid test)) z = (among (worlds M mode (plug z.1 ω) rid test)).bind fun a =>
      .pure (a, plug { z.1 with opened := update z.1.opened rid (some a) } blankΩ, z.2) := by
  simp only [pubHost, vault₀, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl

theorem streams_congr {ω ω' : Omega G} {P : G.Program} (h : ω.1 rid = ω'.1 rid) :
    (plug s ω).F.streams P rid = (plug s ω').F.streams P rid := by
  show pick (ω.1 rid) (s.F.known.getD (fun _ n _ => ω.1 n) P rid) = pick (ω'.1 rid) (s.F.known.getD (fun _ n _ => ω'.1 n) P rid)
  cases s.F.known <;> simp only [Option.getD, h]

theorem world_congr {ω ω' : Omega G} (h : ω.1 rid = ω'.1 rid) (h' : ω.2 rid = ω'.2 rid) :
    (plug s ω).world rid B = (plug s ω').world rid B := by
  have e : ((plug s ω).streams B.req.prog).2 rid = ((plug s ω').streams B.req.prog).2 rid := by
    show pick (ω.2 rid) (s.kside.getD (fun _ n _ => ω.2 n) _ rid) = pick (ω'.2 rid) (s.kside.getD (fun _ n _ => ω'.2 n) _ rid)
    cases s.kside <;> simp only [Option.getD, h']
  rw [Vault.world, Vault.world, streams_congr h, e]

theorem left_sides (hs : Inv X M s) (k) (ω : Omega G) :
    Left M (plug (plug { s with kside := some (s.kside.getD k) } blankΩ) ω) ↔ Left M (plug s ω) := by
  refine forall₃_congr fun rid B hB => and_congr Iff.rfl (and_congr (forall₄_congr fun y l x hl => ?_) Iff.rfl)
  obtain ⟨k₀, e⟩ := Option.isSome_iff_exists.1 ((hs.kept rid B hB).log y l hl).2.1
  have : (plug (plug { s with kside := some (s.kside.getD k) } blankΩ) ω).world rid B = (plug s ω).world rid B := by
    show (⟨_, pick _ ((some (s.kside.getD k)).getD _ _ rid)⟩ : G.World) = ⟨_, pick _ (s.kside.getD _ _ rid)⟩
    rw [e]; rfl
  rw [this]

/-- The streams under one name. -/
def atName (rid : G.Dg) : Lens (Omega G) (G.Stream × G.Side) where
  get ω := (ω.1 rid, ω.2 rid)
  set ω a := (update ω.1 rid a.1, update ω.2 rid a.2)
  get_set ω a := by simp
  set_get ω := by simp
  set_set ω a b := by simp

/-- Values at the places of the program, as a message. -/
def asMsg (e : G.Replies) : G.Msg
  | .prog p => e p
  | _ => 0

theorem oneOne_msg {A : Type} {K : A → Prop} {J : G.Place → Prop} {f : A → G.Replies} (h : OneOne K J f) :
    OneOne K (fun y : G.Spot => ∃ p, y = .prog p ∧ J p) fun a => asMsg (f a) :=
  ⟨fun a a' k k' e => h.inj a a' k k' fun p hp => e (.prog p) ⟨p, rfl, hp⟩, fun m => by
    obtain ⟨a, k, e⟩ := h.surj fun p => m (.prog p)
    exact ⟨a, k, by rintro _ ⟨p, rfl, hp⟩; exact e p hp⟩⟩

theorem actual_matched {P : G.Program} (N : G.Matching) {p : G.Place} (hp : P.Matched p) (W : G.World) (x : G.H → G.Priv)
    (v : G.Seen) (z : ℕ → G.K.Λ) : actual P W x v z (.prog p) = P.truth W.toHand x (P.replies v) p :=
  tau_prog (N := N) (w := fun _ => some (v, z)) hp

section Class
variable {P : G.Program} {N : G.Matching} {h : G.Hand} {x : G.H → G.Priv}
  {log : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)} {ρ : Option G.Rest}

/-- The stream has the pinned rest and makes the logged values true, loose places aside. -/
def Test (P : G.Program) (N : G.Matching) (h : G.Hand) (x : G.H → G.Priv)
    (log : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)) (ρ : Option G.Rest) (a : G.Stream) : Prop :=
  some (N.rest (pick a h.t)) = ρ ∧
    ∀ p b, log (.prog p) = some b → ¬ P.Loose p → P.truth (handWith h a) x (P.replies b.1) p = b.2.2

/-- Matched places that are neither loose nor logged. -/
def Free (P : G.Program) (log : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)) (y : G.Spot) : Prop :=
  ∃ p, y = .prog p ∧ P.Matched p ∧ ¬ P.Loose p ∧ log (.prog p) = none

/-- The pieces of these places. -/
def label (P : G.Program) (N : G.Matching) (h : G.Hand) (log : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y))
    (a : G.Stream) : G.Msg := cutTo (Free P log) (asMsg (N.piece (pick a h.t)))

theorem handWith_twice (h : G.Hand) (a b : G.Stream) : handWith (handWith h a) b = handWith h b := by
  simp only [handWith, pick_pick]

theorem alike {a b : G.Stream} (e : N.rest (pick a h.t) = N.rest (pick b h.t)) : N.Alike (handWith h a) (handWith h b) :=
  ⟨(known_pick ..).trans (known_pick ..).symm, e, rfl, rfl⟩

theorem label_iff {a b : G.Stream} : label P N h log a = label P N h log b ↔
    ∀ p, P.Matched p → ¬ P.Loose p → log (.prog p) = none → N.piece (pick a h.t) p = N.piece (pick b h.t) p := by
  refine ⟨fun e p h1 h2 h3 => ?_, fun e => funext fun y => ?_⟩
  · have := congrFun e (.prog p)
    rwa [label, label, cutTo, cutTo, if_pos ⟨p, rfl, h1, h2, h3⟩, if_pos ⟨p, rfl, h1, h2, h3⟩] at this
  · simp only [label, cutTo]
    split_ifs with k
    · obtain ⟨p, rfl, h1, h2, h3⟩ := k
      exact e p h1 h2 h3
    · rfl

theorem class_iff (hP : P.Good N X) (ns : ¬ P.Sealed) (hh : P.Values h) (hm : ∀ p b, log (.prog p) = some b → P.Matched p)
    {a b : G.Stream} (hb : Test P N h x log ρ b) :
    (N.rest (pick a h.t) = N.rest (pick b h.t) ∧
      ∀ p, P.Matched p → ¬ P.Loose p → N.piece (pick a h.t) p = N.piece (pick b h.t) p) ↔
      Test P N h x log ρ a ∧ label P N h log a = label P N h log b := by
  refine ⟨fun ⟨e, k⟩ => ⟨⟨e ▸ hb.1, fun p l hl np => ?_⟩, label_iff.2 fun p h1 h2 _ => k p h1 h2⟩, fun ⟨ha, k⟩ => ?_⟩
  · rw [← hb.2 p l hl np]
    exact apart_truth hP ns (h := handWith h a) hh (alike e) k x _ (hm p l hl) np
  · have e := Option.some.inj (ha.1.trans hb.1.symm)
    refine ⟨e, apart_piece hP ns (h := handWith h a) hh (alike e) rfl (x := x)
      (w := fun p => (log (.prog p)).map fun l => P.replies l.1) fun p h1 h2 => ?_⟩
    cases hl : log (.prog p) with
    | none => simp only [tauP, hl, Option.map_none]; exact label_iff.1 k p h1 h2 hl
    | some l => simp only [tauP, hl, Option.map_some]; rw [ha.2 p l hl h2, hb.2 p l hl h2]

theorem test_law (hP : P.Good N X) (hh : P.Values h) (hm : ∀ p b, log (.prog p) = some b → P.Matched p) {b : G.Stream}
    (hb : Test P N h x log ρ b) : (among (Test P N h x log ρ)).map (label P N h log) = (unif G.Msg).map (cutTo (Free P log)) := by
  have one := oneOne_msg (tauP_oneOne hP (h := handWith h b) hh x fun p => (log (.prog p)).map fun l => P.replies l.1)
  simp only [handWith_twice] at one
  rw [← one.law (Lens.whole _) ⟨b, hb⟩ (S := Free P log) (fun a ha => ?_) (fun y ⟨p, e, h1, _⟩ => ⟨p, e, h1⟩)
    fun a a' ha k e => ⟨?_, fun p l hl np => ?_⟩]
  · congr 1
    funext a y
    simp only [label, cutTo]
    split_ifs with k
    · obtain ⟨p, rfl, -, -, h3⟩ := k
      simp only [asMsg, tauP, h3, Option.map_none]
      rfl
    · rfl
  · show N.rest (pick a (pick b h.t)) = N.rest (pick b h.t)
    rw [pick_pick]; exact Option.some.inj (ha.1.trans hb.1.symm)
  · have k' : N.rest (pick a' (pick b h.t)) = N.rest (pick b h.t) := k
    rw [pick_pick] at k'
    exact (congrArg some k').trans hb.1
  · have := e (.prog p) ⟨p, rfl, hm p l hl⟩ (by rintro ⟨p', e', -, -, h3⟩; cases e'; rw [hl] at h3; cases h3)
    simp only [asMsg, tauP, hl, Option.map_some] at this
    exact this.trans (ha.2 p l hl np)
end Class

theorem left_test (hB : s.F.records rid = some B) (h : Kept X M s rid B) {k} (hk : s.F.known = some k) (x : G.Priv) {ω : Omega G}
    (hω : Left M (plug s ω)) :
    Test B.req.prog (M B.req.prog) (B.hand (k B.req.prog rid)) (B.privs x) (s.log rid) (s.pin rid) (ω.1 rid) := by
  obtain ⟨a, b, -⟩ := hω rid B hB
  rw [plug_streams hk] at a
  refine ⟨a, fun p l hl _ => ?_⟩
  rw [← b _ l x hl, actual_matched (M B.req.prog) (h.log _ l hl).2.2.1, Vault.world, plug_streams hk]
  rfl

theorem world_eq {k ks} (hk : s.F.known = some k) (hs : s.kside = some ks) (b : G.Stream) (ω : Omega G) :
    (plug s ω).world rid B = worldWith ⟨B.hand (pick b (k B.req.prog rid)), ks B.req.prog rid⟩ (ω.1 rid, ω.2 rid) := by
  have e : ((plug s ω).streams B.req.prog).2 rid = pick (ω.2 rid) (ks B.req.prog rid) := by
    show pick (ω.2 rid) (s.kside.getD (fun _ n _ => ω.2 n) _ rid) = _
    rw [hs]; rfl
  rw [Vault.world, plug_streams hk, e, ← pick_pick (ω.1 rid) b]
  rfl

theorem left_law (ok : G.Ok) (hX : X.Ok M) (hB : s.F.records rid = some B) (h : Kept X M s rid B) (ho : s.opened rid = none) {k}
    (hk : s.F.known = some k) (x : G.Priv) (ne : ∃ ω, Left M (plug s ω)) :
    (among fun ω => Left M (plug s ω)).map
        (fun ω => label B.req.prog (M B.req.prog) (B.hand (k B.req.prog rid)) (s.log rid) (ω.1 rid)) =
      (unif G.Msg).map (cutTo (Free B.req.prog (s.log rid))) := by
  obtain ⟨ω₁, h₁⟩ := id ne
  have pin (ω) (hω : Left M (plug s ω)) := (left_test hB h hk x hω).1
  let ks : G.Program → G.Dg → G.Sets → G.Side := s.kside.getD (Classical.arbitrary _)
  have hks (e : s.kside.isSome) : s.kside = some ks := by
    obtain ⟨k₀, e⟩ := Option.isSome_iff_exists.1 e
    simp only [ks, e, Option.getD_some]
  have one := tau_oneOne ok (h.good hX) (W := ⟨B.hand (pick (ω₁.1 rid) (k B.req.prog rid)), ks B.req.prog rid⟩) (h.values _)
    (w := fun y => (s.log rid y).map fun l => (l.1, l.2.1)) (fun y l e => by
      obtain ⟨l', a, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (h.log y l' a).2.2) (B.privs x)
  rw [← one.law (atName rid) ne (S := Free B.req.prog (s.log rid)) (fun ω hω => ?_) (by rintro _ ⟨p, rfl, h1, -⟩; exact h1)
    fun ω a hω K e rid' B' hB' => ?_]
  · congr 1
    funext ω y
    simp only [label, cutTo]
    split_ifs with c
    · obtain ⟨p, rfl, -, -, h3⟩ := c
      simp only [asMsg, tau, h3, Option.map_none, pieceOf]
      exact congrArg (fun t => (M B.req.prog).piece t p) (pick_pick ..).symm
    · rfl
  · show (M B.req.prog).rest (pick (ω.1 rid) (pick _ _)) = (M B.req.prog).rest (pick _ _)
    rw [pick_pick]; exact Option.some.inj ((pin ω hω).trans (pin ω₁ h₁).symm)
  · by_cases c : rid' = rid
    · subst c
      obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
      have g := (atName rid').get_set ω a
      refine ⟨?_, fun y l x' hl => ?_, fun a₀ e₀ => ?_⟩
      · have K' : (M B.req.prog).rest (pick a.1 (pick _ _)) = (M B.req.prog).rest (pick _ _) := K
        rw [pick_pick] at K'
        rw [plug_streams hk, show ((atName rid').set ω a).1 rid' = a.1 from congrArg Prod.fst g, K']
        exact pin ω₁ h₁
      · obtain ⟨j1, j2, j3⟩ := h.log y l hl
        have hl' : s.log rid' y = some l := hl
        have := e y (by cases y <;> first | exact j3.1 | trivial | exact j3.1.2.2.2.2 ⟨_, rfl⟩)
          (by rintro ⟨p, rfl, -, -, h3⟩; rw [hl'] at h3; cases h3)
        simp only [tau, hl', Option.map_some] at this
        rw [actual_priv (h.good hX).shape j3.1 (privs_eq ok (h.good hX).shape j1 x' x), world_eq hk (hks j2) (ω₁.1 rid'),
          ← (hω rid' B hB).2.1 y l x hl, world_eq hk (hks j2) (ω₁.1 rid')]
        exact (congrArg (fun b => actual _ (worldWith _ b) _ _ _ _) g).trans this
      · rw [show (plug s _).opened rid' = s.opened rid' from rfl, ho] at e₀
        cases e₀
    · have e1 : ((atName rid).set ω a).1 rid' = ω.1 rid' := update_of_ne c ..
      have e2 : ((atName rid).set ω a).2 rid' = ω.2 rid' := update_of_ne c ..
      rw [world_congr e1 e2, streams_congr e1]
      exact hω rid' B' hB'

theorem left_opened (hB : s.F.records rid = some B) (ho : s.opened rid = none) (a : G.Stream) (ω : Omega G) :
    Left M (plug (plug { s with opened := update s.opened rid (some a) } blankΩ) ω) ↔ Left M (plug s ω) ∧
      ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
        (M B.req.prog).piece (pick a ((plug s ω).F.streams B.req.prog rid)) p =
          (M B.req.prog).piece ((plug s ω).F.streams B.req.prog rid) p := by
  refine ⟨fun k => ⟨fun rid' B' hB' => ⟨(k rid' B' hB').1, (k rid' B' hB').2.1, fun b e => ?_⟩,
    (k rid B hB).2.2 a (show update s.opened rid (some a) rid = some a from update_self ..)⟩, fun ⟨k, c⟩ rid' B' hB' => ⟨(k rid' B' hB').1, (k rid' B' hB').2.1, fun b e => ?_⟩⟩
  · have e' : s.opened rid' = some b := e
    exact (k rid' B' hB').2.2 b ((update_of_ne (fun n => by rw [n, ho] at e'; cases e') ..).trans e')
  · have e' : update s.opened rid (some a) rid' = some b := e
    by_cases n : rid' = rid
    · subst n
      obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
      obtain rfl : a = b := Option.some.inj ((update_self rid' (some a) s.opened).symm.trans e')
      exact c
    · exact (k rid' B' hB').2.2 b ((update_of_ne n ..).symm.trans e')
end Opened
open Opened

theorem step_sides (ok : G.Ok) (hX : X.Ok M) (k) : Step X M (.inr (.sides k)) := by
  intro z hz hl hr
  refine Linked.static hl hr fun ω ω' _ _ _ => ⟨by simp only [host_sides], fun r h => ?_⟩
  simp only [host_sides, PMF.mem_support_pure_iff] at h
  subst h
  refine ⟨⟨⟨hz.tables.salt, hz.tables.store, hz.tables.made, hz.tables.went⟩, hz.empty, fun rid B hB => ?_⟩,
    funext fun ω => propext (left_sides hz k ω), rfl⟩
  have h := hz.kept rid B hB
  exact ⟨h.known, h.parse, h.values, h.pin, h.own, h.spoiled, fun y l e => ⟨(h.log y l e).1, rfl, (h.log y l e).2.2⟩, h.asked,
    h.opened, fun e ω ω' a b => h.late e ω ω' ((left_sides hz k ω).1 a) b⟩

theorem step_world (ok : G.Ok) (hX : X.Ok M) (rid test) : Step X M (.inr (.world rid test)) := by
  intro z hz hl hr
  by_cases fair : ∃ ω, Left M (plug z.1 ω) ∧ Fair M (plug z.1 ω) (.inr (.world rid test))
  swap
  · exact Linked.unfair hl fun ω a b => fair ⟨ω, a, b⟩
  obtain ⟨ω₁, h₁, B, hx, hB, sp, ho, ht⟩ := fair
  replace hB : z.1.F.records rid = some B := hB
  replace ho : z.1.opened rid = none := ho
  have h := hz.kept rid B hB
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.known
  have hm : ∀ p b, z.1.log rid (.prog p) = some b → B.req.prog.Matched p := fun p b e => (h.log _ b e).2.2.1
  have lt {ω} (hω : Left M (plug z.1 ω)) := left_test hB h hk hx.choose_spec.choose hω
  have cls {a b} := class_iff (h.good hX) (h.spoiled sp).1 (h.values (k B.req.prog rid)) hm (a := a) (b := b) (x := privs B hx)
    (ρ := z.1.pin rid)
  obtain rfl : test = Test B.req.prog (M B.req.prog) (B.hand (k B.req.prog rid)) (privs B hx) (z.1.log rid) (z.1.pin rid) :=
    funext fun a => propext (by rw [ht a, handAt, plug_streams hk, pick_pick]; rfl)
  refine Linked.draws hl hr
    (Draws.member hl ⟨_, lt h₁⟩ (fun ω => label B.req.prog (M B.req.prog) (B.hand (k B.req.prog rid)) (z.1.log rid) (ω.1 rid))
      (label B.req.prog (M B.req.prog) (B.hand (k B.req.prog rid)) (z.1.log rid))
      ((left_law ok hX hB h ho hk hx.choose_spec.choose hl).trans (test_law (h.good hX) (h.values _) hm (lt h₁)).symm)
      (cls := fun ω => worlds M true (plug z.1 ω) rid _) fun ω hω a => ?_)
    (Draws.const hr _) _ (fun ω _ _ => host_world true ω rid _ z) (fun ω _ => host_world false ω rid _ z) fun a ha r e => ?_
  · refine Iff.trans ?_ (cls (lt hω))
    simp only [worlds, if_true, handAt, plug_streams hk, pick_pick]
    refine ⟨fun c => c B hB, fun c B' hB' => ?_⟩
    obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
    exact c
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
    have ta := Pingo.Engine.Proof.on_passes ⟨_, lt h₁⟩ ha
    refine ⟨⟨⟨hz.tables.salt, hz.tables.store, hz.tables.made, hz.tables.went⟩, fun rid' e' => ?_, fun rid' B' hB' => ?_⟩,
      funext fun ω => propext ?_, rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hz.empty rid' e'
      have hB₀ : z.1.F.records rid = some B := hB
      have e₀ : z.1.F.records rid' = none := e'
      exact ⟨a1, a2, a3, (update_of_ne (fun n => by rw [n, hB₀] at e₀; cases e₀) ..).trans a4⟩
    · have h' := hz.kept rid' B' hB'
      refine ⟨h'.known, h'.parse, h'.values, h'.pin, h'.own, h'.spoiled, h'.log, h'.asked, fun c => ?_,
        fun c ω ω' a b => h'.late c ω ω' ((left_opened hB ho _ ω).1 a).1 b⟩
      by_cases n : rid' = rid
      · subst n
        obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
        exact sp
      · exact h'.opened ((congrArg Option.isSome (update_of_ne n ..)).symm.trans c)
    · rw [left_opened hB ho, plug_streams hk, pick_pick]
      refine and_congr_right fun hω => ⟨fun c => ?_, fun c => ((cls (lt hω)).2 ⟨ta, c.symm⟩).2⟩
      exact ((cls (lt hω)).1 ⟨Option.some.inj (ta.1.trans (lt hω).1.symm), c⟩).2.symm

end SeedEngine.Proof.Game.Swap
