import Refine.Seed.Proof.BatchTop.Machine.Middle
import Refine.Seed.Proof.BatchTop.Machine.LateTools

/-! # The steps up to the statement, on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

theorem partUp_one (known : List (Part F (τ G))) (a : ℕ) : partUp known a [0] = some (failing G) := by
  unfold partUp parsed
  rw [if_neg (by simp)]
  dsimp only
  rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp; omega)]
  rfl

namespace Setting
open Late
variable {S : Setting G} (f : S.Fine) (calm : S.Calm)
include f calm

omit calm in
theorem own_key {n : Member F (τ G)} (h1 : n.batch = S.m.batch) (h2 : n.out = S.m.out) :
    seedOf S.qA (env S.H st S.π) (S.dn n) = (seedOf S.q S.e n :) ∧
    (keyPair S.qA (tables S.H st) (nameOf S.qA (S.dn n)) S.j (seedOf S.q S.e n :)).1 =
      ofBlock (keyPair S.q S.tb (nameOf S.q n) S.j (seedOf S.q S.e n)).1 := by
  obtain ⟨ρ, e⟩ := S.H_eq
  have en : nameOf S.q n = (S.m.batch, S.m.out) := by rw [q_nameOf, h1, h2]
  refine ⟨(seed_is e _).trans (by rw [seedOf, en]; rfl), ?_⟩
  rw [en]
  exact key_is e f.ok _ _ _

omit calm in
theorem join_rel (hl : S.m.last = none) :
    S.Rel (_root_.Seed.Phase.join S.qA (tables S.H st) (env S.H st S.π) S.d) (_root_.Seed.Phase.join S.q S.tb S.e S.m) := by
  obtain ⟨k1, k2⟩ := own_key f (n := S.m) rfl rfl
  rw [dn_self f] at k1 k2
  unfold _root_.Seed.Phase.join
  rw [activeD, actB S.m rfl, meA, k1, k2]
  by_cases c : S.m.batch.val ≤ st.f.val ∧ #S.m.out ≤ st.f.val ∧ S.j ∈ S.A
  · refine (if_pos c).symm ▸ (if_pos c).symm ▸ ?_
    refine rel_posted (by simp) ?_ rfl rfl ?_ (by simp [context]) rfl rfl
    · refine Eq.symm ((dn_d f ?_ ?_ ?_).trans ?_) <;> rfl
    · exact (congrArg (nameOf S.qA) (dn_self f)).symm.trans (name_down f rfl rfl)
  · exact (if_neg c).symm ▸ (if_neg c).symm ▸ rfl

variable {n : Member F (τ G)} (hn : S.Noting n)
include hn

omit calm in
theorem joinsIn_dn (hl : S.m.last = some .join) : joinsIn S.qA (S.dn n) S.XA = joinsDown (joinsIn S.q n S.X) := by
  funext l
  unfold joinsDown joinsIn
  rw [actA n hn.out, actB n hn.out]
  by_cases a : l ∈ S.A
  swap
  · rw [if_neg a, if_neg a]; rfl
  rw [if_pos a, if_pos a]
  rcases bodies f (by simp [hl]) (reads_it hl) l with ⟨e1, e2⟩ | ⟨x, a, c, a', c', hx, e1, e2⟩ <;> rw [e1, e2]
  · rfl
  unfold bodyA bodyOf
  dsimp only
  by_cases v : x.body.length = 1568 ∧ (reading S.y.2.2.1 S.T [] S.m).S.kemValid x.body
  · rw [if_pos v]
    exact congrArg some (SessionTop.Proof.Machine.ofBlock_toBlock (P_bytes f.bytes hx).1 v.1).symm
  · rw [if_neg v]; rfl

omit calm hn in
theorem deal_got (hl : S.m.last = some .deal) (l : F) (x : Log.Message) :
    (∃ D u, bodyOf S.H st S.π S.d .deal l x = (.deal D, u, none) ∧ Canon S.h S.A l D ∧
      u = x.part.elim (if D.1 S.j = S.H.S.part [] then some ([0], fun _ => none) else none)
        (partOf st (#S.A) fun κ => S.j ∈ shownAt st S.A l κ) ∧
      gotUp S.h S.T S.g.known S.m S.j .deal l x = (.deal D, partUp S.g.known (#S.A) (partBytes (#S.A) u), none)) ∨
    ∃ u, bodyOf S.H st S.π S.d .deal l x = (.malformed .deal x.id, u, none) ∧
      gotUp S.h S.T S.g.known S.m S.j .deal l x = (.malformed .deal (short x.id), u.map fun _ => failing G, none) := by
  have hn : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by simp [hl]
  obtain ⟨ρ, e⟩ := S.H_eq
  have me : ((S.π.me : ℕ) : F) = S.j := ZMod.natCast_zmod_val S.j
  have up : ∀ {v u}, bodyOf S.H st S.π S.d .deal l x = (v, u, none) → gotUp S.h S.T S.g.known S.m S.j .deal l x =
      match bodyUp S.h x.id l v with
      | .deal _ => (bodyUp S.h x.id l v, partUp S.g.known (#S.A) (partBytes (#S.A) u), none)
      | _ => gotUp S.h S.T S.g.known S.m S.j .deal l x := fun {v u} e1 => by
    split
    · rename_i e2
      unfold gotUp
      dsimp only
      rw [if_neg (by simp [hl]), ← bodyOf_known hn, e1, e2]
    · rfl
  obtain ho | ⟨v, ho⟩ := Option.eq_none_or_eq_some
    (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none)
  · have e1 : bodyOf S.H st S.π S.d .deal l x = (.malformed .deal x.id,
        if x.parts.length = st.n.val ∧ x.part = none then none else some ([], fun _ => none), none) := by
      simp only [bodyOf, ho]
    refine .inr ⟨_, e1, ?_⟩
    unfold gotUp
    dsimp only
    rw [if_neg (by simp [hl]), ← bodyOf_known hn, e1]
    rfl
  · have e1 : bodyOf S.H st S.π S.d .deal l x = (.deal (Batch.digestsOf S.H st x.parts, fun κ y c =>
        if y ∈ shownAt st S.A l κ then
          v.getD (36 * ((if κ then st.f.val + 1 else 0) + (shownAt st S.A l κ).idxOf y) + c.val) 0 else 0),
        x.part.elim (if Batch.digestsOf S.H st x.parts S.j = S.H.S.part [] then some ([0], fun _ => none) else none)
          (partOf st (#S.A) fun κ => S.j ∈ shownAt st S.A l κ), none) := by
      simp only [bodyOf, ho, me]
      rfl
    refine .inl ⟨_, _, e1, ⟨fun r hr => ?_, fun κ z hz => funext fun c => if_neg hz⟩, rfl, up e1⟩
    exact (if_neg hr).trans (part_nil e)

theorem lacking_iff {s} (hl : S.m.last = some s) (hs : s.early) :
    _root_.Seed.Phase.Lacking S.qA (env S.H st S.π) (S.dn n) S.XA s ↔ _root_.Seed.Phase.Lacking S.q S.e n S.X s := by
  unfold _root_.Seed.Phase.Lacking
  rw [actA n hn.out, actB n hn.out, meA]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  have hr : S.m.last ≠ some .reveal := by rw [hl]; rintro ⟨⟩; cases hs
  by_cases hj : s = .join
  · subst hj
    rcases bodies f hr (reads_it hl) l with ⟨e1, e2⟩ | ⟨x, a, c, a', c', hx, e1, e2⟩ <;> rw [e1, e2]
    unfold bodyA bodyOf
    dsimp only
    by_cases v : x.body.length = 1568 ∧ (reading S.y.2.2.1 S.T [] S.m).S.kemValid x.body
    · rw [if_pos v]; rfl
    · rw [if_neg v]
      exact iff_of_false (fun a => by simp at a) fun a => by simp [bodyUp] at a
  have h2 : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := ⟨by rw [hl]; simpa using hj, hr⟩
  rw [view_same f h2 (reads_it hl), view_up f hr]
  rcases hx : S.P s l with _ | x
  · rfl
  rw [Option.map_some, Option.map_some]
  cases s <;> first | exact absurd hs (by decide) | exact absurd rfl hj | skip
  · obtain ⟨ρ, e⟩ := H_known h2
    rcases deal_got f hl l x with ⟨D, u, e1, -, -, e2⟩ | ⟨u, e1, e2⟩ <;> rw [e1, e2]
    · exact not_congr (Eq.congr_left (part_early e (.inr hl) _))
    · exact and_congr Iff.rfl Option.map_eq_none_iff.symm
  · unfold gotUp
    dsimp only
    rw [if_neg (by simp [hl])]
    rfl
  · by_cases hp : x.parts.length = st.n.val
    · have e1 : (bodyOf S.H st S.π S.d .spread l x).1 = .spread _ := Batch.Proof.spread_fst hp
      have e2 := gotUp_bodyA (T := S.T) (y := S.y) (j := S.j) S.Nm S.g.known S.m .spread l x
      rw [← reading_body S.Nm S.g.known rfl (.inr rfl), ← bodyOf_known h2, e1] at e2
      have k := fun u a z u' a' z' => came_iff f calm hn hl hx (u := u) (a := a) (z := z) (u' := u') (a' := a') (z' := z')
      generalize bodyOf S.H st S.π S.d .spread l x = v at e1 k ⊢
      generalize gotUp S.h S.T S.g.known S.m S.j .spread l x = w at e2 k ⊢
      obtain ⟨v1, a, z⟩ := v
      obtain ⟨w1, a', z'⟩ := w
      dsimp only at e1 e2
      subst e1 e2
      exact not_congr (k _ _ _ _ _ _ rfl rfl).1
    · have e1 : bodyOf S.H st S.π S.d .spread l x = (.malformed .spread x.id,
          if x.parts.length = st.n.val ∧ x.part = none then none else some ([], fun _ => none), none) := if_pos hp
      have e2 := (bodyOf_known h2 .spread l x).symm.trans e1
      simp only [gotUp, if_neg (show ¬ S.m.last ≠ some .spread by simp [hl]), e1, e2]
      exact and_congr (by simp) Option.map_eq_none_iff.symm

/-- The round deals as the game does; out says that the game's round is this step, so its parts are the fresh ones. -/
theorem deal_rel (hl : S.m.last = some .join) (hb : Log.entriesFrom S.b 0 ≠ none)
    (out : S.out = _root_.Seed.Phase.deal S.q S.tb S.e n S.X) :
    S.Rel (_root_.Seed.Phase.deal S.qA (tables S.H st) (env S.H st S.π) (S.dn n) S.XA) (_root_.Seed.Phase.deal S.q S.tb S.e n S.X) := by
  obtain ⟨k1, k2⟩ := own_key f hn.batch hn.out
  have eJ := joinsIn_dn f hn hl
  have eL : (host S.y).listed S.m S.i = joinsIn S.q n S.X := by
    unfold Host.listed
    rw [if_pos hl]
    funext l
    unfold joinsIn
    rw [actB n hn.out, actB S.m rfl]
  have hA := many f (by simp [hl])
  have hj := mine_in f (by simp [hl])
  unfold _root_.Seed.Phase.deal at out ⊢
  rw [meA, k1, k2]
  by_cases c1 : ∃ l ∈ active S.q n, joinsIn S.q n S.X l = none
  · rw [if_pos c1, if_pos (by
      rw [eJ, actA n hn.out, ← actB n hn.out]
      exact c1.imp fun l a => ⟨a.1, by rw [joinsDown, a.2]; rfl⟩)]
    exact void_rel f calm hn hl
  have c1' : ¬ ∃ l ∈ active S.qA (S.dn n), joinsIn S.qA (S.dn n) S.XA l = none := by
    rw [eJ, actA n hn.out, ← actB n hn.out]
    exact fun a => c1 (a.imp fun l a => ⟨a.1, Option.map_eq_none_iff.1 a.2⟩)
  have hJ : Joined S.H S.A (joinsDown (joinsIn S.q n S.X)) := by
    have := Batch.Proof.joined_of (H := S.H) (π := S.π) (c := S.c) (t := S.t) (m := S.dn n) (m₀ := S.d) (b := S.b)
      (K := S.KA) (k := context S.qA S.d .join) (q := S.qA) (Batch.Proof.active_planOf ..) c1'
    rw [show activeOf st (S.dn n) = S.A from congrArg (committee st \ ·) hn.out] at this
    exact eJ ▸ this
  rw [if_neg c1] at out
  rw [if_neg c1, if_neg c1', eJ]
  generalize joinsIn S.q n S.X = L at out eL hJ ⊢
  by_cases c2 : L S.e.me ≠ some (keyPair S.q S.tb (nameOf S.q n) S.e.me (seedOf S.q S.e n)).1
  · rw [if_pos c2, if_pos fun a => c2 (by
      obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 a
      exact e1.trans (congrArg some (SessionTop.Proof.Machine.ofBlock_inj e2)))]
    exact rel_paused (by simp [hn.last, hl]) hn.batch hn.out
  rw [if_neg c2] at out
  have c3 : ¬ joinsDown L S.j ≠ some (ofBlock (keyPair S.q S.tb (nameOf S.q n) S.j (seedOf S.q S.e n)).1) :=
    not_not.2 (congrArg (Option.map ofBlock) (not_not.1 c2))
  rw [if_neg c2, if_neg c3]
  obtain ⟨ρ, e⟩ := S.H_eq
  rw [eL] at e
  have tb : S.tb = tB S.y S.m L := congrArg _ eL
  have fA : frameOf S.qA { S.dn n with joins := some (joinsDown L) } = frA S.Nm S.m L := by
    show _root_.Seed.Phase.Frame.mk (nameOf S.qA (S.dn n)) (active S.qA (S.dn n)) (joinsDown L) = _
    rw [name_down f hn.batch hn.out, actA n hn.out]
  have fB : frameOf S.q { n with joins := some L } = frB S.m L :=
    congrArg₂ (_root_.Seed.Phase.Frame.mk · · L) (by rw [q_nameOf]; exact Prod.ext hn.batch hn.out) (actB n hn.out)
  obtain ⟨s, sB⟩ : ∃ s : Key, seedOf S.q S.e { n with joins := some L } = s := ⟨_, rfl⟩
  have sA : seedOf S.qA (env S.H st S.π) { S.dn n with joins := some (joinsDown L) } = s := k1.trans sB
  dsimp only at out ⊢
  rw [fB, tb, sB] at out
  rw [fA, fB, tb, sA, sB]
  have fr : fresh S.T S.Nm S.vk S.j S.b S.y S.g = (parties st).filterMap (parts S.q (tB S.y S.m L) (frB S.m L) S.j s) := by
    unfold fresh
    dsimp only
    rw [if_neg (by simp [hl]), outcome_eq f.live, if_neg fun a => hb a.2, out]
    rfl
  have hk : ∀ l, ∀ p ∈ parts S.q (tB S.y S.m L) (frB S.m L) S.j s l,
      (fresh S.T S.Nm S.vk S.j S.b S.y S.g ++ S.g.known).find? (cutPart (#S.A) · = cutPart (#S.A) p) = some p := by
    intro l p hp
    have ml : l ∈ parties st := by
      by_contra a
      unfold parts at hp
      rw [if_neg fun b => a (List.mem_toFinset.1 (show l ∈ committee st by simp at b; exact b.2.1))] at hp
      cases hp
    have mem : p ∈ fresh S.T S.Nm S.vk S.j S.b S.y S.g := fr ▸ List.mem_filterMap.2 ⟨l, ml, hp⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x => decide (cutPart (#S.A) x = cutPart (#S.A) p))).2
      ⟨p, mem, decide_eq_true rfl⟩)
    rw [List.find?_append, hu, calm.twins u (List.mem_of_find?_eq_some hu) p mem (by simpa using List.find?_some hu)]
    rfl
  have ed := dealing_down (w := if S.d.went then keysWidth (S.d.squares.getD 0) else width st) e f.ok hA hJ hj (.inl hl) s hk
  have ao : activeOf st (S.dn n) = S.A := congrArg (committee st \ ·) hn.out
  refine rel_posted (by simp) ?_ hn.batch hn.out ?_ (by simp [context]) ?_ ?_
  · refine Eq.symm ((dn_with (n := n) ?_ ?_ ?_).trans ?_) <;> rfl
  · show (_root_.Seed.Phase.Frame.run S.qA (frameOf S.qA { S.dn n with joins := some (joinsDown L) })).1 =
      _root_.Seed.Phase.Frame.run S.q (frameOf S.q { n with joins := some L })
    rw [fA, fB]
    exact congrArg (·.1) (run_down e f.ok hA hJ)
  · exact congrArg (fun d => packF (responses (activeOf st (S.dn n)) S.π.me d).flatten) ed
  · show (parties st).map (fun l => partBytes (#(activeOf st (S.dn n))) (parts S.qA (tables S.H st) (frA S.Nm S.m L) S.j s l)) =
      (parties st).map fun l => partBytes (st := st) (#(activeOf st (S.dn n)))
        ((parts S.q (tB S.y S.m L) (frB S.m L) S.j s l).map fun p => (ctBytes p.1, p.2))
    rw [ao]
    exact List.map_congr_left fun l _ =>
      (congrArg (partBytes _) (parts_down e f.ok hA hJ hj s l)).trans (partBytes_down _ _)

omit calm in
theorem frames {L} (hL : S.m.joins = some L) : frameOf S.qA (S.dn n) = frA S.Nm S.m L ∧ frameOf S.q n = frB S.m L := by
  have j1 : (S.dn n).joins.getD (fun _ => none) = joinsDown L := by
    show (n.joins.map joinsDown).getD _ = _; rw [hn.joins, hL]; rfl
  have j2 : n.joins.getD (fun _ => none) = L := by rw [hn.joins, hL]; rfl
  unfold frameOf
  rw [name_down f hn.batch hn.out, actA n hn.out, actB n hn.out, j1, j2, q_nameOf, hn.batch, hn.out]
  exact ⟨rfl, rfl⟩

/-- A dealer's post, and the member's points but for the places that the code does not send. -/
theorem receive_down (hl : S.m.last = some .deal) {L} (hL : S.m.joins = some L) (i : F) :
    _root_.Seed.Phase.receive S.qA (tables S.H st) (env S.H st S.π) (S.dn n) S.XA i =
      (_root_.Seed.Phase.receive S.q S.tb S.e n S.X i).map (fun r => (r.1, r.2.1.map (cutShares (#S.A)), r.2.2)) ∧
    ∀ r ∈ _root_.Seed.Phase.receive S.q S.tb S.e n S.X i, i ∈ S.A ∧ Canon S.h S.A i r.1 := by
  have h2 : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by simp [hl]
  obtain ⟨ρ, e⟩ := H_known h2
  have eL : (host S.y).listed S.m S.i = L := by
    unfold Host.listed
    rw [if_neg h2.1, if_neg h2.2]
    show S.m.joins.getD _ = L
    rw [hL]; rfl
  rw [eL] at e
  have tb : S.tb = tB S.y S.m L := congrArg _ eL
  have hA := many f (by simp [hl])
  have hj := mine_in f (by simp [hl])
  have hJ := joined f L hL
  obtain ⟨fA, fB⟩ := frames f hn hL
  unfold _root_.Seed.Phase.receive
  rw [actA n hn.out, actB n hn.out, meA, (own_key f hn.batch hn.out).1, fA, fB, tb, view_same f h2 (reads_it hl),
    view_up f h2.2, e_me]
  generalize seedOf S.q S.e n = s
  by_cases a : i ∈ S.A
  swap
  · rw [if_pos a, if_pos a]; exact ⟨rfl, nofun⟩
  rw [if_neg (not_not.2 a), if_neg (not_not.2 a)]
  rcases hx : S.P .deal i with _ | x
  · exact ⟨rfl, nofun⟩
  rw [Option.map_some, Option.map_some]
  rcases deal_got f hl i x with ⟨D, u, e1, cn, eu, e2⟩ | ⟨u, e1, e2⟩ <;> rw [e1, e2]
  swap
  · exact ⟨rfl, nofun⟩
  dsimp only
  by_cases c1 : i = S.j
  · rw [if_pos c1, if_pos c1]
    refine ⟨congrArg (fun v => some (D, some v, true)) (funext fun κ => congrArg (·.1) (sharing_down e f.ok hA hJ a s κ i)), ?_⟩
    rintro _ ⟨⟩; exact ⟨a, cn⟩
  rw [if_neg c1, if_neg c1]
  have pe : S.qA.part u = S.q.part (partUp S.g.known (#S.A) (partBytes (#S.A) u)) := part_early e (.inr hl) _
  rw [pe]
  by_cases c2 : S.q.part (partUp S.g.known (#S.A) (partBytes (#S.A) u)) = D.1 S.j
  swap
  · rw [if_neg c2, if_neg c2]
    exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨a, cn⟩⟩
  rw [if_pos c2, if_pos c2]
  refine ⟨congrArg (fun v => some (D, v, true)) ?_, by rintro _ ⟨⟩; exact ⟨a, cn⟩⟩
  rcases hp : x.part with _ | p <;> rw [hp] at eu
  · by_cases c3 : D.1 S.j = S.H.S.part []
    · rw [show u = some ([0], fun _ => none) from eu.trans (if_pos c3), c3, part_nil e,
        show partBytes (st := st) (#S.A) (some ([0], fun _ => none)) = [0] by simp [partBytes], partUp_one] at c2
      have mk := calm.marks
      simp only [marks, List.nodup_cons, List.mem_cons, not_or] at mk
      exact absurd c2.symm mk.1.1
    · rw [show u = none from eu.trans (if_neg c3)]; rfl
  · rw [eu]
    exact checked_read e f.ok hA hJ a D (mem_erase.2 ⟨fun b => c1 b.symm, hj⟩) s S.g.known ((P_bytes f.bytes hx).2 p hp)

theorem state_rel (hl : S.m.last = some .deal) :
    S.Rel (_root_.Seed.Phase.state S.qA (tables S.H st) (env S.H st S.π) (S.dn n) S.XA) (_root_.Seed.Phase.state S.q S.tb S.e n S.X) := by
  have cr := core f
  obtain ⟨L, hL⟩ : ∃ L, S.m.joins = some L := Option.isSome_iff_exists.1 (by
    have := cr.framed (.inl ((cr.posted (by show S.m.last ≠ _; simp [hl])).trans hl))
    exact Option.isSome_map.symm.trans this)
  obtain ⟨ρ, e⟩ := S.H_eq
  have hA := many f (by simp [hl])
  have run := run_dn f hn.batch hn.out (hn.joins ▸ joined f)
  have er : runOf S.qA (S.dn n) = (runOf S.q n, S.A) := Prod.ext run.1 (run.2 (by rw [hn.joins, hL]; rfl))
  have rd := receive_down f calm hn hl hL
  unfold _root_.Seed.Phase.state
  simp only [fun i => (rd i).1]
  generalize _root_.Seed.Phase.receive S.q S.tb S.e n S.X = R at rd ⊢
  have e1 : (fun i => ((R i).map fun r => (r.1, r.2.1.map (cutShares (#S.A)), r.2.2)).map (·.1)) = fun i => (R i).map (·.1) :=
    funext fun i => by rcases R i with _ | r <;> rfl
  have e2 : (fun i => ((R i).map fun r => (r.1, r.2.1.map (cutShares (#S.A)), r.2.2)).bind (·.2.1)) =
      fun i => ((R i).bind (·.2.1)).map (cutShares (#(committee st \ n.out))) :=
    funext fun i => by rw [hn.out]; rcases R i with _ | r <;> rfl
  have e3 : (fun i => ((R i).map fun r => (r.1, r.2.1.map (cutShares (#S.A)), r.2.2)).bind fun r =>
      if r.2.2 then some (r.2.1.isSome, S.qA.id (runOf S.qA (S.dn n)) i r.1) else none) =
      fun i => (R i).bind fun r => if r.2.2 then some (r.2.1.isSome, S.q.id (runOf S.q n) i r.1) else none :=
    funext fun i => by
      rcases hr : R i with _ | r
      · rfl
      obtain ⟨a, cn⟩ := (rd i).2 r hr
      simp only [Option.map_some, Option.bind_some, Option.isSome_map, er]
      rw [show S.qA.id (runOf S.q n, S.A) i r.1 = S.q.id (runOf S.q n) i r.1 from id_is e f.ok hA a _ cn]
  rw [e1, e2, e3]
  refine rel_posted (by simp) ?_ hn.batch hn.out run.1 (by simp [context]) rfl rfl
  refine Eq.symm ((dn_with (n := n) ?_ ?_ ?_).trans ?_) <;> rfl
end Setting

end Refine.Seed.BatchTop.Proof.Machine
