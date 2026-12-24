import Refine.Seed.Proof.BatchTop.Machine.StepsTools

/-! # The steps from the slices to the digits, on both sides -/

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

section Generic
variable {τ : _root_.Seed.Phase.Types}
def resultOf : Body F τ → Option (_root_.Seed.Phase.Slice F τ) | .gather (some (_, y)) => y | _ => none
theorem decoded_eq (q : Plan F τ) (m : Member F τ) (x : Step → F → Option (Got F τ)) : _root_.Seed.Phase.decoded q m x =
    (q.decCol none fun j => if j ∈ active q m then ((x .gather j).map (·.1)).bind resultOf else none).map
      fun W s => if (q.square s).isSome then _root_.Seed.Phase.listOf W s else 0 := by
  unfold _root_.Seed.Phase.decoded
  congr 2
  funext j
  split
  · rcases x .gather j with _ | ⟨b, u⟩
    · rfl
    · cases b <;> first | rfl | (rename_i g; rcases g with _ | ⟨_, _⟩ <;> rfl)
  · rfl
theorem follow_some {q : Plan F τ} {e m x a y} (h1 : m.values = some a) (h2 : (m.squares <|> _root_.Seed.Phase.decoded q m x) = some y)
    (c : ¬ q.T ≤ _root_.Seed.Phase.votes q m x none) : _root_.Seed.Phase.follow q e m x =
      if q.T ≤ _root_.Seed.Phase.votes q m x (some (q.go (countedOf q m) y)) then
        _root_.Seed.Phase.post q { m with squares := some y, went := true } .digits (.digits fun l => a (q.digit l))
      else _root_.Seed.Phase.pause { m with squares := some y } := by
  unfold _root_.Seed.Phase.follow
  rw [if_neg c]
  split
  · rename_i e1 e2
    obtain rfl := Option.some.inj (e1.symm.trans h1)
    obtain rfl := Option.some.inj (e2.symm.trans h2)
    rfl
  · rename_i n; exact (n _ _ h1 h2).elim
theorem follow_none {q : Plan F τ} {e m x} (h : m.values = none ∨ (m.squares <|> _root_.Seed.Phase.decoded q m x) = none)
    (c : ¬ q.T ≤ _root_.Seed.Phase.votes q m x none) : _root_.Seed.Phase.follow q e m x = _root_.Seed.Phase.pause m := by
  unfold _root_.Seed.Phase.follow
  rw [if_neg c]
  split
  · rename_i e1 e2
    rcases h with h | h
    · cases e1.symm.trans h
    · cases e2.symm.trans h
  · rfl
end Generic

variable {st : setup.Setup} {G : Given st}

theorem up_decide {h : In (frame G).toCore Dig → Dig} {d l} {u : Body F (types st)} {g} :
    bodyUp h d l u = .decide g ↔ u = .decide g := by
  cases u <;> simp [bodyUp]
theorem up_state {h : In (frame G).toCore Dig → Dig} {d l} {u : Body F (types st)} {g} :
    bodyUp h d l u = .state g ↔ u = .state g := by
  cases u <;> simp [bodyUp]
theorem up_result {h : In (frame G).toCore Dig → Dig} {d l} (u : Body F (types st)) :
    resultOf (bodyUp h d l u) = resultOf u := by
  cases u <;> first | rfl | (rename_i g; rcases g with _ | ⟨_, _⟩ <;> rfl)

namespace Setting
variable {S : Setting G} (f : S.Fine)
include f

theorem votes_eq {s} (hl : S.m.last = some s) (hr : s ≠ .reveal) {u : Member F (τ G)} (ho : u.out = S.m.out) (g) :
    _root_.Seed.Phase.votes S.qA (S.dn u) S.XA g = _root_.Seed.Phase.votes S.q u S.X g := by
  have r : S.m.last ≠ some .reveal := by rw [hl]; simpa using hr
  unfold _root_.Seed.Phase.votes
  rw [active_dn f ho, active_up ho]
  refine congrArg card (filter_congr fun l _ => ?_)
  rw [exists_fst, exists_fst, view_down f r (reads_last hl).2.1, X_fst f r]
  rcases S.P .decide l with _ | x
  · simp
  · simp only [Option.map_some, Option.some.injEq, up_decide]
theorem decoded_same {s} (hl : S.m.last = some s) (hr : s ≠ .reveal) {u : Member F (τ G)} (ho : u.out = S.m.out) :
    _root_.Seed.Phase.decoded S.qA (S.dn u) S.XA = _root_.Seed.Phase.decoded S.q u S.X := by
  have r : S.m.last ≠ some .reveal := by rw [hl]; simpa using hr
  rw [decoded_eq, decoded_eq, active_dn f ho, active_up ho]
  have : (fun l => if l ∈ S.A then ((S.XA .gather l).map (·.1)).bind resultOf else none) =
      fun l => if l ∈ S.A then ((S.X .gather l).map (·.1)).bind resultOf else none := by
    funext l
    rw [view_down f r (reads_last hl).2.2, X_fst f r]
    rcases S.P .gather l with _ | x
    · rfl
    · simp only [Option.map_some, Option.bind_some, up_result]
  rw [this]
  rfl
omit f in
theorem decoded_off {u : Member F (τ G)} {z} (h : _root_.Seed.Phase.decoded S.q u S.X = some z) : ∀ s, square st s = none → z s = 0 := by
  rw [decoded_eq] at h
  obtain ⟨W, -, rfl⟩ := Option.map_eq_some_iff.1 h
  intro s hs
  exact if_neg (by rw [q_square, hs]; simp)

variable (calm : S.Calm) {n : Member F (τ G)} (hn : S.Noting n)
include calm hn
theorem void_rel {s} (hl : S.m.last = some s) : S.Rel (_root_.Seed.Phase.void S.qA (S.dn n)) (_root_.Seed.Phase.void S.q n) := by
  obtain ⟨a, b, rfl⟩ := hn.shape
  refine rel_post f rfl rfl ?_ rfl rfl
  show nameOf S.qA _ = S.Nm _
  exact name_down f rfl rfl
theorem follow_rel {s} (hl : S.m.last = some s) (hs : s.noted) :
    S.Rel (_root_.Seed.Phase.follow S.qA (env S.H st S.π) (S.dn n) S.XA) (_root_.Seed.Phase.follow S.q S.e n S.X) := by
  obtain ⟨a, b, rfl⟩ := hn.shape
  have hr : s ≠ .reveal := by rintro rfl; cases hs
  have l0 : S.m.last ≠ none := by rw [hl]; nofun
  have l1 : S.m.last ≠ some .reveal := by rw [hl]; simpa using hr
  have l2 : S.m.last ≠ some .gatherKeys := by rw [hl]; rintro ⟨⟩; cases hs
  generalize hu : ({ S.m with seen := a, twice := b } : Member F (τ G)) = u
  have k : S.Keeps u := hu ▸ ⟨rfl, rfl, rfl, rfl⟩
  have ul : u.last ≠ none := hu ▸ l0
  have uz : ∀ z ∈ u.squares, ∀ s, square st s = none → z s = 0 := hu ▸ f.good.squares
  have v0 := votes_eq f hl hr k.out none
  by_cases c : S.q.T ≤ _root_.Seed.Phase.votes S.q u S.X none
  · unfold _root_.Seed.Phase.follow
    rw [if_pos c, if_pos (show S.qA.T ≤ _ from v0 ▸ c)]
    refine rel_post f k.batch k.out (context_keeps f l0 l1 k uz _) ?_ rfl
    obtain ⟨ρ, e⟩ := S.H_eq
    show Session.keyBytes ((env S.H st S.π).seed _) = Session.keyBytes (S.e.seed (nameOf S.q u))
    rw [seed_is e, e_seed, q_nameOf, k.batch, k.out]
  have c' : ¬ S.qA.T ≤ _root_.Seed.Phase.votes S.qA (S.dn u) S.XA none := v0 ▸ c
  have eq : ((S.dn u).squares <|> _root_.Seed.Phase.decoded S.qA (S.dn u) S.XA) = (u.squares <|> _root_.Seed.Phase.decoded S.q u S.X) := by
    rw [decoded_same f hl hr k.out]; rfl
  rcases e1 : u.values with _ | v
  · rw [follow_none (.inl e1) c, follow_none (m := S.dn u) (.inl e1) c']
    exact rel_pause ul k.batch k.out
  rcases e2 : (u.squares <|> _root_.Seed.Phase.decoded S.q u S.X) with _ | z
  · rw [follow_none (.inr e2) c, follow_none (.inr (eq.trans e2)) c']
    exact rel_pause ul k.batch k.out
  have hz : ∀ s, square st s = none → z s = 0 := by
    rcases e3 : u.squares with _ | z'
    · rw [e3] at e2; exact decoded_off e2
    · rw [e3] at e2; obtain rfl := Option.some.inj e2; exact uz _ e3
  rw [follow_some e1 e2 c, follow_some (m := S.dn u) e1 (eq.trans e2) c', counted_keeps f l0 l1 k, go_keeps f _ hz,
    votes_eq f hl hr k.out]
  by_cases d : S.q.T ≤ _root_.Seed.Phase.votes S.q u S.X (some (S.q.go (countedOf S.q u) z))
  · rw [if_pos d, if_pos (show S.qA.T ≤ _ from d)]
    have e := dn_eq f (u := { u with squares := some z, went := true }) (n := u) rfl rfl (.inr l2)
    rw [show ({ S.dn u with squares := some z, went := true } : Member F (types st)) = _ from e.symm]
    exact rel_post f (u := { u with squares := some z, went := true }) k.batch k.out (context_keeps f (u := { u with squares := some z, went := true }) l0 l1 ⟨k.batch, k.out, k.joins, k.held⟩
      (fun _ (h : some z = some _) => Option.some.inj h ▸ hz) _) rfl rfl
  · rw [if_neg d, if_neg (show ¬ S.qA.T ≤ _ from d)]
    have e := dn_eq f (u := { u with squares := some z }) (n := u) rfl rfl (.inr l2)
    rw [show ({ S.dn u with squares := some z } : Member F (types st)) = _ from e.symm]
    exact rel_pause (u := { u with squares := some z }) ul k.batch k.out
theorem spread_rel (hl : S.m.last = some .state) :
    S.Rel (_root_.Seed.Phase.spread S.qA (S.dn n) S.XA) (_root_.Seed.Phase.spread S.q n S.X) := by
  have vo := void_rel f calm hn hl
  obtain ⟨a, b, rfl⟩ := hn.shape
  have l0 : S.m.last ≠ none := by rw [hl]; nofun
  have l1 : S.m.last ≠ some .reveal := by rw [hl]; nofun
  generalize hu : ({ S.m with seen := a, twice := b } : Member F (τ G)) = u at vo ⊢
  have k : S.Keeps u := hu ▸ ⟨rfl, rfl, rfl, rfl⟩
  have uz : ∀ z ∈ u.squares, ∀ s, square st s = none → z s = 0 := hu ▸ f.good.squares
  obtain ⟨ρ, e⟩ := S.H_eq
  have sh : (S.dn u).shares = fun l => (u.shares l).map (cutShares (#S.A)) := by
    show (fun l => (u.shares l).map fun y κ => cut (#(committee st \ u.out)) κ (y κ)) = _
    rw [k.out]; rfl
  have ids : ∀ i ∈ S.A, ∀ d ∈ u.held i, S.qA.id (runOf S.qA (S.dn u)) i d = S.q.id (runOf S.q u) i d := fun i hi d hd => by
    obtain ⟨x, y⟩ := f.good.held i d (k.held ▸ hd)
    obtain ⟨r1, r2⟩ := run_dn f k.batch k.out (k.joins ▸ joined f)
    rw [show runOf S.qA (S.dn u) = (runOf S.q u, S.A) from Prod.ext r1 (r2 (k.joins ▸ x)), q_id]
    exact id_is e f.ok (many f l0) hi _ y
  have st1 : ∀ l y, (∃ a, S.XA .state l = some (.state y, a)) ↔ ∃ a, S.X .state l = some (.state y, a) := fun l y => by
    rw [exists_fst, exists_fst, view_down f l1 (reads_last hl).1, X_fst f l1]
    rcases S.P .state l with _ | x
    · simp
    · simp only [Option.map_some, Option.some.injEq, up_state]
  have c : (∀ i ∈ active S.qA (S.dn u), ((S.dn u).shares i).isSome ∧ ∃ d ∈ (S.dn u).held i, ∀ j ∈ active S.qA (S.dn u),
      ∃ y a, S.XA .state j = some (.state y, a) ∧ y i = some (true, S.qA.id (runOf S.qA (S.dn u)) i d)) ↔
      ∀ i ∈ active S.q u, (u.shares i).isSome ∧ ∃ d ∈ u.held i, ∀ j ∈ active S.q u,
        ∃ y a, S.X .state j = some (.state y, a) ∧ y i = some (true, S.q.id (runOf S.q u) i d) := by
    rw [active_dn f k.out, active_up k.out, sh]
    refine forall₂_congr fun i hi => and_congr (by rw [Option.isSome_map]) (exists_congr fun d => and_congr_right fun hd =>
      forall₂_congr fun l _ => exists_congr fun y => ?_)
    rw [ids i hi d hd, exists_and_right, exists_and_right, st1]
  unfold _root_.Seed.Phase.spread
  by_cases d : ∀ i ∈ active S.q u, (u.shares i).isSome ∧ ∃ d ∈ u.held i, ∀ j ∈ active S.q u,
      ∃ y a, S.X .state j = some (.state y, a) ∧ y i = some (true, S.q.id (runOf S.q u) i d)
  swap
  · rw [if_neg d, if_neg (mt c.1 d)]; exact vo
  rw [if_pos d, if_pos (c.2 d)]
  dsimp only
  have v : valuesOf S.qA (active S.qA (S.dn u)) (S.dn u).shares = valuesOf S.q (active S.q u) u.shares := by
    rw [active_dn f k.out, active_up k.out, sh]; exact valuesOf_cut f.ok _ _ _
  have w : slices (active S.qA (S.dn u)) (maskedOf S.qA (active S.qA (S.dn u)) (S.dn u).shares) =
      slices (active S.q u) (maskedOf S.q (active S.q u) u.shares) := by
    rw [active_dn f k.out, active_up k.out, sh]
    exact congrArg (slices (τ := types st) S.A) (maskedOf_cut f.ok _ _ _)
  rw [v, w]
  generalize valuesOf S.q (active S.q u) u.shares = vv
  have e := dn_eq f (u := { u with values := some vv }) (n := u) rfl rfl (.inl rfl)
  rw [show ({ S.dn u with values := some vv } : Member F (types st)) = _ from e.symm]
  exact rel_post f (u := { u with values := some vv }) k.batch k.out (context_keeps f (u := { u with values := some vv })
    l0 l1 ⟨k.batch, k.out, k.joins, k.held⟩ uz _) rfl rfl
/-- A slice came on both sides or on neither, and where it came it is the same. -/
theorem came_iff (hl : S.m.last = some .spread) {l x} (hx : S.P .spread l = some x) {u a z u' a' z'}
    (h1 : bodyOf S.H st S.π S.d .spread l x = (.spread u, a, z))
    (h2 : gotUp S.h S.T S.g.known S.m S.j .spread l x = (.spread u', a', z')) :
    (_root_.Seed.Phase.Came S.qA (u S.j) a z ↔ _root_.Seed.Phase.Came S.q (u' S.j) a' z') ∧ (_root_.Seed.Phase.Came S.q (u' S.j) a' z' → z = z') := by
  have l0 : S.m.last ≠ none := by rw [hl]; nofun
  have l1 : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by rw [hl]; exact ⟨nofun, nofun⟩
  have l2 : S.m.last ≠ some .deal := by rw [hl]; nofun
  obtain ⟨ρ, e⟩ := S.H_eq
  obtain ⟨jA, j0⟩ := mine f l0
  have jc : S.j ∈ committee st := (mem_sdiff.1 jA).1
  have went : S.m.went = false := by rw [went_eq f, show last st (bare S.m) = 20 from congrArg (fun v => (Option.map number v).getD 0) hl]; rfl
  have wp : 0 < width st := Batch.Proof.width_pos f.ok.2.2.1
  have nil := part_nil e
  have sl : ∀ z, S.qA.slice z = .inl (S.H.S.part (sliceBytes (width st) z)) := fun z => by
    show Sum.inl (S.H.S.part (sliceBytes (if S.m.went then _ else _) z)) = _
    rw [went]; rfl
  have m := calm.marks
  simp only [BatchTop.marks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at m
  obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, m6, -⟩ := m
  have me : ((S.π.me : ℕ) : F) = S.j := me_is e
  have same : bodyOf (reading S.h S.T S.g.known S.m) st (proc G S.j) (bare S.m) .spread l x = (.spread u, a, z) :=
    (bodyOf_same (reading_valid.trans (valid_is e).symm) (reading_nil.trans nil.symm) rfl (.inr rfl) l x).trans h1
  have pa : S.PA .spread l = some x :=
    (posts_same f l1 (reads_last hl).1 (context_digest f (reads_last hl).1) l).trans hx
  have inb : S.i.1 .spread l = some (S.K .spread, .spread u', a', z') := by
    show (S.P .spread l).map _ = _
    rw [hx, Option.map_some, h2]
  unfold gotUp at h2
  rw [same] at h2
  simp only [bodyUp, hl, ne_eq, not_true, if_false] at h2
  obtain ⟨g1, g2, g3⟩ : (fun j => if j ∉ committee st then S.h (.slice none) else
      if j = l ∧ ((u 0).isRight ∨ ∃ r ∈ committee st, u r = .inl (S.h (.part (some (failing G))))) then x.id
      else sliceUp S.h ((u j).elim id id)) = u' ∧ a.map (fun _ => failing G) = a' ∧
      (if a = none ∧ z = none ∧ u' S.j = S.h (.slice none) then some 0 else z) = z' := by
    obtain ⟨k1, k2⟩ := Prod.mk.inj h2
    obtain ⟨k2, k3⟩ := Prod.mk.inj k2
    have k1 := Body.spread.inj k1
    exact ⟨k1, k2, k1 ▸ k3⟩
  unfold bodyOf at h1
  dsimp only at h1
  by_cases hp : x.parts.length ≠ st.n.val
  · rw [if_pos hp] at h1; cases h1
  rw [if_neg hp] at h1
  generalize hd : Batch.digestsOf S.H st x.parts = dd at h1
  have hu : u = fun j => if j = 0 ∧ x.body ≠ [] then .inr x.id else .inl (dd j) := by
    split at h1 <;> exact (Body.spread.inj (Prod.mk.inj h1).1).symm
  have uj : u S.j = .inl (dd S.j) := by rw [hu]; exact if_neg fun c => j0 c.1
  have vj : u' S.j = sliceUp S.h (dd S.j) := by
    rw [← g1]
    dsimp only
    rw [if_neg (not_not.2 jc), if_neg, uj]
    · rfl
    rintro ⟨rfl, c⟩
    obtain ⟨o1, o2⟩ := calm.own hl x hx (not_not.1 hp)
    rcases c with c | ⟨r, hr, c⟩
    · rw [hu] at c; simp [o1] at c
    · rw [hu] at c
      simp only [o1, ne_eq, not_true, and_false, if_false, Sum.inl.injEq] at c
      exact o2 r hr (hd ▸ c)
  unfold _root_.Seed.Phase.Came
  rw [uj, vj, sl, q_slice, q_junky]
  rw [vj] at g3
  rcases ep : x.part with _ | p
  · rw [ep] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h1).2
    subst g2
    rw [me] at g3 ⊢
    by_cases c : dd S.j = S.H.S.part []
    · rw [if_pos c] at g3 ⊢
      rw [if_neg (by simp)] at g3
      subst g3
      rw [slice_is e f.ok ⟨l1.1, l2⟩ (by rw [went]; rfl) wp (fun _ => went) (z := 0) (fun _ _ => rfl), c, nil, sliceUp,
        if_pos (.inl rfl)]
      simp [Ne.symm m3, Ne.symm m6]
    · rw [if_neg c] at g3 ⊢
      have n : ¬ S.h (.slice z') = sliceUp S.h (dd S.j) := by
        rw [← g3]
        split
        · rename_i w; rw [w.2.2]; exact Ne.symm m6
        · rename_i w; exact fun v => w ⟨rfl, rfl, v.symm⟩
      have n' : ¬ S.H.S.part (sliceBytes (st := st) (width st) none) = dd S.j := fun v => c v.symm
      simp [n, n']
  · obtain ⟨-, fit⟩ := fitted f calm.clashes hl (by decide) pa ep
    rw [hd, part_late e ⟨l1.1, l2, l1.2⟩, went] at fit
    have fit0 := (fitted f calm.clashes hl (by decide) pa ep).2
    rw [hd] at fit0
    rw [ep] at h1
    rcases eu : unpackF p (width st) with _ | L
    · simp only [Option.map_some, eu] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h1).2
      rw [if_neg (by simp)] at g3
      subst g3
      have n : sliceUp S.h (dd S.j) = S.h (.slice none) := by
        rw [sliceUp, if_pos]
        rw [fit]
        simp only [Bool.false_eq_true, if_false, eu, Option.elim]
        split
        · exact .inl rfl
        · exact .inr rfl
      exact ⟨iff_of_true (.inr ⟨rfl, rfl, p, eu, congrArg _ fit0⟩) (.inl n.symm), fun _ => rfl⟩
    · simp only [Option.map_some, eu] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h1).2
      rw [if_neg (by simp)] at g3
      subst g3
      have ne : p ≠ [] := by
        rintro rfl
        have := (Session.Proof.unpackF_some eu).1
        unfold packedLen at this
        simp at this; omega
      simp only [Bool.false_eq_true, if_false, eu, Option.elim, if_neg ne] at fit
      have no := calm.came _ _ _ inb _ rfl
      simp only [BatchTop.marks, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      have n : sliceUp S.h (dd S.j) = S.h (.slice (some (columns st L))) := by
        rw [fit, sliceUp, if_neg (not_or.2 ⟨no.1, no.2.1⟩), if_neg no.2.2]
      refine ⟨iff_of_true (.inl ?_) (.inl n.symm), fun _ => rfl⟩
      rw [Batch.Proof.sliceBytes_columns le_rfl ((P_bytes f.bytes hx).2 p ep) eu, fit0]
theorem gather_rel (hl : S.m.last = some .spread) (hb : Log.entriesFrom S.b 0 ≠ none)
    (out : S.out = _root_.Seed.Phase.gather S.q S.e n S.X) :
    S.Rel (_root_.Seed.Phase.gather S.qA (env S.H st S.π) (S.dn n) S.XA) (_root_.Seed.Phase.gather S.q S.e n S.X) := by
  have came := fun l x hx u a z u' a' z' => @came_iff st G S f calm n hn hl l x hx u a z u' a' z'
  obtain ⟨a, b, rfl⟩ := hn.shape
  have l0 : S.m.last ≠ none := by rw [hl]; nofun
  have l1 : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by rw [hl]; exact ⟨nofun, nofun⟩
  generalize hu : ({ S.m with seen := a, twice := b } : Member F (τ G)) = u at out ⊢
  have k : S.Keeps u := hu ▸ ⟨rfl, rfl, rfl, rfl⟩
  have uz : ∀ z ∈ u.squares, ∀ s, square st s = none → z s = 0 := hu ▸ f.good.squares
  obtain ⟨ρ, e⟩ := S.H_eq
  have me : (env S.H st S.π).me = S.j := me_is e
  have one : ∀ l, ((∃ y a c, S.XA .spread l = some (.spread y, a, c) ∧ _root_.Seed.Phase.Came S.qA (y S.j) a c) ↔
      ∃ y a c, S.X .spread l = some (.spread y, a, c) ∧ _root_.Seed.Phase.Came S.q (y S.j) a c) ∧
      ((∃ y a c, S.X .spread l = some (.spread y, a, c) ∧ _root_.Seed.Phase.Came S.q (y S.j) a c) →
        (S.XA .spread l).bind (·.2.2) = (S.X .spread l).bind (·.2.2)) := fun l => by
    have b1 := view_down f l1.2 (reads_last hl).1 l
    have b2 := X_fst f l1.2 .spread l
    rw [view_same f l1 (reads_last hl).1] at b1 ⊢
    rw [view_up f l1.2] at b2 ⊢
    rcases hx : S.P .spread l with _ | x
    · simp
    rw [hx] at b1 b2
    simp only [Option.map_some, Option.some.injEq, Option.bind_some] at b1 b2 ⊢
    rw [← b1] at b2
    have := came l x hx
    generalize bodyOf S.H st S.π S.d .spread l x = A at b2 this ⊢
    generalize gotUp S.h S.T S.g.known S.m S.j .spread l x = B at b2 this ⊢
    obtain ⟨A, a1, a2⟩ := A
    obtain ⟨B, b1, b3⟩ := B
    dsimp only at b2
    subst b2
    cases A with
    | spread v =>
      obtain ⟨c1, c2⟩ := this v a1 a2 _ b1 b3 rfl rfl
      refine ⟨⟨fun ⟨_, _, _, w, c⟩ => ?_, fun ⟨_, _, _, w, c⟩ => ?_⟩, fun ⟨_, _, _, w, c⟩ => ?_⟩ <;> cases w
      exacts [⟨_, _, _, rfl, c1.1 c⟩, ⟨_, _, _, rfl, c1.2 c⟩, c2 c]
    | _ => simp [bodyUp]
  have off : ∀ l ∉ S.A, (S.XA .spread l).bind (·.2.2) = (S.X .spread l).bind (·.2.2) := fun l h => by
    rw [view_same f l1 (reads_last hl).1, view_up f l1.2]
    rcases hx : S.P .spread l with _ | x
    · rfl
    · exact absurd (P_active hx).1 h
  unfold _root_.Seed.Phase.gather at out ⊢
  dsimp only at out ⊢
  rw [me, e_me, active_dn f k.out] at *
  rw [active_up k.out] at out ⊢
  refine rel_post f k.batch k.out (context_keeps f l0 l1.2 k uz _) ?_ rfl
  by_cases d : ∀ l ∈ S.A, ∃ y a c, S.X .spread l = some (.spread y, a, c) ∧ _root_.Seed.Phase.Came S.q (y S.j) a c
  · rw [if_pos d] at out ⊢
    rw [if_pos fun l h => (one l).1.2 (d l h)]
    have r : (fun l => (S.XA .spread l).bind (·.2.2)) = fun l => (S.X .spread l).bind (·.2.2) := funext fun l => by
      by_cases h : l ∈ S.A
      · exact (one l).2 (d l h)
      · exact off l h
    have o := outcome_eq (S := S) f.live
    rw [if_neg fun c => hb c.2, out] at o
    rw [r]
    refine congrArg (fun v => Log.bytesOf v ++ sliceBytes (width st) _) ?_
    show (if S.m.last = some .reveal then _ else
      match outcome S.T S.Nm S.vk S.j S.b S.y S.g with | .moves _ (some (_, .gather (some x), _)) => x.1 | _ => 0) = _
    rw [if_neg l1.2, o]
    rfl
  · rw [if_neg d, if_neg fun c => d fun l h => (one l).1.1 (c l h)]
    rfl
theorem decide_rel (hl : S.m.last = some .gather) :
    S.Rel (_root_.Seed.Phase.decide S.qA (env S.H st S.π) (S.dn n) S.XA) (_root_.Seed.Phase.decide S.q S.e n S.X) := by
  have fo := follow_rel f calm hn hl rfl
  have vo := void_rel f calm hn hl
  obtain ⟨a, b, rfl⟩ := hn.shape
  have l0 : S.m.last ≠ none := by rw [hl]; nofun
  have l1 : S.m.last ≠ some .reveal := by rw [hl]; nofun
  have l2 : S.m.last ≠ some .gatherKeys := by rw [hl]; nofun
  generalize hu : ({ S.m with seen := a, twice := b } : Member F (τ G)) = u at fo vo ⊢
  have k : S.Keeps u := hu ▸ ⟨rfl, rfl, rfl, rfl⟩
  unfold _root_.Seed.Phase.decide
  rw [decoded_same f hl (by simp) k.out]
  rcases e : _root_.Seed.Phase.decoded S.q u S.X with _ | z
  · dsimp only
    have c : (¬ S.qA.timely ∧ ∃ j ∈ active S.qA (S.dn u), S.XA .gather j = none) ↔
        ¬ S.q.timely ∧ ∃ j ∈ active S.q u, S.X .gather j = none := by
      rw [active_dn f k.out, active_up k.out]
      refine and_congr_right fun _ => exists_congr fun l => and_congr_right fun _ => ?_
      rw [← Option.map_eq_none_iff (f := (·.1)), view_down f l1 (reads_last hl).1, view_up f l1, Option.map_eq_none_iff,
        Option.map_eq_none_iff]
    by_cases d : ¬ S.q.timely ∧ ∃ j ∈ active S.q u, S.X .gather j = none
    · rw [if_pos d, if_pos (c.2 d)]; exact fo
    · rw [if_neg d, if_neg (mt c.1 d)]; exact vo
  · have hz := decoded_off e
    dsimp only
    rw [counted_keeps f l0 l1 k, go_keeps f _ hz]
    have e := dn_eq f (u := { u with squares := some z }) (n := u) rfl rfl (.inr l2)
    rw [show ({ S.dn u with squares := some z } : Member F (types st)) = _ from e.symm]
    exact rel_post f (u := { u with squares := some z }) k.batch k.out (context_keeps f (u := { u with squares := some z }) l0 l1 ⟨k.batch, k.out, k.joins, k.held⟩
      (fun _ (h : some z = some _) => Option.some.inj h ▸ hz) _) rfl rfl
end Setting

end Refine.Seed.BatchTop.Proof.Machine
