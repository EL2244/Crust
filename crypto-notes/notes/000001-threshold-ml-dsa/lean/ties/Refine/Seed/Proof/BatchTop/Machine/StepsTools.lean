import Refine.Seed.Proof.BatchTop.Machine.Notes

/-! # Tools for the steps: states, contexts and posts on both sides -/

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

theorem reading_nil {h : In (frame G).toCore Dig → Dig} {T known} {m : Member F (τ G)} :
    (reading h T known m).S.part [] = h (.part none) := by
  simp [reading, partIn, partUp]

theorem reading_valid {h : In (frame G).toCore Dig → Dig} {T known} {m : Member F (τ G)} :
    (reading h T known m).S.kemValid = G.base.S.kemValid := rfl

/-- What a post says reads the calls through the check of keys and the digest of no part alone. -/
theorem bodyOf_same {H H' : Calls} {π : Process} {u u' : Member F (types st)} (h1 : H.S.kemValid = H'.S.kemValid)
    (h2 : H.S.part [] = H'.S.part []) (h3 : u.out = u'.out) {s : Step}
    (h4 : (s ≠ .gatherKeys ∧ s ≠ .spreadKeys) ∨ u.squares = u'.squares) (l x) :
    bodyOf H st π u s l x = bodyOf H' st π u' s l x := by
  have e : Batch.digestsOf H st = Batch.digestsOf H' st := by
    funext a r; simp only [Batch.digestsOf, Session.digestsOf, h2]
  unfold bodyOf
  rw [Batch.Proof.active_congr h3, e, h1, h2]
  rcases h4 with h4 | h4
  · cases s <;> first | rfl | exact absurd rfl h4.1 | exact absurd rfl h4.2
  · rw [h4]
theorem bodyOf_fst {H H' : Calls} {π : Process} {u u' : Member F (types st)} (h1 : H.S.kemValid = H'.S.kemValid)
    (h2 : H.S.part [] = H'.S.part []) (h3 : u.out = u'.out) {s : Step} (h4 : s ≠ .gatherKeys ∨ u.squares = u'.squares)
    (l x) : (bodyOf H st π u s l x).1 = (bodyOf H' st π u' s l x).1 := by
  by_cases c : s = .spreadKeys
  · subst c
    have e : Batch.digestsOf H st = Batch.digestsOf H' st := by
      funext a r; simp only [Batch.digestsOf, Session.digestsOf, h2]
    simp only [bodyOf, e]
  · rw [bodyOf_same h1 h2 h3 (h4.imp_left fun a => ⟨a, c⟩)]

theorem gotUp_fst {T : Posts} {y : Y G} {known} {m : Member F (τ G)} {j s l x} :
    (gotUp y.2.2.1 T known m j s l x).1 = bodyUp y.2.2.1 x.id l (bodyA T y m j s l x) := by
  have e : (bodyOf (reading y.2.2.1 T known m) st (proc G j) (bare m) s l x).1 = bodyA T y m j s l x :=
    bodyOf_fst (reading_valid.trans reading_valid.symm) (reading_nil.trans reading_nil.symm) rfl (.inr rfl) l x
  unfold gotUp
  dsimp only
  rw [e]
  split
  · rfl
  · split <;> rename_i a <;> first | exact a.symm | rfl

theorem exists_fst {α β : Type} {o : Option (α × β)} {a : α} : (∃ b, o = some (a, b)) ↔ o.map (·.1) = some a := by
  rcases o with _ | ⟨x, z⟩ <;> simp

namespace Setting
variable {S : Setting G}

theorem Noting.shape {n : Member F (τ G)} (hn : S.Noting n) : ∃ a b, n = { S.m with seen := a, twice := b } := ⟨_, _, hn⟩
theorem reads_last {s} (hl : S.m.last = some s) : Reads S.m s ∧ Reads S.m .decide ∧ Reads S.m .gather :=
  ⟨⟨s, hl, .inl rfl⟩, ⟨s, hl, .inr (.inl rfl)⟩, ⟨s, hl, .inr (.inr (.inl rfl))⟩⟩

variable (f : S.Fine)
include f

theorem inv_bare : Inv (rest S.T S.Nm S.y S.m 0 S.j) st (ground G) S.π S.c (down S.h S.T S.Nm [] S.m S.t S.j) S.t :=
  f.good.inv S.c f.batch f.left
theorem went_eq : S.m.went = decide (24 ≤ last st (bare S.m)) :=
  (inv_bare f).went.trans (congrArg (fun n => decide (24 ≤ n))
    (show last st (down S.h S.T S.Nm [] S.m S.t S.j) = last st (bare S.m) from rfl))
theorem mine (hl : S.m.last ≠ none) : S.j ∈ S.A ∧ S.j ≠ 0 :=
  ⟨(f.good.joined hl).2.2, Batch.Proof.Many.ne_zero f.ok.2.1 (many f hl) (f.good.joined hl).2.2⟩

omit f in
theorem dn_shape (u : Member F (τ G)) : S.dn u = { bare u with seen := (S.dn u).seen } := by
  unfold dn down; rfl
/-- Two states with the same notes have the same notes on the code's side. -/
theorem dn_eq {u n : Member F (τ G)} (h1 : u.seen = n.seen) (h2 : u.out = n.out)
    (h3 : u.squares = n.squares ∨ S.m.last ≠ some .gatherKeys) : S.dn u = { bare u with seen := (S.dn n).seen } := by
  have : (S.dn u).seen = (S.dn n).seen := by
    funext s l
    show (u.seen s l).bind _ = (n.seen s l).bind _
    rw [h1]
    refine congrArg _ (funext fun k => ?_)
    dsimp only
    rcases e : (S.t.first s l <|> S.P s l) with _ | x
    · rfl
    have c : s ≠ .gatherKeys ∨ (bare u).squares = (bare n).squares := by
      refine h3.symm.imp (fun a b => ?_) id
      subst b
      rcases e1 : S.t.first .gatherKeys l with _ | x1
      · rw [e1] at e
        obtain ⟨v, hv, w⟩ := (P_active (S := S) e).2
        rcases w with rfl | w | w | w
        · exact a hv
        · cases w
        · cases w
        · exact absurd w.2 (by decide)
      · obtain ⟨-, k, -, -, g⟩ := (inv_bare f).first _ _ _ e1
        exact absurd g.noted (by decide)
    have k1 : ctxDown S.Nm u k.1 = ctxDown S.Nm n k.1 := by cases k.1 <;> simp only [ctxDown, h2]
    simp only [Option.map_some, k1]
    rw [bodyOf_fst (H := reading S.h S.T S.g.known u) (H' := reading S.h S.T S.g.known n)
      (reading_valid.trans reading_valid.symm)
      (reading_nil.trans reading_nil.symm) h2 c]
  exact (dn_shape u).trans (congrArg (fun a => ({ bare u with seen := a } : Member F (types st))) this)
theorem dn_last (u : Member F (τ G)) (l : Option Step) : S.dn { u with last := l } = { S.dn u with last := l } :=
  dn_eq f (u := { u with last := l }) (n := u) rfl rfl (.inl rfl)

theorem X_fst (h : S.m.last ≠ some .reveal) (s l) :
    (S.X s l).map (·.1) = (S.P s l).map fun x => bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x) := by
  rw [view_up f h, Option.map_map]
  exact congrArg (Option.map · _) (funext fun x => gotUp_fst)

theorem active_dn {u : Member F (τ G)} (h : u.out = S.m.out) : active S.qA (S.dn u) = S.A :=
  (Batch.Proof.active_planOf _ _).trans (by show committee st \ u.out = _; rw [h])
omit f in
theorem active_up {u : Member F (τ G)} (h : u.out = S.m.out) : active S.q u = S.A := by rw [q_active, h]

/-- The member's batch, joins and held dealings, before a seed leaves. -/
structure Keeps (S : Setting G) (u : Member F (τ G)) : Prop where
  batch : u.batch = S.m.batch
  out : u.out = S.m.out
  joins : u.joins = S.m.joins
  held : u.held = S.m.held

theorem counted_keeps (hl : S.m.last ≠ none) (hr : S.m.last ≠ some .reveal) {u} (k : S.Keeps u) :
    countedOf S.qA (S.dn u) = countedOf S.q u := by
  refine counted_dn f hl k.batch k.out (k.joins ▸ joined f) fun l d hd => ?_
  rw [k.held] at hd
  obtain ⟨a, b⟩ := f.good.held l d hd
  exact ⟨((inv_bare f).held l).1 (Option.isSome_iff_exists.2 ⟨d, hd⟩), k.joins ▸ a, b, by rw [junk_none hr]; nofun⟩
theorem go_keeps (c : Dig) {z : Slot (types st) → F} (hz : ∀ s, square st s = none → z s = 0) :
    S.qA.go c z = S.q.go c z := by
  obtain ⟨ρ, e⟩ := S.H_eq
  exact go_is e f.ok c hz
/-- The context of a post has one digest on both sides. -/
theorem context_keeps (hl : S.m.last ≠ none) (hr : S.m.last ≠ some .reveal) {u} (k : S.Keeps u)
    (hz : ∀ z ∈ u.squares, ∀ s, square st s = none → z s = 0) (s : Step) :
    contextOf st (context S.qA (S.dn u) s) = contextOf st (ctxDown S.Nm S.m (context S.q u s)) := by
  have a : nameOf S.qA (S.dn u) = S.Nm (nameOf S.q u) := by rw [name_down f k.batch k.out, q_nameOf, k.batch, k.out]
  have b := (run_dn f k.batch k.out (k.joins ▸ joined f)).1
  have c := counted_keeps f hl hr k
  have d : S.qA.go (countedOf S.qA (S.dn u)) ((S.dn u).squares.getD 0) = S.q.go (countedOf S.q u) (u.squares.getD 0) := by
    rw [c]
    refine go_keeps f _ fun r hr => ?_
    show u.squares.getD 0 r = 0
    rcases e : u.squares with _ | z
    · rfl
    · exact hz z e r hr
  cases s
  exacts [a, b, b, c, c, a, a, d, d, d, rfl]

omit f in
theorem rel_pause {u : Member F (τ G)} (hl : u.last ≠ none) (h1 : u.batch = S.m.batch) (h2 : u.out = S.m.out) :
    S.Rel (_root_.Seed.Phase.pause (S.dn u)) (_root_.Seed.Phase.pause u) :=
  ⟨_, none, rfl, fun a => absurd a hl, fun _ => ⟨rfl, h1, h2⟩, trivial⟩
theorem rel_post {u : Member F (τ G)} {s : Step} {bA b psA ps slA sl} (h1 : u.batch = S.m.batch) (h2 : u.out = S.m.out)
    (hc : contextOf st (context S.qA (S.dn u) s) = contextOf st (ctxDown S.Nm S.m (context S.q u s)))
    (hb : bodyBytes st S.π { S.dn u with last := some s } bA =
      bodyBytes st S.π (bare { u with last := some s }) (postDown (context S.q u s, b, ps, sl)).2.1)
    (hp : partsBytes st { S.dn u with last := some s } (context S.qA (S.dn u) s, bA, psA, slA) =
      partsOf { u with last := some s } (context S.q u s, b, ps, sl)) :
    S.Rel (_root_.Seed.Phase.post S.qA (S.dn u) s bA psA slA) (_root_.Seed.Phase.post S.q u s b ps sl) :=
  ⟨_, some _, rfl, nofun, fun _ => ⟨(dn_last f u _).symm, h1, h2⟩, hc, by cases s <;> simp [context], hb, hp⟩
end Setting

end Refine.Seed.BatchTop.Proof.Machine
