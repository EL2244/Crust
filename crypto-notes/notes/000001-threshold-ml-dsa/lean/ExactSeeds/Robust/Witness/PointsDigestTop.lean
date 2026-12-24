import ExactSeeds.Robust.Witness.PointsDigest
/-! # Words that read no digest, at Top

The form of Top reads neither the message nor the name of the run. With words that read no digest, starts on two requests for one attempt
send points of one polynomial, and these decode to `w₁`. Among `2f + 1` online parties a bundle has one slot, and the two messages of one party in
two runs show the difference of the high bits of two attempts. The ideal engine shows Top only once `2f + 1 - |C ∩ O|` honest parties
have started one request. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (basis)
open RobustTools.Proof
open Shares (Rg Place)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {u u' : G.Sight} {j : G.H} {a : Fin G.most} {n : Fin G.room}

/-- Two views at Top of one round, with one online set, the same active attempts and the same home slots of bits. -/
structure AtTop (t₀ : Vec 6 Fq) (u u' : G.Sight) : Prop where
  top : u.step t₀ = .top
  top' : u'.step t₀ = .top
  round : u.round = u'.round
  online : u.O = u'.O
  active : ∀ b, u.Active b ↔ u'.Active b
  home : u.home .two = u'.home .two
namespace AtTop
variable (h : AtTop t₀ u u')
include h
theorem among : u.among t₀ .two (Packs .two) = u'.among t₀ .two (Packs .two) := by
  ext ⟨b, ⟨k, i⟩ | x⟩ <;> simp only [Sight.among, mem_filter, mem_univ, true_and, Sight.Holds, Packs, h.top, h.top', h.active, and_false]
theorem pos (y) : u.pos t₀ .two y = u'.pos t₀ .two y := by rw [Sight.pos, Sight.pos, h.among, h.online, h.home]
theorem places (n) : u.places t₀ (.packed n : G.Elem .two) = u'.places t₀ (.packed n) := by simp only [Sight.places, h.among, h.pos]
theorem abreast (n) : Abreast t₀ u u' (.packed n : G.Elem .two) := ⟨h.round, h.online, by simp only [Sight.zone, h.among, h.online, h.home]⟩
theorem sends (q : u.Sends t₀ (.packed n : G.Elem .two)) : u'.Sends t₀ (.packed n : G.Elem .two) := by
  change (Sight.places ..).Nonempty
  rw [← h.places]; exact q
/-- On the same attempts the terms are the same. -/
theorem term (same : u.seen = u'.seen) (x : G.Store) : u.term A t₀ j x (.packed n : G.Elem .two) = u'.term A t₀ j x (.packed n) := by
  simp only [Sight.term, Sight.factor, Sight.weight, Sight.full, h.places, h.pos, (h.abreast n).zone, h.online, same]
end AtTop
/-- The first views of two requests with one online set, as many attempts and the same layouts are such views. -/
theorem tops_first (m : G.Mem ρ) {r r' : Request Γ} (l : List G.Lay) (g g' : G.Dg) (o : r.O = r'.O) (len : r.attempts.length = r'.attempts.length) :
    AtTop t₀ (m.first r l g) (m.first r' l g') := by
  refine ⟨rfl, rfl, rfl, o, fun b => ?_, funext fun ⟨_, x⟩ => by cases x <;> rfl⟩
  simp only [Sight.Active, Mem.first, Task.run.injEq, List.getElem?_nil, reduceCtorEq, false_imp_iff, implies_true, and_true, exists_and_right,
    existsAndEq, and_self, len]

/-- **Control: Top on two requests.** Take a valid engine, words that read no digest, and two requests among `2f + 1` or more online parties that
differ in the message alone. Let the parties of any set `S` start the first and all others the second, under any two names. Their messages
decode to the bits of `w₁`. -/
theorem two_requests (V : G.Valid) (m : G.Mem ρ) (r : Request Γ) (msg : Bytes) (l : List G.Lay) (g g' g₀ : G.Dg) (fit : 2 * Γ.f < #r.O)
    (la : a < r.attempts.length) (S : Finset G.H) (d : Dealt G) (t : G.Streams) (k i) :
    readAll t₀ (m.first r l g) a
      (fun j => speech A t₀ d (noDigest g₀ t) (if j ∈ S then m.first r l g else m.first { r with msg := msg } l g') j) k i =
      d.val .two (.top (r.name a) k i) := by
  have h : AtTop t₀ (m.first r l g) (m.first { r with msg := msg } l g') := tops_first m l g g' rfl rfl
  have act : (m.first r l g).Active a := ⟨_, _, rfl, la, fun _ e => by simp [Mem.first] at e⟩
  have q : (m.first r l g).Sends t₀ (bundleAt t₀ (m.first r l g) a k i) := ⟨_, top_mem h.top act k i⟩
  have all := read_all (A := A) (d := d) (t := noDigest g₀ t) h.top (bundled V fit) act (by change #r.O - _ + _ ≤ #r.O; omega)
    (fun _ _ => rfl) k i
  refine Eq.trans (congrArg (G.coordE _) (Word.decode_congr _ (fun j _ => ?_) _)) (all.trans (congrArg (d.val .two <| .top · k i) ?_))
  swap
  · exact (List.getD_eq_getElem?_getD ..).symm
  beta_reduce
  split_ifs
  · rfl
  · exact (sub_eq_zero.1 ((no_digest (h.abreast _) q (h.sends q) g₀ d t).trans (sub_eq_zero.2 (h.term rfl _)))).symm
/-- Among `2f + 1` online parties a request has no quorum while an honest member has not started it. -/
theorem no_quorum {τ : Type} {C : Finset (Fin Γ.N)} {st : State Γ τ} {r : Request Γ} (o : #r.O = 2 * Γ.f + 1) {i : Fin Γ.N} (hi : i ∈ r.O \ C)
    (none : ∀ x ∈ (st.party i).runs, x.req ≠ r) : ¬ Quorum C st r := fun q => by
  refine absurd (q.trans_lt (card_lt_card (filter_ssubset.2 ⟨i, (mem_sdiff.1 hi).1, ?_⟩))) (by omega)
  rintro (c | ⟨x, hx, e⟩)
  exacts [(mem_sdiff.1 hi).2 c, none x hx e]

/-- What the coordinator computes at a place of Top from the difference `δ` of two messages of `j` and from the named points. -/
def readApart (A : Mat) (t₀ : Vec 6 Fq) (u u' : G.Sight) (a : Fin G.most) (named : G.H → G.Wires) (j : G.H) (δ : G.Packet) (k : Fin (6 * 256))
    (i : Fin 4) : ZMod 2 :=
  let p := u.pos t₀ .two (topAt a k i)
  let s := u.home .two (topAt a k i)
  G.coordE p.2 (∑ l ∈ insert j G.plus.1, G.ptsE.weight (G.slotsE.a s) (insert j G.plus.1) l * if l = j then δ .two (.packed p.1) else
    joined A t₀ u ⟨named l, 0, 0, 0, 0⟩ .two p.1 s - joined A t₀ u' ⟨named l, 0, 0, 0, 0⟩ .two p.1 s)
theorem joined_wires (h : u.step t₀ = .top) {x x' : G.Store} (e : x.wire = x'.wire) (s) : joined A t₀ u x .two n s = joined A t₀ u x' .two n s :=
  sum_congr rfl fun y hy => by
    obtain ⟨-, k, i, z⟩ := place_top h (mem_filter.1 hy).1
    cases x; cases x'; cases e
    rw [z]; rfl
/-- **Control: one party in two runs.** Take a valid engine, words that read no digest, and two views at Top among `2f + 1` online parties with the
same active positions and home slots. The two messages of one holder outside `C⁺` and the named points give the difference of the bits of `w₁` of
the two attempts at each position. -/
theorem two_runs (V : G.Valid) (h : AtTop t₀ u u') (o : #u.O = 2 * Γ.f + 1) (act : u.Active a) (hj : j ∉ G.plus.1) (g₀ : G.Dg) (d : Dealt G)
    (t : G.Streams) (k i) : readApart A t₀ u u' a d.named j (speech A t₀ d (noDigest g₀ t) u j - speech A t₀ d (noDigest g₀ t) u' j) k i =
      d.val .two (.top (u.seen a).name k i) - d.val .two (.top (u'.seen a).name k i) := by
  have p := bundled V (T := #u.O) (by omega)
  have me := top_mem h.top act k i
  have q : u.Sends t₀ (bundleAt t₀ u a k i) := ⟨_, me⟩
  have homes : ∀ y ∈ u.places t₀ (bundleAt t₀ u a k i), u.home .two y ∈ u.zone t₀ (bundleAt t₀ u a k i) := fun y hy => by
    have := ((p.pos _ (u.home .two)).2 y (mem_filter.1 hy).1).1
    rwa [show (G.pos ..).1 = _ from (mem_filter.1 hy).2] at this
  have z : u.zone t₀ (bundleAt t₀ u a k i) = {u.home .two (topAt a k i)} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.2 (homes _ me)) (((p.pos _ _).1 _).trans (by rw [o, card_singleton]; omega))).symm
  have e' := coord_top (A := A) (d := d) (t := noDigest g₀ t) h.top' (h.online ▸ p) ((h.active a).1 act) k i
  rw [← h.pos, ← h.home] at e'
  rw [← coord_top (A := A) (d := d) (t := noDigest g₀ t) h.top p act k i, ← e', ← map_sub, readApart]
  refine congrArg _ (Eq.trans (sum_congr rfl fun l hl => congrArg _ ?_) (((shares_top (d := d) (t := noDigest g₀ t) h.top _).sub
    (shares_top (d := d) (t := noDigest g₀ t) h.top' _)).interpolate (Set.subset_univ _) (by rw [card_insert_of_notMem hj, G.plus.2]; omega)))
  split_ifs with c
  · rw [c, Pi.sub_apply, Pi.sub_apply, speech_packed q homes, speech_packed (h.sends q) (by rwa [← h.places, ← (h.abreast _).zone, ← h.home]),
      ← (h.abreast _).zone, ← h.online, ← h.round, z]
    simp only [sum_singleton, basis, erase_singleton, prod_empty, one_mul]
    exact add_sub_add_right_eq_sub ..
  · have w := (wires_mem d.val d.named ((mem_insert.1 hl).resolve_left c)).symm
    exact congrArg₂ (· - ·) (joined_wires h.top w _) (joined_wires h.top' w _)
end ExactSeeds.Robust.Witness.Controls
