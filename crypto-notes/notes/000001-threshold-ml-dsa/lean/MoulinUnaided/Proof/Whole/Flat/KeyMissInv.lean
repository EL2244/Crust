import MoulinUnaided.Proof.Whole.Flat.KeyMissPlan
import MoulinUnaided.Proof.Whole.Flat.KeyMissStep
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Watch
open Classical
open Finset hiding val
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (Reply piece)
open MoulinUnaided.Whole.SeedLayer (place Taking)
open MoulinUnaided.Whole.KeyStore (Store place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_map sure_call sure_sample look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf seen_some head_seen)
open MoulinUnaided.Whole.CrsLayer.Fourth.Close (Full Tied sure_look sure_still)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Setup} {F : Face G} {α : Type} {D : Finset (Fin 256)} {K : Taking F α} {ρ : Rules G}
  {k : Supply D G} {π : Trapdoor (naming D G).N} {u : Book G (Slot G)} {z : Base K × Coins G}
variable {τ : Watched G} {v : Book G (Slot G)} {w w' : World G} {x : Fin 128}

def fours (l : List ((Party G × Echo × Digest G) × List ℕ)) : List (Party G × Digest G) :=
  l.filterMap fun y => if y.1.2.1 = .four ∧ ∃ n, y.1.2.2.1 = ⟨.make n⟩ then some (y.1.1, y.1.2.2) else none
abbrev early (d : Digest G) : Digest G := (d.1, d.2.drop (d.2.length - 2))
theorem find_fours {d : Digest G} {n} (e : d.1 = ⟨.make n⟩) (l) : ((fours l).find? (·.2 = d)).map (·.1) =
    (l.find? fun y => y.1.2 = (.four, d)).map (·.1.1) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [fours, List.filterMap_cons, List.find?_cons]
    by_cases q : y.1.2 = (.four, d)
    · rw [if_pos ⟨congrArg Prod.fst q, n, (congrArg (·.2.1) q).trans e⟩]
      simp [q]
    simp only [q, decide_false]
    split_ifs with a
    · rw [List.find?_cons, decide_eq_false fun b => q (Prod.ext a.1 b)]; exact ih
    · exact ih
theorem heard_nil (y) : τ.heard [] y = τ := by
  unfold Watched.heard
  split
  exacts [if_pos rfl, rfl]
theorem heard_cons {o : List ℕ} (ho : o ≠ []) {l} (e₁ : τ.1 = fours l) (j) (d : Digest G) (e) :
    τ.heard o (some (j, d.back, some e)) = (fours (((j, e, d.under e), o) :: l), τ.2) := by
  obtain ⟨⟨n | _ | _⟩, m⟩ := d
  · cases e
    case four => exact (if_neg ho).trans (by rw [fours, List.filterMap_cons, if_pos ⟨rfl, n, Digest.under_fst ..⟩, e₁, Close.under_four]; rfl)
    all_goals
      rw [fours, List.filterMap_cons, if_neg fun a => nomatch a.1]
      exact Prod.ext e₁ rfl
  all_goals
    rw [fours, List.filterMap_cons, if_neg fun ⟨_, _, a⟩ => by rw [Digest.under_fst] at a; cases a]
    exact Prod.ext e₁ rfl
variable (F ρ k π) in
structure Inv (τ : Watched G) (u : Book G (Slot G)) (w : World G) (x : Fin 128) : Prop where
  reach : Reached F ρ k π w
  tied : Tied ρ u w
  sent : ∀ y ∈ u.notes.sent, y.1.2.1 = .four → y.1.1 ∈ y.1.2.2.1.new \ G.C
  opened : τ.1 = fours u.notes.sent
  count : τ.2.1 = w.passed.length
  marks : ∀ r c, w.passed.reverse[r]? = some c → ∃ a, w.runs[c]? = some a ∧ a.kept.isSome ∧ (r ∉ τ.2.2 → ∀ n, a.dg.1 = ⟨.make n⟩ →
    Full u.notes.opened (early a.dg) ∧ u.closer (early a.dg) = some (x.castLE (by decide)))
theorem Inv.stay (h : Inv F ρ k π τ u w x) (g : Stays w w') {c : ℕ} {a : Run G} (hc : w.runs[c]? = some a) (hk : a.kept.isSome) :
    w'.runs[c]? = some a := by
  exact g c a hc (h.reach.sane.kept a (List.mem_of_getElem? hc) hk)
theorem Inv.same (h : Inv F ρ k π τ u w x) (r : Reached F ρ k π w') (g : Stays w w') (t : Tied ρ v w') (e : v.notes.sent = u.notes.sent)
    (p : w'.passed = w.passed) : Inv F ρ k π τ v w' x := by
  refine ⟨r, t, e ▸ h.sent, e ▸ h.opened, p ▸ h.count, fun i c hc => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := h.marks i c (p ▸ hc)
  refine ⟨a, h.stay g a1 a2, a2, fun q n m => ?_⟩
  rw [Notes.opened, Book.closer, e]
  exact a3 q n m
theorem Inv.heard (h : Inv F ρ k π τ u w x) (r : Reached F ρ k π w') (g : Stays w w') (t : Tied ρ v w') (p : w'.passed = w.passed)
    {c o} (s : Shows u c o v w') : Inv F ρ k π (τ.heard o ((seenOf w').map fun y => (y.1, y.2.1.back, y.2.2))[c]?) v w' x := by
  obtain ⟨rfl, e⟩ | ⟨ho, j, d, e, hs, hj, hu, q⟩ := s
  · rw [heard_nil]; exact h.same r g t e p
  rw [List.getElem?_map, hs, Option.map_some, heard_cons ho h.opened]
  have new : e = .four → j ∈ (d.under e).1.new \ G.C := fun a => by
    subst a; exact mem_sdiff.2 ⟨hj, (r.tame.echo hs).1⟩
  refine ⟨r, t, fun y hy => ?_, q ▸ rfl, p ▸ h.count, fun i c hc => ?_⟩
  · rw [q] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [new, h.sent y hy]
  obtain ⟨a, a1, a2, a3⟩ := h.marks i c (p ▸ hc)
  refine ⟨a, h.stay g a1 a2, a2, fun m n b => ?_⟩
  obtain ⟨f, cl⟩ := a3 m n b
  refine ⟨Close.opened_cons q ▸ f.cons _, ?_⟩
  rw [Close.closer_cons q, if_neg fun z => ?_, cl]
  obtain ⟨rfl, z⟩ := Prod.mk.inj z
  have := f j (z ▸ new rfl)
  rw [← z, hu] at this
  cases this
theorem Full.closer {d : Digest G} (ne : (d.1.new \ G.C).Nonempty) (f : Full u.notes.opened d) :
    ∃ y ∈ u.notes.sent.find? fun y => y.1.2 = (.four, d), y ∈ u.notes.sent ∧ y.1.2 = (.four, d) := by
  obtain ⟨i, hi⟩ := ne
  have := f i hi
  rw [Notes.opened, Maj.Com.lookup_map, Option.isSome_map] at this
  obtain ⟨y, hy, q⟩ := List.lookup_isSome_iff.1 this
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y => decide (y.1.2 = (Echo.four, d)))).2 ⟨y, hy,
    (decide_eq_true (congrArg Prod.snd (eq_of_beq q)).symm : decide (y.1.2 = (Echo.four, d)) = true)⟩)
  exact ⟨y', hy', List.mem_of_find?_eq_some hy', by simpa using List.find?_some hy'⟩
theorem rank_place (hG : G.Ok) (j : Party G) : (rank j).castLE (by decide) = place false j := Fin.ext <| by
  have := hG.1 j
  simp only [rank, place, Fin.val_castLE, Fin.val_ofNat]
  simp
  omega
theorem Reached.redraw (h : Reached F ρ k π w) (u) : Engine.Shared.Reach ρ (strs k)
    (Engine.Shared.Redraw.mode (F := Relaxed.coordinator (Named F D)) ρ (strs k) ((naming D G).keys π) ρ.nb u false) w := by
  induction h with
  | empty h => exact .empty h
  | step _ m ih => exact ih.step (Caught.moves_sim m)
theorem Inv.passed (hG : G.Ok) (h : Inv F ρ k π τ u w x) (r : Reached F ρ k π w') (g : Stays w w') (t : Tied ρ v w')
    (e : v.notes.sent = u.notes.sent) {c a} (p : w'.passed = c :: w.passed) (ha : w.runs[c]? = some a) (hk : a.kept.isSome) :
    Inv F ρ k π (τ.passed x ((seenOf w).map fun y => (y.1, y.2.1.back, y.2.2))[c]?) v w' x := by
  refine ⟨r, t, e ▸ h.sent, e ▸ h.opened, by rw [p]; exact congrArg (· + 1) h.count, fun i c' hc => ?_⟩
  rw [Notes.opened, e]
  simp only [Book.closer, e]
  rw [p, List.reverse_cons] at hc
  by_cases lt : i < w.passed.reverse.length
  · rw [List.getElem?_append_left lt] at hc
    obtain ⟨b, b1, b2, b3⟩ := h.marks i c' hc
    refine ⟨b, h.stay g b1 b2, b2, fun q => b3 fun m => q ?_⟩
    unfold Watched.passed
    dsimp only
    split_ifs
    exacts [List.mem_cons_of_mem _ m, m]
  have len := (List.getElem?_eq_some_iff.1 hc).1
  rw [List.length_append, List.length_singleton] at len
  obtain rfl : i = w.passed.reverse.length := by omega
  rw [List.getElem?_concat_length] at hc
  cases hc
  refine ⟨a, h.stay g ha hk, hk, fun q n b => ?_⟩
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨j, ⟨⟨t₀⟩, l⟩, a₃, a₄, a₅, a₆, a₇, a₈⟩ := a
  cases b
  have four := ((Engine.Shared.Redraw.ended (Reached.redraw h.reach 0) ha hκ).four rfl).2.1
  obtain ⟨ne, f⟩ := h.tied.fours _ _ four
  obtain ⟨y, y1, y2, y3⟩ := Full.closer ne f
  have hy := h.sent y y2 (by rw [y3])
  rw [y3] at hy
  have out : (rank y.1.1).castLE (by decide) ∉ pattern G n := fun m => by
    obtain ⟨i, hi, q⟩ := mem_image.1 m
    rw [rank_place hG] at q
    exact (mem_sdiff.1 hy).2 (place_inj hG false n (mem_inter.1 hi).1 (mem_sdiff.1 hy).1 q ▸ (mem_inter.1 hi).2)
  have found := find_fours (d := early (⟨.make n⟩, l)) rfl u.notes.sent
  have y1' : (u.notes.sent.find? fun y => y.1.2 = (.four, early (⟨.make n⟩, l))) = some y := y1
  rw [y1', ← h.opened] at found
  have sh : shut τ.1 n (⟨.make n⟩, l) = rank y.1.1 := by
    obtain ⟨b, b1, b2⟩ := Option.map_eq_some_iff.1 found
    unfold shut
    rw [b1, Option.map_some, b2, Option.filter_some, if_pos (decide_eq_true out)]
    rfl
  refine ⟨f, ?_⟩
  rw [y1', Option.map_some]
  refine congrArg some ((rank_place hG _).symm.trans (congrArg _ (sh.symm.trans (not_not.1 fun ne => q ?_))))
  unfold Watched.passed
  dsimp only
  rw [if_pos ⟨_, by rw [seenOf, List.map_map, List.getElem?_map, ha]; rfl, n, rfl, ne⟩, h.count, List.length_reverse]
  exact List.mem_cons_self
theorem Inv.part (hG : G.Ok) (h : Inv F ρ k π τ u w x) {bad S} (m : Missed ρ bad τ.2.2 S w) : ∃ y ∈ around x, HitAt ρ bad y u S w := by
  obtain ⟨r, c, a, h1, h2, h3, hit⟩ := m
  obtain ⟨b, b1, -, b3⟩ := h.marks r c h1
  cases h2.symm.trans b1
  obtain ⟨n, hn, g, hg, -⟩ := id hit
  obtain ⟨j, ⟨⟨n' | _ | _⟩, l⟩, a₃, a₄, a₅, a₆, a₇, a₈⟩ := a
  · exact ⟨_, mem_insert_self .., _, hit, (b3 h3 n' rfl).2⟩
  · cases hn
  obtain ⟨ne, f⟩ := h.tied.fours _ _ hg
  obtain ⟨y, y1, -, -⟩ := Full.closer ne f
  refine ⟨place true y.1.1, mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩), _, hit, by rw [Book.closer, y1]; rfl⟩
  have := hG.1 y.1.1
  simp only [place, Fin.val_ofNat]
  simp
  omega
end MoulinUnaided.Whole.CrsLayer.Fourth.Watch
