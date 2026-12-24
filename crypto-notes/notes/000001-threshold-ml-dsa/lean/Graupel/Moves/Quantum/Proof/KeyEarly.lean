import Graupel.Moves.Proof.RareKeyBets
import Graupel.Moves.Quantum.Proof.KeyPlan
/-! # The names of hk, of dealt keys and of coin keys -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} (F : Prims E L kem.CT)

/-! ## Reads under keys that a store holds -/
/-- The parties that an input names, the lower one first. -/
def parties : PrfIn CT → Option (Party × Party)
  | .base (.pad i j ..) | .base (.gate i j ..) => some (i, j)
  | .base (.coins i ..) => some (i, i)
  | .tag t => some (min t.lo.party t.hi.party, max t.lo.party t.hi.party)
  | .draw me .. | .capsule me .. => some (me.party, me.party)
  | _ => none
theorem parties_tag (x : PrfIn CT) : parties (tagOf x) = parties x := by rcases x with ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem parties_of {x y : PrfIn CT} (e : tagOf y = tagOf x) : parties y = parties x := by rw [← parties_tag y, e, parties_tag]
theorem pair_ends {a b c d : Party} (e : ({a, b} : Finset Party) = {c, d}) : (min a b, max a b) = (min c d, max c d) := by
  rcases Set.pair_eq_pair_iff.1 (show ({a, b} : Set Party) = {c, d} by simpa using congrArg (fun s : Finset Party => (s : Set Party)) e) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, by rw [min_comm, max_comm]]
section
variable {F} {κ : Pairs L kem} {Q : ℕ} {ρ : Turns L} {v : Vault L kem} {l : List (Mark L kem.CT)} {x : Door L kem}
/-- A read under a hidden name that is no secret of a capsule and no pair key of a run is one under hk or under a stored key. -/
theorem raw_held {h k y} (a : Sane κ Q ρ.room (v, l)) (o : ρ.Lets x) (d : .odd ∉ warned l v x) (m : (some h, k, y) ∈ raws F v x)
    (i : v.Hidden h) (n : Steady.Shut 2 h) : ∃ s, h = .hk s ∧ k = (v.ring s).hk ∨ ∃ j, v.label s (.held j) = some h ∧ k = (v.ring s).held j ∧
      ¬ v.Stray s j ∧ parties y = some (min s.2 j, max s.2 j) := by
  rcases x with ⟨s, ek, c⟩ | _ | _ | _ | _ <;> simp only [raws, List.mem_map, List.mem_singleton, List.not_mem_nil] at m
  swap
  · exact absurd i (shown_spec (Prod.mk.inj m).1.symm).1
  obtain ⟨⟨u, k', y'⟩, m, e'⟩ := m
  obtain ⟨e, rfl, rfl⟩ : aim v s u k' y' = some h ∧ k' = k ∧ y' = y := by simpa [seen] using e'
  clear e'
  have lab : v.label s u = some h := by
    by_cases z : ∃ h' ∈ v.label s u, v.Hidden h'
    · obtain ⟨h', z, z'⟩ := z
      rw [aim_shut z z'] at e; exact e ▸ z
    · rw [aim_open fun h' j j' => z ⟨h', j, j'⟩] at e; exact absurd i (shown_spec e).1
  have even : ¬ Odd l v s c := fun p => d (by simp [warned, p])
  have shape := o.2.1 _ _ _ rfl
  have made {r q} (z : v.label s (.made r q) = some h) : False := by
    obtain ⟨_, _, _, _, rfl | rfl⟩ := a.link _ _ _ _ z <;> exact absurd n (by simp [Steady.Shut])
  have coin {me : Number} {y : PrfIn kem.CT} (p : me.party = s.2) (q : ¬ (me.val < 128 ∧ v.Stray s s.2)) (z : v.label s (coinAt s me) = some h)
      (w : parties y = some (me.party, me.party)) : h = .hk s ∧ keyAt (v.ring s) (coinAt s me) = (v.ring s).hk ∨
      ∃ j, v.label s (.held j) = some h ∧ keyAt (v.ring s) (coinAt s me) = (v.ring s).held j ∧ ¬ v.Stray s j ∧
        parties y = some (min s.2 j, max s.2 j) := by
    unfold coinAt at z ⊢
    split at z
    · exact .inr ⟨s.2, z, by rw [if_pos ‹_›]; rfl, fun t => q ⟨‹_›, t⟩, by rw [w, p, min_self, max_self]⟩
    · exact .inl ⟨(Option.some.inj z).symm, by rw [if_neg ‹_›]; rfl⟩
  refine ⟨s, ?_⟩
  rcases c with ⟨j, c⟩ | _ | _ | ⟨r, me, q, tid, got⟩ | _ | ⟨j | _, t⟩ | ⟨j | _, t, _⟩ | _ <;> simp only [firsts, reads, readAt] at m
  case link =>
    cases z : (v.ring s).sent r q <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨_, _, rfl, -⟩ := got_spec lab; exact absurd n (by simp [Steady.Shut])
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 lab; exact absurd n (by simp [Steady.Shut])
  case keep => obtain ⟨j, -, m⟩ := List.mem_map.1 m; cases m; exact (made lab).elim
  all_goals cases List.mem_singleton.1 m
  · refine .inr ⟨j, lab, rfl, even, ?_⟩
    rcases c with _ | _ | _
    exacts [congrArg some shape.1, congrArg some shape.1, by rw [shape.2, min_self, max_self, ← shape.1]; rfl]
  · exact coin shape even lab rfl
  · exact coin shape.1 (fun t => even (.inl t)) lab rfl
  · exact (made lab).elim
  · exact .inr ⟨j, lab, rfl, even, congrArg some (pair_ends shape.1)⟩
  · exact (made lab).elim
  · exact .inr ⟨j, lab, rfl, even, congrArg some (pair_ends shape.1)⟩
  · exact (made lab).elim
theorem even_of {N : Naming L kem} {i} {s : State N} (a : s.Fresh i x) : .odd ∉ warned s.l s.v x := fun m => by
  obtain ⟨p, t, z⟩ := List.append_of_mem m
  exact a.2 ⟨.odd, t ++ s.l, ⟨p, by simp [z]⟩, fun o => o.2, .inl (.inl rfl)⟩
variable (F) (g : Val L kem) (v) in
/-- A call changes the stored keys of a machine only if this machine keeps a share, or if keys are picked. -/
theorem held_turn (x) (a : Seat L) : let w := (turn F g x v).2
    (w.origin a = v.origin a ∧ (w.ring a).held = (v.ring a).held ∧ (w.ring a).hk = (v.ring a).hk ∧ w.start = v.start) ∨
    (∃ ek r rid handle share n, x = .key a ek (.keep r rid handle share n) ∧ w.origin a ≠ none ∧ (w.ring a).hk = (v.ring a).hk ∧ w.start = v.start ∧
      (w.ring a).held a.2 = look g v a .hk (.coinKey handle (record F a.2 share n (pairs g v a r rid)))) ∨ ∃ keys, x = .pick keys := by
  rcases x with ⟨b, ek, c⟩ | _ | _ | _ | _ <;> try exact .inl ⟨rfl, rfl, rfl, rfl⟩
  swap; · exact .inr (.inr ⟨_, rfl⟩)
  obtain ⟨-, p, -, -, q⟩ := turn_key F g v b ek c
  simp only [p, q, and_true]
  by_cases z : a = b
  · subst z
    rw [update_self]
    rcases c with _ | _ | _ | ⟨r, _, k, _⟩ | _ | _ | _ | _ <;> try exact .inl ⟨rfl, rfl, rfl⟩
    · refine .inl ⟨by simp only [turn, Vault.after]; split <;> rfl, ?_⟩
      simp only [ringed]; cases (v.ring a).sent r k <;> exact ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨_, _, _, _, _, _, rfl, by simp [turn, Vault.after], rfl, by simp [ringed]⟩)
  · refine .inl ⟨?_, by rw [update_of_ne z], by rw [update_of_ne z]⟩
    cases c <;> simp only [turn, Vault.after] <;> first | rfl | (split <;> rfl) | exact update_of_ne z ..
end

/-! ## The secrets hk and the dealt keys -/
variable (L kem) in
/-- Each key of the start is its own name. -/
abbrev dealtNames : Naming L kem where
  H := Early L
  may | .inl _, _ => True | .inr p, x => parties x = some p
  early _ f := f
  first := ⟨fun _ => none, fun η => some (endsOf η)⟩
  plant _ _ γ _ := γ
/-- The stores hold these names. -/
structure Dealt (s : State (dealtNames L kem)) : Prop where
  ghost : s.γ = (dealtNames L kem).first
  hk : ∀ a, (s.v.ring a).hk = s.f (.inl a)
  held : ∀ a j, s.v.origin a = none → a.1 = 0 → a ∉ s.v.fallen → (0, j) ∉ s.v.fallen → (s.v.ring a).held j = s.f (.inr (min a.2 j, max a.2 j))
  start : ∀ a j, a.1 = 0 → a ∉ s.v.fallen → (0, j) ∉ s.v.fallen → (s.v.start a).held j = s.f (.inr (min a.2 j, max a.2 j))
theorem dealt_laws (u) : Laws F 1 (dealtNames L kem) u (128 * (L.last + 1) + 1) where
  few x := by
    refine (card_le_card (t := univ.map Embedding.inl ∪ (parties x).toFinset.map Embedding.inr) ?_).trans ((card_union_le ..).trans ?_)
    · rintro (a | p) m
      · simp
      · simpa using (mem_filter.1 m).2
    · rw [card_map, card_map, card_univ]
      refine add_le_add (by simp [mul_comm]) ?_
      cases parties x <;> simp
  stays _ _ _ _ _ _ e := e
  fit₀ _ _ _ e := nomatch e
  fit _ _ _ _ _ _ _ _ _ _ _ e := e
  blind _ _ _ _ _ _ _ _ := rfl
  start e f η y z o := by
    obtain rfl : z = η := not_not.1 fun n => o (by simp [n])
    rfl
  drawn := .inl ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun φ => Eq.trans (by congr!) (mean_const ..).symm⟩
  covers g κ e f m n := by
    refine ⟨Dealt, ⟨rfl, fun _ => rfl, fun _ _ _ z _ _ => if_pos z, fun _ _ z _ _ => if_pos z⟩, fun s x a ⟨⟨Q, b⟩, _⟩ c o => ⟨?_, fun _ => ?_⟩⟩
    · have hk (t y) : s.Covers (.hk t) (s.v.ring t).hk y := ⟨.inl t, (a.hk t).symm, fun _ _ => trivial, (t, t), by rw [a.ghost]; rfl, .inl rfl⟩
      rintro (⟨h, k, y, m, i, p, -, q⟩ | ⟨t, _, _, _, _, _, _, -, -, _, q⟩)
      swap; · exact q (hk ..)
      obtain ⟨t, ⟨rfl, rfl⟩ | ⟨j, lab, rfl, st, z⟩⟩ := raw_held b o (even_of c) m i (by
        rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | _ | _ <;> simp [Steady.Shut] at p ⊢)
      · exact q (hk ..)
      simp only [Vault.label, Option.some.injEq] at lab
      have none' : s.v.origin t = none := by
        cases w : s.v.origin t; · rfl
        rw [w] at lab; subst lab; split at p <;> simp [Steady.Shut] at p
      obtain ⟨c', t⟩ := t
      obtain rfl : c' = 0 := by simpa [Vault.Stray, none'] using st
      have ends : h.ends = ((0, min t j), 0, max t j) := by
        subst lab; split
        · rename_i w; simp [Label.ends, show j = t from w]
        · rfl
      have up : (0, t) ∉ s.v.fallen ∧ (0, j) ∉ s.v.fallen := by
        rw [Vault.Hidden, ends] at i
        rcases le_total t j with w | w <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, w] at i
        exacts [i, i.symm]
      exact q ⟨.inr (min t j, max t j), (a.held _ j none' rfl up.1 up.2).symm, fun _ w => (parties_of w).trans z, _,
        by rw [a.ghost]; rfl, .inl ends.symm⟩
    · set g' : Val L kem := fun ρ => freely 1 g s (planted (freely 1 g s) x s, ρ)
      have old {t} (w : t ∉ (turn F g' x s.v).2.fallen) : t ∉ s.v.fallen := fun z => w ((turn_fallen ..).2 (.inl z))
      have pick {keys t j} (z : t.1 = 0) (w : t ∉ s.v.fallen) (w' : (0, j) ∉ s.v.fallen) :
          (picked (· ∈ s.v.fallen) keys t (s.v.start t)).held j = s.f (.inr (min t.2 j, max t.2 j)) :=
        (if_neg fun p => p.2 (iff_of_false w w')).trans (a.start t j z w w')
      refine ⟨a.ghost, fun t => ?_, fun t j p z w w' => ?_, fun t j z w w' => ?_⟩ <;>
        rcases held_turn F s.v g' x t with q | ⟨_, _, _, _, _, _, -, q⟩ | ⟨_, rfl⟩
      · exact q.2.2.1.trans (a.hk t)
      · exact q.2.1.trans (a.hk t)
      · exact (b.first t).2.1.trans (a.hk t)
      · exact (congrFun q.2.1 j).trans (a.held t j (q.1.symm.trans p) z (old w) (old w'))
      · exact absurd p q.1
      · exact pick z w w'
      · exact (congrArg (fun r => (r t).held j) q.2.2.2).trans (a.start t j z (old w) (old w'))
      · exact (congrArg (fun r => (r t).held j) q.2.2.1).trans (a.start t j z (old w) (old w'))
      · exact pick z w w'
theorem exists_one : Exists' 1 fun L _ => 128 * (L.last + 1) + 1 := fun _ _ _ F u => ⟨_, dealt_laws F u⟩

/-! ## The coin keys of new shares -/
variable (L kem) in
/-- The coin key of a machine is written at its point from the start. -/
abbrev coinNames : Naming L kem where
  H := Seat L
  may s x := parties x = some (s.2, s.2)
  early e _ := e
  first := ⟨fun | .own (.inr s) => some (s, 0) | _ => none, fun s => some (s, s)⟩
  plant _ _ γ _ := γ
theorem coin_point {z η c} (e : (coinNames L kem).first.W z = some (η, c)) : z = .own (.inr η) := by
  dsimp only at e; split at e <;> cases e; rfl
theorem coin_laws (u) : Laws F 2 (coinNames L kem) u (L.last + 1) where
  few x := by
    refine (card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_univ _) fun a p b q z => ?_).trans (by simp)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at p q
    exact Prod.ext z (Prod.mk.inj (Option.some.inj (p.symm.trans q))).1
  stays _ _ _ _ _ _ e := e
  fit₀ _ η _ e := ⟨_, rfl, .inl ⟨η, coin_point e, rfl, rfl⟩⟩
  fit _ _ _ _ _ _ _ _ _ _ _ e := e
  blind _ _ _ _ _ _ _ _ := rfl
  start _ _ _ _ _ o := absurd rfl o
  drawn := .inr ⟨fun _ _ => rfl, (· = (coinNames L kem).first), rfl, by
    rintro _ rfl
    refine ⟨fun _ _ _ _ _ p q => (coin_point p).trans (coin_point q).symm, fun z p => ?_, fun _ _ _ => ⟨rfl, fun _ => .inl rfl⟩⟩
    obtain ⟨⟨η, c⟩, p⟩ := Option.ne_none_iff_exists'.1 p
    exact .inl ⟨η, coin_point p, le_refl 1⟩⟩
  covers g κ e f m n := by
    refine ⟨fun s => s.γ = (coinNames L kem).first ∧ ∀ t, s.v.origin t ≠ none → (s.v.ring t).held t.2 = s.f t, ⟨rfl, fun _ z => absurd rfl z⟩,
      fun s x a ⟨⟨Q, b⟩, _⟩ c o => ⟨?_, fun _ => ⟨a.1, fun t p => ?_⟩⟩⟩
    · rintro (⟨h, k, y, m, i, p, p', q⟩ | ⟨t, _, _, _, _, _, _, -, p, -⟩)
      swap; · exact p (le_refl 1)
      obtain ⟨t, ⟨rfl, rfl⟩ | ⟨j, lab, rfl, -, z⟩⟩ := raw_held b o (even_of c) m i p
      · exact p' (le_refl 1)
      simp only [Vault.label, Option.some.injEq] at lab
      subst lab
      cases w : s.v.origin t <;> rw [w] at p p' q <;> split at p <;> simp [Steady.Shut, *] at p p'
      rename_i r; subst r
      exact q ⟨t, (a.2 t (by simp [w])).symm, fun _ r => (parties_of r).trans (by simpa using z), (t, t), by rw [a.1]; rfl, .inl (by simp [Label.ends])⟩
    · rcases held_turn F s.v (fun ρ => freely 2 g s (planted (freely 2 g s) x s, ρ)) x t with q | ⟨_, _, _, _, _, _, rfl, -, -, -, q⟩ | ⟨_, rfl⟩
      · exact (congrFun q.2.1 t.2).trans (a.2 t (q.1 ▸ p))
      · have up : t ∉ s.v.fallen := mt (b.fallen t).1 o.1.1
        refine q.trans ?_
        rw [look, peek, aim_shut (h := .hk t) rfl ⟨up, up⟩, worth, planted, a.1]
        simp [freely, reader, written, within, Steady.Shut, place, keyed, Option.filter]
        exact Rare.xor_zero _
      · exact absurd (congrFun (b.blank o.1.1).2.1 t) p
theorem exists_two : Exists' 2 fun L _ => L.last + 1 := fun _ _ _ F u => ⟨_, coin_laws F u⟩
end Graupel.Reshare.Moves.Named
