import Frm.PubSeedDef
import Frm.KeyReshA
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Key
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
attribute [local irreducible] Dist.bind

def truth (s : Sig.SSt Pt X) : Nat → Sig.Pub Pt Y × X
  | 0 => (.key (S.φ s.x), s.x)
  | g + 1 => (.slot ((s.sets g).getD []) none, s.ks.getD g 0)
structure Seeded (p : PSt Pt (Sig.Pub Pt Y) X) (s : Sig.SSt Pt X) (t : SeedSt Pt Y) (u : Sig.SSt Pt X) : Prop where
  x : u.x = s.x
  ks : u.ks = s.ks
  given : u.given = s.given
  sets : u.sets = s.sets
  tsets : t.sets = s.sets
  thand : t.hand = s.hand
  seen : t.seen = p.seen
  taken : t.taken = p.taken
  c : ∀ g z, p.c g = some z → z = truth S s g ∧ (g ≠ 0 → s.sets (g - 1) ≠ none)
  img : ∀ g, s.sets g ≠ none → t.img g = Sig.shown S even s.ks g
  inW : ∀ g i, (g, i) ∈ s.hand → ∃ W, s.sets g = some W ∧ i ∈ W
  pos : ∀ g ∈ p.seen, g ≠ 0
  hand : ∀ g i, (g, i) ∈ u.hand ↔ (g, i) ∈ s.hand ∧ (even g = true → (i, g + 1) ∈ p.taken)
variable {S} {p : PSt Pt (Sig.Pub Pt Y) X} {s u : Sig.SSt Pt X} {t : SeedSt Pt Y}
theorem Seeded.keep (h : Seeded S p s t u) {g} (k : g ≠ 0 → s.sets (g - 1) ≠ none) :
    p.c.keep g (truth S s g) g = some (truth S s g) ∧ Seeded S { p with c := p.c.keep g (truth S s g) } s t u := by
  unfold Cache.keep
  cases e : p.c g with
  | some z => simp only [Option.isSome_some, if_true]; exact ⟨by rw [e, (h.c g z e).1], h⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine ⟨by simp [put], { h with c := fun g' z y => ?_ }⟩
    dsimp only [put] at y; split at y
    · next q => cases y; subst q; exact ⟨rfl, k⟩
    · exact h.c g' z y
theorem Seeded.some (h : Seeded S p s t u) {g i} (m : (g, i) ∈ s.hand) : g + 1 ≠ 0 → s.sets (g + 1 - 1) ≠ none := fun _ e => by
  obtain ⟨W, a, -⟩ := h.inW g i m; rw [Nat.add_sub_cancel, a] at e; cases e

variable (S) (n : Nat)
theorem src_hon (sh) (s : Sig.SSt Pt X) (q G) : ((src S sh n).hon s q).E G = G ((match q.2 with
    | 0 => if q.1 ∈ s.given then some (.key (S.φ s.x), s.x) else none
    | g + 1 => if (g, q.1) ∈ s.hand then some (.slot ((s.sets g).getD []) (Sig.shown S sh s.ks g), s.ks.getD g 0) else none), s) :=
  E_pure _ _
theorem src_hand (sh) (s : Sig.SSt Pt X) {g i} (h : ∃ W, s.sets g = some W ∧ i ∈ W) (G) :
    (((call (.hand g i)).map fun _ => ()).run (src S sh n).adv s).E G = G ((), { s with hand := (g, i) :: s.hand }) :=
  (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((E_pure _ _).trans (by simp only [if_pos h])))

theorem read_hid (c : Cache (Sig.Pub Pt Y) X) (s : Sig.SSt Pt X) (i g) (G) : ((read1 c i g).run (src S (fun _ => false) n).hon s).E G =
    G (keepO c g (match g with
      | 0 => if i ∈ s.given then some (truth S s 0) else none
      | g + 1 => if (g, i) ∈ s.hand then some (truth S s (g + 1)) else none), s) :=
  (Key.E_read1 _ _ _ _ _ _).trans ((src_hon S n _ s _ _).trans (by cases g <;> rfl))
theorem src_adv (sh) (s : Sig.SSt Pt X) (q G) : ((src S sh n).adv s q).E G = G (match q with
    | .pub => (some (S.φ s.x), s)
    | .give i => (none, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.sets g = none then (Sig.shown S sh s.ks g, { s with sets := put s.sets g (some W) }) else (none, s)
    | .hand g i => if ∃ W, s.sets g = some W ∧ i ∈ W then (none, { s with hand := (g, i) :: s.hand }) else (none, s)) := E_pure _ _

/-- With the images opened before the input, the source that shows none realizes the source that shows them at new. -/
theorem shown_drawn : Realizes 0 (mapSrc (seedView Pt X Y).f (seedView Pt X Y).pr ((shown (nonces S) 0).on (src S (fun _ => false) n)))
    (simSeed Pt X Y n) (src S even n) := by
  refine Le.of_sim (fun a b => Seeded S a.1 a.2 b.1 b.2) (fun f f' hf _ => ?_) ?_ ?_
  · refine le2 (E_map _ _ _) (E_map _ _ _) ?_
    refine le2 (E_bind _ _ _) (E_bind _ _ _) (E_mono _ fun x => le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun ks => ?_))
    exact hf ({}, { x := x, ks := ks }) ({}, { x := x, ks := ks })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, fun _ e => absurd rfl e, nofun, nofun, by simp⟩
  · rintro ⟨p, s⟩ ⟨t, u⟩ ⟨i, g⟩ h f f' hf0 _
    have hf : ∀ {a p s t u}, Seeded S p s t u → f (a, (p, s)) ≤ f' (a, (t, u)) := fun h => hf0 _ _ _ h
    have h : Seeded S p s t u := h
    refine le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) ((E_map _ _ _).trans (src_hon S n even u _ _)) ?_
    cases g with
    | zero =>
      simp only [shown, nonces, Option.isSome_none, Bool.false_eq_true, false_and, if_false, h.given, h.x]
      refine le2 ((E_run_map _ _ _ _ _).trans (read_hid S n _ s _ _ _)) rfl ?_
      dsimp only; split
      · obtain ⟨a, b⟩ := h.keep (g := 0) fun e => absurd rfl e
        simp only [keepO, Cache.val, a, Option.map_some, Option.getD_some, Option.map_none, seedView]
        exact hf b
      · exact hf h
    | succ g =>
      have e := h.hand g i
      simp only [shown]
      split
      · next c =>
        have ev : even g = true := by have := c.1; simp only [nonces] at this; split at this <;> simp_all
        rw [E_ret, if_neg fun y => c.2 ((e.1 y).2 ev)]; exact hf h
      · next c =>
        have e : (g, i) ∈ u.hand ↔ (g, i) ∈ s.hand := e.trans ⟨And.left, fun y => ⟨y, fun ev => Classical.not_not.1 fun z =>
          c ⟨by simp [nonces, ev], z⟩⟩⟩
        refine le2 ((E_run_map _ _ _ _ _).trans (read_hid S n _ s _ _ _)) rfl ?_
        simp only [e, h.sets, h.ks]
        split
        · next m =>
          obtain ⟨a, b⟩ := h.keep (h.some m)
          simp only [keepO, Cache.val, Sig.shown, a, Option.map_some, Option.getD_some, nonces]
          cases even g <;> simp only [Bool.false_eq_true, if_false, if_true, Option.map_none, Option.map_some, seedView, a,
            Option.getD_some, Cache.val] <;> exact hf b
        · exact hf h
  · rintro ⟨p, s⟩ ⟨t, u⟩ q h f f' hf0 _
    have hf : ∀ {a p s t u}, Seeded S p s t u → f (a, (p, s)) ≤ f' (a, (t, u)) := fun h => hf0 _ _ _ h
    have h : Seeded S p s t u := h
    refine le2 rfl (E_wrap _ _ _ _ _ _) ?_
    rcases q with (⟨i, _ | g⟩ | ⟨i, g⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩)
    · exact le2 ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))) (E_ret _ _ _ _) (hf h)
    · refine le2 ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _)) rfl ?_
      simp only [shown, nonces, simSeed, h.thand]
      cases ev : even g with
      | false => simp only [Bool.false_eq_true, if_false, false_and, E_ret]; exact hf h
      | true =>
        simp only [if_true, true_and, readAll]
        refine le2 ((E_run_map _ _ _ _ _).trans ((E_run_bind _ _ _ _ _).trans (read_hid S n _ s _ _ _))) rfl ?_
        by_cases m : (g, i) ∈ s.hand
        · obtain ⟨a, b⟩ := h.keep (h.some m)
          simp only [if_pos m, keepO, Sig.shown, a, Option.map_some, Option.isSome_some, if_true, E_ret,
            Cache.val, Option.getD_some, show t.img g = _ from h.img g (h.some m (Nat.succ_ne_zero g)), ev]
          exact hf { b with
            thand := rfl, seen := congrArg (_ :: ·) h.seen
            pos := fun g' y => (List.mem_cons.1 y).elim (fun z => z ▸ Nat.succ_ne_zero g) (h.pos g') }
        · simp only [if_neg m, keepO, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]; exact hf h
    · refine le2 ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))) rfl ?_
      simp only [simSeed, h.seen, h.thand]
      by_cases m : g ∈ p.seen
      · obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := h.pos g m; omega⟩
        simp only [if_pos m, Nat.add_sub_cancel]
        refine le2 (congrArg (fun z => f (.inl none, (z, s))) (if_pos m)) (E_run_map _ _ _ _ _) ?_
        by_cases k : (g, i) ∈ s.hand
        · rw [if_pos k]
          refine le2 rfl (src_hand S n even u (h.sets ▸ h.inW g i k) _) ?_
          refine hf { h with thand := rfl, seen := rfl, taken := congrArg (_ :: ·) h.taken, hand := fun g' j => ?_ }
          have := h.hand g' j
          simp only [List.mem_cons, Prod.mk.injEq, this]; grind
        · rw [if_neg k, E_ret]
          refine hf { h with thand := rfl, seen := rfl, taken := congrArg (_ :: ·) h.taken, hand := fun g' j => ?_ }
          have := h.hand g' j
          simp only [List.mem_cons, Prod.mk.injEq, this]; grind
      · simp only [if_neg m, E_ret]; exact le2 (congrArg (fun z => f (.inl none, (z, s))) (if_neg m)) rfl (hf h)
    · refine le2 ((E_map _ _ _).trans (src_adv S n _ s _ _)) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (src_adv S n _ u _ _))) ?_
      simp only [h.x]; exact hf h
    · refine le2 ((E_map _ _ _).trans (src_adv S n _ s _ _)) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (src_adv S n _ u _ _))) ?_
      dsimp only
      exact hf { h with given := congrArg (_ :: ·) h.given }
    · refine le2 ((E_map _ _ _).trans (src_adv S n _ s _ _)) rfl ?_
      simp only [simSeed, h.tsets]
      by_cases c : g < n ∧ s.sets g = none
      · simp only [if_pos c]
        refine le2 rfl ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (src_adv S n _ u _ _))) ?_
        simp only [h.sets, h.ks, if_pos c, show Sig.shown S (fun _ => false) s.ks g = none from rfl]
        have ne : ∀ k, s.sets k ≠ none → put s.sets g (some W) k = s.sets k := fun k y => if_neg fun e : k = g => y (e ▸ c.2)
        refine hf { h with ks := rfl, sets := rfl, tsets := rfl, c := fun k z y => ?_, img := fun k y => ?_, inW := fun k j y => ?_ }
        · obtain ⟨a, b⟩ := h.c k z y
          cases k with
          | zero => exact ⟨a, fun e => absurd rfl e⟩
          | succ k =>
            have := ne k (b (Nat.succ_ne_zero k))
            exact ⟨by simp only [truth, this]; exact a, fun e => by rw [Nat.add_sub_cancel]; dsimp only; rw [this]; exact b e⟩
        · dsimp only [put] at y ⊢; split
          · next e => subst e; rfl
          · next e => rw [if_neg e] at y; exact h.img k y
        · obtain ⟨V, a, b⟩ := h.inW k j y
          exact ⟨V, (ne k (by rw [a]; nofun)).trans a, b⟩
      · simp only [if_neg c, E_ret]; exact hf h
    · refine le2 ((E_map _ _ _).trans (src_adv S n _ s _ _)) rfl ?_
      simp only [simSeed, h.tsets, h.taken]
      by_cases c : ∃ W, s.sets g = some W ∧ i ∈ W
      · have iw : ∀ k j, (k, j) ∈ (g, i) :: s.hand → ∃ W, s.sets k = some W ∧ j ∈ W := fun k j y =>
          (List.mem_cons.1 y).elim (fun e => by cases e; exact c) (h.inW k j)
        simp only [if_pos c]
        refine le2 rfl (E_run_map _ _ _ _ _) ?_
        by_cases k : even g = true → (i, g + 1) ∈ p.taken
        · rw [if_pos k]
          refine le2 rfl (src_hand S n even u (h.sets ▸ c) _) ?_
          refine hf { h with tsets := rfl, taken := rfl, thand := congrArg (_ :: ·) h.thand, inW := iw, hand := fun g' j => ?_ }
          have := h.hand g' j
          simp only [List.mem_cons, Prod.mk.injEq, this]; grind
        · rw [if_neg k, E_ret]
          refine hf { h with tsets := rfl, taken := rfl, thand := congrArg (_ :: ·) h.thand, inW := iw, hand := fun g' j => ?_ }
          have := h.hand g' j
          simp only [List.mem_cons, Prod.mk.injEq, this]; grind
      · simp only [if_neg c, E_ret]; exact hf h

end Frm.Pub
