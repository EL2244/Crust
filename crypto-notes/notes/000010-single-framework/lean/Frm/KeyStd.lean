import Frm.KeyFlag
import Frm.KeyJoin
import Frm.EvJoin
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb X : Type}

/-- The old parties that were given the key, and whether a touch has succeeded. -/
noncomputable def simStdMoved (Pb : Type) (nw : Pt → Bool) :
    Simu (MvA Pt ⊕ SA Pt) (Option Pb ⊕ (Pb ⊕ Bool)) (SA Pt) (Pb ⊕ Bool) where
  τ := List Pt × Bool
  t0 := ([], false)
  step s q := match q with
    | .inl (.touch i) => if nw i = false ∧ i ∈ s.1 then (call .pub).map fun a =>
        (.inl (match a with | .inl p => some p | .inr _ => none), (s.1, true)) else .ret (.inl none, s)
    | .inl (.give i) => if s.2 = true ∧ nw i = true then (call (.give i)).map fun _ => (.inl none, s) else .ret (.inl none, s)
    | .inr (.give i) => if nw i = true then .ret (.inr (.inr true), (i :: s.1, s.2))
        else (call (.give i)).map fun a => (.inr a, (i :: s.1, s.2))
    | .inr a => (call a).map fun c => (.inr c, s)

structure MS (pub : X → Pb) (nw : Pt → Bool) (b : Bool) (c : Cache Pb X) (got : List Pt) (s : SSt Pt X) (t : List Pt × Bool)
    (u : SSt Pt X) : Prop where
  k : u.k = s.k
  slot : u.slot = s.slot
  handed : u.handed = s.handed
  old : t.1 = s.given
  flag : t.2 = b
  c0 : c 0 = none ∨ c 0 = some (pub s.k, s.k)
  set : b = true → c 0 = some (pub s.k, s.k)
  has : ∀ i ∈ got, c 0 = some (pub s.k, s.k)
  given : ∀ i, i ∈ u.given ↔ if nw i = true then i ∈ got else i ∈ s.given
theorem keep0 {c : Cache Pb X} {y : Pb × X} (h : c 0 = none ∨ c 0 = some y) : c.keep 0 y 0 = some y := by
  unfold Cache.keep; rcases h with h | h <;> simp [h, put]

/-- **The moved standard source realizes the standard source**: a move is a give. -/
theorem moved_std (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) (nw : Pt → Bool) :
    Realizes 0 (movedT nw (stdSrc gen pub D mk n)) (simStdMoved Pb nw) (stdSrc gen pub D mk n) := by
  refine Le.of_sim (fun a b => MS pub nw a.1 a.2.1.1 a.2.1.2 a.2.2 b.1 b.2) (fun f f' hf _ => ?_) ?_ ?_
  · refine le2 ((E_map _ _ _).trans ((E_map _ _ _).trans (E_map (fun k : X => ({ k := k } : SSt Pt X)) gen _)))
      ((E_map _ _ _).trans (E_map (fun k : X => ({ k := k } : SSt Pt X)) gen _)) (E_mono _ fun k => ?_)
    exact hf (false, ((fun _ => none, []), { k := k })) (([], false), { k := k })
      ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, nofun, nofun, fun i => by simp⟩
  · rintro ⟨b, ⟨c, got⟩, s⟩ ⟨t, u⟩ ⟨i, g⟩ h f f' hf _
    have h : MS pub nw b c got s t u := h
    refine le2 (E_map _ _ _) ((E_map _ _ _).trans (E_pure _ _)) ?_
    cases g with
    | zero =>
      have e := h.given i
      by_cases w : nw i = true
      · refine le2 (hi_new nw (stdSrc gen pub D mk n) i s (c, got) w _) rfl ?_
        rw [if_pos w] at e
        by_cases x : i ∈ got
        · simp only [if_pos x, if_pos (e.2 x), h.has i x, h.k]; exact hf _ (b, ((c, got), s)) (t, u) h
        · simp only [if_neg x, if_neg fun y => x (e.1 y)]; exact hf _ (b, ((c, got), s)) (t, u) h
      · refine le2 ((hi_old nw (stdSrc gen pub D mk n) i s (c, got) w _).trans (E_pure _ _)) rfl ?_
        rw [if_neg w] at e
        by_cases x : i ∈ s.given
        · have z := keep0 h.c0
          simp only [if_pos x, if_pos (e.2 x), keepO, z, h.k, Option.map_some, Option.isSome_some, if_true]
          exact hf _ (b, ((c.keep 0 (pub s.k, s.k), got), s)) (t, u) { h with c0 := .inr z, set := fun _ => z, has := fun _ _ => z }
        · simp only [if_neg x, if_neg fun y => x (e.1 y), keepO, Option.isSome_none, Bool.false_eq_true, if_false]
          exact hf _ (b, ((c, got), s)) (t, u) h
    | succ g =>
      refine le2 ((hi_src nw (stdSrc gen pub D mk n) i s (c, got) (Nat.succ_ne_zero g) _).trans (E_pure _ _)) rfl ?_
      simp only [h.handed, h.slot]; exact hf _ (b, ((c, got), s)) (t, u) h
  · rintro ⟨b, ⟨c, got⟩, s⟩ ⟨⟨old, fl⟩, u⟩ q h f f' hf _
    have h : MS pub nw b c got s (old, fl) u := h
    obtain rfl : old = s.given := h.old
    obtain rfl : fl = b := h.flag
    refine le2 (E_wrap _ _ _ _ _ _) (E_wrap _ _ _ _ _ _) ?_
    rcases q with (i | i) | a
    · refine le2 ((E_run_map _ _ _ _ _).trans ((adv_net (moved nw) (stdSrc gen pub D mk n) _ _ _).trans (E_wrap _ _ _ _ _ _))) rfl ?_
      simp only [moved, simStdMoved]
      by_cases w : nw i = true
      · rw [if_pos w, if_neg (by simp [w]), E_ret, E_ret]
        simp only [Option.isSome_none, Bool.or_false]; exact hf _ (fl, ((c, got), s)) ((s.given, fl), u) h
      · rw [if_neg w]
        refine le2 ((E_run_map _ _ _ _ _).trans ((E_read1 _ _ _ _ _ _).trans (E_pure _ _))) rfl ?_
        by_cases x : i ∈ s.given
        · have z := keep0 h.c0
          rw [if_pos (show nw i = false ∧ i ∈ s.given from ⟨by simpa using w, x⟩)]
          refine le2 rfl ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) ?_
          simp only [if_pos x, keepO, z, h.k, Option.map_some, Option.isSome_some, Bool.or_true]
          exact hf _ (true, ((c.keep 0 (pub s.k, s.k), got), s)) ((s.given, true), u)
            { h with flag := rfl, c0 := .inr z, set := fun _ => z, has := fun _ _ => z }
        · rw [if_neg (fun y : nw i = false ∧ i ∈ s.given => x y.2), E_ret]
          simp only [if_neg x, keepO, Option.isSome_none, Bool.or_false]; exact hf _ (fl, ((c, got), s)) ((s.given, fl), u) h
    · simp only [flagged, simStdMoved]
      cases fl with
      | false => rw [if_neg (by simp), if_neg (by simp), E_ret, E_ret]; exact hf _ (false, ((c, got), s)) ((s.given, false), u) h
      | true =>
        have z := h.set rfl
        rw [if_pos rfl]
        refine le2 ((E_run_map _ _ _ _ _).trans ((adv_net (moved nw) (stdSrc gen pub D mk n) _ _ _).trans
          ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)))) rfl ?_
        simp only [z, Option.isSome_some, if_true, true_and]
        by_cases w : nw i = true
        · rw [if_pos w]
          refine le2 rfl ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) ?_
          refine hf _ (true, ((c, i :: got), s)) ((s.given, true), { u with given := i :: u.given })
            { h with has := fun _ _ => z, given := fun j => ?_ }
          have e := h.given j
          by_cases v : nw j = true
          · simp only [if_pos v, List.mem_cons] at e ⊢; rw [e]
          · have : j ≠ i := fun y => v (y ▸ w)
            simp only [if_neg v, List.mem_cons, this, false_or] at e ⊢; exact e
        · rw [if_neg w, E_ret]
          refine hf _ (true, ((c, i :: got), s)) ((s.given, true), u) { h with has := fun _ _ => z, given := fun j => ?_ }
          have e := h.given j
          by_cases v : nw j = true
          · have : j ≠ i := fun y => w (y ▸ v)
            simp only [if_pos v, List.mem_cons, this, false_or] at e ⊢; exact e
          · simp only [if_neg v] at e ⊢; exact e
    · refine le2 ((E_run_map _ _ _ _ _).trans (adv_src (moved nw) (stdSrc gen pub D mk n) a (c, got) s _)) rfl ?_
      cases a with
      | pub =>
        refine le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) ?_
        simp only [h.k]; exact hf _ (fl, ((c, got), s)) ((s.given, fl), u) h
      | give i =>
        refine le2 (E_pure _ _) rfl ?_
        simp only [simStdMoved]
        by_cases w : nw i = true
        · rw [if_pos w, E_ret]
          refine hf _ (fl, ((c, got), { s with given := i :: s.given })) ((i :: s.given, fl), u) { h with old := rfl, given := fun j => ?_ }
          have e := h.given j
          by_cases v : nw j = true
          · simp only [if_pos v] at e ⊢; exact e
          · have : j ≠ i := fun y => v (y ▸ w)
            simp only [if_neg v, List.mem_cons, this, false_or] at e ⊢; exact e
        · rw [if_neg w]
          refine le2 rfl ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) ?_
          refine hf _ (fl, ((c, got), { s with given := i :: s.given })) ((i :: s.given, fl), { u with given := i :: u.given })
            { h with old := rfl, given := fun j => ?_ }
          have e := h.given j
          by_cases v : nw j = true
          · have : j ≠ i := fun y => w (y ▸ v)
            simp only [if_pos v, List.mem_cons, this, false_or] at e ⊢; exact e
          · simp only [if_neg v, List.mem_cons] at e ⊢; rw [e]
      | new g W =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _)) ?_
        simp only [stdSrc, h.slot, h.k]
        split
        · rw [E_map, E_map]
          exact E_mono _ fun x => hf _ (fl, ((c, got), { s with slot := put s.slot g (some (W, x)) }))
            ((s.given, fl), ⟨s.k, u.given, put s.slot g (some (W, x)), u.handed⟩) { h with k := rfl, slot := rfl }
        · rw [E_pure, E_pure]; exact hf _ (fl, ((c, got), s)) ((s.given, fl), u) h
      | hand g i =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _)) ?_
        simp only [stdSrc, h.slot, h.k, h.handed]
        split
        · rw [E_pure, E_pure]
          exact hf _ (fl, ((c, got), { s with handed := (g, i) :: s.handed }))
            ((s.given, fl), ⟨s.k, u.given, s.slot, (g, i) :: s.handed⟩) { h with k := rfl, slot := rfl, handed := rfl }
        · rw [E_pure, E_pure]; exact hf _ (fl, ((c, got), s)) ((s.given, fl), u) h

variable {O A' C' K L : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}
/-- **Resharing preserves F_open on the standard source.** -/
theorem reshare_std (e : Code K X O) {M : Dist X} (hM : Flip K M) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop)
    (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false) {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat}
    {R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A' C'} {σ}
    (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked M p).on (stdSrc gen pub D mk n)))) :
    Realizes δ (withResh e cor nw Q R)
      ((((σ.left _ _).right _ _).comp (simResh e M cor nw Q _ _)).comp ((simStdMoved Pb nw).right _ _))
      ((box (linBox K cor Q)).on (stdSrc gen pub D mk n)) :=
  ((reshare_moves e hM p cor nw Q hQ h).trans ((moved_std gen pub D mk n nw).under _)).mono (by grind)
end Frm.Key
