-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDrawMember`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C C₂ : Crowd G} {i j : Party G}
  {d : Transcript G} {n n' : Noise G} {k : ℕ} {v : Vals}

def Near (no : ℕ) (n n' : Noise G) : Prop := (∀ m ≠ no, nth n' m = nth n m) ∧ ∀ c : Fin 8, 5 ≤ c.val → nth n' no c = nth n no c
theorem Near.high {no : ℕ} (h : Near no n n') (m : ℕ) {c : Fin 8} (hc : 5 ≤ c.val) : nth n' m c = nth n m c := by
  by_cases e : m = no
  exacts [e ▸ h.2 c hc, by rw [h.1 m e]]
theorem Near.mask {no : ℕ} (h : Near no n n') (cs : List (Crowd G)) : Tags.mask s Γ cs n' = Tags.mask s Γ cs n := by
  funext m; simp only [Tags.mask, h.high m (c := 5) le_rfl]
theorem coin_drawn (C₂ : Crowd G) : coinDigest (drawnState w s C d k v) C₂ = coinDigest s C₂ := rfl
theorem fill_make {t : Task G} {ρ} (m : t = .keygen ρ) (y : Vals) (o : OutputShares) : fill t j y o = o := by subst m; rfl
theorem gap_some {cs : List (Crowd G)} {m : ℕ} (h : cs[m]? = some C) : (realGap s Γ cs n).pre m = Γ.pre m (loc s C Γ n) ∧ ∀ j,
    (realGap s Γ cs n).post m j = if Tests C then filled s C Γ (loc s C Γ n) j - lump C.t (notes s m + mend s C Γ (loc s C Γ n)) j else 0 := by
  refine ⟨?_, fun j => ?_⟩ <;> simp only [realGap, h, Option.elim]
theorem gap_none {cs : List (Crowd G)} {m : ℕ} (h : cs[m]? = none) : (realGap s Γ cs n).pre m = 0 ∧ ∀ j, (realGap s Γ cs n).post m j = 0 := by
  refine ⟨?_, fun j => ?_⟩ <;> simp only [realGap, h, Option.elim]
variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (hk : k ∈ Icc 3 5) (un : drew s C.no k = none)
  (near : Near C.no n n')
include good hC ht hk un near in
theorem other_drawn (h₂ : C₂ ∈ crowds s w ds) (t₂ : Tests C₂) (ne : C₂.no ≠ C.no) : let s' := drawnState w s C d k v
    loc s' C₂ Γ n = loc s C₂ Γ n' ∧ mend s' C₂ Γ = mend s C₂ Γ ∧ filled s' C₂ Γ = filled s C₂ Γ := by
  have b := base_other (d := d) (v := v) good hC hk ht h₂ t₂ ne
  have f (d') : first (drawnState w s C d k v) C₂ d' = first s C₂ d' := by rw [first, b]; rfl
  have N : notes (drawnState w s C d k v) C₂.no = notes s C₂.no := by
    rw [notes_drawn hk un, Pi.add_apply, Pi.single_eq_of_ne ne, add_zero]
  have D {m : ℕ} (h : m ≠ 0) : drew (drawnState w s C d k v) C₂.no m = drew s C₂.no m := drew_else h (.inl ne)
  refine ⟨?_, funext fun x => ?_, funext₂ fun x j => ?_⟩
  · simp only [loc, coin_drawn, f, N, D (m := 3) (by decide), D (m := 4) (by decide), D (m := 5) (by decide), near.1 _ ne,
      near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide)]
  · simp only [mend, coin_drawn, N, D (m := 5) (by decide)]
  · simp only [filled, keyGap, b]
include good hC ht hk in
theorem filled_drawn (x : Loc) : filled (drawnState w s C d k v) (turned v C) Γ x = filled s C Γ x := by
  funext j
  have e (s : State G) : filled s (turned v C) Γ x j = filled s C Γ x j := rfl
  rw [e, filled, filled]
  rcases ht.cases with ⟨ρ, m⟩ | ⟨S, y, ρ, m⟩
  · rw [fill_make m, fill_make m]
  · rw [keyGap, keyGap, drew_kept (by have := mem_Icc.1 hk; omega) (.inl ((good.hid hC ht).hand (new_hand (good.ok hC) m)).1)]
include hG good hC ht hk un near in
theorem member_drawn (un5 : drew s C.no 5 = none) (hl : loc (drawnState w s C d k v) (turned v C) Γ n = loc s C Γ n')
    (hm : mend (drawnState w s C d k v) (turned v C) Γ (loc s C Γ n') = 0) :
    member (drawnState w s C d k v) Γ w ds n = member s Γ w ds n' := by
  have M := (mask_drawn (d := d) (v := v) (n := n) good hk un).trans (near.mask _).symm
  have base := fun x hx => base_rec (C := C) (d := d) (v := v) (x := x) good hk hG hx
  have get := crowds_drawn (d := d) (v := v) good hk un
  have N := notes_drawn (w := w) (d := d) (v := v) hk un
  have other := fun C₂ h₂ t₂ ne => other_drawn (d := d) (v := v) (C₂ := C₂) good hC ht hk un near h₂ t₂ ne
  have fd := filled_drawn (d := d) (v := v) good hC ht hk
  have runs : (drawnState w s C d k v).runs = s.runs.map (shift w (Pi.single C.no v)).run := rfl
  have recs : (drawnState w s C d k v).stored = s.stored := (congrArg State.stored (shift_state w (Pi.single C.no v) s) :)
  have rest : ∀ a b, ({ drawnState w s C d k v with runs := a, stored := b, fast.drawn := [] } : State G) =
    { s with runs := a, stored := b, fast.drawn := [] } := fun _ _ => rfl
  generalize drawnState w s C d k v = s' at *
  have both (m : ℕ) : (realGap s' Γ (crowds s' w ds) n).pre m = (realGap s Γ (crowds s w ds) n').pre m ∧ ∀ j,
      lump (taskAt w m) ((Pi.single C.no v : ℕ → Vals) m) j + (realGap s' Γ (crowds s' w ds) n).post m j =
        (realGap s Γ (crowds s w ds) n').post m j := by
    have get := get m
    by_cases c : m = C.no
    · subst c
      rw [good.at hC, Pi.single_eq_same, Option.map_some] at get
      obtain ⟨a1, a2⟩ := gap_some (s := s') (Γ := Γ) (n := n) get
      obtain ⟨b1, b2⟩ := gap_some (s := s) (Γ := Γ) (n := n') (good.at hC)
      refine ⟨by rw [a1, b1, hl], fun j => ?_⟩
      rw [a2, b2, if_pos ht, if_pos (show Tests (turned v C) from ht), hl, hm, fd, mend_none un5, N, Pi.add_apply, Pi.single_eq_same,
        add_zero, add_zero, good.task hC, show (turned v C).t = C.t from rfl, lump_add, Pi.add_apply]
      abel
    · rw [Pi.single_eq_of_ne c] at get ⊢
      rw [lump_zero]
      cases e : (crowds s w ds)[m]? with
      | none =>
        rw [e] at get
        exact ⟨(gap_none get).1.trans (gap_none e).1.symm, fun j => by rw [(gap_none get).2, (gap_none e).2]; exact add_zero _⟩
      | some C₂ =>
        have h₂ := List.mem_of_getElem? e
        obtain rfl : C₂.no = m := (good.well.tidy.crowds.2 _ _ e).1
        rw [e, Option.map_some, turned_zero] at get
        obtain ⟨a1, a2⟩ := gap_some (s := s') (Γ := Γ) (n := n) get
        obtain ⟨b1, b2⟩ := gap_some (s := s) (Γ := Γ) (n := n') e
        by_cases t₂ : Tests C₂
        · obtain ⟨e1, e2, e3⟩ := other C₂ h₂ t₂ c
          refine ⟨by rw [a1, b1, e1], fun j => ?_⟩
          rw [a2, b2, e1, e2, e3, N, Pi.add_apply, Pi.single_eq_of_ne c, add_zero, Pi.zero_apply, zero_add]
        · have z := good.hides C₂ h₂
          rw [if_neg t₂] at z
          exact ⟨by rw [a1, b1, z]; rfl, fun j => by rw [a2, b2, if_neg t₂, if_neg t₂]; exact add_zero _⟩
  have keys : ∀ x ∈ s.stored, (realGap s' Γ (crowds s' w ds) n).recs x.2.1.keyNo = (realGap s Γ (crowds s w ds) n').recs x.2.1.keyNo := fun x hx => by
    simp only [realGap, keyGap, near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide), base x hx]
  simp only [member, ideal, M]
  generalize realGap s' Γ (crowds s' w ds) n = R' at both keys
  generalize realGap s Γ (crowds s w ds) n' = R at both keys
  generalize mask s Γ (crowds s w ds) n' = ε
  refine Prod.ext (world_congr fun m _ => (both m).1) (Prod.ext ?_ rfl)
  rw [shift_state, shift_state]
  simp only [Gap.state, runs, recs, List.map_map]
  have e1 : s.runs.map (R'.run ∘ (shift w ε).run ∘ (shift w (Pi.single C.no v)).run) = s.runs.map (R.run ∘ (shift w ε).run) :=
    List.map_congr_left fun b _ => by
      simp only [comp, Gap.run, ← (both b.own.1).2 b.party, shift]
      congr 2; abel
  have e2 : (s.stored.map fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • R'.recs x.2.1.keyNo)) =
      s.stored.map fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • R.recs x.2.1.keyNo) := List.map_congr_left fun x hx => by rw [keys x hx]
  rw [e1, e2]
  exact rest _ _
end MoulinHelped.Adaptive.Tags
