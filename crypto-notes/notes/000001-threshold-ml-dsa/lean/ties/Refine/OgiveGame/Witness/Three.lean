import Refine.OgiveGame.Witness.Table
/-! # Three signers: a win, and a party that answers each step -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Function
open Common hiding part fixed
open _root_.Ogive (Hash)
open _root_.Ogive.Three (State Checked vector)
open Rime.Live.Sign (mem_unif)
open Three
set_option maxRecDepth 4000
variable {Y : Three.Setup} (K : Calls Y) (h : Y.Fit)

theorem pure_mem {α : Type} (a : α) : a ∈ (PMF.pure a).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem map_mem {α β : Type} {p : PMF α} {a : α} (F : α → β) (h : a ∈ p.support) : F a ∈ (p.map F).support := (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
theorem bind_mem {α β : Type} {p : PMF α} {F : α → PMF β} {a b} (h : a ∈ p.support) (k : b ∈ (F a).support) : b ∈ (p.bind F).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, k⟩
def dealt₃ (a : Rho × Mat) : Hosted Y := ⟨{ State.start with dealt := true, key := some 0 }, keepers a (vector a.2 (0 : Y.Party → Pair)) 0, []⟩
include h in
theorem deal₃ (g a) : (some (image a.2 0), dealt₃ a) ∈ (host K g a (some 0) (.inr (.deal 0)) ⟨.start, keepers a 0 0, []⟩).support := by
  have z : update (0 : Y.Party → Pair) Y.u 0 = 0 := update_eq_self ..
  have c : Checked (Γ := Y.Γ) 0 := fun S _ e => by simpa [Ogive.Three.triple] using passes_zero h.row
  simp only [host, Ogive.Three.answer, State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, c, decide_true,
    if_true, Option.getD_some]
  exact map_mem _ (pure_mem _)
include h in
theorem wins₃ (G) : ∃ g A, Drawn g ∧ 0 < wins K g G A := by
  refine ⟨calm h, fun _ => .ask (.inr (.deal 0)) fun _ => .ret ([], ⟨take 48 Rime.Live.fine, 0, fun _ => false⟩), calm_drawn h,
    pos_iff_ne_zero.2 ?_⟩
  refine bind_mem (mem_unif 0) (bind_mem (piece_zero h.row) (bind_mem (bind_mem (deal₃ K h _ _) (pure_mem _)) ?_))
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨0, rfl, wins_calm G _ (by have := h.1.2; simp [Setup.τ, formOf] at this; omega)⟩).symm
theorem send₃ {g a x s i r y k l} (hi : i ≠ Y.u) (e : @Request.run (shake g) (K.φ g) (s.keepers i) r = (some y, k))
    (rest : ∀ s' : Hosted Y, s'.keepers i = k → Served (host K g a x) Answered l s') : Served (host K g a x) Answered (.inr (.send i r) :: l) s :=
  ⟨_, pure_mem _, by simp only [if_neg hi, e]; rfl, rest _ (by simp only [if_neg hi, e, update_self])⟩
theorem played₃ : Three.Played := fun Y K h hQ => by
  have f := h.1.2
  simp only [Setup.τ, formOf, if_true] at f
  have hN : 3 ≤ Y.N := by have c : ∀ ρ ∈ rows, ρ.n ≠ 0 → 3 ≤ ρ.n := by decide
                          exact f.2.1 ▸ c _ h.row f.1
  have hb : (Y.ρ.bits + 7) / 8 = 1 := (by decide : ∀ ρ ∈ rows, ρ.n ≠ 0 → (ρ.bits + 7) / 8 = 1) _ h.row f.1
  let S : Ogive.Three.Seats Y.Γ := Fin.castLE hN
  have hS : _root_.Ogive.Seated .three S := Fin.strictMono_castLE hN
  obtain ⟨q, hq⟩ : ∃ q, S q ≠ Y.u := by
    by_contra c; push Not at c
    exact absurd (seated_injective hS ((c 0).trans (c 1).symm)) (by decide)
  let g := calm h; let a : Rho × Mat := (0, 0); let named : Ogive.Three.Named Y.Γ := ⟨0, 0⟩
  have ex : S q ≠ Y.Γ.u ∧ ∃ p, S p = S q := ⟨hq, q, rfl⟩
  have pq : ex.2.choose = q := seated_injective hS ex.2.choose_spec
  let k := keepers a (vector a.2 (0 : Y.Party → Pair)) 0 (S q); let φ := K.φ g 0
  let P := pooled (Y := Y) 0 0 S q 16 [k.s.link φ (S (q + 1) + 1) (bits (0 : Hash)), k.s.link φ (S (q + 2) + 1) (bits (0 : Hash))]
    [k.s.triple (seats S) (S (q + 2) + 1), k.s.triple (seats S) (S (q + 1) + 1)] (k.s.common φ (bits (0 : Hash)) (seats S)) (upTo 16 (kit g 0 S named q))
  have kp : (k.keep P).1 = ⟨k.s, [P], [], [], [], [P.id]⟩ := by
    rw [Keeper.keep, if_pos ⟨rfl, rfl, List.not_mem_nil, show 0 < 16 by decide, show 0 < 2 ^ 16 by decide⟩]; rfl
  obtain ⟨x₁, b₂, b₃, r₀, r₁, r₃, K₁, K₂, K₃, P', d1, mu, y, e₀, e₁, e₂, e₃, ld, pp, pc, pk, -⟩ :=
    to_list (K.reads g 0 (calm_drawn h)) 0 _ (s := k.s) (a := P) (p := q) [P.id] hS ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, show 1 ≤ 16 by decide, rfl⟩
      ⟨List.cons_ne_nil _ _, fun G m => by
        rcases List.mem_pair.1 m with rfl | rfl <;> exact let ⟨key, e⟩ := link_eq h ⟨rfl, rfl⟩ _ 0; ⟨key, _, e⟩⟩ (k := 0) rfl
  letI := shake g
  obtain ⟨b₄, P'', l, r₄, i₄, l₁, l₂, l₃, l₄, e₄⟩ := score_ok φ (s := k.s) (a := P') (n := [P.id]) rfl (pp ▸ q.2) pc (by rw [pk]; simp [P, pooled, upTo])
    ld mu y fun coin lc => picks (K.reads g 0 (calm_drawn h)) 0 _ lc ld _ _
  have li : l.id.length = 16 := by simp [l₁, nameOf, ld]
  obtain ⟨b₅, l', r₅, m₁, m₂, m₃, e₅⟩ := release_ok (K.φ g 1) (s := k.s) (a := P'') (n := [P.id]) rfl hb li ⟨l₂.trans i₄.symm, l₃, l₄⟩
  obtain ⟨b₆, K₆, e₆⟩ := reclaim_ok (s := k.s) (a := P'') (n := [P.id]) (m₁ ▸ li) ⟨m₂, m₃⟩
  refine ⟨g, a, some 0, piece_zero h.row, calm_drawn h, S, 0, named, S q, ([head P, head P ++ x₁, b₂, b₃, b₄, b₅, b₆][·]!), _, deal₃ K h g a, trivial, ?_⟩
  have sz : Ogive.Three.Sized S 16 16 := ⟨hS, by decide⟩
  refine ⟨_, map_mem _ (by
    simp only [Ogive.Three.answer, dealt₃, Option.isSome_some, sz, and_self, if_true]
    exact bind_mem (mem_unif 0) (pure_mem _)), trivial, _, map_mem _ (by
    simp only [Ogive.Three.answer, State.start, update_self, Option.orElse_eq_orElse, Option.orElse_none, Option.filter,
      Option.isNone_none, Nat.zero_add, show (16 ≤ Y.Γ.Qa) from hQ, and_self, decide_true, if_true, Option.elim_some]
    exact bind_mem (mem_unif 0) (pure_mem _)), trivial, _, pure_mem _, trivial, ?_⟩
  simp only [keeping, update_self, dif_pos ex, pq, Option.elim_some]
  refine send₃ K hq (k := K₁) (by simp only [update_self]; erw [kp]; simp only [Request.run, List.getElem!_cons_zero]; erw [e₀]; simp [said]; rfl) fun s k => ?_
  refine send₃ K hq (k := K₂) (by rw [k]; exact congrArg said e₁) fun s k => ?_
  refine send₃ K hq (k := K₃) (by rw [k]; exact congrArg done e₂) fun s k => ?_
  refine send₃ K hq (by rw [k]; exact congrArg said e₃) fun s k => ?_
  refine send₃ K hq (by rw [k]; exact congrArg said e₄) fun s k => ?_
  refine send₃ K hq (by rw [k]; exact congrArg said e₅) fun s k => ?_
  exact send₃ K hq (by rw [k]; exact congrArg done e₆) fun _ _ => trivial
end Refine.Ogive.Play.Lives
