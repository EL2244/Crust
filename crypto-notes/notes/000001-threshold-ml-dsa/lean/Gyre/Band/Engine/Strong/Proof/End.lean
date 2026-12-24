import Gyre.Band.Engine.Strong.Proof.Step
import Gyre.Engine.Proof.StrongEnd
import Gyre.Engine.Proof.Padded
/-! # At the end: an opened signature was given -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset Polynomial
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Online (muOf)
open Gyre.Band (Shown)
open Gyre.Band.Circuit (outcome attempt_law)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces dOf Memory look Has name_unique range_getD)
open Gyre.Band.Released (Entry)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}
attribute [local irreducible] accepted third publicPart result

theorem value_eq (hp : p.Ok) (B : Basic band H E ω s) (hL : ¬ Lucky band H E ω s) (I : Inv band H E ω s) {sid V a}
    (h : (sid, V, a) ∈ s.first) : value H E ω s sid V =
      (List.range 1280).map fun i => ((sharing band H E ω sid V).1.front.2.1.map (eval 0)).getD i 0 := by
  obtain ⟨-, -, j, v, hj⟩ := I.first.2 _ _ _ h
  obtain ⟨x, hx, hV, hk, -⟩ := I.said _ _ _ hj
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  have all := ((I.honest n x hn).2.2.2 _ hM).2.2.2.2
  have V0 : V ≠ [] := by
    rintro rfl
    simp [skeleton, Plan.front] at hk
  have low := (I.onPoly _ _ _ hx V V0 (head_of_prefix hV V0)).2
  rw [kind_eq natural good ω] at hk
  unfold value
  dsimp only
  generalize hG : ({a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?} :
    Finset (Party p)) = G
  have at' : ∀ a ∈ G, sharesAt band H E ω s sid V a = (sharing band H E ω sid V).1.front.2.1.map (eval (point a)) := by
    intro a ha
    rw [← hG, mem_filter] at ha
    obtain ⟨-, hC, m, hm, y, hy, hyM, hh⟩ := ha
    obtain ⟨y', hy', e₁, e₂⟩ := all a hC m hm
    obtain rfl : y = y' := Option.some.inj ((Option.mem_def.1 hy).symm.trans hy')
    have mem : s.member sid a = some y := member_iff.2 ⟨m, hm, hy, e₁, e₂.trans ht, hyM⟩
    unfold sharesAt
    rw [(I.onPoly _ _ _ mem V V0 hh.symm).1]
    generalize (sharing band H E ω sid V).1 = c at hk
    cases c <;> first | rfl | simp [Plan.front] at hk
  have big : p.f < #G := by
    obtain ⟨u₁, -, u₃⟩ := I.used _ _ _ h
    obtain ⟨_, _, -, -, lk⟩ := B.used_view natural good hp hL h
    obtain ⟨D, hd, W, o, e, -⟩ := lk.shape
    have sub : (used band H E s sid).lockers ⊆ G := by
      intro a ha
      obtain ⟨-, y, hy, hp'⟩ := mem_filter.1 ha
      obtain ⟨m, h₁, h₂, h₃, -, h₅⟩ := member_spec hy
      rw [← hG, mem_filter]
      have ne : lockView band H E s sid ≠ [] := by rw [e]; simp
      exact ⟨mem_univ _, h₃ ▸ (I.honest m y h₂).1, m, h₁, y, h₂, h₅, (head_of_prefix hp' ne).symm.trans (head_of_prefix u₁ ne)⟩
    have := card_le_card sub
    have := u₃.trans (Nat.add_le_add_right ((card_filter_le _ _).trans hp.2.2.2) _)
    have := hp.2.1
    omega
  have deg : ∀ y ∈ (sharing band H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := by
    generalize (sharing band H E ω sid V).1 = c at hk low
    cases c <;> first | exact low.1 | simp [Plan.front] at hk
  refine List.map_congr_left fun i _ => ?_
  rw [sum_congr rfl fun a ha => by rw [at' a ha]]
  generalize (sharing band H E ω sid V).1.front.2.1 = l at deg
  by_cases hi : i < l.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact sum_weight_eval hp.1 G ((deg _ (List.getElem_mem hi)).trans_lt big)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
theorem given_of {g N π ω₂ s' z zl name i m σ e} (hp : p.Ok) (hh : Hopeful (Γ := band) H E g N π ω s)
    (hb : Beside (Γ := band) H E g ω ω₂ s s' z) (h : Tied H E g s z zl) (hi : (s.stored i name).isSome)
    (hg : s.born[g]? = some name.members) (he : e ∈ zl.2) (ho : e.opened) (hm : e.msg = m) (hs : e.sig = some σ) :
    Given H E ω s name m σ := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem he
  obtain ⟨sid, V, a, x, y⟩ := h.opened n e hn ho
  obtain ⟨name', w, B, M, V₀, o₁, o₂, o₃, j, e', rfl, rfl, r₃, ⟨i', r₄⟩, r₅, r₆, r₇, r₈, r₉, l, y₂, -⟩ := h.known _ _ _ x
  obtain rfl : e' = e := Option.some.inj (r₇.symm.trans hn)
  have I := hh.inv good hp
  obtain rfl : name' = name := name_unique I r₄ hi (Option.some.inj (r₃.symm.trans hg))
  have K := skel_of_natural (p := p) (H := H) (E := E) natural good
  rw [K.kind ω s _ i] at r₅
  rw [K.note ω s _ i] at r₆ r₈ r₉
  obtain ⟨_, V₁, _, c, -, -, -, hc, ec⟩ := (hb.cache _).1 y₂.mem
  injection ec with e₁ e₂
  injection e₂ with e₂ e₃
  subst e₁
  have := (mem_chain hc).2
  rw [← e₂, ← e₃, l, Plan.front_map] at this
  dsimp only at this
  have val := value_eq hp (hh.basic good hp) hh.not_lucky I y
  rw [← this, range_getD _ _ (third_length _)] at val
  cases hc : (node band H E ω s (.sign name' w B, M) i V₀).1 <;> rw [hc] at r₅ r₆ r₈ r₉ <;> try cases r₅
  exact ⟨w, B, M, i, V₀, _, _, _, o₁, o₂, o₃, j, hc, r₆, ⟨a, y⟩, r₈.trans hm, by rw [val, ← hs]; exact r₉⟩
end Gyre.Engine.BandStrong
