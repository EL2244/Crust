import Gyre.Band.Reshare.Strong.Proof.Step
/-! # At the end: an opened signature was given -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw Reduce.unif_key)
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin keyVec opensFrom Valid)
open Gyre.Band.Engine (band openings good)
open Gyre.Engine.Strong (fed pieces keyOf dOf twin_trans front_three range_getD)
open Gyre.Engine.BandStrong (Draw publicPart parts accepted result third views fulls entries results Late Two' lateHost askView serve_views
  set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length)
open Gyre.Reshare.Strong (keyOnly Memory look Has look_cons has_cons twin_free mark_first game_calls')
open Gyre.Band.Released (Entry openAt)
open Gyre.Engine (mem_chain)
open Polynomial
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}
attribute [local irreducible] accepted third publicPart result

theorem value_eq (B : Basic band H E ω s) (hL : ¬ Lucky band H E ω s) (I : Inv band H E ω s) {sid : Sid p} {V a} (fit : sid.1.Fit)
    (h : (sid, V, a) ∈ s.first) : value H E ω s sid V =
      (List.range 1280).map fun i => ((sharing band H E ω sid V).1.front.2.1.map (eval 0)).getD i 0 := by
  obtain ⟨-, -, j, v, hj⟩ := I.first.2 _ _ _ h
  obtain ⟨x, hx, hV, hk, -⟩ := I.said _ _ _ hj
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  obtain ⟨-, -, ok, -, -, hon⟩ := I.honest n x hn
  obtain ⟨-, -, sub₀, -, -, all⟩ := hon _ hM
  rw [ht] at ok sub₀
  have V0 : V ≠ [] := by
    rintro rfl
    simp [skeleton, Plan.front] at hk
  have low := (I.onPoly _ _ _ fit hx V V0 (head_of_prefix hV V0)).2
  rw [kind_eq good ω] at hk
  unfold value
  dsimp only
  generalize hG : ({a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?} :
    Finset (Party p)) = G
  have at' : ∀ a ∈ G, sharesAt band H E ω s sid V a = (sharing band H E ω sid V).1.front.2.1.map (eval (sid.1.com.point a)) := by
    intro a ha
    rw [← hG, mem_filter] at ha
    obtain ⟨-, hC, m, hm, y, hy, hyM, hh⟩ := ha
    obtain ⟨y', hy', e₁, e₂⟩ := all a hC m hm
    obtain rfl : y = y' := Option.some.inj ((Option.mem_def.1 hy).symm.trans hy')
    have mem : s.member sid a = some y := member_iff.2 ⟨m, hm, hy, e₁, e₂.trans ht, hyM⟩
    unfold sharesAt
    rw [(I.onPoly _ _ _ fit mem V V0 hh.symm).1]
    generalize (sharing band H E ω sid V).1 = c at hk
    cases c <;> first | rfl | simp [Plan.front] at hk
  have inside : G ⊆ sid.1.com.members := fun a ha => by
    rw [← hG, mem_filter] at ha
    obtain ⟨-, -, m, hm, -⟩ := ha
    exact sub₀ a (by rw [Option.mem_def.1 hm]; rfl)
  have big : sid.1.com.f < #G := by
    obtain ⟨u₁, -, u₃⟩ := I.used _ _ _ fit h
    obtain ⟨_, _, -, -, -, lk⟩ := B.used_view good hL fit h
    obtain ⟨D, hd, W, o, e, -⟩ := lk.shape
    have sub : (used band H E s sid).lockers ⊆ G := by
      intro a ha
      obtain ⟨-, y, hy, hp'⟩ := mem_filter.1 ha
      obtain ⟨m, h₁, h₂, h₃, -, h₅⟩ := member_spec hy
      rw [← hG, mem_filter]
      have ne : lockView band H E s sid ≠ [] := by rw [e]; simp
      exact ⟨mem_univ _, h₃ ▸ (I.honest m y h₂).1, m, h₁, y, h₂, h₅, (head_of_prefix hp' ne).symm.trans (head_of_prefix u₁ ne)⟩
    have := card_le_card sub
    have few : #{j ∈ p.C | (sid.2 j).isSome} ≤ sid.1.com.f := le_trans (card_le_card fun a ha =>
      mem_inter.2 ⟨(mem_filter.1 ha).1, sub₀ a (mem_filter.1 ha).2⟩) fit.com
    have := u₃.trans (Nat.add_le_add_right few _)
    have := ok.1.2.1
    omega
  have deg : ∀ y ∈ (sharing band H E ω sid V).1.front.2.1, y.natDegree ≤ sid.1.com.f := by
    generalize (sharing band H E ω sid V).1 = c at hk low
    cases c <;> first | exact low.1 | simp [Plan.front] at hk
  refine List.map_congr_left fun i _ => ?_
  rw [sum_congr rfl fun a ha => by rw [at' a ha]]
  generalize (sharing band H E ω sid V).1.front.2.1 = l at deg
  by_cases hi : i < l.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact Committee.sum_weight_eval ok.1 inside ((deg _ (List.getElem_mem hi)).trans_lt big)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
theorem given_of {g N π ω₂ s' z zl name i m σ e} (hh : Hopeful band H E g N π ω s)
    (hb : Beside (Γ := band) H E g ω ω₂ s s' z) (h : Tied H E g s z zl) (hi : (s.stored i name).isSome)
    (hg : Descends g s name) (he : e ∈ zl.2) (ho : e.opened) (hm : e.msg = m) (hs : e.sig = some σ) :
    Given H E ω s (Name.root name) m σ := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem he
  obtain ⟨sid, V, a, x, y⟩ := h.opened n e hn ho
  obtain ⟨name', w, B, rows, M, V₀, o₁, o₂, o₃, j, e', rfl, rfl, r₃, ⟨i', r₄⟩, r₅, r₆, r₇, r₈, r₉, l, y₂, -⟩ := h.known _ _ _ x
  obtain rfl : e' = e := Option.some.inj (r₇.symm.trans hn)
  have I := hh.inv good
  have root : name'.root = name.root := root_unique I r₄ hi r₃.2 hg.2 (Option.some.inj (r₃.1.symm.trans hg.1))
  have K := skel (p := p) (H := H) (E := E) good
  rw [K.kind ω s _ i] at r₅
  rw [K.note ω s _ i] at r₆ r₈ r₉
  obtain ⟨_, V₁, _, c, -, -, -, hc, ec⟩ := (hb.cache _).1 y₂.mem
  injection ec with e₁ e₂
  injection e₂ with e₂ e₃
  subst e₁
  have := (mem_chain hc).2
  rw [← e₂, ← e₃, l, Plan.front_map] at this
  dsimp only at this
  have val := value_eq (hh.basic good) hh.not_lucky I (sid := (⟨.sign name' w B, rows⟩, M)) r₃.2 y
  rw [← this, range_getD _ _ (third_length _)] at val
  cases hc : (node band H E ω s (⟨.sign name' w B, rows⟩, M) i V₀).1 <;> rw [hc] at r₅ r₆ r₈ r₉ <;> try cases r₅
  exact ⟨name', w, B, rows, M, i, V₀, _, _, _, o₁, o₂, o₃, j, root, r₃.2, hc, r₆, ⟨a, y⟩, r₈.trans hm, by rw [val, ← hs]; exact r₉⟩
end Gyre.Reshare.BandStrong
