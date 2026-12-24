import Gyre.Engine.Proof.StrongStep
import Gyre.Engine.Proof.Padded
/-! # At the end: an opened signature was given -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Online.Released (Entry)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}
attribute [local irreducible] accepted third publicPart result

theorem store_last {Γ : Suite} {sid : Sid p} {V U : View p} {a b a' b'} (h : (skeleton Γ H E sid V).1 = .store a b 0)
    (h' : (skeleton Γ H E sid (V ++ U)).1 = .store a' b' 0) : U = [] := by
  obtain ⟨D, hd, W, rfl⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by rw [h]; simp [Plan.front])
  rw [List.cons_append, skeleton_dealt, Plan.run_append] at h'
  rw [skeleton_dealt] at h
  rw [h] at h'
  cases U with
  | nil => rfl
  | cons e U =>
    rw [Plan.run_cons, show ((Plan.store a b 0 : Plan PUnit).after e).1 = .stop by cases e <;> rfl, Plan.stop_run] at h'
    cases h'
theorem name_unique {Γ : Suite} (I : Inv Γ H E ω s) {i i' name name'} (h : (s.stored i name).isSome) (h' : (s.stored i' name').isSome)
    (e : name.members = name'.members) : name = name' := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨-, -, -, x, hx, ex, st⟩ := I.stored _ _ _ (stored_mem hv)
  obtain ⟨-, -, -, x', hx', ex', st'⟩ := I.stored _ _ _ (stored_mem hv')
  obtain ⟨M, V, r, t⟩ := name
  obtain ⟨M', V', r', t'⟩ := name'
  obtain rfl : M = M' := e
  have : V = V' := by
    rcases I.agree _ _ _ _ _ V V' hx hx' (ex ▸ List.prefix_rfl) (ex' ▸ List.prefix_rfl) (by rw [st]; simp [Plan.front])
      (by rw [st']; simp [Plan.front]) with ⟨U, rfl⟩ | ⟨U, rfl⟩
    · rw [store_last st st', List.append_nil]
    · rw [store_last st' st, List.append_nil]
  subst this
  have := st.symm.trans st'
  injection this with a b
  rw [show r = r' from a, show t = t' from b]
theorem value_eq (hp : p.Ok) (B : Basic gyre H E ω s) (hL : ¬ Lucky gyre H E ω s) (I : Inv gyre H E ω s) {sid V a}
    (h : (sid, V, a) ∈ s.first) : value H E ω s sid V =
      (List.range 640).map fun i => ((sharing gyre H E ω sid V).1.front.2.1.map (eval 0)).getD i 0 := by
  obtain ⟨-, -, j, v, hj⟩ := I.first.2 _ _ _ h
  obtain ⟨x, hx, hV, hk, -⟩ := I.said _ _ _ hj
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  have all := ((I.honest n x hn).2.2.2 _ hM).2.2.2.2
  have V0 : V ≠ [] := by
    rintro rfl
    simp [skeleton, Plan.front] at hk
  have low := (I.onPoly _ _ _ hx V V0 (head_of_prefix hV V0)).2
  rw [kind_eq natural gyreGood ω] at hk
  unfold value
  dsimp only
  generalize hG : ({a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?} :
    Finset (Party p)) = G
  have at' : ∀ a ∈ G, sharesAt gyre H E ω s sid V a = (sharing gyre H E ω sid V).1.front.2.1.map (eval (point a)) := by
    intro a ha
    rw [← hG, mem_filter] at ha
    obtain ⟨-, hC, m, hm, y, hy, hyM, hh⟩ := ha
    obtain ⟨y', hy', e₁, e₂⟩ := all a hC m hm
    obtain rfl : y = y' := Option.some.inj ((Option.mem_def.1 hy).symm.trans hy')
    have mem : s.member sid a = some y := member_iff.2 ⟨m, hm, hy, e₁, e₂.trans ht, hyM⟩
    unfold sharesAt
    rw [(I.onPoly _ _ _ mem V V0 hh.symm).1]
    generalize (sharing gyre H E ω sid V).1 = c at hk
    cases c <;> first | rfl | simp [Plan.front] at hk
  have big : p.f < #G := by
    obtain ⟨u₁, -, u₃⟩ := I.used _ _ _ h
    obtain ⟨_, _, -, -, lk⟩ := B.used_view natural gyreGood hp hL h
    obtain ⟨D, hd, W, o, e, -⟩ := lk.shape
    have sub : (used gyre H E s sid).lockers ⊆ G := by
      intro a ha
      obtain ⟨-, y, hy, hp'⟩ := mem_filter.1 ha
      obtain ⟨m, h₁, h₂, h₃, -, h₅⟩ := member_spec hy
      rw [← hG, mem_filter]
      have ne : lockView gyre H E s sid ≠ [] := by rw [e]; simp
      exact ⟨mem_univ _, h₃ ▸ (I.honest m y h₂).1, m, h₁, y, h₂, h₅, (head_of_prefix hp' ne).symm.trans (head_of_prefix u₁ ne)⟩
    have := card_le_card sub
    have := u₃.trans (Nat.add_le_add_right ((card_filter_le _ _).trans hp.2.2.2) _)
    have := hp.2.1
    omega
  have deg : ∀ y ∈ (sharing gyre H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := by
    generalize (sharing gyre H E ω sid V).1 = c at hk low
    cases c <;> first | exact low.1 | simp [Plan.front] at hk
  refine List.map_congr_left fun i _ => ?_
  rw [sum_congr rfl fun a ha => by rw [at' a ha]]
  generalize (sharing gyre H E ω sid V).1.front.2.1 = l at deg
  by_cases hi : i < l.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact sum_weight_eval hp.1 G ((deg _ (List.getElem_mem hi)).trans_lt big)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
theorem range_getD (l : List Fq) (n : ℕ) (h : l.length = n) : (List.range n).map (fun i => l.getD i 0) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [h₂]
theorem given_of {g N π ω₂ s' z zl name i m σ e} (hp : p.Ok) (hh : Hopeful (Γ := gyre) H E g N π ω s)
    (hb : Beside (Γ := gyre) H E g ω ω₂ s s' z) (h : Tied H E g s z zl) (hi : (s.stored i name).isSome)
    (hg : s.born[g]? = some name.members) (he : e ∈ zl.2) (ho : e.opened) (hm : e.msg = m) (hs : e.sig = some σ) :
    Given H E ω s name m σ := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem he
  obtain ⟨sid, V, a, x, y⟩ := h.opened n e hn ho
  obtain ⟨name', w, B, M, V₀, o₁, o₂, j, e', rfl, rfl, r₃, ⟨i', r₄⟩, r₅, r₆, r₇, r₈, r₉, l, y₂, -⟩ := h.known _ _ _ x
  obtain rfl : e' = e := Option.some.inj (r₇.symm.trans hn)
  have I := hh.inv gyreGood hp
  obtain rfl : name' = name := name_unique I r₄ hi (Option.some.inj (r₃.symm.trans hg))
  have K := skel_of_natural (p := p) (H := H) (E := E) natural gyreGood
  rw [K.kind ω s _ i] at r₅
  rw [K.note ω s _ i] at r₆ r₈ r₉
  obtain ⟨_, V₁, _, c, -, -, -, hc, ec⟩ := (hb.cache _).1 y₂.mem
  injection ec with e₁ e₂
  injection e₂ with e₂ e₃
  subst e₁
  have := (mem_chain hc).2
  rw [← e₂, ← e₃, l, Plan.front_map] at this
  dsimp only at this
  have val := value_eq hp (hh.basic gyreGood hp) hh.not_lucky I y
  rw [← this, range_getD _ _ (third_length _)] at val
  cases hc : (node gyre H E ω s (.sign name' w B, M) i V₀).1 <;> rw [hc] at r₅ r₆ r₈ r₉ <;> try cases r₅
  exact ⟨w, B, M, i, V₀, _, _, _, o₁, o₂, j, hc, r₆, ⟨a, y⟩, r₈.trans hm, by rw [val, ← hs]; exact r₉⟩
end Gyre.Engine.Strong
