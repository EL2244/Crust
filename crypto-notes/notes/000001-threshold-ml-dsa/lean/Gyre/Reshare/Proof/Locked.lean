import Gyre.Reshare.Proof.Agree
import Gyre.Reshare.Proof.Said
import Gyre.Engine.Proof.Locked
/-! # A locked member holds a true transcript, and the invariant -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

section
variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include G B hL
theorem Basic.locked {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x) (hl : (skeleton Γ H E sid x.view).2 = true) :
    TrueView Γ H E ω sid x.view := by
  obtain ⟨L, hLx, a⟩ := exists_lockedAt hl
  obtain ⟨D, h, V₀, o₀, rfl, a₁, a₂, -⟩ := a.shape
  obtain ⟨W, hW⟩ := hLx
  have hv : x.view = .dealt D h :: (V₀ ++ [o₀] ++ W) := hW.symm
  rw [hv]
  set c := clear Γ H E ω sid D h fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0 with hc
  show c.True _
  have e₁ := clear_eq (H := H) (E := E) G ω sid D h
  have e₂ := fun V => skeleton_bare (H := H) (E := E) G ω sid (.dealt D h :: V)
  have flag (V : View p) : (c.run V).2 = ((bare Γ H E sid D).run V).2 := by rw [hc, e₁, ← skeleton_dealt sid D h, e₂]
  have kind (V : View p) : (c.run V).1.front.1 = ((bare Γ H E sid D).run V).1.front.1 := by
    rw [hc, e₁, ← skeleton_dealt sid D h, e₂, Plan.front_map, Plan.front_map]
  have len (V : View p) : (c.run V).1.front.2.1.length = (skeleton Γ H E sid (.dealt D h :: V)).1.front.2.1.length := by
    rw [hc, e₁, e₂, Plan.front_map, Plan.front_map]; simp
  have up {U : View p} {e} (hU : U ++ [e] <+: V₀ ++ [o₀] ++ W) : .dealt D h :: U ++ [e] <+: x.view := by
    rw [hv]; exact List.cons_prefix_cons.2 ⟨rfl, hU⟩
  have shown (U o) (hU : U ++ [.shown o] <+: V₀ ++ [o₀] ++ W) : o = (c.run U).1.front.2.1 := by
    rw [hc, e₁, Plan.front_map]; exact B.shown_true G hL fit hx (up hU)
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  have pre : c.True (V₀ ++ [o₀]) := by
    refine n_coin ω sid D h _ _ ⟨by rw [flag, a₂], by rw [List.dropLast_concat, flag, a₁]⟩
      (fun U o hU => ?_) (fun U r hU hb => ?_) fun U o hU => shown U o (hU ▸ List.prefix_append _ _)
    · rw [len]; exact B.sized sid j x _ o hx (up (hU.trans (List.prefix_append _ _)))
    · refine hL ⟨x, List.mem_of_getElem? hn, ht ▸ fit.com, _, hM, D, h, _, hv, .inr ⟨U, r, hU.trans (List.prefix_append _ _), ?_⟩⟩
      rw [ht]; exact ⟨hb, hl⟩
  refine (c.true_iff _).2 ⟨fun U o hU hk => ?_, fun U o hU _ => shown U o hU⟩
  rcases List.prefix_or_prefix_of_prefix hU (List.prefix_append _ W) with b | b
  · exact ((c.true_iff _).1 pre).1 U o b hk
  · rcases List.prefix_concat_iff.1 b with b | b
    · exact ((c.true_iff _).1 pre).1 U o (b ▸ List.prefix_rfl) hk
    · rw [kind] at hk
      exact (no_sum_after (guarded_bare sid D) (Plan.locked_mono _ b a₂) hk).elim

omit G B hL in
theorem find_inits {sid : Sid p} {X L : View p} (h : X.inits.find? (fun V => (skeleton Γ H E sid V).2) = some L) :
    L <+: X ∧ LockedAt Γ H E sid L := by
  have h₁ : L <+: X := (List.mem_inits _ _).1 (List.mem_of_find?_eq_some h)
  have h₂ : (skeleton Γ H E sid L).2 = true := List.find?_some (p := fun V => (skeleton Γ H E sid V).2) h
  refine ⟨h₁, h₂, ?_⟩
  obtain ⟨-, i, hi, e, hlt⟩ := List.find?_eq_some_iff_getElem.1 h
  rw [List.getElem_inits] at e
  rw [List.length_inits] at hi
  have hi₀ : i ≠ 0 := by rintro rfl; subst e; cases h₂
  have := hlt (i - 1) (by omega)
  rw [List.getElem_inits] at this
  rw [← e, List.dropLast_eq_take, List.take_take, List.length_take, show min (min i X.length - 1) i = i - 1 by omega]
  simpa using this

/-- If a member locked at `L`, then `L` is the batch's transcript at its lock. -/
theorem Basic.lockView_eq {sid : Sid p} (fit : sid.1.Fit) {j x L} (hx : s.member sid j = some x) (h : L <+: x.view) (a : LockedAt Γ H E sid L) :
    lockView Γ H E s sid = L := by
  unfold lockView
  cases hf : (List.finRange p.N).findSome? fun j => (s.member sid j).bind fun y =>
      y.view.inits.find? fun V => (skeleton Γ H E sid V).2 with
  | none =>
    have := List.findSome?_eq_none_iff.1 hf j (List.mem_finRange j)
    rw [hx, Option.bind_some, List.find?_eq_none] at this
    exact (this L ((List.mem_inits _ _).2 h) a.1).elim
  | some L' =>
    obtain ⟨j', -, hj'⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨x', hx', hL'⟩ := Option.bind_eq_some_iff.1 hj'
    exact B.one_lock G hL fit hx' hx (find_inits hL').1 h (find_inits hL').2 a

omit G B hL in
theorem count_le {sid : Sid p} {y : Statement p} {J : Finset (Party p)} (h : ∀ a, (a, sid, y) ∈ s.said → a ∈ J) :
    s.count sid y ≤ #{j ∈ p.C | (sid.2 j).isSome} + #J := by
  refine (card_le_card (fun a ha => ?_)).trans (card_union_le _ _)
  obtain ⟨h₁, h₂⟩ := (mem_filter.1 ha).2
  exact mem_union.2 (h₂.imp (fun hC => mem_filter.2 ⟨hC, h₁⟩) (h a))

theorem Basic.used {sid : Sid p} (fit : sid.1.Fit) {V k} (h : (sid, V, k) ∈ s.first) : lockView Γ H E s sid <+: V ∧ (∀ j, (j, sid) ∉ s.disclosed) ∧
    sid.1.com.T ≤ #{j ∈ p.C | (sid.2 j).isSome} + #(used Γ H E s sid).lockers := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, hk, -⟩ := B.said j sid _ hs
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  have eL := B.lockView_eq G hL fit hx (hLV.trans hV) a
  obtain ⟨D, hd, W, rfl⟩ := ne_nil_of_kind (sid := sid) (V := V) (by intro h; rw [h] at hk; simp at hk)
  rw [skeleton_dealt] at hk hl
  obtain ⟨U, hU, hUl⟩ := echo_before (guarded_bare (Γ := Γ) (H := H) (E := E) sid D) (V := W)
    (by rcases hk with h | h <;> simp_all)
  have hU' : .dealt D hd :: U ++ [.echoed] <+: x.view := (List.cons_prefix_cons.2 ⟨rfl, hU⟩).trans hV
  have lU : (skeleton Γ H E sid (.dealt D hd :: U)).2 = true := by rw [skeleton_dealt, hUl, hl]
  have hq := B.echoed sid j x _ hx hU'
  have hLU : L <+: .dealt D hd :: U := a.prefix lU (hLV.trans hV) ((List.prefix_append _ _).trans hU')
  refine ⟨eL ▸ hLV, fun i hi => ?_, hq.trans (count_le fun i hi => ?_)⟩
  · obtain ⟨b, hb, hb'⟩ := quorum (B.listed hx).1 fit (B.listed hx).2.1 (B.listed hx).2.2.1 hq (B.disclosed i sid hi)
    obtain ⟨y, hy, h₁, -⟩ := B.said b sid _ hb
    obtain ⟨y', hy', -, h₂⟩ := B.said b sid _ hb'
    rw [hy] at hy'
    cases hy'
    rw [skeleton_mono h₁ lU] at h₂
    cases h₂
  · obtain ⟨y, hy, h₁, -⟩ := B.said i sid _ hi
    exact mem_filter.2 ⟨mem_univ _, y, hy, eL ▸ hLU.trans h₁⟩

theorem Basic.inv : Inv Γ H E ω s where
  honest := B.honest
  tested := B.tested
  onPoly _ _ _ fit hx _ h₀ hV := B.onPoly G hL fit hx h₀ hV
  said j sid y h := by
    obtain ⟨x, hx, hy⟩ := B.said j sid y h
    refine ⟨x, hx, ?_⟩
    cases y with
    | shares V v => exact ⟨hy.1, hy.2.1, fun fit => (B.shares G hL fit h).1⟩
    | _ => exact hy
  echoed := B.echoed
  agree _ _ _ _ _ _ _ fit hx hx' := B.agree G hL fit hx hx'
  locked _ _ _ fit hx := B.locked G hL fit hx
  stored j name v h fit := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := B.key_spec G hL h fit
    have := B.stored j name v h
    cases name with
    | born c r M V rho t =>
      obtain ⟨-, x, hx, hv, -⟩ := this
      obtain ⟨ok, -, -, a, b⟩ := B.listed hx
      refine ⟨ok.1, a, b, h₂, h₁ ω, h₃, h₄, x, hx, hv, ?_⟩
      rw [skeleton_bare G ω]
      exact congrArg (Plan.map _) (B.born_spec G hL h fit ω).2.1
    | moved old c r M V =>
      obtain ⟨i, x, D, hd, -, -, -, a, b⟩ := h₅ _ _ _ _ _ rfl
      exact ⟨this.2.2.1.2, this.1, this.2.1, h₂, h₁ ω, h₃, h₄, a, i, b⟩
  holds := B.holds
  first := B.first
  released := B.released
  used _ _ _ fit h := B.used G hL fit h
  disclosed := B.disclosed
end

theorem invariant : Invariant := fun p Γ G H E ω =>
  ⟨(reaches p Γ G H E ω).1, fun s hs hL => ((reaches p Γ G H E ω).2 s hs).inv G hL⟩
end Gyre.Reshare
