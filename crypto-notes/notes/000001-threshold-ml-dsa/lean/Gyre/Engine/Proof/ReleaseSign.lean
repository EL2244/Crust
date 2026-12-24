import Gyre.Engine.Proof.ReleasePlace
/-! # A release in a batch that signs under the planted key -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' t t' s₁ : State p} {g N : ℕ}
  {π : Record p} {z : Side p}

/-- A released place after the lock is a place of a set that has begun. -/
theorem cached (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω₁ t) (I : Inv Γ H E ω₁ t) {name : Name p} {w b M j x}
    (hx : t.member (.sign name w b, M) j = some x) {V k} (hV : V <+: x.view) (hf : ((.sign name w b, M), V, k) ∈ t.first)
    (hk : (skeleton Γ H E (.sign name w b, M) V).1.front.1 = 3 ∨ (skeleton Γ H E (.sign name w b, M) V).1.front.1 = 4) :
    ∃ V₀ k, ((.sign name w b, M), V₀, k) ∈ t.first ∧ k ≠ 0 ∧
      (V, (polys Γ H E ω₁ (.sign name w b, M) V).map (eval 0)) ∈ chain (clearNode Γ H E ω₁ (.sign name w b, M)) Γ.joint V₀ := by
  obtain ⟨hl, hk', -⟩ := B.first.2 _ _ _ hf
  have fr := clearNode_front (H := H) (E := E) G ω₁ (.sign name w b, M)
  by_cases hn : (skeleton Γ H E (.sign name w b, M) V).1.front.2.2 = []
  · have tv := (I.locked _ j x hx (skeleton_mono hV hl)).prefix hV (by rintro rfl; simp [skeleton] at hl)
    obtain ⟨L, ⟨U, rfl⟩, a⟩ := exists_lockedAt hl
    obtain ⟨n, h1, -, h3⟩ := spending_spec G ω₁ a
    have f := fun U => fr (L ++ U)
    simp only [h1] at f
    obtain ⟨U₀, o, h4, h5, h6⟩ := (spendFacts p Γ G H _ _ _ w n _ U).2 (h3 U tv)
      (by have := congrArg Prod.fst (f U); exact this ▸ hk) ((congrArg (·.2.2) (f U)).trans hn)
    have h5 : (skeleton Γ H E (.sign name w b, M) (L ++ U₀)).1.front.2.2 ≠ [] := fun h => h5 ((congrArg (·.2.2) (f U₀)).trans h)
    refine ⟨L ++ U₀, _, B.passed_first hp hx (e := .shown o) (List.IsPrefix.trans ?_ hV) h5, by simpa using h5, ?_⟩
    · rw [List.append_assoc]; exact (List.prefix_append_right_inj _).2 h4
    · rw [chain_spending h1]
      exact List.mem_map.2 ⟨_, h6, Prod.ext rfl (congrArg (·.2.1) (f U))⟩
  · refine ⟨V, k, hf, by rw [hk']; simpa using hn, ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero G.joint_pos.ne'
    rw [hm, chain, fr]
    exact List.mem_cons_self
theorem Beside.lookup (G : Γ.Good) (h : Beside (Γ := Γ) H E g ω₁ ω₂ t t' z) {sid V} (hc : ∃ o, (sid, V, o) ∈ z.1.1) :
    (z.1.1.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2) = (polys Γ H E ω₁ sid V).map (eval 0) := by
  obtain ⟨o, ho⟩ := hc
  cases hy : z.1.1.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | none => simpa using List.find?_eq_none.1 hy _ ho
  | some y =>
    obtain ⟨sid', V₀, k, e, -, -, -, he, rfl⟩ := (h.cache y).1 (List.mem_of_find?_eq_some hy)
    obtain ⟨rfl, rfl⟩ : sid' = sid ∧ e.1 = V := by simpa using List.find?_some hy
    exact (mem_chain he).2.trans (congrArg (·.2.1) (clearNode_front G ω₁ _ _))
theorem store_last {sid : Sid p} {V W : View p} (h : V <+: W) (hV : (skeleton Γ H E sid V).1.front.1 = 7)
    (hW : (skeleton Γ H E sid W).1.front.1 = 7) : V = W := by
  obtain ⟨D, hd, U, rfl⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by omega)
  obtain ⟨X, rfl⟩ := h
  cases X with
  | nil => simp
  | cons e X =>
    rw [List.cons_append, skeleton_dealt, Plan.run_append, Plan.run_cons, Plan.after_eq] at hW
    rw [skeleton_dealt] at hV
    generalize ((bare Γ H E sid D).run U).1 = c at hV hW
    cases c <;> simp only [Plan.front] at hV <;> try omega
    cases e <;> simp [Plan.pre, Plan.settle, Plan.stop_run, Plan.front] at hW
/-- One key generation gives one name. -/
theorem names_eq (I : Inv Γ H E ω₁ t) {i i' name name'} (h : (t.stored i name).isSome)
    (h' : (t.stored i' name').isSome) (e : name.members = name'.members) : name = name' := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨-, -, -, x, hx, e1, e2⟩ := I.stored _ _ _ (stored_mem hv)
  obtain ⟨-, -, -, x', hx', e1', e2'⟩ := I.stored _ _ _ (stored_mem hv')
  obtain ⟨M, V, rho, tt⟩ := name
  obtain ⟨M', V', rho', tt'⟩ := name'
  dsimp only at *
  subst e
  have k1 : (skeleton Γ H E (.keygen, M) V).1.front.1 = 7 := by rw [e2]; rfl
  have k2 : (skeleton Γ H E (.keygen, M) V').1.front.1 = 7 := by rw [e2']; rfl
  obtain rfl : V = V' := by
    rcases I.agree _ _ _ _ _ V V' hx hx' (e1 ▸ List.prefix_rfl) (e1' ▸ List.prefix_rfl) (by simp [k1]) (by simp [k2]) with h | h
    exacts [store_last h k1 k2, (store_last h k2 k1).symm]
  rw [e2] at e2'
  injection e2' with a b
  rw [a, b]

variable (G : Γ.Good) (hp : p.Ok) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
  (hs : Hopeful (Γ := Γ) H E g N π ω₁ s) (ht : Hopeful (Γ := Γ) H E g N π ω₁ t) (e : Extends s t) (hd : t.disk = s.disk)
  (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z)
  (ht' : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
include hp L hs ht e hd h ht'
/-- A set begins. -/
theorem beside_new {name : Name p} {w b M j x} (hx : s.member (.sign name w b, M) j = some x)
    (hg : s.born[g]? = some name.members) (hn : (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 ≠ [])
    (hf : ¬ ∃ k, ((.sign name w b, M), x.view, k) ∈ s.first)
    (hft : t.first = ((.sign name w b, M), x.view, (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2.length) :: s.first) :
    Beside (Γ := Γ) H E g ω₁ ω₂ t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
      (.sign name w b, M) x.view (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 z) := by
  have B := hs.basic G hp
  have Bt := ht.basic G hp
  obtain ⟨s₁, F⟩ := ht.final G hp
  have sg : Signs g s (.sign name w b, M) := ⟨name, w, b, rfl, hg⟩
  have hc := calls_cons B e hft (g := g)
  rw [if_pos (e.signs sg), addCalls, calls_count sg, count_consumed G hp B hs.not_lucky hx hn hf] at hc
  dsimp only at hc
  have hπ : calls g t <+: π.calls := by rw [← F.record]; exact calls_prefix Bt F.ext
  have hN : (calls g s).length + (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2.length ≤ N := by
    have := hπ.length_le.trans F.formed.calls.2.1
    simpa [hc] using this
  have inf : ((.sign name w b, M), x.view, _) ∈ t.first := hft ▸ List.mem_cons_self
  have hl := (Bt.first.2 _ _ _ inf).1
  have held : (s.stored j name).isSome := by
    obtain ⟨n, -, hn, rfl, htk, -⟩ := member_spec hx
    exact B.holds x (List.mem_of_getElem? hn) name w b htk
  obtain ⟨r1, r2, r3⟩ := keyIs p Γ G H E g N π ω₁ ω₂ k δ s j name hp L hs held hg
  obtain ⟨u, hu, eu⟩ := F.first_in_record (F.ext.first.subset inf) (.inr (F.ext.signs (e.signs sg)))
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  obtain ⟨-, -, -, a, tr, -⟩ := F.batch G hp hu
  have pre := F.extends G hp hu (eu ▸ hx₁) gr.2.2.2.1 (eu ▸ hl)
  have huse : u ∈ π.uses := (List.mem_cons.1 hu).resolve_left fun h => by
    have := F.formed.key; rw [← h, eu] at this; cases this
  have rdy := L.ready u huse tr name w b (by rw [eu])
  obtain ⟨sid, L₀, lk⟩ := u
  obtain rfl : sid = (.sign name w b, M) := eu
  obtain ⟨U, hU⟩ := pre
  dsimp only at hU a rdy
  obtain ⟨n, h1, h2, -⟩ := spending_spec G ω₁ a
  have f := congrArg (·.2.2) (clearNode_front (H := H) (E := E) G ω₁ (.sign name w b, M) (L₀ ++ U))
  simp only [h1] at f
  rw [← hU] at hn hc hN hft hf ⊢
  obtain ⟨-, ⟨m, U₀, p1, p2, p3⟩, -⟩ := (spendFacts p Γ G H _ _ _ w n _ U).1 (f ▸ hn)
  have h2 := h2 U
  unfold spending at h1 h2 f
  rw [← h2] at p2 p3
  rw [f] at p2
  have er : readyOf (Γ := Γ) E ω₁ ⟨(.sign name w b, M), L₀, lk⟩ = readyOf E ω₁ ⟨(.sign name w b, M), L₀, ∅⟩ := rfl
  rw [er] at rdy
  have nc : ¬ ∃ o, ((Task.sign name w b, M), L₀ ++ U, o) ∈ z.1.1 := by
    rintro ⟨o, ho⟩
    obtain ⟨sid, V₀, k₀, c, -, a2, a3, a4, a5⟩ := (h.cache _).1 ho
    obtain ⟨rfl, a6, -⟩ : (Task.sign name w b, M) = sid ∧ L₀ ++ U = c.1 ∧ o = c.2 := by simpa [Prod.ext_iff] using a5
    obtain ⟨b1, b2, -⟩ := B.first.2 _ _ _ a2
    exact hn (a6 ▸ chain_quiet G ω₁ b1 (fun h => a3 (by rw [b2, h]; rfl)) a4 fun h => hf ⟨k₀, a6 ▸ h ▸ a2⟩)
  generalize readyOf (Γ := Γ) E ω₁ ⟨(.sign name w b, M), L₀, ∅⟩ = rs at *
  generalize consumed (clearNode Γ H E ω₁ (.sign name w b, M)) (L₀ ++ U) = c at *
  generalize (skeleton Γ H E (.sign name w b, M) (L₀ ++ U)).1.front.2.2 = note at *
  have os : opensFrom H E G k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) z.2.1 note =
      ((rs.drop c).take (w + 1)).map fun r => (Γ.finish H (PK.of (name.rho, E name.rho) name.t).A name.t
        (fun i => (keyPoly Γ H E ω₁ name i).eval 0) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run.1 := by
    rw [h.count.2]
    apply List.ext_getElem (by simp [opensFrom, p2])
    intro i h3 h4
    have hi : i < note.length := by simpa [opensFrom] using h3
    have hi' : i < ((rs.drop c).take (w + 1)).length := by simpa using h4
    have hj : (calls g s).length + i < N := by omega
    have e1 : π.calls[(calls g s).length + i]? = some ((.sign name w b, M), c + i) := by
      obtain ⟨X, hX⟩ := hπ
      rw [← hX, hc, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hi]
    have e2 := rdy ⟨_, hj⟩ _ e1 ((rs.drop c).take (w + 1))[i] (by
      rw [Option.mem_def, ← List.getElem?_eq_getElem hi', List.getElem?_take, if_pos (by simp at hi'; omega), List.getElem?_drop])
    have e3 : note[i] = (Γ.pub ((rs.drop c).take (w + 1))[i], m) := by simp only [p2, List.getElem_map]
    simp only [opensFrom, List.getElem_mapIdx, List.getElem_map, dif_pos hj, e3, opensOf]
    rw [← r2, ← r3, ← r1, ← e2]
    rfl
  rw [sideAfter, if_neg (by rw [h.count.1]; push Not; exact ⟨hn, fun o ho => nc ⟨o, ho⟩, hN⟩), os]
  have hst : ∀ i name, t.stored i name = s.stored i name := fun i name => by simp only [State.stored, hd]
  have msg : ∀ m' ∈ (note.map (·.2)).reverse, m' = m := by
    intro m' hm
    rw [p2, List.mem_reverse, List.map_map] at hm
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hm
    rfl
  refine ⟨ht', by simp [hc, h.count.1, h.count.2], fun y => (p3 _ _ L₀ y).trans ?_, fun m' hm name' hb ⟨i, hi⟩ => ?_, fun m' hm => ?_⟩
  · rw [h.cache y, hft]
    constructor
    · rintro (⟨sid, V, k, c, a1, a2, a3⟩ | ⟨c, a1, rfl⟩)
      · exact ⟨sid, V, k, c, e.signs a1, List.mem_cons_of_mem _ a2, a3⟩
      · exact ⟨_, _, _, (L₀ ++ c.1, c.2), e.signs sg, List.mem_cons_self, by simpa using hn,
          by rw [chain_spending h1]; exact List.mem_map.2 ⟨c, a1, rfl⟩, rfl⟩
    · rintro ⟨sid, V, k, c, a1, a2, a3, a4, rfl⟩
      rcases List.mem_cons.1 a2 with a2 | a2
      · cases a2
        rw [chain_spending h1] at a4
        obtain ⟨c', a5, rfl⟩ := List.mem_map.1 a4
        exact .inr ⟨c', a5, rfl⟩
      · exact .inl ⟨sid, V, k, c, (signs_first B e a2).1 a1, a2, a3, a4, rfl⟩
  · rw [hst] at hi
    have hb := born_back B e hi hb
    refine e.excused ?_
    rcases List.mem_append.1 hm with hm | hm
    · obtain rfl := msg _ hm
      obtain rfl := names_eq (hs.inv G hp) held hi (Option.some.inj (hg.symm.trans hb))
      have := B.echoed _ j x (L₀ ++ U₀ ++ [.message m']) hx (by
        rw [← hU, List.append_assoc, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (by simpa using p1))
      refine ⟨w, b, M, L₀ ++ U₀, this.trans ((count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans ?_)⟩
      exact Nat.add_le_add_right (card_filter_le _ _) _
    · exact h.log m' hm name' hb ⟨i, hi⟩
  · exact ⟨name, j, e.born_get hg, e.isSome held⟩
end Gyre.Engine
