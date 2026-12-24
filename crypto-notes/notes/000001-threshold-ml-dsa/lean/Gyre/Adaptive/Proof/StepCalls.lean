import Gyre.Adaptive.Proof.StepZero
/-! # The list of calls, the places of sets, and a set that begins -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
section
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s t : State p} {g : ℕ} {F : Finset (Party p)}

theorem born_back (B : Basic Γ H E ω F s) (e : Extends s t) {i name} (h : (s.stored i name).isSome)
    (hg : t.born[g]? = some name.members) : s.born[g]? = some name.members := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨a, ha⟩ := List.getElem?_of_mem (B.stored _ _ _ (stored_mem hv)).1
  have h2 := e.born_get ha
  have nd : t.born.Nodup := nodup_eraseDups _
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
  obtain rfl := (List.Nodup.getElem_inj_iff nd).1 (h4.trans h6.symm)
  exact ha
theorem signs_member (B : Basic Γ H E ω F s) (e : Extends s t) {sid j x} (hx : s.member sid j = some x) :
    Signs g t sid ↔ Signs g s sid := by
  refine ⟨fun ⟨name, w, b, h1, h2⟩ => ⟨name, w, b, h1, ?_⟩, e.signs⟩
  obtain ⟨n, -, hn, -, ht, -⟩ := member_spec hx
  exact born_back B e (B.holds x (List.mem_of_getElem? hn) name w b (ht.trans h1)) h2
theorem signs_first (B : Basic Γ H E ω F s) (e : Extends s t) {y} (hy : y ∈ s.first) : Signs g t y.1 ↔ Signs g s y.1 := by
  obtain ⟨-, -, j, v, h⟩ := B.first.2 y.1 y.2.1 y.2.2 hy
  obtain ⟨x, hx, -⟩ := h
  exact signs_member B e hx

theorem filter_signs (B : Basic Γ H E ω F s) (e : Extends s t) :
    (s.first.reverse.filter fun x => Signs g t x.1) = s.first.reverse.filter fun x => Signs g s x.1 :=
  List.filter_congr fun y hy => by simp [signs_first B e (List.mem_reverse.1 hy)]
theorem calls_prefix (B : Basic Γ H E ω F s) (e : Extends s t) : calls g s <+: calls g t := by
  obtain ⟨X, hX⟩ := e.first
  rw [calls_eq, calls_eq, ← hX, List.reverse_append, List.filter_append, List.foldl_append, filter_signs B e]
  exact fold_prefix _ _
theorem calls_cons (B : Basic Γ H E ω F s) (e : Extends s t) {y} (h : t.first = y :: s.first) :
    calls g t = if Signs g t y.1 then addCalls (calls g s) y else calls g s := by
  rw [calls_eq, calls_eq, h, List.reverse_cons, List.filter_append, List.foldl_append, filter_signs B e]
  by_cases hs : Signs g t y.1 <;> simp [hs]
theorem calls_same (B : Basic Γ H E ω F s) (e : Extends s t) (h : t.first = s.first) : calls g t = calls g s := by
  rw [calls_eq, calls_eq, h, filter_signs B e]
variable {ω₂ : Coins p} {s' t' : State p} {z : Engine.Side p}
/-- A change that stores nothing and begins no set under the planted key leaves the side state valid. -/
theorem beside_keep (h : Beside (Γ := Γ) H E g ω ω₂ s s' z) (B : Basic Γ H E ω F s) (e : Extends s t) (hd : t.disk = s.disk)
    (ht : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
    (hf : t.first = s.first ∨ ∃ y, t.first = y :: s.first ∧ (y.2.2 = 0 ∨ ¬ Signs g t y.1)) :
    Beside (Γ := Γ) H E g ω ω₂ t t' z := by
  have hc : calls g t = calls g s := by
    rcases hf with hf | ⟨y, hf, hy⟩
    · exact calls_same B e hf
    · rw [calls_cons B e hf]
      rcases hy with hy | hy
      · simp [addCalls, hy]
      · rw [if_neg hy]
  have hst : ∀ i name, t.stored i name = s.stored i name := fun i name => by simp only [State.stored, hd]
  refine ⟨ht, hc ▸ h.count, fun y => (h.cache y).trans ⟨?_, ?_⟩, fun m hm name hb ⟨i, hi⟩ => ?_, fun m hm => ?_⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3⟩
    exact ⟨sid, V, k, c, e.signs h1, e.first.subset h2, h3⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3, h4⟩
    have : (sid, V, k) ∈ s.first := by
      rcases hf with hf | ⟨y, hf, hy⟩
      · exact hf ▸ h2
      · rw [hf] at h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hy.elim (fun a => absurd a h3) fun a => absurd h1 a
        · exact h2
    exact ⟨sid, V, k, c, (signs_first B e this).1 h1, this, h3, h4⟩
  · rw [hst] at hi
    exact e.excused (h.log m hm name (born_back B e hi hb) ⟨i, hi⟩)
  · obtain ⟨name, i, h1, h2⟩ := h.holder m hm
    exact ⟨name, i, e.born_get h1, e.isSome h2⟩

/-- A place with a note that a member has passed was released. -/
theorem Basic.passed_first (hp : Bound F) (B : Basic Γ H E ω F s) {sid j x} (hx : s.member sid j = some x) {V e}
    (hV : V ++ [e] <+: x.view) (hn : (skeleton Γ H E sid V).1.front.2.2 ≠ []) :
    (sid, V, (skeleton Γ H E sid V).1.front.2.2.length) ∈ s.first := by
  have hl : (skeleton Γ H E sid V).2 = true := by
    by_contra h; exact hn (unlocked_note sid V (by simpa using h))
  have k3 := kind_of_note hn
  have := B.fits sid j x V e hx (by rintro rfl; exact hn rfl) hV
  rw [k3] at this
  cases e <;> simp only [Event.kind] at this <;> try omega
  obtain ⟨P, -, hP⟩ := B.shown sid j x V _ hx hV
  obtain ⟨i, hC, hi⟩ := hp.outside hP
  obtain ⟨k, hk⟩ := B.released _ _ _ _ hi hC hl
  rwa [← (B.first.2 _ _ _ hk).2.1]
/-- At the first release of a place, the attempts that earlier releases began are those of the notes before it. -/
theorem count_consumed (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) {sid j x}
    (hx : s.member sid j = some x) (hn : (skeleton Γ H E sid x.view).1.front.2.2 ≠ []) (hf : ¬ ∃ k, (sid, x.view, k) ∈ s.first) :
    ((s.first.filter (·.1 = sid)).map (·.2.2)).sum = consumed (clearNode Γ H E ω sid) x.view := by
  let len (V : View p) := (skeleton Γ H E sid V).1.front.2.2.length
  have e1 : (s.first.filter (·.1 = sid)).map (·.2.2) = ((s.first.filter (·.1 = sid)).map (·.2.1)).map len := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain rfl : y.1 = sid := by simpa using h2
    exact (B.first.2 y.1 y.2.1 y.2.2 h1).2.1
  have nd : ((s.first.filter (·.1 = sid)).map (·.2.1)).Nodup := by
    refine List.Nodup.map_on (fun y hy y' hy' e => ?_) ((List.Nodup.of_map _ B.first.1).filter _)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain ⟨h3, h4⟩ := List.mem_filter.1 hy'
    exact List.inj_on_of_nodup_map B.first.1 h1 h3 (Prod.ext (by simp_all) e)
  have e2 : consumed (clearNode Γ H E ω sid) x.view = ∑ V ∈ (range x.view.length).image (x.view.take ·), len V := by
    rw [sum_image fun a ha b hb e => by
      have := congrArg List.length e
      simp only [List.length_take] at this
      have := mem_range.1 ha; have := mem_range.1 hb; omega]
    exact sum_congr rfl fun i _ => by rw [clearNode_front G]
  rw [e1, e2, ← List.sum_toFinset _ nd]
  refine sum_subset (fun V hV => ?_) fun V hV hV' => ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain rfl : y.1 = sid := by simpa using h2
    obtain ⟨-, -, j', v, hs⟩ := B.first.2 y.1 y.2.1 y.2.2 h1
    obtain ⟨x', hx', hV', hk, -⟩ := hs
    have hne : y.2.1 ≠ x.view := fun e => hf ⟨y.2.2, e ▸ h1⟩
    rcases B.agree natural G hp hL hx' hx hV' List.prefix_rfl (hk.elim .inl fun h => .inr (.inl h))
      (.inl (kind_of_note hn)) with h | ⟨U, hU⟩
    · refine mem_image.2 ⟨y.2.1.length, mem_range.2 (lt_of_le_of_ne h.length_le fun e => hne (h.eq_of_length e)), ?_⟩
      exact (List.prefix_iff_eq_take.1 h).symm
    · cases U with
      | nil => exact absurd (by simpa using hU.symm) hne
      | cons e U =>
        exact absurd ⟨_, B.passed_first hp hx' (e := e) (List.IsPrefix.trans ⟨U, by simpa using hU⟩ hV') hn⟩ hf
  · by_contra h0
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hV
    have hi := mem_range.1 hi
    refine hV' (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨B.passed_first hp hx (e := x.view[i]) ?_
      fun h => h0 (by simp only [h]; rfl), by simp⟩, rfl⟩))
    rw [← List.take_succ_eq_append_getElem]
    exact List.take_prefix _ _
end
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ ω₃ : Coins p} {s s' t t' s₁ : State p} {g N : ℕ}
  {π : Record p} {z : Engine.Side p} {F : Finset (Party p)}

/-- A released place after the lock is a place of a set that has begun. -/
theorem cached (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω₁ F t) (hL : ¬ Lucky Γ H E ω₁ t) {name : Name p} {w b M j x}
    (hx : t.member (.sign name w b, M) j = some x) {V k} (hV : V <+: x.view) (hf : ((.sign name w b, M), V, k) ∈ t.first)
    (hk : (skeleton Γ H E (.sign name w b, M) V).1.front.1 = 3 ∨ (skeleton Γ H E (.sign name w b, M) V).1.front.1 = 4) :
    ∃ V₀ k, ((.sign name w b, M), V₀, k) ∈ t.first ∧ k ≠ 0 ∧
      (V, (polys Γ H E ω₁ (.sign name w b, M) V).map (eval 0)) ∈ chain (clearNode Γ H E ω₁ (.sign name w b, M)) Γ.joint V₀ := by
  obtain ⟨hl, hk', -⟩ := B.first.2 _ _ _ hf
  have fr := clearNode_front (H := H) (E := E) G ω₁ (.sign name w b, M)
  by_cases hn : (skeleton Γ H E (.sign name w b, M) V).1.front.2.2 = []
  · have tv := (B.locked Engine.natural G hp hL coinSound hx (skeleton_mono hV hl)).prefix hV (by rintro rfl; simp [skeleton] at hl)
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
/-- One key generation gives one name. -/
theorem names_eq (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω₁ F t) (hL : ¬ Lucky Γ H E ω₁ t) {i i' name name'} (h : (t.stored i name).isSome)
    (h' : (t.stored i' name').isSome) (e : name.members = name'.members) : name = name' := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h'
  have sk : ∀ {j name v}, (j, name, v) ∈ t.disk →
      (skeleton Γ H E (.keygen, name.members) name.view).1 = .store name.rho name.t 0 := fun hd => by
    rw [skeleton_bare Engine.natural G ω₁, (B.keyPoly_spec Engine.natural G hp hL hd ω₁).2.1]; rfl
  obtain ⟨-, x, hx, e1, -⟩ := B.stored _ _ _ (stored_mem hv)
  obtain ⟨-, x', hx', e1', -⟩ := B.stored _ _ _ (stored_mem hv')
  have e2 := sk (stored_mem hv)
  have e2' := sk (stored_mem hv')
  clear sk
  obtain ⟨M, V, rho, tt⟩ := name
  obtain ⟨M', V', rho', tt'⟩ := name'
  dsimp only at *
  subst e
  have k1 : (skeleton Γ H E (.keygen, M) V).1.front.1 = 7 := by rw [e2]; rfl
  have k2 : (skeleton Γ H E (.keygen, M) V').1.front.1 = 7 := by rw [e2']; rfl
  obtain rfl : V = V' := by
    rcases B.agree Engine.natural G hp hL hx hx' (V := V) (V' := V') (e1 ▸ List.prefix_rfl) (e1' ▸ List.prefix_rfl) (by simp [k1]) (by simp [k2]) with h | h
    exacts [store_last h k1 k2, (store_last h k2 k1).symm]
  rw [e2] at e2'
  injection e2' with a b
  rw [a, b]

variable (G : Γ.Good) (hp : Bound F) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ)
  (hs : Hopeful Γ H E g N F π ω₁ s) (ht : Hopeful Γ H E g N F π ω₁ t) (e : Extends s t) (hd : t.disk = s.disk)
  (h : Beside (Γ := Γ) H E g ω₁ ω₃ s s' z)
  (ht' : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₃ x.2.1 i).eval (point x.1)) })
include hp L hs ht e hd h ht'
/-- A set begins. -/
theorem beside_new {name : Name p} {w b M j x} (hx : s.member (.sign name w b, M) j = some x)
    (hg : s.born[g]? = some name.members) (hn : (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 ≠ [])
    (hf : ¬ ∃ k, ((.sign name w b, M), x.view, k) ∈ s.first)
    (hft : t.first = ((.sign name w b, M), x.view, (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2.length) :: s.first) :
    Beside (Γ := Γ) H E g ω₁ ω₃ t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
      (.sign name w b, M) x.view (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2 z) := by
  have B := hs.basic G hp
  have Bt := ht.basic G hp
  obtain ⟨s₁, Z⟩ := ht.final G hp
  have sg : Signs g s (.sign name w b, M) := ⟨name, w, b, rfl, hg⟩
  have hc := calls_cons B e hft (g := g)
  rw [if_pos (e.signs sg), addCalls, calls_count sg, count_consumed G hp B hs.not_lucky hx hn hf] at hc
  dsimp only at hc
  have hπ : calls g t <+: π.calls := by rw [← Z.record]; exact calls_prefix Bt Z.ext
  have hN : (calls g s).length + (skeleton Γ H E (.sign name w b, M) x.view).1.front.2.2.length ≤ N := by
    have := hπ.length_le.trans Z.formed.calls.2.1
    simpa [hc] using this
  have inf : ((.sign name w b, M), x.view, _) ∈ t.first := hft ▸ List.mem_cons_self
  have hl := (Bt.first.2 _ _ _ inf).1
  have held : (s.stored j name).isSome := by
    obtain ⟨n, -, hn, rfl, htk, -⟩ := member_spec hx
    exact B.holds x (List.mem_of_getElem? hn) name w b htk
  obtain ⟨r1, r2, r3⟩ := keyIs p Γ G H E g N F π ω₁ ω₂ k δ s j name hp L hs held hg
  obtain ⟨u, hu, eu⟩ := Z.first_in_record (Z.ext.first.subset inf) (.inr (Z.ext.signs (e.signs sg)))
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans Z.ext).member hx
  obtain ⟨-, -, -, a, tr, -⟩ := Z.batch G hp hu
  have pre := Z.extends G hp hu (eu ▸ hx₁) gr.2.2.2.1 (eu ▸ hl)
  have huse : u ∈ π.uses := (List.mem_cons.1 hu).resolve_left fun h => by
    have := Z.formed.key; rw [← h, eu] at this; cases this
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
      obtain rfl := names_eq G hp B hs.not_lucky held hi (Option.some.inj (hg.symm.trans hb))
      have := B.echoed _ j x (L₀ ++ U₀ ++ [.message m']) hx (by
        rw [← hU, List.append_assoc, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (by simpa using p1))
      refine ⟨w, b, M, L₀ ++ U₀, this.trans ((Engine.count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans ?_)⟩
      exact Nat.add_le_add_right (card_filter_le _ _) _
    · exact h.log m' hm name' hb ⟨i, hi⟩
  · exact ⟨name, j, e.born_get hg, e.isSome held⟩
omit hp L hs ht e hd h ht' in
theorem beside_stays (G' : Γ.Good) (hp : Bound F) (B : Beside (Γ := Γ) H E g ω₁ ω₃ s (mirror Γ H E ω₃ s) z) (e : Extends s s') (hf : s'.first = s.first)
    (I : Basic Γ H E ω₁ F s') (hL : ¬ Lucky Γ H E ω₁ s') : Beside (Γ := Γ) H E g ω₁ ω₃ s' (mirror Γ H E ω₃ s') z := by
  have hb : s'.born = s.born := by unfold State.born; rw [hf]
  have hs : Signs g s' = Signs g s := by funext sid; unfold Engine.Signs; rw [hb]
  have hc : calls g s' = calls g s := by unfold calls; rw [hf, hs]
  refine ⟨rfl, by rw [hc]; exact B.count, by rw [hs, hf]; exact B.cache, ?_, ?_⟩
  · rintro m hm name h1 ⟨i, hi⟩
    obtain ⟨name', j, a, b⟩ := B.holder m hm
    rw [hb] at h1
    obtain rfl := names_eq G' hp I hL hi (e.isSome b) (Option.some.inj (h1.symm.trans a))
    obtain ⟨w, B', M, V, h⟩ := B.log m hm name h1 ⟨j, b⟩
    refine ⟨w, B', M, V, h.trans (Nat.add_le_add_left (card_le_card fun k => ?_) _)⟩
    simp only [mem_filter, mem_univ, true_and]
    exact fun o => e.said.subset o
  · intro m hm
    obtain ⟨name', j, a, b⟩ := B.holder m hm
    exact ⟨name', j, by rw [hb]; exact a, e.isSome b⟩

end Gyre.Adaptive
