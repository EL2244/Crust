import Gyre.Reshare.Proof.ReleasePlace
/-! # A release in a batch that signs under the planted key -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
open Gyre.Engine (chain_spending spendFacts mem_chain muOf)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' t t' s₁ : State p} {g N : ℕ}
  {π : Record p} {z : Side p}

/-- A released place after the lock is a place of a set that has begun. -/
theorem cached (G : Γ.Good) (B : Basic Γ H E ω₁ t) (I : Inv Γ H E ω₁ t) {name : Name p} (fit : name.Fit) {w b r M j x}
    (hx : t.member (⟨.sign name w b, r⟩, M) j = some x) {V k} (hV : V <+: x.view) (hf : ((⟨.sign name w b, r⟩, M), V, k) ∈ t.first)
    (hk : (skeleton Γ H E (⟨.sign name w b, r⟩, M) V).1.front.1 = 3 ∨ (skeleton Γ H E (⟨.sign name w b, r⟩, M) V).1.front.1 = 4) :
    ∃ V₀ k, ((⟨.sign name w b, r⟩, M), V₀, k) ∈ t.first ∧ k ≠ 0 ∧
      (V, (polys Γ H E ω₁ (⟨.sign name w b, r⟩, M) V).map (eval 0)) ∈ chain (clearNode Γ H E ω₁ (⟨.sign name w b, r⟩, M)) Γ.joint V₀ := by
  obtain ⟨hl, hk', -⟩ := B.first.2 _ _ _ hf
  have fr := clearNode_front (H := H) (E := E) G ω₁ (⟨.sign name w b, r⟩, M)
  by_cases hn : (skeleton Γ H E (⟨.sign name w b, r⟩, M) V).1.front.2.2 = []
  · have tv := (I.locked (⟨.sign name w b, r⟩, M) j x fit hx (skeleton_mono hV hl)).prefix hV (by rintro rfl; simp [skeleton] at hl)
    obtain ⟨L, ⟨U, rfl⟩, a⟩ := exists_lockedAt hl
    obtain ⟨n, h1, -, h3⟩ := spending_spec G ω₁ a
    have f := fun U => fr (L ++ U)
    simp only [h1] at f
    obtain ⟨U₀, o, h4, h5, h6⟩ := (spendFacts p Γ G H _ _ _ w n _ U).2 (h3 U tv)
      (by have := congrArg Prod.fst (f U); exact this ▸ hk) ((congrArg (·.2.2) (f U)).trans hn)
    have h5 : (skeleton Γ H E (⟨.sign name w b, r⟩, M) (L ++ U₀)).1.front.2.2 ≠ [] := fun h => h5 ((congrArg (·.2.2) (f U₀)).trans h)
    refine ⟨L ++ U₀, _, B.passed_first (sid := (⟨.sign name w b, r⟩, M)) fit hx (e := .shown o) (List.IsPrefix.trans ?_ hV) h5, by simpa using h5, ?_⟩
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
theorem script_iff (sid : Sid p) {os k V} {X : List (View p × List Fq)} {L : View p} (z y)
    (h : ∀ (sid₀ : Engine.Sid p) y₀, y₀ ∈ Engine.script Γ sid₀ os [] k V ↔ y₀ ∈ [] ∨ ∃ e ∈ X, y₀ = (sid₀, L ++ e.1, e.2)) :
    y ∈ script Γ sid os z k V ↔ y ∈ z ∨ ∃ e ∈ X, y = (sid, L ++ e.1, e.2) := by
  have := mem_script (Γ := Γ) sid (.keygen, fun _ => none) os k V z [] y
  simp only [h, List.not_mem_nil, false_or, false_and, exists_false, or_false] at this
  rw [← this, or_comm]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨e, ⟨e', he, h1⟩, rfl⟩
    exact ⟨e', he, by rw [(Prod.mk.inj h1).2]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

variable (G : Γ.Good) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
  (hs : Hopeful Γ H E g N π ω₁ s) (ht : Hopeful Γ H E g N π ω₁ t) (e : Extends s t)
  (h : Beside (Γ := Γ) H E g ω₁ ω₂ s s' z)
  (ht' : t' = { t with disk := t.disk.map (midDisk Γ H E g ω₂ t) })
include L hs ht e h ht'
/-- A set begins. -/
theorem beside_new (hK : KeyIs) {name : Name p} {w b r M j x} (hx : s.member (⟨.sign name w b, r⟩, M) j = some x)
    (hg : Descends g s name) (hn : (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2 ≠ [])
    (hf : ¬ ∃ k, ((⟨.sign name w b, r⟩, M), x.view, k) ∈ s.first)
    (hft : t.first = ((⟨.sign name w b, r⟩, M), x.view, (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2.length) :: s.first) :
    Beside (Γ := Γ) H E g ω₁ ω₂ t t' (sideAfter H E G N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some)
      (⟨.sign name w b, r⟩, M) x.view (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2 z) := by
  have B := hs.basic G
  have Bt := ht.basic G
  obtain ⟨s₁, F⟩ := ht.final G
  have sg : OnLine g s (⟨.sign name w b, r⟩, M) := ⟨name, rfl, hg⟩
  have nl := hs.not_lucky
  have hc := calls_cons G B nl e hft (g := g)
  rw [if_pos (e.onLine sg), addCalls, calls_count sg, count_consumed G B nl sg.fit hx hn hf] at hc
  dsimp only at hc
  have hπ : calls g t <+: π.calls := by rw [← F.record]; exact calls_prefix G Bt ht.not_lucky F.ext
  have hN : (calls g s).length + (skeleton Γ H E (⟨.sign name w b, r⟩, M) x.view).1.front.2.2.length ≤ N := by
    have := hπ.length_le.trans F.formed.calls.2.1
    simpa [hc] using this
  have inf : ((⟨.sign name w b, r⟩, M), x.view, _) ∈ t.first := hft ▸ List.mem_cons_self
  have hl := (Bt.first.2 _ _ _ inf).1
  have held : (s.stored j name).isSome := by
    obtain ⟨v, hv⟩ := B.holds' hx (n := name) rfl
    simp [hv]
  obtain ⟨r0, r3⟩ := hK p Γ G H E g N π ω₁ ω₂ k δ s name L hs hg j held
  have r1 : name.key.1 = k.2.2 := congrArg Prod.fst r0
  have r2 : name.key.2 = image (E k.2.2) k.key := congrArg Prod.snd r0
  obtain ⟨u, hu, eu⟩ := F.first_in_record (F.ext.first.subset inf) (.inr (F.ext.onLine (e.onLine sg)))
  obtain ⟨x₁, hx₁, gr⟩ := (e.trans F.ext).member hx
  obtain ⟨-, -, -, a, tr, -⟩ := F.batch G hu
  have pre := F.extended G hu (eu ▸ hx₁) gr.2.2.2.1 (eu ▸ hl)
  have huse : u ∈ π.uses := by
    obtain ⟨sid₀, c, -, h1, -, -, h2⟩ := F.key_sid
    rw [h2] at hu
    refine (List.mem_cons.1 hu).resolve_left fun h => ?_
    have : u.sid = sid₀ := by rw [h]; rfl
    rw [← this, eu] at h1; cases h1
  have rdy := L.ready u huse tr name w b (by rw [eu])
  obtain ⟨sid, L₀, lk⟩ := u
  obtain rfl : sid = (⟨.sign name w b, r⟩, M) := eu
  obtain ⟨U, hU⟩ := pre
  dsimp only at hU a rdy
  obtain ⟨n, h1, h2, -⟩ := spending_spec G ω₁ a
  have f := congrArg (·.2.2) (clearNode_front (H := H) (E := E) G ω₁ (⟨.sign name w b, r⟩, M) (L₀ ++ U))
  simp only [h1] at f
  rw [← hU] at hn hc hN hft hf ⊢
  obtain ⟨-, ⟨m, U₀, p1, p2, p3⟩, -⟩ := (spendFacts p Γ G H _ _ _ w n _ U).1 (f ▸ hn)
  have h2 := h2 U
  unfold spending at h1 h2 f
  rw [← h2] at p2 p3
  rw [f] at p2
  have er : readyOf (Γ := Γ) E ω₁ ⟨(⟨.sign name w b, r⟩, M), L₀, lk⟩ = readyOf E ω₁ ⟨(⟨.sign name w b, r⟩, M), L₀, ∅⟩ := rfl
  rw [er] at rdy
  have nc : ¬ ∃ o, (((⟨.sign name w b, r⟩ : Task p), M), L₀ ++ U, o) ∈ z.1.1 := by
    rintro ⟨o, ho⟩
    obtain ⟨sid, V₀, k₀, c, -, a2, a3, a4, a5⟩ := (h.cache _).1 ho
    obtain ⟨rfl, a6, -⟩ : ((⟨.sign name w b, r⟩ : Task p), M) = sid ∧ L₀ ++ U = c.1 ∧ o = c.2 := by simpa [Prod.ext_iff] using a5
    obtain ⟨b1, b2, -⟩ := B.first.2 _ _ _ a2
    exact hn (a6 ▸ chain_quiet G ω₁ b1 (fun h => a3 (by rw [b2, h]; rfl)) a4 fun h => hf ⟨k₀, a6 ▸ h ▸ a2⟩)
  generalize readyOf (Γ := Γ) E ω₁ ⟨(⟨.sign name w b, r⟩, M), L₀, ∅⟩ = rs at *
  generalize consumed (clearNode Γ H E ω₁ (⟨.sign name w b, r⟩, M)) (L₀ ++ U) = c at *
  generalize (skeleton Γ H E (⟨.sign name w b, r⟩, M) (L₀ ++ U)).1.front.2.2 = note at *
  have os : opensFrom H E G k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) z.2.1 note =
      ((rs.drop c).take (w + 1)).map fun u => (Γ.finish H (PK.of (name.key.1, E name.key.1) name.key.2).A name.key.2
        (fun i => (keyPoly Γ H E ω₁ name i).eval 0) u (muOf H (.of (name.key.1, E name.key.1) name.key.2) m)).run.1 := by
    rw [h.count.2]
    apply List.ext_getElem (by simp [opensFrom, p2])
    intro i h3 h4
    have hi : i < note.length := by simpa [opensFrom] using h3
    have hi' : i < ((rs.drop c).take (w + 1)).length := by simpa using h4
    have hj : (calls g s).length + i < N := by omega
    have e1 : π.calls[(calls g s).length + i]? = some ((⟨.sign name w b, r⟩, M), c + i) := by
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
  have msg : ∀ m' ∈ (note.map (·.2)).reverse, m' = m := by
    intro m' hm
    rw [p2, List.mem_reverse, List.map_map] at hm
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hm
    rfl
  have sc := fun z y => script_iff (Γ := Γ) ((⟨.sign name w b, r⟩ : Task p), M) z y fun sid₀ y₀ => p3 sid₀ [] L₀ y₀
  refine ⟨ht', by simp [hc, h.count.1, h.count.2], fun y => (sc _ y).trans ?_, fun m' hm => ?_⟩
  · rw [h.cache y, hft]
    constructor
    · rintro (⟨sid, V, k, c, a1, a2, a3⟩ | ⟨c, a1, rfl⟩)
      · exact ⟨sid, V, k, c, e.onLine a1, List.mem_cons_of_mem _ a2, a3⟩
      · exact ⟨_, _, _, (L₀ ++ c.1, c.2), e.onLine sg, List.mem_cons_self, by simpa using hn,
          by rw [chain_spending h1]; exact List.mem_map.2 ⟨c, a1, rfl⟩, rfl⟩
    · rintro ⟨sid, V, k, c, a1, a2, a3, a4, rfl⟩
      rcases List.mem_cons.1 a2 with a2 | a2
      · cases a2
        rw [chain_spending h1] at a4
        obtain ⟨c', a5, rfl⟩ := List.mem_map.1 a4
        exact .inr ⟨c', a5, rfl⟩
      · exact .inl ⟨sid, V, k, c, (onLine_first G B nl e a2).1 a1, a2, a3, a4, rfl⟩
  · rcases List.mem_append.1 hm with hm | hm
    · obtain rfl := msg _ hm
      have := B.echoed _ j x (L₀ ++ U₀ ++ [.message m']) hx (by
        rw [← hU, List.append_assoc, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (by simpa using p1))
      obtain ⟨ok, lst, -⟩ := B.listed hx
      refine ⟨name, e.descends hg, ⟨j, e.isSome held⟩, excused_on e ⟨name, w, b, r, M, L₀ ++ U₀, rfl, ok.1, hg.2,
        this.trans ((count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans (Nat.add_le_add_right (card_le_card fun a ha => ?_) _))⟩⟩
      exact mem_inter.2 ⟨(mem_filter.1 ha).1, lst a (mem_filter.1 ha).2⟩
    · obtain ⟨name', h1, ⟨i, h2⟩, h3⟩ := h.log m' hm
      exact ⟨name', e.descends h1, ⟨i, e.isSome h2⟩, excused_on e h3⟩
end Gyre.Reshare
