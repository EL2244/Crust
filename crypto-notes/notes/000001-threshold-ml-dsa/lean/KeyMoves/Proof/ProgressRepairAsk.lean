import KeyMoves.Proof.ProgressRepairSteps

/-! # One exchange between two good places -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {t : Pos T → Val T} {st s s' : State T} {base : List (State T)}
  {p j u : ℕ} {K : Com T} {names : List T.Name}

/-- The place of line `u` has filed the claim of line `j` on each sharing that line `j` stored in the state `s₀`, and its cell if the sharing was named. -/
def Filed (D : Design T) (K : Com T) (names : List T.Name) (g : ℕ) (s₀ s : State T) (u j : ℕ) : Prop :=
  ∀ R v row sh, (s₀.place (K.owner j)).rows.lookup R = some ⟨v, some (row, sh)⟩ → (K, j, R, g) ∈ (s.place (K.owner u)).claims ∧
    (R ∈ names → (s.place (K.owner u)).cells R j = some (row u, some (saltOf D (K.owner j) sh.rid K u)))
theorem Along.line (h : Along D C t base k s) (e : (s.place p).seat = some (K, j)) : K.line j = some (p, p) ∧ K.Ok D :=
  let ⟨_, _, h⟩ := h; ⟨(h.trace.seat_ok (.head _) e).2.1, (h.trace.seat_ok (.head _) e).2.2.2.1⟩

theorem exchange_files (hH : Injective D.H) (h : Along D C t base k st) {Gu Gj} (mu : st.Member D (K.owner u) K u Gu) (mj : st.Member D (K.owner j) K j Gj)
    (ne : u ≠ j) (e : Leads (On t) (exchange D K names st (u, j)) s') : Along D C t base k s' ∧ (∀ p, Kept p none st s') ∧
      (∀ p, (st.place p).claims ⊆ (s'.place p).claims) ∧ (∀ p R i, p ≠ K.owner u ∨ i ≠ j → (s'.place p).cells R i = (st.place p).cells R i) ∧
      Filed D K names Gj.key st s' u j := by
  obtain ⟨lu, ok⟩ := h.line mu.seat
  have lj := (h.line mj.seat).1
  have far : K.owner j ≠ K.owner u := fun c => ne (by have := mu.seat; rw [← c, mj.seat] at this; exact (Prod.mk.inj (Option.some.inj this)).2.symm)
  unfold Filed
  simp only [exchange, leads_bind] at e
  obtain ⟨s₁, e₁, e⟩ := e
  obtain ⟨q, hq⟩ : ∃ q : Request T, q = ⟨K, u, names, (K.owner u, (st.place (K.owner u)).count), (st.place (K.owner u)).toward (K.owner u) K j⟩ := ⟨_, rfl⟩
  obtain ⟨f₁, h₁, k₁⟩ := h.passes hH (.ask (K.owner u) K j names) rfl (val_ask mu ok (by rw [lj]; rfl)) e₁
  rw [← hq] at f₁ h₁ k₁; rw [← f₁] at h₁ k₁
  obtain ⟨rfl, rfl, rfl, from_⟩ : q.K = K ∧ q.asker = u ∧ q.names = names ∧ q.ct.target = K.owner j := by subst hq; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hq e₁
  generalize q.K.owner j = pj at *
  generalize q.K.owner q.asker = pu at *
  have asked : (s₁.place pu).asked (st.place pu).count = some (q, j) := by simp [f₁]
  have a₁ : s₁.place pj = st.place pj := f₁ ▸ State.put_ne _ far
  have c₁ (p) : (s₁.place p).claims = (st.place p).claims ∧ (s₁.place p).cells = (st.place p).cells :=
    f₁ ▸ ⟨put_keep (·.claims) rfl, put_keep (·.cells) rfl⟩
  simp only [asked, leads_bind] at e
  obtain ⟨s₂, e₂, e⟩ := e
  obtain ⟨o, vb⟩ := val_answer (t := t) ((k₁ pj).member mj) ⟨ne, by rw [lu]; rfl⟩
  obtain ⟨f₂, h₂, k₂⟩ := h₁.passes hH (.answer pj q) rfl vb e₂
  rw [← f₂] at h₂ k₂
  have to_ : ((st.place pj).toward pj q.K q.asker).target = pu := by simp only [Local.toward, lu, Option.getD_some]
  rw [a₁, to_, show q.ct.open pj = q.ct.secret from if_pos from_] at f₂
  obtain ⟨a, ha⟩ : ∃ a, a = (st.place pj).answer D t pj q Gj.key := ⟨_, rfl⟩
  rw [← ha] at f₂
  have sent : a.ct = some ((st.place pj).toward pj q.K q.asker) := ha ▸ rfl
  have last : s₂.logs.tags.getLast? = some (q.ct.secret, D.H (.answer q (some pu) a)) := by simp [f₂]
  have a₂ : s₂.place pu = s₁.place pu := f₂ ▸ State.put_ne _ far.symm
  have c₂ (p) : (s₂.place p).claims = (st.place p).claims ∧ (s₂.place p).cells = (st.place p).cells := by
    rw [← (c₁ p).1, ← (c₁ p).2, f₂, ← a₁]; exact ⟨put_keep (·.claims) rfl, put_keep (·.cells) rfl⟩
  split at e
  swap
  · rename_i no; exact (no ⟨a, by rw [last, sent]; rfl⟩).elim
  rename_i ex
  have pick : ex.choose = a := (Word.answer.inj (hH (Prod.mk.inj (Option.some.inj (ex.choose_spec.symm.trans last))).2)).2.2
  rw [pick] at e
  obtain ⟨tr, -, h₀⟩ := h
  have vc := val_file (t := t) ((k₂ pu).member ((k₁ pu).member mu)) (a₂ ▸ asked) sent (.inr (List.mem_of_getLast? last))
    (by simpa only [ha, Local.answer, List.map_map, comp_def] using h₀.trace.rows_nodup (p := pj) (.head _))
    (fun y hy => by rw [ha] at hy; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; rfl)
    fun y hy => .inl (by rw [f₂]; exact List.mem_append_right _ (List.mem_map_of_mem hy))
  obtain ⟨rfl, h₃, k₃⟩ := h₂.passes hH (.file pu (st.place pu).count a) rfl vc e
  refine ⟨h₃, fun p => (k₁ p).trans ((k₂ p).trans (k₃ p)), fun p => ?_, fun p R i c => ?_, fun R v row sh e => ?_⟩
  · rw [← (c₂ p).1, State.put_place]; split
    · subst p; exact List.subset_append_left _ _
    · exact List.Subset.refl _
  · rw [← (c₂ p).2, State.put_place]; split
    · subst p; exact update_of_ne (c.resolve_left (by simp)) ..
    · rfl
  · simp only [State.put_self, update_self]
    rw [ha]
    exact ⟨List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, mem_of_lookup e, rfl⟩, rfl⟩), fun hR => by rw [filed_cell to_ from_ hR e]; rfl⟩

end KeyMoves
