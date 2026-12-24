import LargeTables.Proof.Join.Bad.Priced

/-! # A list that is taken -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {s s' : F.Home} {f : F.setting.Func} {T T' : Tb F}

theorem honest_of {M : Mode F} {j o g} (t : Tidy C C' X M f) (h : Holds f j o g) : j ∉ C := by
  obtain ⟨n, -, hp⟩ := h
  obtain ⟨rid, B, hj, -⟩ := t.passed j n g hp
  exact (t.joined j n rid hj).1
/-- A step that moves the stage of j alone. -/
theorem Inv.moved {S j x} (h : Inv C C' X key c s f T) (a : Adds S T T') (reach : Reach C C' X (star C' false key) (shownKey key) (s', f))
    (stage : s'.stage = update s.stage j x) (up : level (s.stage j) ≤ level x)
    (macs : ∀ l i k y, S (keyed (.mac l i k y)) → (k = j ∧ l.number < level x) ∨ (Ready f T' l.number l.first l.second ∧ y = trueList key f T' l.number l.first l.second i))
    (told : Told key f T' j x) (clear : ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T' g Old) (sound : Sound key false f s') :
    Inv C C' X key c s' f T' := by
  refine h.same a reach rfl rfl (fun i => ?_) (fun l i k y b => (macs l i k y b).imp_left fun ⟨e, n⟩ => by rwa [stage, e, update_self]) (fun i => ?_) clear sound
  · rw [stage]; by_cases e : i = j
    · rwa [e, update_self]
    · rw [update_of_ne e]
  · rw [stage]; by_cases e : i = j
    · rw [e, update_self]; exact .inr told
    · exact .inl (update_of_ne e ..)
theorem told_end {j x} (hx : labelOf x = none) : Told key f T j x :=
  ⟨fun _ _ _ _ e => by simp [e, labelOf] at hx, fun _ e => by simp [hx] at e, fun _ _ _ e => by simp [e, labelOf] at hx⟩
theorem sound_at {j x} (h : Sound key false f s) : Sound key false f (s.at j x) := h
/-- The MACs that j reads. -/
def Read (l : F.Label) (j : p.Party) (z : Z F) : Prop := ∃ i y, z = keyed (.mac l i j y)
theorem Read.cases {l j l' i k y} (h : Read (F := F) l j (keyed (.mac l' i k y))) : k = j ∧ l' = l := by
  obtain ⟨_, _, e⟩ := h; cases e; exact ⟨rfl, rfl⟩

section Take
variable (ok : Setup F X C C') (h : Inv C C' X key c s f T) {j l o₁ o₂ own} (hs : s.stage j = .listed l o₁ o₂ own)
include h hs
theorem Inv.stop (a : Adds (Read l j) T T') (reach : Reach C C' X (star C' false key) (shownKey key) (s.at j .stopped, f)) :
    Inv C C' X key c (s.at j .stopped) f T' := by
  have st := h.reach.2.stage j; rw [hs] at st
  have n : l.number < 5 := Nat.lt_succ_of_le st.2.2.2.2.1
  exact h.moved a reach rfl (hs ▸ n.le) (fun l' i k y b => .inl ⟨b.cases.1, b.cases.2 ▸ n⟩) (told_end rfl)
    (h.still a fun _ ⟨_, _, e⟩ => e ▸ id) (sound_at h.sound)
include ok
/-- If no MAC in the sum is new, the slots are true. -/
theorem Inv.slots {y : p.Party → F.Entries} (me : Entries.at y (.inl j) = own) (old : ∀ i ∈ Cᶜ.erase j, macAt T l i j (Entries.at y (.inl i)) ≠ none) :
    (fun a => Entries.at y (.inr a)) = trueSlots key f T l.number l.first l.second := by
  have st := h.reach.2.stage j; rw [hs] at st
  refine slots_true ok h.reach (st.2.1.passed h.reach.1) (fun n => ?_) fun i hi => ?_
  · have b := st.2.2.2.2.2; rw [if_neg n] at b
    obtain ⟨g, v, e, -, b, -⟩ := b
    exact ⟨g, _, e, b.passed h.reach.1⟩
  · by_cases e : i = j
    · rw [e, me]; exact (h.own j l o₁ o₂ own hs).2
    · rcases h.macs l i j _ (old i (mem_erase.2 ⟨e, mem_compl.2 hi⟩)) with b | b
      · rw [hs] at b; exact (lt_irrefl _ b).elim
      · exact b.2
omit ok in
theorem Inv.told_next {v} (hv : v = trueSlots key f T l.number l.first l.second) (k w) (e : (nextLabel l v).shown[k]? = some w) :
    Ready f T (k + 1) l.first l.second ∧ w = trueSlots key f T (k + 1) l.first l.second := by
  have st := h.reach.2.stage j; rw [hs] at st
  have len : l.shown.length + 1 = l.number := st.2.2.2.1
  simp only [nextLabel] at e
  rcases lt_trichotomy k l.shown.length with b | b | b
  · exact h.shown j l (by rw [hs]; rfl) k w (by rwa [List.getElem?_append_left b] at e)
  · subst b; simp only [List.getElem?_concat_length, Option.some.injEq] at e
    rw [len, ← e]; exact ⟨(h.own j l o₁ o₂ own hs).1, hv⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
/-- A pass of list 2 on true slots: the key passes, and its copy is true. -/
theorem Inv.seeds (short : Short key) (two : l.number = 2) (pass : Passes (trueSlots key f T 2 l.first l.second) (opened (l.shown.headD (trueSlots key f T 2 l.first l.second)))) :
    Sound key false f { s with seeded := True } := by
  have st := h.reach.2.stage j; rw [hs] at st
  have b := st.2.2.2.2.2; rw [if_neg (by omega)] at b
  obtain ⟨g, v, e, hd, b, -⟩ := b
  have first := st.2.1.passed h.reach.1
  have second := b.passed h.reach.1
  obtain ⟨rid, B, x, hB, hx, hg⟩ := id second
  have so := h.sound.resolve_left Bool.false_ne_true
  have o : opened v = trueOpened f l.first := so.1 rid B _ _ x hB hx
  obtain ⟨g', e', -, w⟩ := (two ▸ (h.own j l o₁ o₂ own hs).1).2 (by omega)
  obtain rfl : g = g' := Option.some.inj (e.symm.trans e')
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 w
  have hh : l.shown.headD (trueSlots key f T 2 l.first l.second) = v := by rw [List.headD_eq_head?_getD, hd]; rfl
  rw [hh, o, e] at pass
  rw [o] at second hx
  obtain ⟨test, luck⟩ := passes_true ok h.reach short first second (h.top rid B _ _ x hB hx) hw pass
  obtain ⟨Old, -, cl⟩ := h.clear _ first
  have gap := luck.resolve_left (cl.weights g w (cl.leads (h.leads rid B g hB hg) (cl.name _ x rid (hx ▸ h.named rid B hB))) hw)
  refine .inr ⟨so.1, fun _ => ⟨test, fun g₁ o' g₂ b e => ?_⟩, so.2.2⟩
  obtain ⟨-, -, rfl⟩ := h.reach.one_second ok second b
  rw [copy_true ok h.reach first second, gap]; exact add_zero _
/-- A pass of list 4 on true slots gives the public key. -/
theorem Inv.stores (four : l.number = 4) {v} (hv : v = trueSlots key f T 4 l.first l.second) :
    Sound key false f (storedAt s j l.first ((seedOf (l.shown.getLastD v), key.1.2), imageOf v) (keyOf o₁ o₂)) := by
  have st := h.reach.2.stage j; rw [hs] at st
  have b := st.2.2.2.2.2; rw [if_neg (by omega)] at b
  obtain ⟨g, v₁, e, -, b, -, -, -, -, sd, -⟩ := b
  have so := h.sound.resolve_left Bool.false_ne_true
  have len : l.shown.length = 3 := by have := st.2.2.2.1; omega
  obtain ⟨w, hw⟩ : ∃ w, l.shown[2]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have last : l.shown.getLastD v = w := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, len, hw]; rfl
  have k := key_true (T := T) ok h.reach (st.2.1.passed h.reach.1) (b.passed h.reach.1) ((so.2.1 (sd (by omega))).2 _ _ _ (b.passed h.reach.1))
  rw [last, (h.shown j l (by rw [hs]; rfl) 2 w hw).2, hv, e, k]
  refine .inr ⟨so.1, so.2.1, fun k hk => ?_⟩
  simp only [storedAt, Home.at, Option.mem_def, Option.some.injEq] at hk ⊢
  cases hb : s.desk.book.key with
  | none =>
    refine ⟨by rw [← hk, hb]; rfl, fun n => n.elim (fun n => ?_) fun ⟨_, n, _⟩ => by cases n⟩
    obtain ⟨i, g', hi⟩ := (h.reach.2.made rfl).2.1 (.inr n)
    have := h.reach.2.stage i; rw [hi] at this
    exact this.elim (fun n => n hb) fun n => by cases n
  | some k' =>
    obtain ⟨rfl, n⟩ := so.2.2 k' hb
    exact ⟨by rw [← hk, hb]; rfl, fun m => m.elim n fun ⟨_, m, m'⟩ => m' (Option.some.inj m).symm⟩
/-- A test that holds on true slots. -/
theorem Inv.passes (short : Short key) {T₁ v} (a : Adds (Read l j) T T₁) (hv : v = trueSlots key f T l.number l.first l.second) :
    ∀ r ∈ (lawWith (ro law) (passO C key s j l o₁ o₂ v) T₁).support, Reach C C' X (star C' false key) (shownKey key) (r.1.2, f) → Inv C C' X key c r.1.2 f r.2 := by
  intro r hr reach
  have st := h.reach.2.stage j; rw [hs] at st
  have rd := (h.own j l o₁ o₂ own hs).1
  have un : ∀ z, Read l j z → ¬ Counted z := fun _ ⟨_, _, e⟩ => e ▸ id
  have send {s₀ : F.Home} {y} (e₀ : s₀.stage = s.stage) (so : Sound key false f s₀) (n : l.number ≠ 1) (hy : y = trueList key f T (l.number + 1) l.first l.second j)
      (hr : r ∈ (lawWith (ro law) (sendO C s₀ j (nextLabel l v) o₁ o₂ y) T₁).support) : Inv C C' X key c r.1.2 f r.2 := by
    obtain ⟨e, b⟩ := send_adds r hr
    have ab := a.or b
    have x : Ext f T f r.2 := ab.ext fun _ _ i => i
    have rd' : Ready f T (l.number + 1) l.first l.second := ⟨rd.1, fun _ => rd.2 n⟩
    have me : Ready f r.2 (l.number + 1) l.first l.second ∧ y = trueList key f r.2 (l.number + 1) l.first l.second j := ⟨x.ready rd', hy.trans (congrFun (x.list rd') j).symm⟩
    rw [e] at reach ⊢
    refine h.moved ab reach (by rw [← e₀]; rfl) (by rw [hs]; exact Nat.le_succ l.number) (fun l' i k y' b => ?_) (Told.ext ⟨?_, ?_, fun _ _ _ e => by cases e⟩ x)
      (h.still ab fun z b => b.elim (un z) fun ⟨_, e⟩ => e ▸ id) (sound_at so)
    · rcases b with b | ⟨_, b⟩
      · exact .inl ⟨b.cases.1, b.cases.2 ▸ Nat.lt_succ_self _⟩
      · cases b; exact .inr me
    · intro _ _ _ _ e; cases e; exact ⟨rd', hy⟩
    · intro _ e; cases e; exact h.told_next hs hv
  rw [passO] at hr
  split_ifs at hr with h₁ h₂ h₃ h₄ h₅
  · rw [mem_lawWith_pure.1 hr] at reach ⊢; exact h.stop hs a reach
  · rw [mem_lawWith_pure.1 hr] at reach ⊢
    refine h.moved a reach rfl (by rw [hs]; simp [level, h₁]) (fun l' i k y b => .inl ⟨b.cases.1, by rw [b.cases.2]; simp [level, h₁]⟩)
      (Told.ext ⟨fun _ _ _ _ e => (by cases e), ?_, ?_⟩ (a.ext fun _ _ i => i)) (h.still a un) (sound_at h.sound)
    · intro _ e; cases e; exact h.told_next hs hv
    · intro _ _ _ e i n; cases e; exact h₂ ⟨i, n⟩
  · refine send (s₀ := { s with seeded := True }) rfl (h.seeds ok hs short h₃ (by rwa [hv, h₃] at h₄)) h₁ ?_ hr
    simp only [trueList, h₃, st.2.2.1]; rfl
  · rw [mem_lawWith_pure.1 hr] at reach ⊢; exact h.stop hs a reach
  · refine send rfl h.sound h₁ ?_ hr
    have b := st.2.2.2.2.2; rw [if_neg h₁] at b
    obtain ⟨g, -, e, -, -, b, -⟩ := b
    simp only [trueList, h₅, e, b]; rfl
  · have four : l.number = 4 := by have := st.2.2.2.1; have := st.2.2.2.2.1; omega
    rw [mem_lawWith_pure.1 hr] at reach ⊢
    exact h.moved a reach rfl (by rw [hs]; simp [level, four]) (fun l' i k y b => .inl ⟨b.cases.1, by rw [b.cases.2]; simp [level, four]⟩)
      (told_end rfl) (h.still a un) (h.stores ok hs four (four ▸ hv))
end Take

end LargeTables.Run.Over.Bad
