import MoulinUnaided.Proof.Adaptive.Forms
import Adaptive.Proof.Cells
/-! # The whole run, cell by cell -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {g : Table}

def fallen : Event (scheme Q) → Option ℕ | .corrupt i => some i | _ => none
/-- The corrupted parties, oldest first. -/
def order (w : Log (scheme Q)) : List ℕ := (w.events.filterMap fallen).reverse
theorem mem_order (w : Log (scheme Q)) (i : ℕ) : i ∈ order w ↔ w.Corrupt i := by
  simp only [order, List.mem_reverse, List.mem_filterMap, Log.Corrupt]
  constructor
  · rintro ⟨e, he, c⟩; cases e <;> simp [fallen] at c; exact c ▸ he
  · exact fun h => ⟨_, h, rfl⟩
theorem order_step (w : Log (scheme Q)) (i run x o n) : order (w.add (.step i run x o n)) = order w := rfl
theorem order_corrupt (w : Log (scheme Q)) (i : ℕ) : order (w.add (.corrupt i)) = order w ++ [i] := by
  simp [order, Log.add, fallen]
theorem corrupt_step (w : Log (scheme Q)) (i run x o n) : (w.add (.step i run x o n)).Corrupt = w.Corrupt := by
  funext j; simp [Log.Corrupt, Log.add]

abbrev RS (Q : Caps) := Config (scheme Q)
abbrev SS (Q : Caps) := (Log (scheme Q) × Board × Memo) × CS
def realHost (Q : Caps) (g : Table) (x : Move (scheme Q)) (s : RS Q) : PMF (x.Reply × RS Q) := fixed g ((model Q).answer x s)
/-- A cell names all corruptions in their order, and for each key session the weights and the corrupt receivers of its lists. -/
abbrev Cell := List ℕ × Plans
def Open (c : Cell) (s : RS Q) : Prop := order s.log <+: c.1 ∧ Alive c.1 c.2 s.log.Corrupt s.shared.1
def Inv (g : Table) (c : Cell) (s : RS Q) (t : SS Q) : Prop := t.1.1 = s.log ∧
  ∃ rem, c.1 = order s.log ++ rem ∧ Both Q g c.1 rem c.2 s.log.Corrupt s.shared.1 s.shared.2 t.1.2.1 t.1.2.2 t.2

theorem real_step {w : Log (scheme Q)} {st b s i run x} (ok : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)) :
    realHost Q g (.step i run x) ⟨w, st, b, s⟩ = .pure (some ((), (act Q g w.Corrupt i run b x).1),
      ⟨w.add (.step i run x () (act Q g w.Corrupt i run b x).1), update st i (), (act Q g w.Corrupt i run b x).2, s⟩) := by
  simp only [realHost, Model.answer]
  rw [if_pos ⟨ok.1, trivial, ok.2⟩, link_eq]
  show (PMF.pure ()).bind (fun _ => fixed g (Prog.serve (link Q w.Corrupt i) ((fun n => (((), n), ())) <$> step call run x) (b, s) >>= _)) = _
  rw [PMF.pure_bind]
  refine (Hop.fixed_bind g _ _).trans ?_
  have : fixed g (Prog.serve (link Q w.Corrupt i) ((fun n => (((), n), ())) <$> step call run x) (b, s)) =
      .pure ((((), (act Q g w.Corrupt i run b x).1), ()), (act Q g w.Corrupt i run b x).2, s) := by
    rw [serve_map, Hop.fixed_map]; exact (congrArg _ (real_act i run x)).trans (PMF.pure_map ..)
  exact (congrArg (PMF.bind · _) this).trans (PMF.pure_bind ..)
/-- Each real move lets the log and the board grow, and keeps the facts on real runs. -/
theorem real_move (x : Move (scheme Q)) (s : RS Q) : ∀ r ∈ (realHost Q g x s).support,
    order s.log <+: order r.2.log ∧ Grows s.log.Corrupt s.shared.1 r.2.shared.1 ∧ (Known s.log s.shared.1 → Known r.2.log r.2.shared.1) := by
  obtain ⟨w, st, b, s⟩ := s
  intro r hr
  have same {a : x.Reply} (h : r ∈ (PMF.pure (a, (⟨w, st, b, s⟩ : RS Q))).support) :
      order w <+: order r.2.log ∧ Grows w.Corrupt b r.2.shared.1 ∧ (Known w b → Known r.2.log r.2.shared.1) := by
    cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨List.prefix_rfl, .refl b, id⟩
  cases x with
  | oracle z => exact same hr
  | step i run x =>
    by_cases ok : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
    · rw [real_step ok] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨List.prefix_rfl, (act_form i run x).grows, fun K => K.form ok.2 (act_form i run x)⟩
    · simp only [realHost, Model.answer] at hr
      rw [if_neg fun z => ok ⟨z.1, z.2.2⟩] at hr; exact same hr
  | corrupt i =>
    simp only [realHost, Model.answer] at hr
    split at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨by rw [order_corrupt]; exact List.prefix_append .., .refl b, fun K => K.step (later_add w _) (.refl (bad := w.Corrupt) b)
        (fun _ c => later_add w _ _ c) (fun j rn t t' h h' => K.once j rn t t' (by simpa [Log.Started, Log.add] using h)
          (by simpa [Log.Started, Log.add] using h')) (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl)
        (fun j rn k h => .inl (by simpa [Log.Noted, Log.add] using h)) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl) fun _ _ => .inl⟩
    · exact same hr
  | ideal c x =>
    simp only [realHost, Model.answer] at hr
    split at hr
    · rename_i hc
      rw [Hop.fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rcases (ask_form hc x z hz).2 with e | ⟨t, y, a0, a1, a2, a3, e⟩ | ⟨sid, y, new, e⟩ <;> simp only [e]
      · exact ⟨List.prefix_rfl, .refl b, id⟩
      · exact ⟨List.prefix_rfl, grows_keyStart a0.1 y, fun K => K.keyStart a0 a1 a2 a3⟩
      · exact ⟨List.prefix_rfl, grows_start new y, fun K => K.step (fun _ => id) (grows_start (bad := w.Corrupt) new y) (fun _ => id)
          K.once (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl)
          (fun _ => .inl) fun _ _ => .inl⟩
    · exact same hr
/-- A cell that is closed stays closed. -/
theorem shut (c : Cell) (x : Move (scheme Q)) (s : RS Q) (h : ¬ Open c s) : ∀ r ∈ (realHost Q g x s).support, ¬ Open c r.2 := by
  intro r hr o
  obtain ⟨h1, G, -⟩ := real_move x s r hr
  have more {j} (e : s.log.Corrupt j) : r.2.log.Corrupt j := (mem_order ..).1 (h1.subset ((mem_order ..).2 e))
  refine h ⟨h1.trans o.1, fun t z e => ?_, fun t y hy => o.2.2 t y (G.listed t y hy)⟩
  obtain ⟨few, pl⟩ := o.2.1 t z (G.keyed t z e)
  have done := o.2.2 t
  refine ⟨few, fun new y hy => ?_⟩
  cases c' : r.2.shared.1.listed t with
  | none => exact ⟨(monotone_filter_right _ fun _ _ => more).trans (pl c' y hy).1, (pl c' y hy).2⟩
  | some y' =>
    cases (done y' c').symm.trans hy
    rw [G.opens t y new c', show s.shared.1.parties t = z.c.parties by simp [Board.parties, e]]
    exact ⟨subset_rfl, monotone_filter_right _ fun j _ e => (h1.trans o.1).subset ((mem_order ..).2 e)⟩

/-- One move in an open cell. -/
theorem one_move (c : Cell) (x : Move (scheme Q)) (s : RS Q) (t : SS Q) (I : Inv g c s t) :
    Coupled (fun r r' => ¬ Open c r.2 ∨ (r.1 = r'.1 ∧ Inv g c r.2 r'.2)) 1 0 (realHost Q g x s) (under (core Q g) (host Q) x t) := by
  obtain ⟨l, plan⟩ := c
  obtain ⟨w, st, b, s⟩ := s
  obtain ⟨⟨w', b', n⟩, σ'⟩ := t
  obtain ⟨rfl, rem, hl, B⟩ : w' = w ∧ ∃ rem, l = order w ++ rem ∧ Both Q g l rem plan w.Corrupt b s b' n σ' := I
  cases x with
  | oracle z =>
    simp only [under, host, lawWith_map]
    rw [core_oracle]
    simp only [PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, rfl, rem, hl, B⟩)
  | step i run x =>
    by_cases ok : ¬ w'.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w'.Started i run t)
    · rw [real_step ok]
      by_cases live : Alive l plan w'.Corrupt (act Q g w'.Corrupt i run b x).2
      swap
      · refine coupled_left _ fun r hr _ => .inl fun o => live ?_
        cases (PMF.mem_support_pure_iff ..).1 hr
        have := o.2
        exact (congrArg (Alive l plan · _) (corrupt_step w' i run x () _)).mp this
      obtain ⟨b₂', n₂, σ₂, e', B₂⟩ := shad_act B i run x live.2
      have r2 : under (core Q g) (host Q) (.step i run x) ((w', b', n), σ') = .pure (some ((), (act Q g w'.Corrupt i run b x).1),
          (w'.add (.step i run x () (act Q g w'.Corrupt i run b x).1), b₂', n₂), σ₂) := by
        simp only [under, host, if_pos ok, lawWith_map]
        erw [show lawWith _ _ _ = _ from e']
        simp only [PMF.pure_map]
      rw [r2]
      exact Coupled.pure (.inr ⟨rfl, rfl, rem, hl, (corrupt_step w' i run x () _).symm ▸ B₂⟩)
    · simp only [realHost, Model.answer, under, host, if_neg ok]
      rw [if_neg fun z => ok ⟨z.1, z.2.2⟩]
      simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, rfl, rem, hl, B⟩)
  | corrupt i =>
    simp only [realHost, Model.answer, under, host, lawWith_pure, PMF.pure_map]
    by_cases c : w'.Corrupt i
    · rw [if_neg fun z => z.2 c, if_neg (not_not.2 c)]; exact Coupled.pure (.inr ⟨rfl, rfl, rem, hl, B⟩)
    · rw [if_pos ⟨trivial, c⟩, if_pos c]
      refine Coupled.pure (or_iff_not_imp_left.2 fun o => ?_)
      obtain ⟨⟨rem', e⟩, al⟩ := not_not.1 o
      rw [order_corrupt, hl, List.append_assoc] at e
      obtain rfl : i :: rem' = rem := List.append_cancel_left e
      exact ⟨rfl, rfl, rem', by rw [order_corrupt, hl]; simp,
        B.corrupt (fun j => by simp [Log.Corrupt, Log.add, or_comm]) fun t x e => (al.1 t x e).2⟩
  | ideal c x =>
    simp only [realHost, Model.answer, under, host]
    split
    · rename_i hc
      simp only [Hop.fixed_map, lawWith_map, PMF.map_comp]
      refine ((ask_coupled B hc x).mono (fun r r' e => ?_) le_rfl le_rfl).map
      rcases e with dead | ⟨e, B₂⟩
      · exact .inl fun o => dead o.2
      · exact .inr ⟨congrArg some e, rfl, rem, hl, B₂⟩
    · simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, rfl, rem, hl, B⟩)
end MoulinUnaided.Adaptive
