import RimeCapped.Levers.Proof.Any.Front.LinkRel
/-! # Any T of N: a step on a session, in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Mid (folds folds_inv)
variable {G : Sharing} {D : Draws G} {α β γ : Type}

variable (A : Mat) (key : Key G)
/-- The law q of the middle game lies below the code d of the front, along post. -/
def Sim (q : PMF γ) (d : Front.Code D β) (s : World D) (post : γ → β → World D → Prop) : Prop :=
  ∀ (F : γ → ℝ≥0∞) (Φ : β → World D → ℝ≥0∞), (∀ v b s', post v b s' → F v ≤ Φ b s') → mean q F ≤ after A key d s Φ
/-- The records agree, and the facts on such states hold. -/
def St.Fine (t : St G) : Prop := t.Sound ∧ t.Sane
/-- After a move: equal replies and related states, unless the records disagree. -/
def Moved (r : β × St G × Table D) (b : β) (s : World D) : Prop :=
  ¬ r.2.1.Fine ∨ r.1 = b ∧ ∃ ν f c, s = world r.2.2 f c ∧ Tied key ν r.2.1 f c
/-- After the body of a step on the session h: both fail and nothing else has changed, or the records disagree, or both pass. -/
def Stepped (f : Front.State D) (c : Core.State G) (h : ℕ) (r : Done D β) (b : Option (β × Front.Shadow G)) (s : World D) : Prop :=
  r.1 = none ∧ b = none ∧ s = world r.2 f c ∨ ∃ v t', r.1 = some (v, t') ∧ (¬ t'.Fine ∨ ∃ sh ν' f' c', b = some (v, sh) ∧ s = world r.2 f' c' ∧
    Tied key ν' t' { f' with sessions := f'.sessions.set h { sh with stage := sh.passed } } c')
variable {A key} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {h : ℕ} {u : Rec G}
/-- An end of a step whose records disagree lies below any code. -/
theorem Stepped.free {F : Done D β → ℝ≥0∞} {Φ : Option (β × Front.Shadow G) → World D → ℝ≥0∞}
    (hF : ∀ v b s', Stepped key f c h v b s' → F v ≤ Φ b s') {v : β} {t' : St G} (bad : ¬ t'.Fine) (T : Table D) (b s) :
    F (some (v, t'), T) ≤ Φ b s := hF _ _ _ (.inr ⟨v, t', rfl, .inl bad⟩)
theorem after_close (T : Table D) (f : Front.State D) (c : Core.State G) (i : Party G) (b n : ℕ) (Φ : (Fin n → Unit) → World D → ℝ≥0∞) :
    after A key (each n fun ℓ => Front.core D (.close i (b + ℓ))) (world T f c) Φ =
      Φ (fun _ => ()) (world T f { c with books := update c.books i ((c.books i).closed (Ico b (b + n))) }) := by
  rw [after_each _ (fun _ => pure ()) (fun _ _ => ())
    (fun ℓ _ s => { s with books := update s.books i ((s.books i).closed {b + ℓ.val}) }) (fun _ _ => True) f
    (fun _ _ _ _ _ => by rw [after_core, mean_run_pure]; exact mean_pure _ _) (fun _ _ _ _ => trivial) trivial, each_pure, mean_run_pure]
  congr 2
  refine folds_inv (fun m (s : Core.State G) => s = { c with books := update c.books i ((c.books i).closed (Ico b (b + m))) }) (fun j s e => ?_)
    (s := c) (by simp [Books.closed])
  subst e
  simp only [update_self, update_idem, Books.closed, sdiff_sdiff_left, sup_eq_union, ← Nat.add_assoc,
    Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right b j), union_comm, insert_eq]
theorem Tied.get (L : Tied key ν t f c) (h : ℕ) : f.sessions[h]? = t.sessions[h]?.map (shadow t ν) := by rw [L.shadows, List.getElem?_map]
theorem Tied.lose (L : Tied key ν t f c) (hs : t.Shape) (hu : t.sessions[h]? = some u) :
    Tied key ν (t.lose h u) { f with sessions := f.sessions.set h { shadow t ν u with stage := 0 } }
      { c with books := update c.books u.i ((c.books u.i).closed u.slots) } := by
  have mu := List.mem_of_getElem? hu
  have n : u.Then { u with stage := 0 } := ⟨rfl, rfl, fun c => ⟨c, rfl, rfl, rfl⟩, fun c => ⟨c, rfl, rfl⟩, fun c => ⟨c, rfl⟩⟩
  have bk (i) : ((t.lose h u).books i).att = (t.books i).att ∧ ((t.lose h u).books i).next = (t.books i).next := by
    by_cases q : i = u.i
    · subst q; simp [St.lose, Books.closed]
    · simp [St.lose, q]
  exact L.set hs hu rfl n rfl rfl (fun _ _ => rfl) rfl (fun p => ⟨.inl ⟨p, rfl⟩, (bk _).1 ▸ L.room u mu p⟩) .inl (fun i => (bk i).1.ge)
    (fun _ _ _ _ _ => .rfl) (fun _ _ => rfl) rfl (L.attempts u mu) (L.early u mu) L.key₁ L.key₂ L.gid (by rw [L.books]; rfl) L.given
    (fun i => by rw [(bk i).1, (bk i).2]; exact L.next i) L.aimed L.flagged rfl (L.owed.put hs hu rfl n rfl rfl rfl)
    (L.listed.put hs hu rfl (fun _ => id) (L.listed u mu)) (L.tags.put hs hu rfl n id rfl)
theorem take_sim (L : Tied key ν t f c) (s : t.Sane) (T : Table D) (h n : ℕ) (step : Rec G → Dig → PMF (Done D β))
    (step' : Front.Shadow G → Dig → OptionT (Front.Code D) (β × Front.Shadow G))
    (pass : ∀ u g, t.sessions[h]? = some u → u.stage = n → u.passed = n → t.gid = some g →
      Sim A key (step u g) (step' (shadow t ν u) g).run (world T f c) (Stepped key f c h)) :
    Sim A key (take t T h n step) (Front.take D h n step') (world T f c) (Moved key) := by
  intro F Φ hF
  rw [Front.take, after_bind, after_get, take, show (world T f c).1.sessions[h]? = _ from L.get h]
  rcases hu : t.sessions[h]? with _ | u
  · simp only [Option.map_none, Option.elim_none, mean_pure', after_pure]
    exact hF _ _ _ (.inr ⟨rfl, ν, f, c, rfl, L⟩)
  let Ψ : Option (β × Front.Shadow G) → World D → ℝ≥0∞ := fun r s => after A key (do
    modify fun s => { s with sessions := s.sessions.set h (r.elim { shadow t ν u with stage := 0 } fun r => { r.2 with stage := r.2.passed }) }
    if r.isNone ∧ 2 ≤ u.stage then discard (each G.ρ.ns fun ℓ => Front.core D (.close u.i (u.first + ℓ)))
    pure (r.map (·.1))) s Φ
  have lose (T' : Table D) : F (none, t.lose h u, T') ≤ Ψ none (world T' f c) := by
    refine (hF _ none _ (.inr ⟨rfl, ν, _, _, rfl, L.lose s.shape hu⟩)).trans_eq ?_
    simp only [Ψ, after_bind, after_modify, Option.isNone_none, true_and, Rec.slots]
    split_ifs
    · simp only [after_bind, after_discard, after_pure]
      exact (after_close T' { f with sessions := f.sessions.set h { shadow t ν u with stage := 0 } } c _ _ _ fun _ s => Φ none s).symm
    · simp only [after_bind, after_pure, Books.closed, sdiff_empty, update_eq_self]; rfl
  show _ ≤ after A key ((do test (u.stage = n ∧ n ≠ 0); step' (shadow t ν u) (← need f.gid) : OptionT (Front.Code D) _).run >>= _) _ _
  rw [after_bind]
  show _ ≤ after A key _ _ Ψ
  simp only [Option.elim_some, mean_map', after_obind, after_test, after_need, L.gid]
  split_ifs with q
  swap; · rw [mean_pure']; exact lose T
  rcases hg : t.gid with _ | g
  · simp only [Option.elim_none, mean_pure']; exact lose T
  have p : u.passed = n := by rcases (s.well u (List.mem_of_getElem? hu)).stage with z | z <;> omega
  refine pass u g hu q.1 p hg _ _ ?_
  rintro ⟨r, T'⟩ b s (⟨rfl, rfl, rfl⟩ | ⟨v, t', rfl, bad | ⟨sh, ν', f', c', rfl, rfl, L'⟩⟩)
  · exact lose T'
  · exact le_after _ _ fun _ _ => hF _ _ _ (.inl bad)
  · refine (hF _ (some v) _ (.inr ⟨rfl, ν', _, _, rfl, L'⟩)).trans_eq ?_
    simp only [Ψ, after_bind, after_modify, Option.isNone_some, Bool.false_eq_true, false_and, if_false, after_pure]; rfl
end RimeCapped.Levers.Any.Middle
