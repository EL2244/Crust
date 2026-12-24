import LargeTables.Proof.Engine.Luck.Step

/-! The mean of a potential over one call. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common SeedEngine Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}
variable {Ω : Type} (W : Peeks.World (Peek.Ans (G := G)) Ω) (ω : Ω)

/-- What follows a successful Live.take. -/
def after (C : Finset G.H) (i : G.H) (n : ℕ) (p : Past G) (o : Option G.Live × Pub G) : Looks G (G.Sent × Pub G) := match o.1 with
  | none => pure (.stop, o.2.set i n p .stopped)
  | some L =>
    let p' : Past G := { p with L, trail := if p.L.seen.length < L.seen.length then p.trail ++ [L.now] else p.trail }
    if L.taken = L.levels + 4 then (.stop, ·) <$> passes i n p' (o.2.set i n p' .passed) else
      let s := o.2.set i n p' .live
      sends i n p' { s with early := s.early ∨ (L.taken = L.prog.depth ∧ s.Early C L.rid) }
theorem leaves_map {α β : Type} {P : β → Prop} (f : α → β) {p : Looks G α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {α : Type} {P P' : α → Prop} {p : Looks G α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_after {s s₁ : Pub G} {i n p d} {o : Option G.Live} (hp : s.runs i n = some (p, .live)) (low : Low X s s₁ d)
    (e : s₁.early = s.early ∧ s₁.known = s.known ∧ s₁.salts = s.salts ∧ s₁.runs = s.runs ∧ s₁.run = s.run)
    (h₀ : o = none → ∀ i n a, d ≠ .note i n a) (h₁ : ∀ L, o = some L → ∀ t, Took i n p { p with L, trail := t } d) :
    Leaves (fun r => Step C X s r.2 d) (after C i n p (o, s₁)) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  have low' (s₂ : Pub G) (a : s₂.tab = s₁.tab) (b : s₂.drawn = s₁.drawn) (c : s₂.clash = s₁.clash) : Low X s s₂ d := by
    cases d <;> simpa only [Low, a, b, c] using low
  rcases o with _ | L
  · exact ⟨low' _ rfl rfl rfl, .same e₅ (fun j m => by simpa only [Pub.set, e₄] using put_map s.runs (·.1) (b' := (p, .stopped)) hp rfl j m) (e₁ ▸ Iff.rfl) (h₀ rfl) (.inl e₃),
      fun _ => e₂⟩
  · have took := h₁ L rfl (if p.L.seen.length < L.seen.length then p.trail ++ [L.now] else p.trail)
    have f₁ : L.prog = p.L.prog := took.fixed.1
    have f₂ : L.rid = p.L.rid := took.fixed.2.1
    simp only [after]
    split_ifs with h
    all_goals first
      | refine leaves_map _ (leaves_mono (leaves_passes _ _ _ _) fun r l => Step.like ?_ l)
        refine ⟨low' _ rfl rfl rfl, .took i n p _ .passed hp (h₁ L rfl _) e₃ e₅ (by simp only [Pub.set, e₄]; rfl) ?_, fun _ => e₂⟩
        have : L.taken ≠ p.L.prog.depth := by rw [h, Live.levels, f₁]; omega
        simp only [Pub.set, e₁, this, false_and, or_false]
      | refine leaves_mono (leaves_sends _ _ _ _) fun r l => Step.like ?_ l
        refine ⟨low' _ rfl rfl rfl, .took i n p _ .live hp (h₁ L rfl _) e₃ e₅ (by simp only [Pub.set, e₄]; rfl) ?_, fun _ => e₂⟩
        simp only [Pub.set, e₁, f₁, f₂]; rfl

theorem mean_chain (L : G.Live) (e : G.Pub) (s : Pub G) (τ) (Ψ : (G.Live × Pub G) × Log G → ℝ≥0∞) :
    mean (lawWith (W.host ω) ((L.chain e).serve (ask X) s) τ) Ψ = mean (ro (Hash.law G) (.chain L.seen.length L.now e) s.tab) fun r =>
      Ψ (({ L with taken := L.taken + 1, seen := L.seen ++ [(e, r.1.2)], now := r.1.1 },
        { s with tab := r.2, clash := s.clash ∨ Clash X s.tab (.chain L.seen.length L.now e) r.1 }), τ) := by
  show mean (lawWith _ (ask X _ s >>= _) τ) _ = _
  rw [mean_lawWith_seq, mean_ask]; exact congrArg _ (funext fun r => mean_lawWith_pure ..)
theorem serve_map {α β : Type} (f : α → β) (p : G.Code α) (s : Pub G) (τ) (Ψ : (β × Pub G) × Log G → ℝ≥0∞) :
    mean (lawWith (W.host ω) ((f <$> p).serve (ask X) s) τ) Ψ = mean (lawWith (W.host ω) (p.serve (ask X) s) τ) fun r => Ψ ((f r.1.1, r.1.2), r.2) := by
  rw [mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map]

theorem mean_took {s : Pub G} {i n p} (hp : s.runs i n = some (p, .live)) {e : G.Reply} (due : Due p.L i e) (f : Prop) (τ)
    {Ψ : Pub G → Log G → ℝ≥0∞} {Φ : Draw G → ℝ≥0∞} {B} (h : ∀ d s' τ', Step C X s s' d → Ψ s' τ' ≤ Φ d) (hB : Laws (.reply i n e) s Φ B) :
    mean (lawWith (W.host ω) ((takeAs p.L e).serve (ask X) { s with forged := f } >>= after C i n p) τ) (fun r => Ψ r.1.2 r.2) ≤ B := by
  rw [mean_lawWith_seq]
  have fin {s₁ d o} (τ') := fun a b c d' => le_of_leaves W ω (Ψ := fun r => Ψ r.1.2 r.2) (leaves_after (C := C) (X := X) (s₁ := s₁) (d := d) (o := o) hp a b c d') τ'
    fun r hr => h d _ _ hr
  have chain (e' : G.Pub) (g : G.Live → Option G.Live) (hg : ∀ L L', g L = some L' → L' = L) (late : p.L.prog.depth ≤ p.L.taken) :
      mean (lawWith (W.host ω) ((g <$> p.L.chain e').serve (ask X) { s with forged := f }) τ)
        (fun r => mean (lawWith (W.host ω) (after C i n p r.1) r.2) fun r => Ψ r.1.2 r.2) ≤ B := by
    rw [serve_map, mean_chain]
    refine le_trans (mean_mono _ fun r hr => ?_) (hB.2.1 rfl _)
    refine fin _ (by exact low_ask hr rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => nofun) fun L hL t => ?_
    rw [hg _ _ hL]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun c => absurd c (by show p.L.taken + 1 ≠ _; omega), nofun, rfl⟩
  cases e with
  | slices sum y =>
    simp only [takeAs]
    split_ifs with c
    · refine le_trans (le_of_eq (mean_bind _ _ _)) (le_trans (mean_mono _ fun a _ => ?_) (hB.2.2.2 rfl i n))
      refine (mean_pure _ _).le.trans (fin _ ⟨rfl, rfl, Iff.rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ nofun fun L hL t => ?_)
      cases hL
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun l => absurd c (by omega), fun _ => rfl, fun _ _ _ _ => c, rfl⟩
    · refine le_trans ((mean_pure _ _).le.trans (fin (d := .quiet) _ ⟨rfl, rfl, Iff.rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ nofun fun L hL t => ?_)) hB.1
      cases hL
      have : p.L.taken + 1 ≤ p.L.prog.depth := due
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun l => absurd l (by omega), fun l => absurd l c, nofun, rfl⟩
  | notes a => exact chain _ _ (fun _ _ h => (Option.some.inj h).symm) due.1.ge
  | level a => exact chain _ _ (fun _ _ h => by split_ifs at h; exact (Option.some.inj h).symm) due.1.le
  | form sum y o => exact chain _ _ (fun _ _ h => (Option.some.inj h).symm) (by have : _ = _ := due; unfold Live.levels at this; omega)
  | blind a => exact chain _ _ (fun _ _ h => (Option.some.inj h).symm) (by have : _ = _ := due; unfold Live.levels at this; omega)
  | echo sum =>
    have late : p.L.prog.depth ≤ p.L.taken := by have : _ = _ := due; unfold Live.levels at this; omega
    show mean (lawWith _ (ask X _ _ >>= _) τ) _ ≤ _
    rw [mean_lawWith_seq, mean_ask]
    refine le_trans (mean_mono _ fun r hr => ?_) (hB.2.1 rfl _)
    refine (mean_pure _ _).le.trans (fin _ (by exact low_ask hr rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => nofun) fun L hL t => ?_)
    cases hL
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun c => absurd c (by show p.L.taken + 1 ≠ _; omega), nofun, rfl⟩
  | last sum y =>
    have late : p.L.prog.depth ≤ p.L.taken := by have := due.1; unfold Live.levels at this; omega
    refine le_trans ((mean_pure _ _).le.trans (fin (d := .quiet) _ ⟨rfl, rfl, Iff.rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ nofun fun L hL t => ?_)) hB.1
    cases hL
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun c => absurd c (by show p.L.taken + 1 ≠ _; omega), nofun, rfl⟩

theorem mean_whole (c : G.Call) (s : Pub G) (τ) {Ψ : Pub G → Log G → ℝ≥0∞} {Φ : Draw G → ℝ≥0∞} {B}
    (h : ∀ d s' τ', Step C X s s' d → Ψ s' τ' ≤ Φ d) (hB : Laws c s Φ B) :
    mean (lawWith (W.host ω) (whole C C' X c s) τ) (fun r => Ψ r.1.2 r.2) ≤ B := by
  have quiet (s' : Pub G) (τ') (a : Low X s s' .quiet) (b : s'.run = s.run) (c : ∀ j n, (s'.runs j n).map (·.1) = (s.runs j n).map (·.1))
      (d : s'.early = s.early) (e : s'.salts = s.salts) (f : s.known.isSome → s'.known = s.known) : Ψ s' τ' ≤ B :=
    (h .quiet s' τ' ⟨a, .same b c (d ▸ Iff.rfl) nofun (.inl e), f⟩).trans hB.1
  have stay (τ') : Ψ s τ' ≤ B := quiet s τ' ⟨rfl, rfl, Iff.rfl⟩ rfl (fun _ _ => rfl) rfl rfl fun _ => rfl
  cases c with
  | hash z =>
    simp only [whole]; rw [mean_ask]
    refine le_trans (mean_mono _ fun r hr => h _ _ _ ?_) (hB.2.1 rfl z)
    exact ⟨low_ask hr rfl rfl rfl, .same rfl (fun _ _ => rfl) Iff.rfl nofun (.inl rfl), fun _ => rfl⟩
  | fix k => exact (mean_pure _ _).le.trans (quiet _ _ ⟨rfl, rfl, Iff.rfl⟩ rfl (fun _ _ => rfl) rfl rfl fun k => by
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 k; simp [e])
  | store ρ l y => exact (mean_pure _ _).le.trans (quiet _ _ ⟨rfl, rfl, Iff.rfl⟩ rfl (fun _ _ => rfl) rfl rfl fun _ => rfl)
  | draw i =>
    simp only [whole]
    split_ifs
    · rw [mean_lawWith_map, mean_lawWith_sample]
      refine le_trans (mean_mono _ fun a _ => h (.salt a) _ _ ?_) (hB.2.2.1 rfl)
      exact ⟨⟨rfl, rfl, Iff.rfl⟩, .same rfl (fun _ _ => rfl) Iff.rfl nofun (.inr ⟨i, a, rfl⟩), fun _ => rfl⟩
    · exact (mean_pure _ _).le.trans (stay _)
  | start i x priv =>
    simp only [whole]
    split
    · exact (mean_pure _ _).le.trans (stay _)
    split_ifs with c
    · rw [mean_lawWith_seq, mean_ask]
      refine (mean_mono _ fun r hr => ?_).trans (hB.2.1 rfl (.name x))
      rw [mean_lawWith_seq]
      refine le_of_leaves W ω (leaves_sends _ _ _ _) _ fun y l => (mean_pure _ _).le.trans (h _ _ _ (Step.like ?_ l))
      exact ⟨by exact low_ask hr rfl rfl rfl, .start i _ (by rw [c.1]; nofun) rfl rfl rfl rfl Iff.rfl nofun, fun _ => rfl⟩
    · exact (mean_pure _ _).le.trans (stay _)
  | reply i n e =>
    simp only [whole]
    split
    · rename_i p hp
      have stop (τ') : Ψ (s.set i n p .stopped) τ' ≤ B :=
        quiet _ _ ⟨rfl, rfl, Iff.rfl⟩ rfl (fun j m => put_map s.runs (·.1) (b' := (p, .stopped)) hp rfl j m) rfl rfl fun _ => rfl
      split_ifs with due
      · rw [mean_lawWith_call_seq]
        refine mean_le _ fun r _ => ?_
        split_ifs
        exacts [mean_took W ω hp due _ _ h hB, (mean_pure _ _).le.trans (stop _)]
      · exact (mean_pure _ _).le.trans (stop _)
    · exact (mean_pure _ _).le.trans (stay _)
  | result i n => exact (mean_pure _ _).le.trans (stay _)

/-- The mean over one call, from a state of Reach. -/
theorem mean_host {fake moved : Bool} (ω : Omega G) (c : G.Call) {s : Pub G × Log G} (hs : Reach C C' X s.1 s.2) {Ψ : Pub G × Log G → ℝ≥0∞}
    {Φ : Draw G → ℝ≥0∞} {B} (h : ∀ d s' τ', Reach C C' X s' τ' → Step C X s.1 s' d → Ψ (s', τ') ≤ Φ d) (hB : Laws c s.1 Φ B) :
    mean (host C C' X fake moved ω c s) (fun r => Ψ r.2) ≤ B := by
  rw [mean_congr _ (g' := fun r => if Reach C C' X r.2.1 r.2.2 then Ψ r.2 else 0) fun r hr => (if_pos (reach_host C C' X hs r hr)).symm]
  rw [host, under, mean_map]
  refine mean_whole _ ω c s.1 s.2 (Ψ := fun s' τ' => if Reach C C' X s' τ' then Ψ (s', τ') else 0) (fun d s' τ' st => ?_) hB
  split_ifs with r
  exacts [h d s' τ' r st, zero_le]

end LargeTables.Engine.Luck
