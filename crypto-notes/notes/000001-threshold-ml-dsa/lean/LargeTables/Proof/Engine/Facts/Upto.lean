import LargeTables.Proof.Engine.Facts.Later

/-! Earlier states of a run. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {p p' : Past G}

theorem past_ext (h₁ : p.L.prog = p'.L.prog) (h₂ : p.L.rid = p'.L.rid) (h₃ : p.L.priv = p'.L.priv) (h₄ : p.L.given = p'.L.given)
    (h₅ : p.L.taken = p'.L.taken) (h₆ : p.L.slices = p'.L.slices) (h₇ : p.L.seen = p'.L.seen) (h₈ : p.L.now = p'.L.now) (h₉ : p.L.note = p'.L.note)
    (h₁₀ : p.L.formCoins = p'.L.formCoins) (h₁₁ : p.fake = p'.fake) (h₁₂ : p.trail = p'.trail) : p = p' := by
  obtain ⟨⟨⟩⟩ := p; obtain ⟨⟨⟩⟩ := p'; simp_all
theorem pubs_mono (Pr : G.Program) {k k' : ℕ} (h : k ≤ k') : pubs Pr k ≤ pubs Pr k' := by unfold pubs; split_ifs <;> omega
theorem pubs_le (Pr : G.Program) (k : ℕ) : pubs Pr k ≤ Pr.height + 3 := by unfold pubs; split_ifs <;> omega
section
variable (p) (k : ℕ)
@[simp] theorem upto_prog : (p.upto k).L.prog = p.L.prog := rfl
@[simp] theorem upto_rid : (p.upto k).L.rid = p.L.rid := rfl
@[simp] theorem upto_priv : (p.upto k).L.priv = p.L.priv := rfl
@[simp] theorem upto_given : (p.upto k).L.given = p.L.given := rfl
@[simp] theorem upto_taken : (p.upto k).L.taken = k := rfl
@[simp] theorem upto_levels : (p.upto k).L.levels = p.L.levels := rfl
@[simp] theorem upto_fake : (p.upto k).fake = p.fake := rfl
theorem upto_slices : (p.upto k).L.slices = fun ρ x => if p.L.prog.slice x ≤ k then p.L.slices ρ x else 0 := rfl
theorem upto_seen : (p.upto k).L.seen = p.L.seen.take (pubs p.L.prog k) := rfl
theorem upto_now : (p.upto k).L.now = p.digest (pubs p.L.prog k) := rfl
theorem upto_note : (p.upto k).L.note = if p.L.prog.depth ≤ k then p.L.note else 0 := rfl
theorem upto_formCoins : (p.upto k).L.formCoins = if p.L.levels < k then p.L.formCoins else 0 := rfl
theorem upto_trail : (p.upto k).trail = p.trail.take (pubs p.L.prog k) := rfl
end
theorem upto_digest (p : Past G) {k i : ℕ} (h : i ≤ pubs p.L.prog k) : (p.upto k).digest i = p.digest i := by
  unfold Past.digest
  split_ifs with z
  · rfl
  · rw [upto_trail, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]; rfl
theorem ite_ite {β : Type} {a b : Prop} {_ : Decidable a} {_ : Decidable b} {x y : β} (h : a → b) :
    (if a then (if b then x else y) else y) = if a then x else y := by
  by_cases e : a
  · rw [if_pos e, if_pos e, if_pos (h e)]
  · rw [if_neg e, if_neg e]
theorem upto_upto (p : Past G) {k k' : ℕ} (h : k ≤ k') : (p.upto k').upto k = p.upto k := by
  have m := pubs_mono p.L.prog h
  refine past_ext rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ rfl ?_
  · funext ρ x; exact ite_ite fun a => a.trans h
  · simp only [upto_seen, upto_prog, List.take_take, min_eq_left m]
  · simp only [upto_now, upto_prog, upto_digest p m]
  · exact ite_ite fun a => a.trans h
  · exact ite_ite fun a => a.trans_le h
  · simp only [upto_trail, upto_prog, List.take_take, min_eq_left m]
/-- p is an earlier state of p'. -/
def Past.Le (p p' : Past G) : Prop := p.L.taken ≤ p'.L.taken ∧ p = p'.upto p.L.taken
theorem Past.Le.trans {p'' : Past G} (h : p.Le p') (k : p'.Le p'') : p.Le p'' :=
  ⟨h.1.trans k.1, by rw [← upto_upto p'' h.1, ← k.2]; exact h.2⟩
theorem Past.Le.prog (h : p.Le p') : p.L.prog = p'.L.prog := by rw [h.2]; rfl
theorem Past.Le.rid (h : p.Le p') : p.L.rid = p'.L.rid := by rw [h.2]; rfl
theorem Past.Le.levels (h : p.Le p') : p.L.levels = p'.L.levels := by rw [h.2]; rfl
theorem Past.Le.upto (h : p.Le p') {k} (hk : k ≤ p.L.taken) : p'.upto k = p.upto k := by rw [← upto_upto p' hk, ← h.2]

/-- What holds of a run by itself. -/
structure Shaped (j : G.H) (p : Past G) : Prop where
  self : p = p.upto p.L.taken
  seen : p.L.seen.length = pubs p.L.prog p.L.taken
  trail : p.trail.length = p.L.seen.length
  zero : ∀ ρ x, p.L.prog.slice x = 0 → p.L.slices ρ x = 0
  kinds : ∀ i (e : G.Pub) c, p.L.seen[i]? = some (e, c) → match e with
    | .notes n => i = 0 ∧ n j = p.L.note | .level _ => 1 ≤ i ∧ i ≤ p.L.prog.height | .opened .. => i = p.L.prog.height + 1 | .blind _ => i = p.L.prog.height + 2
  clear : p.L.prog.Clear p.L.seen
/-- The calls of a run stand in the table. -/
structure Tabled (z : Pub G) (p : Past G) : Prop where
  chain : ∀ i e c, p.L.seen[i]? = some (e, c) → z.tab (.chain i (p.digest i) e) = some (p.digest (i + 1), c)
  form : p.L.levels < p.L.taken → z.tab (.form (p.digest (p.L.prog.height + 1))) = some p.L.formCoins
theorem Tabled.mono (h : Tabled s p) (k : Later s s') : Tabled s' p := ⟨fun i e c x => k.tab _ _ (h.chain i e c x), fun x => k.tab _ _ (h.form x)⟩
theorem Shaped.now {j} (h : Shaped j p) : p.L.now = p.digest p.L.seen.length := by rw [h.seen, ← upto_now, ← h.self]
theorem Shaped.le {j} (h : Shaped j p) : p.Le p := ⟨le_rfl, h.self⟩
theorem Shaped.slices {j} (h : Shaped j p) {ρ} {x : G.Held ρ} (hx : p.L.taken < p.L.prog.slice x) : p.L.slices ρ x = 0 := by
  rw [h.self, upto_slices]; exact if_neg (by simpa using hx)
theorem Shaped.note {j} (h : Shaped j p) (hx : p.L.taken < p.L.prog.depth) : p.L.note = 0 := by rw [h.self, upto_note]; exact if_neg (by simpa using hx)
theorem Shaped.formCoins {j} (h : Shaped j p) (hx : p.L.taken ≤ p.L.levels) : p.L.formCoins = 0 := by
  rw [h.self, upto_formCoins]; exact if_neg (by simpa using hx)
theorem shaped_born {i y rid priv} : Shaped i (s.born C' i y rid priv) ∧ Tabled s' (s.born C' i y rid priv) :=
  ⟨⟨past_ext rfl rfl rfl rfl rfl (by funext ρ x; simp [upto_slices, Pub.born]) (by simp [upto_seen, Pub.born])
      (by simp [upto_now, Pub.born, pubs, Past.digest]) (by simp [upto_note, Pub.born]) (by simp [upto_formCoins, Pub.born]) rfl (by simp [upto_trail, Pub.born]),
    by simp [Pub.born, pubs], rfl, fun _ _ _ => rfl, by simp [Pub.born], fun _ _ _ _ h => by simp [Pub.born] at h⟩,
    by simp [Pub.born], by simp [Pub.born]⟩

theorem next_same {L : G.Live} (h : L.seen = p.L.seen) : p.next L = { p with L } := by simp [Past.next, h]
theorem next_chained (e a) : p.next (chained p.L e a) = { p with L := chained p.L e a, trail := p.trail ++ [a.1] } := by simp [Past.next, chained]
theorem digest_snoc {L : G.Live} (hL : L.rid = p.L.rid) (g : G.Dg) {i : ℕ} (h : i ≤ p.trail.length) :
    ({ p with L, trail := p.trail ++ [g] } : Past G).digest i = p.digest i := by
  unfold Past.digest
  split_ifs with z
  · exact hL
  · simp only [List.getD_eq_getElem?_getD, hL]; rw [List.getElem?_append_left (by omega)]
theorem digest_last {L : G.Live} (g : G.Dg) : ({ p with L, trail := p.trail ++ [g] } : Past G).digest (p.trail.length + 1) = g := by
  simp [Past.digest]
/-- A call of the chain, at a stage that has a public reply. -/
theorem step_chained {j} (h : Shaped j p) (t : Tabled s p) {e a} (ha : s.Agrees (.chain p.L.seen.length p.L.now e) a)
    (hp : pubs p.L.prog (p.L.taken + 1) = pubs p.L.prog p.L.taken + 1) (hd : p.L.prog.depth ≤ p.L.taken) (hl : p.L.taken ≠ p.L.levels)
    (hk : match e with
      | .notes n => p.L.seen.length = 0 ∧ n j = p.L.note | .level _ => 1 ≤ p.L.seen.length ∧ p.L.seen.length ≤ p.L.prog.height
      | .opened .. => p.L.seen.length = p.L.prog.height + 1 | .blind _ => p.L.seen.length = p.L.prog.height + 2)
    (hc : p.L.prog.Clear (chained p.L e a).seen) : let p' := p.next (chained p.L e a)
    Shaped j p' ∧ p.Le p' ∧ Tabled (s.hashed X (.chain p.L.seen.length p.L.now e) a) p' := by
  intro p'
  have e' : p' = { p with L := chained p.L e a, trail := p.trail ++ [a.1] } := next_chained e a
  have d (i) (hi : i ≤ p.trail.length) : p'.digest i = p.digest i := by rw [e']; exact digest_snoc rfl _ hi
  have dl : p'.digest (p.trail.length + 1) = a.1 := by rw [e']; exact digest_last _
  have l₁ := h.seen; have l₂ := h.trail
  have sn : p'.L.seen = p.L.seen ++ [(e, a.2)] := by rw [e']; rfl
  have tr : p'.trail = p.trail ++ [a.1] := by rw [e']
  have get {i x} (hx : p'.L.seen[i]? = some x) : p.L.seen[i]? = some x ∧ i < p.L.seen.length ∨ (i = p.L.seen.length ∧ x = (e, a.2)) := by
    rw [sn] at hx
    rcases lt_trichotomy i p.L.seen.length with c | c | c
    · rw [List.getElem?_append_left c] at hx; exact .inl ⟨hx, c⟩
    · subst c; simp at hx; exact .inr ⟨rfl, hx.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
  refine ⟨⟨?_, ?_, ?_, h.zero, ?_, hc⟩, ⟨Nat.le_succ _, ?_⟩, ?_, ?_⟩
  · refine past_ext rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ rfl ?_
    · funext ρ x
      change p.L.slices ρ x = if p.L.prog.slice x ≤ p.L.taken + 1 then p.L.slices ρ x else 0
      split_ifs with c; exacts [rfl, h.slices (by omega)]
    · change _ = p'.L.seen.take (pubs p.L.prog (p.L.taken + 1)); rw [List.take_of_length_le (by rw [sn]; simp; omega)]
    · change a.1 = p'.digest (pubs p.L.prog (p.L.taken + 1)); rw [hp, ← l₁, ← l₂, dl]
    · change p.L.note = if p.L.prog.depth ≤ p.L.taken + 1 then p.L.note else 0; rw [if_pos (by omega)]
    · change p.L.formCoins = if p.L.levels < p.L.taken + 1 then p.L.formCoins else 0
      split_ifs with c; exacts [rfl, h.formCoins (by omega)]
    · change _ = p'.trail.take (pubs p.L.prog (p.L.taken + 1)); rw [List.take_of_length_le (by rw [tr]; simp; omega)]
  · change _ = pubs p.L.prog (p.L.taken + 1); rw [sn]; simp; omega
  · rw [sn, tr]; simp [l₂]
  · intro i e₁ c hx
    rcases get hx with ⟨y, -⟩ | ⟨rfl, y⟩
    · exact h.kinds i e₁ c y
    · cases y; cases e <;> exact hk
  · refine past_ext rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ rfl ?_
    · funext ρ x
      change p.L.slices ρ x = if p.L.prog.slice x ≤ p.L.taken then p.L.slices ρ x else 0
      split_ifs with c; exacts [rfl, h.slices (by omega)]
    · change _ = p'.L.seen.take (pubs p.L.prog p.L.taken); rw [sn, ← l₁]; simp
    · change p.L.now = p'.digest (pubs p.L.prog p.L.taken); rw [← l₁, d _ l₂.ge, h.now]
    · change p.L.note = if p.L.prog.depth ≤ p.L.taken then p.L.note else 0; rw [if_pos hd]
    · change p.L.formCoins = if p.L.levels < p.L.taken then p.L.formCoins else 0
      split_ifs with c; exacts [rfl, h.formCoins (by omega)]
    · change _ = p'.trail.take (pubs p.L.prog p.L.taken); rw [tr, ← l₁, ← l₂]; simp
  · intro i e₁ c hx
    rcases get hx with ⟨y, c'⟩ | ⟨rfl, y⟩
    · rw [d i (by omega), d (i + 1) (by omega)]; exact (later_hashed ha).tab _ _ (t.chain i e₁ c y)
    · cases y; rw [d _ l₂.ge, ← h.now, ← l₂, dl, l₂]; simp [Pub.hashed]
  · intro c
    change p.L.levels < p.L.taken + 1 at c
    have c' : p.L.levels < p.L.taken := by omega
    have : p.L.prog.height + 1 ≤ p.trail.length := by
      rw [l₂, l₁]; unfold Live.levels at c'; unfold pubs; split_ifs <;> omega
    change _ = some p.L.formCoins
    rw [show p'.L.prog = p.L.prog from rfl, d _ this]; exact (later_hashed ha).tab _ _ (t.form c')

theorem clear_snoc {Pr : G.Program} {v : G.Seen} (h : Pr.Clear v) {x : G.Pub × G.Coins}
    (hx : ∀ ρ ∈ Pr.rings, 1 ≤ v.length → v.length ≤ (Pr.blocks ρ).length → ¬ Meets (G.kind ρ).node (x.2 ρ).2) : Pr.Clear (v ++ [x]) := by
  intro ρ hρ i hi hl
  rcases (by simp at hl; omega : i + 1 < v.length ∨ i + 1 = v.length) with c | c
  · have := h ρ hρ i hi c
    simpa only [Seen.coins, List.getElem?_append_left c] using this
  · have := hx ρ hρ (by omega) (by omega)
    simpa [Seen.coins, c] using this
theorem blocks_le (Pr : G.Program) {ρ} (h : ρ ∈ Pr.rings) : (Pr.blocks ρ).length ≤ Pr.height := le_sup (f := fun ρ => (Pr.blocks ρ).length) h
/-- A step with no public reply. -/
theorem step_plain {j} (h : Shaped j p) (t : Tabled s p) (k : Later s s') {L : G.Live} (e₁ : L.prog = p.L.prog) (e₂ : L.rid = p.L.rid) (e₃ : L.priv = p.L.priv)
    (e₄ : L.given = p.L.given) (e₅ : L.taken = p.L.taken + 1) (e₆ : L.seen = p.L.seen) (e₇ : L.now = p.L.now)
    (hp : pubs p.L.prog (p.L.taken + 1) = pubs p.L.prog p.L.taken)
    (hs : ∀ ρ (x : G.Held ρ), p.L.prog.slice x ≠ p.L.taken + 1 → L.slices ρ x = p.L.slices ρ x)
    (hn : p.L.taken + 1 ≠ p.L.prog.depth → L.note = p.L.note) (hf : p.L.taken ≠ p.L.levels → L.formCoins = p.L.formCoins)
    (hf' : p.L.taken = p.L.levels → s'.tab (.form p.L.now) = some L.formCoins) : Shaped j (p.next L) ∧ p.Le (p.next L) ∧ Tabled s' (p.next L) := by
  rw [next_same e₆]
  have l₁ := h.seen; have l₂ := h.trail
  have lv : L.levels = p.L.levels := by simp only [Live.levels, e₁]
  have d (i) : ({ p with L } : Past G).digest i = p.digest i := by simp only [Past.digest, e₂]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨e₅ ▸ Nat.le_succ _, ?_⟩, ?_, ?_⟩
  · refine past_ext rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ rfl ?_
    · funext ρ x
      change L.slices ρ x = if L.prog.slice x ≤ L.taken then L.slices ρ x else 0
      split_ifs with c
      · rfl
      · rw [e₁, e₅] at c; rw [hs ρ x (by omega), h.slices (by omega)]
    · change L.seen = L.seen.take (pubs L.prog L.taken); rw [e₁, e₅, hp, e₆, ← l₁, List.take_length]
    · change L.now = Past.digest _ (pubs L.prog L.taken); rw [d, e₁, e₅, hp, e₇, ← l₁, h.now]
    · change L.note = if L.prog.depth ≤ L.taken then L.note else 0
      split_ifs with c
      · rfl
      · rw [e₁, e₅] at c; rw [hn (by omega), h.note (by omega)]
    · change L.formCoins = if L.levels < L.taken then L.formCoins else 0
      split_ifs with c
      · rfl
      · rw [lv, e₅] at c; rw [hf (by omega), h.formCoins (by omega)]
    · change p.trail = p.trail.take (pubs L.prog L.taken); rw [e₁, e₅, hp, ← l₁, ← l₂, List.take_length]
  · change L.seen.length = pubs L.prog L.taken; rw [e₁, e₅, hp, e₆, l₁]
  · change p.trail.length = L.seen.length; rw [e₆, l₂]
  · intro ρ x c
    change L.prog.slice x = 0 at c; rw [e₁] at c
    exact (hs ρ x (by omega)).trans (h.zero ρ x c)
  · intro i e c hx
    change L.seen[i]? = _ at hx; rw [e₆] at hx
    have kk := h.kinds i e c hx
    have lt : i < p.L.seen.length := (List.getElem?_eq_some_iff.1 hx).1
    have nn : L.note = p.L.note := hn (by rw [l₁] at lt; unfold pubs at lt; split_ifs at lt <;> omega)
    cases e <;> (dsimp only at kk ⊢; first | (rw [nn]; exact kk) | (rw [e₁]; exact kk))
  · change L.prog.Clear L.seen; rw [e₁, e₆]; exact h.clear
  · refine past_ext e₁.symm e₂.symm e₃.symm e₄.symm rfl ?_ ?_ ?_ ?_ ?_ rfl ?_
    · funext ρ x
      change p.L.slices ρ x = if L.prog.slice x ≤ p.L.taken then L.slices ρ x else 0
      rw [e₁]
      split_ifs with c; exacts [(hs ρ x (by omega)).symm, h.slices (by omega)]
    · change p.L.seen = L.seen.take (pubs L.prog p.L.taken); rw [e₁, e₆, ← l₁, List.take_length]
    · change p.L.now = Past.digest _ (pubs L.prog p.L.taken); rw [d, e₁, ← l₁, h.now]
    · change p.L.note = if L.prog.depth ≤ p.L.taken then L.note else 0
      rw [e₁]
      split_ifs with c; exacts [(hn (by omega)).symm, h.note (by omega)]
    · change p.L.formCoins = if L.levels < p.L.taken then L.formCoins else 0
      rw [lv]
      split_ifs with c; exacts [(hf (by omega)).symm, h.formCoins (by omega)]
    · change p.trail = p.trail.take (pubs L.prog p.L.taken); rw [e₁, ← l₁, ← l₂, List.take_length]
  · intro i e c hx
    change L.seen[i]? = _ at hx; rw [e₆] at hx
    rw [d, d]; exact k.tab _ _ (t.chain i e c hx)
  · intro c
    change L.levels < L.taken at c; rw [lv, e₅] at c
    change s'.tab (.form (Past.digest _ (L.prog.height + 1))) = some L.formCoins
    rw [d, e₁]
    by_cases w : p.L.taken = p.L.levels
    · have : p.L.seen.length = p.L.prog.height + 1 := by rw [l₁]; unfold Live.levels at w; unfold pubs; split_ifs <;> omega
      rw [← this, ← h.now]; exact hf' w
    · rw [hf w]; exact k.tab _ _ (t.form (by omega))
theorem Took.shaped {j e L} (k : Took X p.L s e (some L) s') (d : Due p.L j e) (h : Shaped j p) (t : Tabled s p) :
    Shaped j (p.next L) ∧ p.Le (p.next L) ∧ Tabled s' (p.next L) ∧ p.L.taken ≤ p.L.levels + 3 := by
  have l₁ := h.seen
  have bl := @blocks_le G p.L.prog
  have fin {a b c d : Prop} (x : a ∧ b ∧ c) (y : d) : a ∧ b ∧ c ∧ d := ⟨x.1, x.2.1, x.2.2, y⟩
  unfold pubs at l₁
  cases k with
  | slices sum y n hn =>
    simp only [Due] at d
    refine fin (step_plain h t (.refl _) rfl rfl rfl rfl rfl rfl rfl (by unfold pubs; split_ifs <;> omega) (fun ρ x c => if_neg c)
      (fun c => (hn c).trans (h.note (by omega)).symm) (fun _ => rfl) fun c => by unfold Live.levels at c; omega) (by unfold Live.levels; omega)
  | notes n a ha =>
    simp only [Due] at d
    have z : p.L.seen.length = 0 := by split_ifs at l₁ <;> omega
    exact fin (step_chained h t ha (by unfold pubs; split_ifs <;> omega) d.1.ge (by unfold Live.levels; omega) ⟨z, d.2⟩
      (clear_snoc h.clear fun _ _ _ _ => by omega)) (by unfold Live.levels; omega)
  | level e a ha m =>
    simp only [Due, Live.levels] at d
    exact fin (step_chained h t ha (by unfold pubs; split_ifs <;> omega) d.1.le (by unfold Live.levels; omega) (by split_ifs at l₁ <;> omega)
      (clear_snoc h.clear fun ρ hρ _ c w => m ⟨ρ, hρ, c, by simpa [chained, Seen.coins] using w⟩)) (by unfold Live.levels; omega)
  | echo sum c ha =>
    simp only [Due, Live.levels] at d
    exact fin (step_plain h t (later_hashed ha) rfl rfl rfl rfl rfl rfl rfl (by unfold pubs; split_ifs <;> omega) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun w => absurd d w) fun _ => by simp [Pub.hashed]) (by unfold Live.levels; omega)
  | form sum y o a ha =>
    simp only [Due, Live.levels] at d
    exact fin (step_chained h t ha (by unfold pubs; split_ifs <;> omega) (by omega) (by unfold Live.levels; omega) (by split_ifs at l₁ <;> omega)
      (clear_snoc h.clear fun ρ hρ _ c => by have := bl hρ; split_ifs at l₁ <;> omega)) (by unfold Live.levels; omega)
  | blind e a ha =>
    simp only [Due, Live.levels] at d
    exact fin (step_chained h t ha (by unfold pubs; split_ifs <;> omega) (by omega) (by unfold Live.levels; omega) (by split_ifs at l₁ <;> omega)
      (clear_snoc h.clear fun ρ hρ _ c => by have := bl hρ; split_ifs at l₁ <;> omega)) (by unfold Live.levels; omega)
  | last sum y =>
    have d := d.1
    simp only [Live.levels] at d
    exact fin (step_plain h t (.refl _) rfl rfl rfl rfl rfl rfl rfl (by unfold pubs; split_ifs <;> omega) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun c => by unfold Live.levels at c; omega) (by unfold Live.levels; omega)

end LargeTables.Engine
