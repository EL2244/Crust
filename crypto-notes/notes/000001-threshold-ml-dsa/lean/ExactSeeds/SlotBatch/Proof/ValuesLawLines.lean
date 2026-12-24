import ExactSeeds.SlotBatch.Proof.ValuesPlain
/-! # The distributions of digits in slots and of new parts of nonces, given what opens -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open ExactSeeds.Sorter (Row)
open ExactSeeds.Proof
open scoped BigOperators ENNReal
variable {N : ℕ} (G : Program N) (r : BatchReq N)

/-- A uniform sum for each slot and use. -/
abbrev Sums := (u : Use) → Fin (made r u.1) → Fin (G.lay u.1).slots → Fin (2 ^ u.bits)
/-- The sums that open, where the slot has a digit. -/
def thetaOf (sh : Use → ℕ → Option ℕ) (θ : Sums G r) (u : Use) (i j : ℕ) : Option ℕ :=
  (digitAt G r sh u i j).map fun _ => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then θ u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

section Seats
variable {L J α τ : Type} {γ : J → Type} {sh : J → α → τ} {keep : τ → Prop} {kept : α → Prop} {code : (j : J) → α → γ j}
  {build : (j : J) → τ → γ j → α} {use : (L → Prop) → J → Option L}
/-- The codes of lines in use are uniform and independent of what shows, also if the code of a line reads the place that takes it. -/
theorem mean_seats [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α] [∀ j, Fintype (γ j)] [∀ j, Nonempty (γ j)]
    (W : ∀ j, Whole (sh j) keep (code j) (build j)) (same : ∀ j a, keep (sh j a) ↔ kept a)
    (sound : ∀ K j l, use K j = some l → K l) (once : ∀ K j j' l, use K j = some l → use K j' = some l → j = j')
    (g : (L → α) → ((j : J) → Option (γ j)) → ℝ≥0∞)
    (blind : ∀ s s' o, (∀ l, kept (s l) ↔ kept (s' l)) → (∀ l, (∀ j, use (fun l => kept (s l)) j ≠ some l) → s' l = s l) →
      (∀ j l, use (fun l => kept (s l)) j = some l → sh j (s' l) = sh j (s l)) → g s' o = g s o) :
    (mean (unif (L → α)) fun s => g s fun j => (use (fun l => kept (s l)) j).map fun l => code j (s l)) =
    mean (unif (L → α)) fun s => mean (unif ((j : J) → γ j)) fun c => g s fun j => (use (fun l => kept (s l)) j).map fun _ => c j := by
  let U (s : L → α) := use fun l => kept (s l)
  let σ (x : (L → α) × ((j : J) → γ j)) : (L → α) × ((j : J) → γ j) :=
    (fun l => if h : ∃ j, U x.1 j = some l then build _ (sh h.choose (x.1 l)) (x.2 h.choose) else x.1 l,
      fun j => (U x.1 j).elim (x.2 j) fun l => code j (x.1 l))
  have used (x) {j l} (e : U x.1 j = some l) : (σ x).1 l = build j (sh j (x.1 l)) (x.2 j) := by
    have h : ∃ j, U x.1 j = some l := ⟨j, e⟩
    obtain rfl : j = h.choose := once _ _ _ _ e h.choose_spec
    exact dif_pos h
  have ok (x : (L → α) × ((j : J) → γ j)) {j l} (e : U x.1 j = some l) : keep (sh j (x.1 l)) := (same j _).2 (sound _ _ _ e)
  have free (x) (l) (e : ∀ j, U x.1 j ≠ some l) : (σ x).1 l = x.1 l := dif_neg fun ⟨j, h⟩ => e j h
  have shows (x) {j l} (e : U x.1 j = some l) : sh j ((σ x).1 l) = sh j (x.1 l) := by rw [used x e, (W j).shows _ _ (ok x e)]
  have keeps (x) (l) : kept (x.1 l) ↔ kept ((σ x).1 l) := by
    by_cases h : ∃ j, U x.1 j = some l
    · obtain ⟨j, e⟩ := h
      rw [← same j, ← same j, shows x e]
    · rw [free x l fun j e => h ⟨j, e⟩]
  have uses (x) : U (σ x).1 = U x.1 := congrArg use (funext fun l => propext (keeps x l).symm)
  have hσ : Function.Involutive σ := fun x => by
    refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
    · by_cases h : ∃ j, U x.1 j = some l
      · obtain ⟨j, e⟩ := h
        rw [used (σ x) ((congrFun (uses x) j).trans e), shows x e, show (σ x).2 j = code j (x.1 l) by simp only [σ, e, Option.elim]]
        exact (W j).back _ (ok x e)
      · rw [free _ l fun j e => h ⟨j, (congrFun (uses x) j).symm.trans e⟩, free x l fun j e => h ⟨j, e⟩]
    · show (U (σ x).1 j).elim ((σ x).2 j) (fun l => code j ((σ x).1 l)) = _
      rw [uses]
      rcases e : U x.1 j with _ | l
      · simp only [σ, e, Option.elim]
      · rw [Option.elim_some, used x e, (W j).codes _ _ (ok x e)]
  have e := mean_unif_equiv hσ.toPerm fun x => g x.1 fun j => (U x.1 j).map fun l => code j (x.1 l)
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  refine e.symm.trans (congrArg _ (funext fun s => congrArg _ (funext fun c => ?_)))
  simp only [Function.Involutive.coe_toPerm, uses]
  rw [blind s _ _ (keeps (s, c)) (free (s, c)) fun _ _ => shows (s, c)]
  refine congrArg _ (funext fun j => ?_)
  rcases e : U s j with _ | l
  · rw [show use (fun l => kept (s l)) j = none from e]; rfl
  · rw [show use (fun l => kept (s l)) j = some l from e, Option.map_some, Option.map_some, used (s, c) e, (W j).codes _ _ (ok (s, c) e)]
end Seats

/-- The lines of digits in use, and the places that take them. -/
abbrev Line := (u : Use) × Fin (G.digits r u)
abbrev Seat := (u : Use) × Fin (made r u.1) × Fin (G.lay u.1).slots
def marks (K : Line G r → Prop) (u : Use) (l : ℕ) : Option ℕ := if ∃ h : l < G.digits r u, K ⟨u, l, h⟩ then some 0 else none
/-- The line that a place takes, from the set of kept lines. -/
def taken (K : Line G r → Prop) (j : Seat G r) : Option (Line G r) :=
  (digitAt G r (marks G r K) j.1 j.2.1 j.2.2).attach.map fun l => ⟨l.1.1, l.1.2, (digitAt_some l.2).2.2.1⟩
variable {G r} in
theorem taken_iff {K j} {l : Line G r} : taken G r K j = some l ↔
    digitAt G r (marks G r K) j.1 j.2.1 j.2.2 = some (l.1, l.2.val) := by
  simp only [taken, Option.map_eq_some_iff, Option.attach_eq_some_iff]
  refine ⟨?_, fun h => ⟨⟨_, h⟩, h, rfl⟩⟩
  rintro ⟨⟨a, h⟩, -, rfl⟩
  exact h
theorem marks_ne (K) (l : Line G r) : marks G r K l.1 l.2 ≠ none ↔ K l := by simp [marks]
theorem at_lines (s : Line G r → Fp) : digitAt G r (shownOf G r fun u => spread 0 fun l => s ⟨u, l⟩) =
    digitAt G r (marks G r fun l => ((s l).val + 3) / 64 ≠ 0) :=
  digitAt_congr fun u l h => by
    rw [shownOf, digitTops, if_pos h, shown_ne, spread, dif_pos h]
    exact (marks_ne G r (fun l => ((s l).val + 3) / 64 ≠ 0) ⟨u, l, h⟩).symm

theorem digit_law (B : Use → ℕ → ℕ → Row) (g : (Use → ℕ → Option ℕ) → (Use → ℕ → ℕ → Option ℕ) → ℝ≥0∞) :
    (mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d => g (shownOf G r fun u => spread 0 (d u)) fun u i j =>
      (digitAt G r (shownOf G r fun u => spread 0 (d u)) u i j).map fun l =>
        num u.bits fun e => B u i j e + bit (((spread 0 (d l.1) l.2).val + 3) % 2 ^ u.bits) e) =
    mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d => mean (unif (Sums G r)) fun θ =>
      g (shownOf G r fun u => spread 0 (d u)) (thetaOf G r (shownOf G r fun u => spread 0 (d u)) θ) := by
  have link (s : Line G r → Fp) (j : Seat G r) : digitAt G r (shownOf G r fun u => spread 0 fun l => s ⟨u, l⟩) j.1 j.2.1 j.2.2 =
      (taken G r (fun l => ((s l).val + 3) / 64 ≠ 0) j).map fun l => (l.1, l.2.val) := by
    rw [at_lines]
    ext l
    simp only [Option.map_eq_some_iff, taken_iff]
    exact ⟨fun h => ⟨⟨l.1, l.2, (digitAt_some h).2.2.1⟩, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  have e := mean_seats (L := Line G r) (J := Seat G r) (use := taken G r) (kept := fun a : Fp => (a.val + 3) / 64 ≠ 0)
    (fun j => shown_whole j.1.bits (bits_le _)) (fun _ _ => shown_ne ..)
    (fun K j l h => (marks_ne G r K l).1 (digitAt_some (taken_iff.1 h)).2.2.2)
    (fun K j j' l h h' => by
      obtain ⟨u, i, k⟩ := j
      obtain ⟨u', i', k'⟩ := j'
      obtain ⟨rfl, a, b⟩ : u = u' ∧ i.val = i'.val ∧ k.val = k'.val := by simpa using digitAt_once (taken_iff.1 h) (taken_iff.1 h')
      rw [Fin.ext a, Fin.ext b])
    (fun s o => g (shownOf G r fun u => spread 0 fun l => s ⟨u, l⟩) fun u i j => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then
      (o ⟨u, ⟨i, h.1⟩, ⟨j, h.2⟩⟩).map fun V => (plusBits u.bits (B u i j) V).val else none)
    fun s s' o same free shows => congrArg (g · _) (by
      have at' : digitAt G r (highOf G r fun u l => (spread 0 (fun l => s' ⟨u, l⟩) l).val + 3) =
          digitAt G r (highOf G r fun u l => (spread 0 (fun l => s ⟨u, l⟩) l).val + 3) :=
        digitAt_congr fun u l h => by simp only [highOf, if_pos h, shown_ne, spread, dif_pos h]; exact (same _).symm
      funext u l
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
      show shown (hiddenBits G r (highOf G r _) _) _ = shown (hiddenBits G r (highOf G r _) _) _
      have bits : hiddenBits G r (highOf G r fun u l => (spread 0 (fun l => s' ⟨u, l⟩) l).val + 3) (u, l) =
          hiddenBits G r (highOf G r fun u l => (spread 0 (fun l => s ⟨u, l⟩) l).val + 3) (u, l) := by simp only [hiddenBits, at']
      rw [bits]
      simp only [spread, dif_pos h]
      by_cases c : ∃ j, taken G r (fun l => ((s l).val + 3) / 64 ≠ 0) j = some ⟨u, l, h⟩
      · obtain ⟨j, c⟩ := c
        have := (congrFun₃ (digitAt_tops r _) ..).symm.trans ((link s j).trans (congrArg (Option.map _) c))
        exact (congrArg (shown · _) (hiddenBits_at this)).trans ((shows j _ c).trans (congrArg (shown · _) (hiddenBits_at this)).symm)
      · rw [free _ fun j e => c ⟨j, e⟩])
  have curry (F : ((u : Use) → Fin (G.digits r u) → Fp) → ℝ≥0∞) :
      mean (unif _) F = mean (unif (Line G r → Fp)) fun s => F fun u l => s ⟨u, l⟩ :=
    (mean_unif_congr (Equiv.piCurry fun (u : Use) (_ : Fin (G.digits r u)) => Fp) F).symm
  refine (curry _).trans (Eq.trans ?_ (curry _).symm)
  refine Eq.trans (congrArg _ (funext fun s => congrArg _ (funext fun u => funext fun i => funext fun j => ?_)))
    (e.trans (congrArg _ (funext fun s => ?_)))
  · split_ifs with h
    · refine (congrArg (Option.map _) (link s ⟨u, ⟨i, h.1⟩, ⟨j, h.2⟩⟩)).trans ?_
      rw [Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun l => by simp only [Function.comp, spread, dif_pos l.2.2]; rfl)
    · rw [digitAt, if_neg h]; rfl
  · rw [← mean_unif_congr ((Equiv.piCongrRight fun j : Seat G r => plusBits j.1.bits (B j.1 j.2.1 j.2.2)).trans
      ((Equiv.piCurry fun (u : Use) (_ : Fin (made r u.1) × Fin (G.lay u.1).slots) => Fin (2 ^ u.bits)).trans
        (Equiv.piCongrRight fun u => Equiv.curry _ _ _)))]
    refine congrArg _ (funext fun c => congrArg _ (funext fun u => funext fun i => funext fun j => ?_))
    unfold thetaOf
    split_ifs with h
    · refine Eq.trans ?_ (congrArg (Option.map _) (link s ⟨u, ⟨i, h.1⟩, ⟨j, h.2⟩⟩)).symm
      rw [Option.map_map, Option.map_map]; rfl
    · rw [digitAt, if_neg h]; rfl

/-- New part `i` has a line at each place. -/
def Full (top : ℕ → ℕ) (P : Part) (i : ℕ) : Prop := i < made r P ∧ ∀ t < P.width * P.height, lineAt G r top P i t ≠ none
/-- A place of a new part as a place of the route. -/
def position : (Fin r.kept × Fin (3 * 256)) ⊕ (Fin r.fresh × Fin (2 * 256)) → Part × ℕ × ℕ
  | .inl j => (.kept, j.1, j.2)
  | .inr j => (.fresh, j.1, j.2)
theorem position_inj : Function.Injective (position r) := by
  rintro (⟨i, t⟩ | ⟨i, t⟩) (⟨i', t'⟩ | ⟨i', t'⟩) h <;> simp only [position, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  all_goals rw [Fin.ext h.1, Fin.ext h.2]
theorem lineAt_kept (top : ℕ → ℕ) (i : Fin r.kept) (t : Fin (3 * 256)) :
    lineAt G r top .kept i t = (G.fill r).get (G.lines r) (top · ≠ 0) (position r (.inl (i, t))) := if_pos ⟨i.2, t.2⟩
theorem lineAt_fresh (top : ℕ → ℕ) (i : Fin r.fresh) (t : Fin (2 * 256)) :
    lineAt G r top .fresh i t = (G.fill r).get (G.lines r) (top · ≠ 0) (position r (.inr (i, t))) := if_pos ⟨i.2, t.2⟩

theorem nonce_law (hG : G.Sound) (g : (ℕ → ℕ) → (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → ℝ≥0∞)
    (hg : ∀ top k k' f f', (∀ i, Full G r top .kept i → k i = k' i) → (∀ i, Full G r top .fresh i → f i = f' i) →
      g top k f = g top k' f') :
    (mean (many (G.lines r) (unif Fq) 0) fun y => g (topOf G r y) (keptBy G r y) (freshBy G r y)) =
    mean (many (G.lines r) (unif Fq) 0) fun y => mean (many r.kept (nonce 3) 0) fun k =>
      mean (many r.fresh (nonce 2) 0) fun f => g (topOf G r y) k f := by
  let val (o : Option (Fin (1048575 + 1))) : ℤ := o.elim 0 fun v => -524287 + v.val
  have e := mean_uses (U := Unit) (J := fun _ => (Fin r.kept × Fin (3 * 256)) ⊕ (Fin r.fresh × Fin (2 * 256)))
    (n := fun _ => G.lines r) (0 : Fq) 0 (use := fun _ t j => (G.fill r).get (G.lines r) (t · ≠ 0) (position r j))
    (fun _ => window_whole G.k hG.1.1 hG.1.2.1)
    (fun _ => ⟨fun _ _ _ h => (G.fill r).kept _ _ _ _ h, fun _ _ _ _ h h' => position_inj r ((G.fill r).once _ _ _ _ _ h h')⟩)
    fun t o => g (t ()) (spread 0 fun i t => val (o () (.inl (i, t)))) (spread 0 fun i t => val (o () (.inr (i, t))))
  simp only [mean_many_unif, nonce, boxInt, mean_many_map]
  rw [← mean_unif_congr (Equiv.funUnique Unit (Fin (G.lines r) → Fq)),
    ← mean_unif_congr (Equiv.funUnique Unit (Fin (G.lines r) → Fq))]
  refine Eq.trans (congrArg _ (funext fun y => hg _ _ _ _ _ (fun i h => funext fun t => ?_) fun i h => funext fun t => ?_))
    (e.trans (congrArg _ (funext fun y => ?_)))
  · rw [spread, dif_pos (show i < r.kept from h.1), keptBy, partOf, lineAt_kept G r _ ⟨i, h.1⟩]
    show _ = val (Option.map _ ((G.fill r).get _ (topOf G r (spread 0 (y ())) · ≠ 0) _))
    show ((G.fill r).get _ (topOf G r (spread 0 (y ())) · ≠ 0) _).elim _ _ = _
    cases (G.fill r).get (G.lines r) (topOf G r (spread 0 (y ())) · ≠ 0) (position r (.inl (⟨i, h.1⟩, t))) with
    | none => rfl
    | some l => exact (neg_add_eq_sub _ _).symm
  · rw [spread, dif_pos (show i < r.fresh from h.1), freshBy, partOf, lineAt_fresh G r _ ⟨i, h.1⟩]
    show _ = val (Option.map _ ((G.fill r).get _ (topOf G r (spread 0 (y ())) · ≠ 0) _))
    show ((G.fill r).get _ (topOf G r (spread 0 (y ())) · ≠ 0) _).elim _ _ = _
    cases (G.fill r).get (G.lines r) (topOf G r (spread 0 (y ())) · ≠ 0) (position r (.inr (⟨i, h.1⟩, t))) with
    | none => rfl
    | some l => exact (neg_add_eq_sub _ _).symm
  · rw [← mean_unif_prod (fun c : (Fin r.kept → Vec 3 (Fin (1048575 + 1))) × (Fin r.fresh → Vec 2 (Fin (1048575 + 1))) =>
      g _ (spread 0 fun i t => -524287 + ((c.1 i t).val : ℤ)) (spread 0 fun i t => -524287 + ((c.2 i t).val : ℤ))),
      ← mean_unif_congr ((Equiv.funUnique Unit _).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.curry _ _ _).prodCongr (Equiv.curry _ _ _))))]
    refine congrArg _ (funext fun c => hg _ _ _ _ _ (fun i h => funext fun t => ?_) fun i h => funext fun t => ?_)
    · have := h.2 t t.2
      rw [lineAt_kept G r _ ⟨i, h.1⟩] at this
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 this
      simp only [spread, dif_pos (show i < r.kept from h.1)]
      exact congrArg (fun o => val (Option.map _ o)) hl
    · have := h.2 t t.2
      rw [lineAt_fresh G r _ ⟨i, h.1⟩] at this
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 this
      simp only [spread, dif_pos (show i < r.fresh from h.1)]
      exact congrArg (fun o => val (Option.map _ o)) hl
end ExactSeeds.SlotBatch.Proof.Batch
