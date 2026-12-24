import ExactSeeds.SlotBatch.Proof.Joined.KeysShape
/-! # Many keys: the ideal step with a true key, beside the same with a stand-in -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash user put adversary)
open Prep.Key (generating)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}

theorem image_standIn (A : Mat) (t : Vec 6 Fq) : image A (standIn t) = t := by
  funext k
  have : modq (0 : Vec 5 ℤ) = 0 := by funext i; simp [modq]
  have z : A.app 0 = 0 := by funext k; simp [Mat.app, ringMul]
  simp only [Common.image, standIn, this, z, zero_add]
  simp [modq]
theorem step_draw (o k rid) (s : S.E.Func) (v l) : stepWith o k (.inr (.draw rid)) ((s, v), l) =
    if v rid = none ∧ ∃ R ∈ s.records rid, R.Joined then (fun a => (a.1, a.2, l ++ [rid])) <$>
      generating S.π.matching S.K.reading S.K.expandA (.draw rid) (s, if l.length = k then update v rid o else v)
    else (fun a => (a.1, a.2, l)) <$> generating S.π.matching S.K.reading S.K.expandA (.draw rid) (s, v) := by
  rw [stepWith]
  split
  · rename_i h
    obtain ⟨e, h'⟩ := h.choose_spec
    rw [← Prep.Key.Ask.draw.inj e] at h' ⊢
    rw [if_pos h']
  · rename_i h
    rw [if_neg fun h' => h ⟨rid, rfl, h'⟩]
theorem step_other (o k) (c : Prep.Key.Ask S.E) (hc : ∀ rid, c ≠ .draw rid) (s : S.E.Func) (v l) :
    stepWith o k (.inr c) ((s, v), l) = (fun a => (a.1, a.2, l)) <$> generating S.π.matching S.K.reading S.K.expandA c (s, v) := by
  rw [stepWith, dif_neg fun ⟨rid, e, _⟩ => hc rid e]

/-- Two programs make the same draws and calls, and their results are related. -/
def Side {Q α β : Type} {R : Q → Type} (Rel : α → β → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop :=
  ∃ (γ : Type) (q : Prog Q R γ) (f : γ → α) (f' : γ → β), p = f <$> q ∧ p' = f' <$> q ∧ ∀ c, Rel (f c) (f' c)
theorem Side.pure {Q α β : Type} {R : Q → Type} {Rel : α → β → Prop} {a b} (h : Rel a b) :
    Side Rel (pure a : Prog Q R α) (pure b) := ⟨Unit, Pure.pure (), fun _ => a, fun _ => b, rfl, rfl, fun _ => h⟩
theorem Side.coupled {Q α β τ : Type} {R : Q → Type} {Rel : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Side Rel p p')
    (g : (x : Q) → τ → PMF (R x × τ)) (T : τ) :
    Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith g p T) (lawWith g p' T) := by
  obtain ⟨γ, q, f, f', rfl, rfl, h⟩ := h
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((Coupled.refl _).mono (fun a b e => e ▸ ⟨h _, rfl⟩) le_rfl le_rfl)

/-- The first pass on the name was under the digest `g`. -/
def FirstOn (s : S.E.Func) (rid g : S.E.Dg) : Prop := ∃ R y, s.records rid = some R ∧ R.first = some (g, y)
variable (rho : Rho) (s₀ : Pair) (k : ℕ)
/-- The two desks agree, but for the planted key and the points and values that come from it. -/
structure Twin (d d' : Desk S) : Prop where
  func : d'.1.1 = { d.1.1 with stand := d'.1.1.stand, made := d'.1.1.made }
  order : d'.2 = d.2
  made : ∀ g, (d'.1.1.made g).map (fun f k o => (f k o).map (·.1)) = (d.1.1.made g).map fun f k o => (f k o).map (·.1)
  stand : ∀ i n, d'.1.1.stand i n = d.1.1.stand i n ∨ ∃ out out' rid, d.1.1.stand i n = .passed out ∧
    d'.1.1.stand i n = .passed out' ∧ out'.digest = out.digest ∧ out'.shown = out.shown ∧ d.2[k]? = some rid ∧
    FirstOn d.1.1 rid out.digest
  keys : ∀ rid, d.2[k]? ≠ some rid → d'.1.2 rid = d.1.2 rid
  plant : ∀ rid, d.2[k]? = some rid → d.1.2 rid = some (rho, s₀) ∧
    d'.1.2 rid = some (rho, standIn (image (S.K.expandA rho) s₀))
/-- The run of the planted key is spoiled. -/
def Lost (d : Desk S) : Prop := ∃ rid R, d.2[k]? = some rid ∧ d.1.1.records rid = some R ∧ R.spoiled
abbrev After (c : Ask S) (r r' : Told S c × Desk S) : Prop := Lost k r.2 ∨ (r.1 = r'.1 ∧ Twin rho s₀ k r.2 r'.2)
variable {rho s₀ k}

section Moves
variable {s : S.E.Func} {a : S.E.H → ℕ → S.E.Stand} {b} {v v' : S.E.Dg → Option (Rho × Pair)} {l : List S.E.Dg}
  (t : Twin rho s₀ k ((s, v), l) (({ s with stand := a, made := b }, v'), l))
include t
/-- A step that keeps first passes, stands and outputs. -/
theorem Twin.keep {s₁ : S.E.Func} (e₁ : s₁.stand = s.stand) (e₂ : s₁.made = s.made)
    (e₃ : ∀ rid g, FirstOn s rid g → FirstOn s₁ rid g) :
    Twin rho s₀ k ((s₁, v), l) (({ s₁ with stand := a, made := b }, v'), l) :=
  ⟨rfl, rfl, e₂ ▸ t.made, fun i n => e₁ ▸ (t.stand i n).imp id fun ⟨o, o', r, h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
    ⟨o, o', r, h₁, h₂, h₃, h₄, h₅, e₃ _ _ h₆⟩, t.keys, t.plant⟩
theorem Twin.put (i n x) : Twin rho s₀ k (({ s with stand := put s.stand i n x }, v), l)
    (({ s with stand := put a i n x, made := b }, v'), l) := by
  refine ⟨rfl, rfl, t.made, fun j m => ?_, t.keys, t.plant⟩
  by_cases e : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := e; exact .inl (by simp [SeedEngine.Setting.put])
  · have (z : S.E.H → ℕ → S.E.Stand) : SeedEngine.Setting.put z i n x j m = z j m := by
      unfold SeedEngine.Setting.put
      by_cases h : j = i
      · subst h; simp [update_of_ne fun c => e ⟨rfl, c⟩]
      · simp [update_of_ne h]
    simp only [this]; exact t.stand j m
theorem Twin.same {i n} (h : ∀ out, s.stand i n ≠ .passed out) : a i n = s.stand i n :=
  (t.stand i n).elim id fun ⟨o, _, _, h₁, _⟩ => absurd h₁ (h o)
theorem Twin.passed {i n out} (h : s.stand i n = .passed out) : ∃ out', a i n = .passed out' :=
  (t.stand i n).elim (fun e => ⟨out, e.trans h⟩) fun ⟨_, o', _, _, h₂, _⟩ => ⟨o', h₂⟩
theorem Twin.unmade (g) : b g = none ↔ s.made g = none := by
  have := t.made g
  cases h : b g <;> cases h' : s.made g <;> simp_all
end Moves

theorem firstOn_note {s : S.E.Func} {rid R R'} (h : s.records rid = some R) (e : ∀ g y, R.first = some (g, y) → R'.first = some (g, y))
    (r g) (f : FirstOn s r g) : FirstOn (s.note rid R') r g := by
  obtain ⟨B, y, hB, hy⟩ := f
  by_cases c : r = rid
  · subst c; obtain rfl := Option.some.inj (h.symm.trans hB)
    exact ⟨R', y, by simp [SeedEngine.Setting.Func.note], e _ _ hy⟩
  · exact ⟨B, y, by simp [SeedEngine.Setting.Func.note, update_of_ne c, hB], hy⟩

theorem twin_user {d d' : Desk S} (t : Twin rho s₀ k d d') (o o') (c : S.E.User) (hc : ∀ i n, c ≠ .result i n) :
    Side (After rho s₀ k (.inl c)) (stepWith o k (.inl c) d) (stepWith o' k (.inl c) d') := by
  obtain ⟨⟨s, v⟩, l⟩ := d
  obtain ⟨⟨s', v'⟩, l'⟩ := d'
  obtain rfl : l' = l := t.order
  obtain ⟨a, b, rfl⟩ : ∃ a b, s' = { s with stand := a, made := b } := ⟨_, _, t.func⟩
  cases c with
  | result i n => exact absurd rfl (hc i n)
  | store | give | peek => exact .pure (.inr ⟨rfl, t.keep rfl rfl fun _ _ f => f⟩)
  | draw i =>
    simp only [stepWith, user]
    split
    · exact ⟨_, sample (unif S.E.Dg), _, _, Functor.map_map .., Functor.map_map .., fun _ => .inr ⟨rfl, t.keep rfl rfl fun _ _ f => f⟩⟩
    · exact .pure (.inr ⟨rfl, t⟩)
  | start i x p =>
    have e : (fun g k o => if s.holds i g then ((b g).bind (· k o)).bind (·.1) else none) =
        fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none := by
      funext g k o
      have w (z : Option ((k : S.E.S) → S.E.Out k → Option (Option S.E.Address × (S.E.kind k).P))) : (z.bind (· k o)).bind (·.1) =
          ((z.map fun f k o => (f k o).map (·.1)).bind (· k o)).join := by
        rcases z with _ | f
        · rfl
        · simp only [Option.bind_some, Option.map_some]; cases f k o <;> rfl
      have := t.made g
      dsimp only at this
      rw [w, w, this]
    simp only [stepWith, user]
    split
    · exact .pure (.inr ⟨rfl, t⟩)
    rename_i y _
    rw [e]
    split
    swap
    · exact .pure (.inr ⟨rfl, t⟩)
    refine ⟨_, call (Hash.name x), _, _, (map_bind ..).trans (bind_pure_comp ..), (map_bind ..).trans (bind_pure_comp ..), fun rid => ?_⟩
    have car : (fun k c => ((y.prog.reads k c).bind fun _ => ((b (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0) =
        fun k c => ((y.prog.reads k c).bind fun _ => ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0 :=
      funext fun _ => funext fun c => c.elim
    simp only [car]
    split
    · refine .inr ⟨rfl, (t.keep (s₁ := { s with salt := update s.salt i none }.note rid _) rfl rfl fun r g f => ?_).put ..⟩
      cases h : s.records rid with
      | some B => exact firstOn_note (s := { s with salt := _ }) h (fun _ _ e => by simpa [h] using e) r g f
      | none =>
        obtain ⟨B, z, hB, hz⟩ := f
        have c : r ≠ rid := fun c => by rw [c, h] at hB; cases hB
        exact ⟨B, z, by simp [SeedEngine.Setting.Func.note, update_of_ne c, hB], hz⟩
    · exact .inr ⟨rfl, t.keep (s₁ := { s with salt := update s.salt i none }) rfl rfl fun _ _ f => f⟩
end ExactSeeds.SlotBatch.Joined.Proof.Keys
