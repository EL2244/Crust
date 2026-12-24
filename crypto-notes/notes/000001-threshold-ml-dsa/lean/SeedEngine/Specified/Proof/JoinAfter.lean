import SeedEngine.Specified.Proof.JoinHosts
/-! After the first admission, both worlds give the same answers. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Join
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Gate Look Draw naming)
open Setup.Proof.Stored
open Setup.Proof.Feed (beside beside_congr mem_leaves Reader looked Admits admitted Clean low_clean Adm Match looked_same looked_near)
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (F₀ : S.short.Fn) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)

/-- The first world. -/
def hostL (rd : Reader E S.short P) (u : Draws P) := under (midL X I opens Z rd u) (gate T)
/-- The second world. -/
def hostR (u : Draws P) (g : S.short.Streams) := under (midR T X I F F₀ opens Z C u g) (gate T)
/-- Its state. -/
def embT (o : Option S.short.Named) (x : Gate E P × Below Y Z) := (x.1, emb Z o x.2)

theorem lookedL (rd : Reader E S.short P) (u : Draws P) (x : Below Y Z) (c : P.Look) :
    midL X I opens Z rd u (.inl (.inr c)) x = .pure (seen u x.2.2.2 c, x) := by
  rw [midL_low, low_look, PMF.pure_map]
theorem lookedR (u : Draws P) (g o) (x : Below Y Z) (c : P.Look) :
    midR T X I F F₀ opens Z C u g (.inl (.inr c)) (emb Z o x) = .pure (seen u x.2.2.2 c, emb Z o x) := by
  rw [midR_low, low_look, PMF.pure_map]

omit [E.Chosen] in
theorem admit_or (c : Top S P) : (∃ i m, c = .admit i m) ∨ ∀ i m, c ≠ .admit i m := by
  cases c <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr fun _ _ => nofun

variable {C} {n : P.Dg} {v : (P.S → P.K) × P.Streams}
variable (n v) in
/-- The state after an admission under the name `n` with the named values `v`. -/
structure After (x : Gate E P × Below Y Z) : Prop where
  name : x.1.name = some n
  clean : Clean x.2.2.2.2
  base : ∃ m h, x.2.2.2.2.kept m = some (h, v) ∧ h.name = n
  runs : ∀ j m, x.1.runs j = some m → ∃ τ, T.fits τ ∧ x.2.2.2.2.kept m = some (⟨T.same j, τ, n⟩, v)
  adm : Adm (fun j => (x.1.runs j).isSome) x.2.1

variable {T Z}
theorem After.named {x} (h : After T Z n v x) : x.2.2.2.2.named n = some v :=
  let ⟨_, _, a, b⟩ := h.base; b ▸ (kept_iff.1 a).2.2.1
theorem After.honest {x} (h : After T Z n v x) {j m} (e : x.1.runs j = some m) : j ∉ E.corrupt :=
  fun c => let ⟨_, _, k⟩ := h.runs j m e; h.clean m _ _ (kept_iff.1 k).1 ((T.corrupt j).2 c)

theorem After.keep (rd) (w : Draws P) (c x) (h : After T Z n v x) :
    ∀ y ∈ (hostL T X I opens Z rd w c x).support, After T Z n v y.2 := by
  obtain ⟨t, x⟩ := x
  intro y hy
  have pu {A : Type} {a : A} {z} {y : A × Gate E P × Below Y Z} (h : y ∈ (PMF.pure (a, z)).support) : y.2 = z := by
    rw [(PMF.mem_support_pure_iff _ _).1 h]
  unfold hostL at hy
  rcases c with (c | c) | c
  · rw [gate_message, midL_low, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have l := low_later opens Z w _ _ z hz
    exact ⟨h.name, low_clean opens Z w _ h.clean z hz, let ⟨m, a, b, c⟩ := h.base; ⟨m, a, l _ _ b, c⟩,
      fun j m e => (h.runs j m e).imp fun _ k => ⟨k.1, l _ _ k.2⟩, h.adm⟩
  · rw [gate_look T t (lookedL X I opens Z rd w x)] at hy
    obtain ⟨a, b⟩ := looked_same (T := T) (seen w x.2.2.2) t c
    rw [pu hy]
    exact ⟨a.trans h.name, h.clean, h.base, b ▸ h.runs, b ▸ h.adm⟩
  rcases admit_or c with ⟨i, m, rfl⟩ | hc
  · rw [gate_admit T t (lookedL X I opens Z rd w x)] at hy
    simp only [seen] at hy
    rcases e : x.2.2.2.kept m with _ | ⟨a, w'⟩ <;> simp only [e, Option.map_none, Option.map_some, Option.elim] at hy
    · rw [pu hy]; exact h
    split_ifs at hy with q
    swap
    · rw [pu hy]; exact h
    rw [midL_fix, PMF.pure_map] at hy
    rw [pu hy]
    obtain ⟨q₁, q₂, q₃⟩ := q
    have nm : a.name = n := by
      rcases q₃ with q | q
      · exact Option.some.inj (q.symm.trans h.name)
      · exact nomatch q.1.symm.trans h.name
    have same : w' = v := Option.some.inj ((kept_iff.1 e).2.2.1.symm.trans (nm ▸ h.named))
    refine ⟨congrArg some nm, h.clean, h.base, fun j m' z => ?_, (Adm.mono ⟨h.adm.salt, h.adm.runs, h.adm.joined⟩ fun j z => ?_)⟩ <;>
      dsimp only [admitted] at z ⊢ <;> by_cases p : j = i
    · subst p
      rw [update_self] at z; cases z
      exact ⟨_, q₂, by rw [e, same, ← nm, ← q₁]⟩
    · rw [update_of_ne p] at z; exact h.runs j m' z
    · rw [p, update_self]; rfl
    · rwa [update_of_ne p]
  · rcases gate_host (RB := RB) T hc t with ⟨a, e⟩ | ⟨d, f, p, e⟩ <;> rw [e] at hy
    · rw [pu hy]; exact h
    · rw [midL_down, PMF.map_comp, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨h.name, h.clean, h.base, h.runs, mem_leaves (adm_code X I h.adm p.draws) z hz⟩

/-- Each request of a call that the gate hands on comes from a party that has admitted its run, names a key of this party, and goes to this run. -/
theorem Passes.asked {t : Gate E P} {c : Top S P} {d f} (h : Passes t c d f) {s} (hs : Adm (fun j => (t.runs j).isSome) s) :
    (code X I d s).Calls (Sum.elim (fun _ => false) fun y =>
      ¬ ∃ m, t.runs y.1 = some m ∧ Join.whose d y.1 = some m ∧ Has y.1 (S.short.keyOf y.2)) 0 := by
  have own {d : Down S P} (w : Join.whose d = t.runs) (n : ∀ i m a x, d ≠ .stream i m a x) :
      (code X I d s).Calls (Sum.elim (fun _ => false) fun y =>
        ¬ ∃ m, t.runs y.1 = some m ∧ Join.whose d y.1 = some m ∧ Has y.1 (S.short.keyOf y.2)) 0 := by
    refine (adm_asked X I (c := d) hs fun _ _ _ _ e => absurd e (n _ _ _ _)).of_le ?_
    rintro (_ | y) k
    · exact k
    · simp only [Sum.elim_inr, decide_eq_true_eq, w] at k ⊢
      exact fun z => k (let ⟨m, e⟩ := Option.isSome_iff_exists.1 z.1; ⟨m, e, e, z.2⟩)
  cases h with
  | run c => exact own rfl nofun
  | stream i a x m e has =>
    exact code_asks X I (o' := fun _ => true) (fun _ _ _ _ => rfl) nofun (fun _ _ _ _ z => by
      cases z; simp [Join.whose, e, Setting.Keying.keyOf, has]) nofun
  | draw => exact code_asks X I (o' := fun _ => true) (fun _ _ _ _ => rfl) nofun nofun nofun
  | hash => exact code_asks X I (o' := fun _ => true) (fun _ _ _ _ => rfl) nofun nofun nofun
  | clock => exact own rfl nofun

variable {F F₀} in
theorem After.step {rd w u g} (M : Match T F F₀ C n v rd w u g) (c x) (h : After T Z n v x) :
    hostR T X I F F₀ opens Z C u g c (embT Z (some (naming T F n v (u (.inl n)))) x) =
      (hostL T X I opens Z rd w c x).map fun y => (y.1, embT Z (some (naming T F n v (u (.inl n)))) y.2) := by
  obtain ⟨t, x⟩ := x
  unfold hostL hostR embT
  dsimp only
  rcases c with (c | c) | c
  · rw [gate_message, gate_message, midL_low, midR_low, low_message opens Z u w]
    simp only [PMF.map_comp]; rfl
  · rw [gate_look T t (lookedL X I opens Z rd w x), gate_look T t (lookedR T X I F F₀ opens Z C u _ _ x),
      looked_near T u M.off M.keys h.name, PMF.pure_map]
  rcases admit_or c with ⟨i, m, rfl⟩ | hc
  · rw [gate_admit T t (lookedL X I opens Z rd w x), gate_admit T t (lookedR T X I F F₀ opens Z C u _ _ x)]
    simp only [seen]
    rcases e : x.2.2.2.kept m with _ | ⟨a, w'⟩ <;> simp only [Option.map_none, Option.map_some, Option.elim]
    · rw [PMF.pure_map]
    by_cases q : Admits T t i ⟨a, fun _ => none⟩
    swap
    · rw [if_neg (by exact q), if_neg (by exact q), PMF.pure_map]
    · rw [if_pos (by exact q), if_pos (by exact q)]
      simp only [midL_fix, midR_fix, PMF.pure_map, Option.getD_some]
  · rcases gate_host (RB := RB) T hc t with ⟨a, e⟩ | ⟨d, f, p, e⟩ <;> rw [e, e]
    · rw [PMF.pure_map]
    · rw [midL_down, midR_down T X I F F₀ opens Z C u _ _ x p.not_fix, beside_congr (fun y hy => ?_) (p.asked X I h.adm)]
      · simp only [PMF.map_comp]; rfl
      · simp only [decide_eq_false_iff_not, not_not] at hy
        obtain ⟨m, e, e', has⟩ := hy
        obtain ⟨τ, f, z⟩ := h.runs _ m e
        rw [readL, readR, e', Option.elim, M.val _ _ _ _ y.2 f z (h.honest e) has]
        rfl

end SeedEngine.Specified.Proof.Join
