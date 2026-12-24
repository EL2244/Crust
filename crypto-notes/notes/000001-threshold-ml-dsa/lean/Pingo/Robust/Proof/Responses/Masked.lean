import Pingo.Robust.Statement.Responses
import Pingo.Seeds.Proof.Responses
/-! # Responses under pair masks alone

Given the responses so far, the masks fit them, and each shift that keeps them keeps the distribution. A shift along the mask of two honest signers who have not answered moves the
next response by any amount. At the last honest response the masks of honest pairs cancel. -/
noncomputable section
namespace Pingo.Robust.Proof
open Finset Function Classical Common Seeds Seeds.Proof
open Seeds.Proof.Responses (along atLock fresh_shift shift_keep)
namespace Responses
variable {V Γ β : Type} {T : ℕ} [AddCommGroup Γ]

/-- A mask for each label and pair. -/
abbrev Tape (V : Type) (T : ℕ) (Γ : Type) := V → Fin T → Fin T → Γ
/-- What is recorded under one label. -/
abbrev Page (T : ℕ) (Γ : Type) := Finset (Fin T) × (Fin T → Fin T → Γ) × (Fin T → Option (Γ × Γ))
/-- What signer `i` adds to its value. -/
def cover (C : Finset (Fin T)) (known : Fin T → Fin T → Γ) (ω : Tape V T Γ) (v : V) (i : Fin T) : Γ := pads univ (mixPairs C known (ω v)) i

theorem cover_add (C : Finset (Fin T)) (known : Fin T → Fin T → Γ) (ω e : Tape V T Γ) (v : V) (i : Fin T) :
    cover C known (ω + e) v i = cover C known ω v i + cover C 0 e v i := by
  simp only [cover, Pi.add_apply, mixPairs_add, pads_add]

theorem cover_along (C : Finset (Fin T)) {v v' : V} {i j : Fin T} (h : v' = v → i ∉ C ∧ j ∉ C) (t : Γ) (k : Fin T) :
    cover C 0 (along v i j t) v' k = atLock v i t v' k - atLock v j t v' k := by
  by_cases q : v' = v
  · exact Seeds.Proof.Responses.pads_along ⟨univ, C, univ, subset_rfl, ⟨i, by simp [(h q).1]⟩, 0⟩
      (fun _ => by simpa [Seeds.Responses.Crew.honest] using h q) t k
  · simp [cover, pads, mixPairs, along, atLock, q]

/-- The masks of honest pairs cancel in the sum over all honest signers. -/
theorem sum_cover (C : Finset (Fin T)) (known : Fin T → Fin T → Γ) (ω : Tape V T Γ) (v : V) :
    ∑ i ∈ Cᶜ, cover C known ω v i = ∑ i ∈ Cᶜ, pads C known i := by
  have e (i) : cover C known ω v i = pads C known i + pads Cᶜ (mixPairs C known (ω v)) i := by
    rw [← pads_congr C (m := mixPairs C known (ω v)) fun l hl => ⟨if_neg fun o => o.2 hl, if_neg fun o => o.1 hl⟩]
    exact (sum_add_sum_compl C _).symm
  simp only [e, sum_add_distrib, sum_pads, add_zero]

/-- The page after the response `z` of `i` to the value `y`. -/
def Page.with (c : Page T Γ) (i : Fin T) (y z : Γ) : Page T Γ := (c.1, c.2.1, update c.2.2 i (some (y, z)))

/-- The answer of the protocol and the next book, on a fixed tape. -/
def step : Masked.Call V T Γ → Tape V T Γ → Masked.Book V T Γ → Option Γ × Masked.Book V T Γ
  | .name v C mask, _, b => (none, if b v = none then update b v (some (C, mask, fun _ => none)) else b)
  | .respond v i y, ω, b => (b v).elim (none, b) fun c => if i ∉ c.1 ∧ c.2.2 i = none then
      (some (y + cover c.1 c.2.1 ω v i), update b v (some (Page.with c i y (y + cover c.1 c.2.1 ω v i)))) else (none, b)

theorem real_answer [Fintype V] [Fintype Γ] (x : Masked.Call V T Γ) (u : Tape V T Γ × Masked.Book V T Γ) :
    (Masked.real V T Γ).answer x u = .pure ((step x u.1 u.2).1, u.1, (step x u.1 u.2).2) := by
  obtain ⟨ω, b⟩ := u
  cases x with
  | name v C mask => rfl
  | respond v i y =>
    simp only [Masked.real, Masked.host, step]
    cases b v with
    | none => rfl
    | some c =>
      simp only [Option.elim_some]
      split_ifs
      · exact PMF.pure_map _ _
      · rfl

/-- The shift keeps all responses that were shown. -/
def Keeps (b : Masked.Book V T Γ) (e : Tape V T Γ) : Prop := ∀ v c, b v = some c → ∀ l, c.2.2 l ≠ none → cover c.1 0 e v l = 0

structure Fit (r : Masked.Book V T Γ) (b : Unit × Masked.Book V T Γ) (μ : PMF (Tape V T Γ)) : Prop where
  same : r = b.2
  honest : ∀ v c, r v = some c → ∀ l, c.2.2 l ≠ none → l ∉ c.1
  fits : ∀ ω ∈ μ.support, ∀ v c, r v = some c → ∀ l y z, c.2.2 l = some (y, z) → z = y + cover c.1 c.2.1 ω v l
  shift : ∀ e, Keeps r e → μ.map (· + e) = μ

variable {b : Masked.Book V T Γ} {μ : PMF (Tape V T Γ)} {v : V} {c : Page T Γ} {i : Fin T} {y z : Γ}

omit [AddCommGroup Γ] in
/-- A page of the new book is the new page or an old one. -/
theorem pages {c₀ c' : Page T Γ} {v' : V} (h : update b v (some c₀) v' = some c') : v' = v ∧ c' = c₀ ∨ v' ≠ v ∧ b v' = some c' := by
  by_cases e : v' = v
  · subst e
    exact .inl ⟨rfl, by simpa using h.symm⟩
  · exact .inr ⟨e, by simpa only [update_of_ne e] using h⟩

theorem keeps_with (hc : b v = some c) {e : Tape V T Γ} (k : Keeps (update b v (some (Page.with c i y z))) e) :
    Keeps b e ∧ cover c.1 0 e v i = 0 := by
  refine ⟨fun v' c' q l o => ?_, k v _ (update_self ..) i (by simp [Page.with])⟩
  by_cases e : v' = v
  · subst e
    obtain rfl := Option.some.inj (hc.symm.trans q)
    refine k v' _ (update_self ..) l ?_
    by_cases a : l = i
    · simp [Page.with, a]
    · simpa only [Page.with, update_of_ne a] using o
  · exact k v' c' ((update_of_ne e ..).trans q) l o

/-- What stays true when a response is shown. -/
theorem Fit.with (h : Fit b ((), b) μ) (hc : b v = some c) (hi : i ∉ c.1) {μ' : PMF (Tape V T Γ)}
    (new : ∀ ω ∈ μ'.support, z = y + cover c.1 c.2.1 ω v i)
    (old : ∀ ω ∈ μ'.support, ∀ v c, b v = some c → ∀ l y z, c.2.2 l = some (y, z) → z = y + cover c.1 c.2.1 ω v l)
    (shift : ∀ e, Keeps b e → cover c.1 0 e v i = 0 → μ'.map (· + e) = μ') :
    Fit (update b v (some (Page.with c i y z))) ((), update b v (some (Page.with c i y z))) μ' := by
  refine ⟨rfl, fun v' c' q l o => ?_, fun ω hω v' c' q l y' z' o => ?_, fun e k => shift e (keeps_with hc k).1 (keeps_with hc k).2⟩
  · rcases pages q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    · by_cases a : l = i
      · exact a ▸ hi
      · exact h.honest _ c hc l (by simpa only [Page.with, update_of_ne a] using o)
    · exact h.honest v' c' q l o
  · rcases pages q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    · by_cases a : l = i
      · subst a
        obtain ⟨rfl, rfl⟩ : y = y' ∧ z = z' := by simpa [Page.with] using o
        exact new ω hω
      · exact old ω hω _ c hc l y' z' (by simpa only [Page.with, update_of_ne a] using o)
    · exact old ω hω v' c' q l y' z' o

variable [Fintype Γ]

theorem step_name (h : Fit b ((), b) μ) (v : V) (C : Finset (Fin T)) (mask : Fin T → Fin T → Γ) :
    Step step (Masked.simulated V T Γ).answer Fit β (.name v C mask) b ((), b) μ 0 := by
  refine Step.same (a := none) (fun ω _ => rfl) rfl ?_
  split_ifs with hv
  swap
  · exact h
  refine ⟨rfl, fun v' c' q l o => ?_, fun ω hω v' c' q l y z o => ?_, fun e k => h.shift e fun v' c' q => ?_⟩
  · rcases pages q with ⟨-, rfl⟩ | ⟨-, q⟩
    · exact absurd rfl o
    · exact h.honest v' c' q l o
  · rcases pages q with ⟨-, rfl⟩ | ⟨-, q⟩
    · cases o
    · exact h.fits ω hω v' c' q l y z o
  · exact k v' c' ((update_of_ne (by rintro rfl; simp [hv] at q) _ _).trans q)

omit [Fintype Γ] in
/-- The last honest response is the sum of the values and the known masks, less the other responses. -/
theorem last_eq {ω : Tape V T Γ} (hi : i ∉ c.1 ∧ c.2.2 i = none) (honest : ∀ l, c.2.2 l ≠ none → l ∉ c.1)
    (fits : ∀ l y z, c.2.2 l = some (y, z) → z = y + cover c.1 c.2.1 ω v l) (all : ∀ l ∉ c.1, l ≠ i → c.2.2 l ≠ none) :
    y + cover c.1 c.2.1 ω v i = y + ∑ l, (c.2.2 l).elim 0 (·.1) + ∑ l ∈ c.1ᶜ, pads c.1 c.2.1 l - ∑ l, (c.2.2 l).elim 0 (·.2) := by
  have e : ∑ l, (c.2.2 l).elim 0 (·.2) = ∑ l, (c.2.2 l).elim 0 (·.1) + ∑ l ∈ c.1ᶜ.erase i, cover c.1 c.2.1 ω v l := by
    rw [← sum_ite_mem_eq (c.1ᶜ.erase i), ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases o : c.2.2 l with _ | ⟨y', z'⟩
    · rw [if_neg fun m => all l (mem_compl.1 (mem_of_mem_erase m)) (ne_of_mem_erase m) o]; simp
    · rw [if_pos (mem_erase.2 ⟨by rintro rfl; simp [hi.2] at o, mem_compl.2 (honest l (by simp [o]))⟩)]
      exact fits l y' z' o
  rw [e, ← sum_cover c.1 c.2.1 ω v, ← add_sum_erase _ _ (mem_compl.2 hi.1)]
  abel

theorem step_respond (h : Fit b ((), b) μ) (v : V) (i : Fin T) (y : Γ) :
    Step step (Masked.simulated V T Γ).answer Fit β (.respond v i y) b ((), b) μ 0 := by
  cases hc : b v with
  | none => exact Step.same (a := none) (fun ω _ => by simp [step, hc]) (by simp only [Masked.simulated, Masked.host, hc]; rfl) h
  | some c =>
    by_cases ha : i ∉ c.1 ∧ c.2.2 i = none
    swap
    · exact Step.same (a := none) (fun ω _ => by simp only [step, hc, Option.elim_some, if_neg ha])
        (by simp only [Masked.simulated, Masked.host, hc, Option.elim_some, if_neg ha]; rfl) h
    have real (ω) : step (.respond v i y) ω b =
        (some (y + cover c.1 c.2.1 ω v i), update b v (some (Page.with c i y (y + cover c.1 c.2.1 ω v i)))) := by
      simp only [step, hc, Option.elim_some, if_pos ha]
    by_cases all : ∀ l ∉ c.1, l ≠ i → c.2.2 l ≠ none
    · have last (ω) (hω : ω ∈ μ.support) := last_eq (y := y) ha (h.honest v c hc) (h.fits ω hω v c hc) all
      refine Step.same (fun ω hω => by rw [real, last ω hω]) ?_ (h.with hc ha.1 (fun ω hω => (last ω hω).symm) h.fits fun e k _ => h.shift e k)
      simp only [Masked.simulated, Masked.host, hc, Option.elim_some, if_pos ha, if_pos all]
      exact PMF.pure_map _ _
    obtain ⟨l, m, n, o⟩ : ∃ l ∉ c.1, l ≠ i ∧ c.2.2 l = none := by
      by_contra q
      exact all fun l m n o => q ⟨l, m, n, o⟩
    have cd (t : Γ) (v' c') (q : b v' = some c') (k) : cover c'.1 0 (along v i l t) v' k = atLock v i t v' k - atLock v l t v' k :=
      cover_along _ (by rintro rfl; obtain rfl := Option.some.inj (hc.symm.trans q); exact ⟨ha.1, m⟩) t k
    have keeps (t : Γ) : Keeps b (along v i l t) := fun v' c' q k p => by
      rw [cd t v' c' q, atLock, atLock, if_neg, if_neg, sub_self] <;>
      · rintro ⟨rfl, rfl⟩
        obtain rfl := Option.some.inj (hc.symm.trans q)
        first | exact p o | exact p ha.2
    have mv (ω : Tape V T Γ) (t) : y + cover c.1 c.2.1 (ω + along v i l t) v i = y + cover c.1 c.2.1 ω v i + t := by
      rw [cover_add, cd t v c hc, atLock, atLock, if_pos ⟨rfl, rfl⟩, if_neg fun e => n e.2.symm, sub_zero, add_assoc]
    refine Step.fresh (fun ω => y + cover c.1 c.2.1 ω v i) (unif Γ)
      (fun a => μ.map fun ω => ω + along v i l (a - (y + cover c.1 c.2.1 ω v i))) some
      (fun a => update b v (some (Page.with c i y a))) (fun a => ((), update b v (some (Page.with c i y a))))
      (fun Φ => by rw [fresh_shift (fun ω : Tape V T Γ => y + cover c.1 c.2.1 ω v i) _ (fun t => h.shift _ (keeps t)) mv, excess_self])
      (fun ω _ => real ω) (by simp only [Masked.simulated, Masked.host, hc, Option.elim_some, if_pos ha, if_neg all]; rfl) fun a =>
      h.with hc ha.1 (fun ω hω => ?_) (fun ω hω v' c' q k y' z' p => ?_) fun e k z0 => ?_
    · obtain ⟨ω₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
      rw [mv, add_sub_cancel]
    · obtain ⟨ω₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hω
      rw [cover_add, keeps _ v' c' q k (by simp [p]), add_zero]
      exact h.fits ω₀ h₀ v' c' q k y' z' p
    · exact shift_keep (fun ω : Tape V T Γ => y + cover c.1 c.2.1 ω v i) _ a (h.shift e k) fun ω => by rw [cover_add, z0, add_zero]

theorem exact : Robust.Masked := by
  intro V Γ α T _ _ _ A
  have start : Fit (V := V) (T := T) (Γ := Γ) (fun _ => none) ((), fun _ => none) (unif (Tape V T Γ)) :=
    ⟨rfl, nofun, nofun, fun e _ => by simpa only [add_comm] using unif_map_add (α := Tape V T Γ) e⟩
  have := excess_run (h := step) (h' := (Masked.simulated V T Γ).answer) (Fit := Fit) (p := fun _ => false)
    (q := fun _ => false) (δ := 0) (γ := 0) (fun x r b μ h => by
      obtain ⟨⟨⟩, b⟩ := b
      obtain rfl := h.same
      cases x with
      | name v C mask => exact (step_name h v C mask).mono zero_le
      | respond v i y => exact (step_respond h v i y).mono zero_le)
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A 0 0 (calls_false A) (calls_false A) _ _ _ start
  refine ((PMF.bind_map _ _ _).trans ?_).trans ((eq_of_excess (this.trans (by simp))).trans (PMF.pure_bind _ fun s =>
    (lawWith (Masked.simulated V T Γ).answer A s).map Prod.fst).symm)
  congr 1
  funext ω
  refine Eq.trans ?_ (law_tape (h := step) ω A _)
  exact congrArg (fun h => (lawWith h A (ω, fun _ => none)).map Prod.fst) (funext₂ real_answer)
end Responses

theorem masked : Masked := Responses.exact

end Pingo.Robust.Proof
