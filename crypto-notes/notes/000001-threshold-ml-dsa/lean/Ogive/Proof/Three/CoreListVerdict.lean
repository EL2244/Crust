import Ogive.Proof.Three.CoreOpenLaw
/-! # The verdict of a live place, from cells and in the core -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {A : Mat} {x : Pair} {w : Written Γ} {T : Lazy Γ} {S : Seats Γ} {r : Γ.Party → Pair} {z : Attempt} {kn : Known Γ}

theorem le_of_eq_of_le' {α β : Type} {μ : PMF α} {ν ν' : PMF β} {q} (e : ν = ν') (h : Le μ ν' q) : Le μ ν q := e ▸ h
theorem triple_off (h : Seated .three S) {c : Fin 3} (hc : ¬ Hidden S c) : triple (update r Γ.u x) S c = triple (update r Γ.u 0) S c := by
  have inj : Injective S := StrictMono.injective h
  have m : S c = Γ.u ∨ S (c + 1) = Γ.u := (mem_group ..).1 (not_not.1 hc)
  have n : S (c + 2) ≠ Γ.u := fun e => m.elim (fun a => (by decide : ∀ c : Fin 3, c + 2 ≠ c) c (inj (e.trans a.symm)))
    fun a => (by decide : ∀ c : Fin 3, c + 2 ≠ c + 1) c (inj (e.trans a.symm))
  have u : Γ.u ∈ univ.image S := m.elim (fun a => mem_image.2 ⟨_, mem_univ _, a⟩) fun a => mem_image.2 ⟨_, mem_univ _, a⟩
  simp only [triple, update_of_ne n]
  exact congrArg _ (sum_congr rfl fun v hv => by rw [update_of_ne, update_of_ne] <;> exact fun e => mem_compl.1 hv (e ▸ u))
/-- The cells of an attempt that the verdict reads for the first time. -/
def NoiseOf (z : Attempt) (y : Cell Γ) : Prop := ∃ G, y = .noise (z.pid, G, z.toss, z.j)
/-- The count of a group, as code on cells. -/
def countL (A : Mat) (w : Written Γ) (s : Γ.Party → Pair) (S : Seats Γ) (z : Attempt) (ch : Rime.Challenge) (c : Fin 3) : L Γ ℤ := if Hidden S c then do
    let k ← cell (.coins A (z.pid, S.group c, z.toss, z.j)); let ξ : Option Γ.D.Noise ← cell (.noise (z.pid, S.group c, z.toss, z.j))
    pure (ξ.elim 0 fun ξ => Γ.D.count ξ ((Γ.D.nonce A k).getD 0) ch (triple s S c))
  else low .split A w (count A s S z ch c)
theorem serve_countOf (s ch c) : (countOf (direct 3) A s S z ch c).serve (serveSec .split A) w = (·, w) <$> countL A w s S z ch c := by
  unfold countOf countL nonceOf
  by_cases h : Hidden S c
  · have h' : (direct 3).direct = true ∧ Hidden S c := ⟨rfl, h⟩
    simp only [if_pos h, if_pos h', sec, Common.serve_seq, Common.serve_map, Common.serve_call, serveSec, bind_map_left, _root_.map_bind, Functor.map_map]; rfl
  · rw [if_neg h, if_neg fun k => h k.2]; exact serve_via A w _ (look .split A w) _ (fun _ => Common.serve_call ..) _
theorem le_counts (s : Seated .three S) (k : Knows g w S z.pid z.toss z.j kn) (ch)
    (full : ∀ c, Hidden S c → (T (.coins A (z.pid, S.group c, z.toss, z.j))).isSome) (new : ∀ y, NoiseOf z y → T y = none) :
    Le (lsem g A (each 3 (countOf (direct 3) A (allOf r (some x)) S z ch)) w T)
      (each 3 fun c => if Hidden S c then Γ.D.countLaw (nonces A T S z.pid z.toss z.j c) ch (triple (update r Γ.u x) S c) else pure 0)
      fun y n => y.1.2 = w ∧ Off (NoiseOf z) T y.2 ∧ ∑ c, y.1.1 c = knownCount A r S kn ch + ∑ c, n c := by
  rw [lsem, lsem_each A w _ _ (serve_countOf _ ch), lz_map, lz_each]
  refine Le.mapLeft ((le_each _ _ _ (fun c y => Hidden S c ∧ y = .noise (z.pid, S.group c, z.toss, z.j))
    (fun T' => ∀ c, T' (.coins A (z.pid, S.group c, z.toss, z.j)) = T (.coins A (z.pid, S.group c, z.toss, z.j)))
    (fun c a b _ => a = (if Hidden S c then 0 else (kn c).2.elim 0 fun ξ => Γ.D.count ξ ((Γ.D.nonce A (kn c).1).getD 0) ch (triple (update r Γ.u 0) S c)) + b)
    (fun c c' y a b => group_inj s (by have := a.2.symm.trans b.2; simpa using this)) (fun T₁ T₂ a o c => (o _ (by rintro ⟨_, -, h⟩; cases h)).trans (a c))
    (fun _ _ _ _ _ a _ => a) (fun c T' hC n => ?_) T (fun _ => rfl) fun c y h => new y ⟨_, h.2⟩).mono fun y n ⟨o, e⟩ =>
      ⟨rfl, o.trans (Off.refl (NoiseOf z) _) (fun y ⟨c, h⟩ => ⟨_, h.2⟩) fun _ h => h, ?_⟩)
  · show Le (lz g _ T') _ _
    unfold countL
    by_cases h : Hidden S c
    · obtain ⟨kc, e⟩ := Option.isSome_iff_exists.1 (full c h)
      simp only [if_pos h, lz_bind, lz_old g T' (z := .coins A _) trivial ((hC c).trans e), PMF.pure_bind, lz_cell g T' (z := .noise _) trivial, nonces, e, Option.elim]
      refine (le_cell _ (n _ ⟨h, rfl⟩)).bind fun y b ⟨e', _⟩ => ?_
      subst e'; exact Le.pure ⟨Off.update _ ⟨h, rfl⟩ _, (zero_add _).symm⟩
    · simp only [if_neg h]
      have m : Γ.u ∈ S.group c := not_not.1 h
      rw [lz_low g A w T' (only_count ⟨trivial, fun _ => m⟩ ⟨trivial, fun _ => m⟩)]
      refine Le.pure ⟨Off.refl _ _, ?_⟩
      simp only [count, eval_bind, eval_nonce, (k c h).1, (k c h).2, eval_pure, allOf, Option.getD_some, triple_off s h, add_zero]
  · simp only [e, sum_add_distrib, knownCount, sum_filter, ite_not]
theorem le_verdict (s : Seated .three S) (k : Knows g w S z.pid z.toss z.j kn) (snd : Sound A S kn) (ch) {d n}
    (full : ∀ c, Hidden S c → (T (.coins A (z.pid, S.group c, z.toss, z.j))).isSome) (new : ∀ y, NoiseOf z y → T y = none) (num : T (.num d n) = none) :
    Le (lsem g A ((fun b => decide (b = 1)) <$> verdictOf (direct 3) A (allOf r (some x)) S z ch (sec (.cell (.num d n)))) w T)
      ((sampled Γ).verdict A r x ⟨S, s⟩ kn ch (nonces A T S z.pid z.toss z.j))
      fun y b => y.1 = (b, w) ∧ Off (fun c => NoiseOf z c ∨ c = .num d n) T y.2 := by
  rw [lsem_map, verdictOf, lsem_bind, PMF.map_bind]
  refine le_of_eq_of_le' (if_pos snd) ((le_counts s k ch full new).bind fun y m ⟨ew, o, es⟩ => ?_)
  obtain ⟨⟨m', w'⟩, T'⟩ := y
  cases ew
  rw [lsem_bind, lsem_cell, lz_cell g T' (z := .num d n) trivial, PMF.bind_map, PMF.map_bind]
  refine (le_cell _ ((o _ (by rintro ⟨_, h⟩; cases h)).trans num)).bind fun y b ⟨e', _⟩ => ?_
  subst e'
  simp only [Function.comp, lsem_pure, PMF.pure_map]
  exact Le.pure ⟨by rw [show ∑ c, m' c = _ from es], o.trans (Off.update (S := (· = .num d n)) _ rfl _) (fun _ => .inl) fun _ => .inr⟩
end Ogive.Three.Proof.CoreTie
