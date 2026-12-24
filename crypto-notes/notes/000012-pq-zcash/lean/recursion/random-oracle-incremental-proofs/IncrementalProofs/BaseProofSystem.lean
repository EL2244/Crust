import IncrementalProofs.ArbitraryDomainOracle
import IncrementalProofs.LinMixFragments
import IncrementalProofs.KLBudgetSwap
/-! Completeness, uniqueness and soundness error (q+v)2^-λ, and a guessing count. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
namespace Sums
variable {F Id : Type} [Field F] [Fintype F] {D lam : ℕ} (H H' : Finset F) (f : Id → List F → F)

/-- value of node y (a list, last coordinate first) with r coordinates left -/
def val (i : Id) : ℕ → List F → F
  | 0, y => f i y
  | r+1, y => ∑ h ∈ H, val i r (h :: y)
def Deg (D : ℕ) : Prop := ∀ i pre post, PD D fun Y : F => f i (pre ++ Y :: post)
theorem val_pd (hf : Deg f D) (i : Id) (y : List F) : ∀ r pre, PD D fun Y : F => val H f i r (pre ++ Y :: y)
  | 0, pre => hf i pre y
  | r+1, pre => PD.sum H fun h _ => val_pd hf i y r (h :: pre)
def Pf (F : Type) (D lam : ℕ) : ℕ → Type
  | 0 => Unit
  | r+1 => (Fin (D+1) → F) × (Fin lam → Pf F D lam r)
abbrev Pnt (Id F : Type) (D : ℕ) := Id × ℕ × List F × (Fin (D+1) → F)
variable (O : Pnt Id F D → Fin lam → H')
def Acc (i : Id) : ∀ r, List F → F → Pf F D lam r → Prop
  | 0, y, z, _ => z = f i y
  | r+1, y, z, π => ∑ h ∈ H, ev π.1 h = z ∧
      ∀ k, Acc i r (O (i, r, y, π.1) k :: y) (ev π.1 (O (i, r, y, π.1) k : F)) (π.2 k)
variable (hf : Deg f D)
noncomputable def G0 (i : Id) (r : ℕ) (y : List F) : Fin (D+1) → F := (val_pd H f hf i y r []).choose
theorem G0_spec (i r y) (Y : F) : val H f i r (Y :: y) = ev (G0 H f hf i r y) Y :=
  (val_pd H f hf i y r []).choose_spec Y
/-- the honest proof: G0 interpolates the children, λ of their proofs are kept -/
noncomputable def hon (i : Id) : ∀ r, List F → Pf F D lam r
  | 0, _ => ()
  | r+1, y => (G0 H f hf i r y, fun k => hon i r (O (i, r, y, G0 H f hf i r y) k :: y))
theorem complete (i : Id) : ∀ r y, Acc H H' f O i r y (val H f i r y) (hon H H' f O hf i r y)
  | 0, _ => rfl
  | r+1, y => ⟨by simp only [hon, val, G0_spec H f hf], fun k => by
      simp only [hon, ← G0_spec]; exact complete i r _⟩

def seq {P : Type} {Ω : P → Type} : List (Alg P Ω Unit) → Alg P Ω Unit
  | [] => .ret ()
  | a :: l => a.bind fun _ => seq l
theorem seq_depth {P : Type} {Ω : P → Type} {v : ℕ} : ∀ l : List (Alg P Ω Unit), (∀ a ∈ l, a.Depth v) →
    (seq l).Depth (l.length * v)
  | [], _ => trivial
  | a :: l, h => (Alg.Depth.bind (fun _ => seq_depth l fun b hb => h b (by simp [hb])) (h a (by simp))).mono
      (by simp [Nat.succ_mul, add_comm])
theorem seq_trace {P : Type} {Ω : P → Type} (O) {a x} : ∀ l : List (Alg P Ω Unit), a ∈ l → x ∈ a.trace O →
    x ∈ (seq l).trace O
  | b :: l, h, hx => by
      rw [seq, Alg.trace_bind, List.mem_append]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl hx
      · exact Or.inr (seq_trace O l h hx)
/-- V's queries -/
def ver (i : Id) : ∀ r, List F → Pf F D lam r → Alg (Pnt Id F D) (fun _ => Fin lam → H') Unit
  | 0, _, _ => .ret ()
  | r+1, y, π => .ask (i, r, y, π.1) fun c => seq (List.ofFn fun k => ver i r (c k :: y) (π.2 k))
def vq (lam : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => lam * vq lam r + 1
theorem ver_depth (i : Id) : ∀ r y (π : Pf F D lam r), (ver H' i r y π).Depth (vq lam r)
  | 0, _, _ => trivial
  | r+1, y, π => fun c => by
      have := seq_depth (List.ofFn fun k => ver H' i r (c k :: y) (π.2 k)) fun a ha => by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 ha; exact ver_depth i r _ _
      rwa [List.length_ofFn] at this
def Bad (x : Pnt Id F D) (c : Fin lam → H') : Prop := x.2.2.2 ≠ G0 H f hf x.1 x.2.1 x.2.2.1 ∧
  ∀ k, ev x.2.2.2 (c k : F) = ev (G0 H f hf x.1 x.2.1 x.2.2.1) (c k : F)
theorem break_bad (i : Id) : ∀ r y z π, Acc H H' f O i r y z π →
    ¬ (z = val H f i r y ∧ π = hon H H' f O hf i r y) → ∃ x ∈ (ver H' i r y π).trace O, Bad H H' f hf x (O x)
  | 0, _, _, _, a, n => absurd ⟨a, rfl⟩ n
  | r+1, y, z, ⟨G, π⟩, a, n => by
      by_cases h : ∀ k, ev G (O (i, r, y, G) k : F) = val H f i r (O (i, r, y, G) k :: y) ∧
          π k = hon H H' f O hf i r (O (i, r, y, G) k :: y)
      · refine ⟨(i, r, y, G), List.mem_cons_self, fun e => n ?_, fun k => (h k).1.trans (G0_spec ..)⟩
        obtain rfl : G = G0 H f hf i r y := e
        exact ⟨by rw [← a.1]; simp only [val, G0_spec H f hf], Prod.ext rfl (funext fun k => (h k).2)⟩
      · obtain ⟨k, hk⟩ := not_forall.1 h
        obtain ⟨x, hx, hb⟩ := break_bad i r _ _ _ (a.2 k) hk
        exact ⟨x, List.mem_cons_of_mem _ (seq_trace O _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩) hx), hb⟩
theorem bad_le [Nonempty H'] (hH : 2 * D ≤ H'.card) (x) :
    dens (Bad (lam := lam) H H' f hf x) ≤ (1/2) ^ lam := by
  by_cases e : x.2.2.2 = G0 H f hf x.1 x.2.1 x.2.2.1
  · rw [dens_false fun _ h => h.1 e]; positivity
  let S : Finset H' := Finset.univ.filter fun c => ev x.2.2.2 (c : F) = ev (G0 H f hf x.1 x.2.1 x.2.2.1) (c : F)
  have hS : S.card ≤ D := le_trans (Finset.card_le_card_of_injOn Subtype.val
    (fun c hc => by simpa [S] using hc) Subtype.val_injective.injOn) (card_ev_eq e)
  refine (dens_le_card (Fintype.piFinset fun _ => S) fun c h => by simpa [S] using h.2).trans ?_
  have p : (0:ℝ) < H'.card := by rw [← Fintype.card_coe]; exact_mod_cast Fintype.card_pos
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_div_iff₀ p (by norm_num)]; norm_cast; omega

/-- soundness: f, node, value and proof are all chosen by the prover -/
theorem base_sound [Nonempty H'] [MeasurableSpace (Fin lam → H')] [DiscreteMeasurableSpace (Fin lam → H')]
    (hH : 2 * D ≤ H'.card) (r q : ℕ)
    (A : Alg (Pnt Id F D) (fun _ => Fin lam → H') (Id × List F × F × Pf F D lam r)) (hA : A.Depth q) :
    (rom (Pnt Id F D) fun _ => Fin lam → H').real {O | let o := A.run O
      Acc H H' f O o.1 r o.2.1 o.2.2.1 o.2.2.2 ∧
        ¬ (o.2.2.1 = val H f o.1 r o.2.1 ∧ o.2.2.2 = hon H H' f O hf o.1 r o.2.1)}
      ≤ (q + vq lam r : ℕ) * (1/2) ^ lam := by
  refine (MeasureTheory.measureReal_mono ?_).trans (hit_rom (by positivity) _ (bad_le H H' f hf hH)
    (A.bind fun o => ver H' o.1 r o.2.1 o.2.2.2) _ (Alg.Depth.bind (fun _ => ver_depth H' _ _ _ _) hA))
  rintro O ⟨a, n⟩
  obtain ⟨x, hx, hb⟩ := break_bad H H' f O hf _ _ _ _ _ a n
  exact ⟨x, by rw [Alg.trace_bind]; exact List.mem_append_right _ hx, hb⟩
/-- non-vacuity: the product of the coordinates has degree 1 in each -/
example : Deg (fun (_ : Unit) (y : List F) => y.prod) 1 := fun _ pre post => by
  simpa [mul_left_comm] using PD.mon (K := F) (le_refl 1) (pre.prod * post.prod)
end Sums

/-- an output that depends on w only through a string of ≤ p bits hits w with 2^(p+1-|w|) -/
theorem guess_bound {W Z M : Type} [Fintype W] [Nonempty W] [Fintype Z] [Fintype M] (ν : Law Z)
    (mu : Z → W → M) (E : Z → M → W) {p n : ℕ} (hM : Fintype.card M ≤ 2 ^ (p+1))
    (hW : Fintype.card W = 2 ^ n) :
    (ν.prod (Law.unif W)).pr (fun x => E x.1 (mu x.1 x.2) = x.2) ≤ 2 ^ (p+1) / 2 ^ n := by
  refine Law.pr_prod_le _ _ _ fun z => ?_
  rw [Law.pr_unif]
  refine (dens_le_card (Finset.univ.image (E z)) fun w h =>
    Finset.mem_image.2 ⟨_, Finset.mem_univ _, h⟩).trans ?_
  rw [hW]; push_cast; gcongr
  exact_mod_cast Finset.card_image_le.trans hM

#print axioms Sums.complete
#print axioms Sums.base_sound
#print axioms guess_bound
end IncrementalProofs
