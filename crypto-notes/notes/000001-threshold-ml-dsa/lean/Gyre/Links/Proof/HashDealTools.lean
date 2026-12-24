import Gyre.Links.Proof.HashMono
/-! # Tools for the move deal: a bad record, lists, links -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

theorem coupled_bad (hK : Keeps) {γ δ : Type} {Rel' : γ × Book p.N π × Rec p π → δ → Prop} (c : Code p π γ) (hb : r.2.bad) (q : PMF δ)
    (hR : ∀ x y, x.2.2.2.bad → Rel' x y) : Coupled Rel' 1 0 (law1 g z c (b, r)) q := fun F F' _ h => by
  rw [one_mul, add_zero]
  refine mean_le _ fun a ha => le_mean _ fun y _ => h _ _ (hR _ _ ?_)
  refine lawWith_inv (Inv := fun u : Book p.N π × Rec p π => u.2.2.bad) (fun x u hu v hv => ?_) c (s := (b, r)) hb a ha
  rcases x with x | x
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv; exact hu
  · simp only [host1, PMF.support_pure, Set.mem_singleton_iff] at hv; subst hv; exact next_bad hK _ _ hu
theorem calm_vetted {o} (job M a ob) : Calm o (vetted (p := p) (π := π) enc job M a ob) :=
  Calm.bind (.each fun _ => .elim (.pure _) fun _ => calm_signedBy ..) fun _ =>
    Calm.bind (.each fun _ => .each fun _ => .elim (.pure _) fun _ => .map _ (calm_signedBy ..)) fun _ => trivial
/-- What the check of a list says. -/
def Vetted (z : Seeds p.N π) (enc : Text p π → Bytes) (b : Book p.N π) (job : Job) (M : Hellos p π) (a : Sigs p π)
    (ob : Party p → Sigs p π) : Prop :=
  (∀ i, ∀ m ∈ M i, ∃ σ, peek z b (.verify i (enc (.hello job m.1 m.2)) σ)) ∧
  ∀ l i, ∀ σ ∈ ob l i, peek z b (.verify l (enc (.objection i)) σ) ∧ (M l).isSome ∧ (M i).isSome
theorem ev_vetted (job M a ob) : (ev g z b (vetted enc job M a ob) r).2 = r ∧
    ((ev g z b (vetted enc job M a ob) r).1 → Vetted z enc b job M a ob) := by
  unfold vetted
  simp only [ev_bind, ev_pure]
  rw [ev_each' (r := r) fun i => by cases M i <;> simp [ev_signedBy]]
  dsimp only
  have inner : ∀ l, ev g z b (each p.N fun i => (ob l i).elim (pure True) fun s =>
      (· ∧ (M l).isSome ∧ (M i).isSome) <$> signedBy enc l (.objection i) (some s)) r = (_, r) :=
    fun l => ev_each' fun i => by cases ob l i <;> simp [ev_signedBy]
  rw [ev_each b inner]
  refine ⟨rfl, fun ⟨h₁, h₂⟩ => ⟨fun i m hm => ?_, fun l i σ hσ => ?_⟩⟩
  · have := h₁ i
    rw [Option.mem_def.1 hm] at this
    simp only [Option.elim_some, ev_signedBy] at this
    obtain ⟨σ, -, h⟩ := this; exact ⟨σ, h⟩
  · have := h₂ l i
    dsimp only at this
    rw [Option.mem_def.1 hσ] at this
    simpa [ev_signedBy] using this
/-- The meaning of a list that passes. -/
theorem hash_list (F : Fine z z' enc enc₀) (h : Good g r) {b'} (B : Books g z enc enc₀ r.1 b b' b₀) {job j₀ M a ob j v ek n}
    (hj : r.1.job job = some j₀) (V : Vetted z enc b job M a ob) (hM : M j = some (v, ek)) (hn : r.1.get v = some (.nonce n j job ek))
    (hC : j ∉ p.C) (o : Finset (Party p × Party p)) (ho : ∀ y ∈ o, (ob y.1 y.2).isSome) (nb : ¬ (r.next g (.hash (.list job M o))).2.bad) :
    ∃ M₀, (r.next g (.hash (.list job M o))).1.batch (g.2 (.hash (.list job M o))) = some (j₀, M₀) ∧
      (∀ i, (M₀ i).isSome = (M i).isSome) ∧ M₀ j = some n ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∀ k ∈ M₀ i, (i, enc₀ (.hello k j₀ m.2)) ∈ b₀.signed := by
  obtain ⟨k, hk⟩ := logged h (.list job M o)
  obtain ⟨γ, e⟩ := means_now (next_good F.keeps h _ nb) hk
  have G := next_grows (g := g) F.keeps r (.hash (.list job M o))
  generalize (r.next g (.hash (.list job M o))).1 = c at e G
  have hello : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ n, c.get m.1 = some (.nonce n i job m.2) ∧ (i, enc₀ (.hello n j₀ m.2)) ∈ b₀.signed := by
    intro i hi m hm
    obtain ⟨σ, hσ⟩ := V.1 i m hm
    obtain ⟨n, j', e₁, e₂, e₃⟩ := B.honest F.inj hi hσ
    rw [hj] at e₂; cases e₂
    exact ⟨n, G.get _ _ e₁, e₃⟩
  let named (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some (c.sized k).seen.length else
    (c.get m.1).bind fun | .nonce n i' job' ek => if i' = i ∧ job' = job ∧ ek = m.2 then some n else none | _ => none
  have hnamed : ∀ i ∉ p.C, ∀ m n, c.get m.1 = some (.nonce n i job m.2) → named i m = some n := fun i hi m n e => by
    simp [named, hi, e]
  have hall : ∀ i, ∀ m ∈ M i, (named i m).isSome := fun i m hm => by
    by_cases hi : i ∈ p.C
    · simp [named, hi]
    · obtain ⟨n, e, -⟩ := hello i hi m hm; rw [hnamed i hi m n e]; rfl
  have hc : o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome := by
    rcases o.eq_empty_or_nonempty with e | ⟨y, hy⟩
    · exact .inl e
    · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (ho y hy)
      obtain ⟨h₁, h₂, h₃⟩ := V.2 _ _ σ hσ
      by_cases hl : y.1 ∈ p.C
      · exact .inr ⟨_, hl, h₂⟩
      · exact .inr ⟨_, (B.honest F.inj hl h₁).1, h₃⟩
  have hm : (c.sized k).members job M o = some fun i => (M i).bind (named i) := if_pos ⟨hc, hall⟩
  have hj' : (c.sized k).job job = some j₀ := G.job hj
  refine ⟨fun i => (M i).bind (named i), ?_, fun i => ?_, ?_, fun i hi m hm' n hn' => ?_⟩
  · rw [Core.batch, e]; simp [Core.meaning, hm, hj']
  · dsimp only
    cases hi : M i with
    | none => rfl
    | some m => exact hall i m hi
  · dsimp only; rw [hM]; exact hnamed j hC _ n (G.get _ _ hn)
  · obtain ⟨n', e₁, e₂⟩ := hello i hi m hm'
    dsimp only at hn'
    rw [Option.mem_def, Option.mem_def.1 hm', Option.bind_some, hnamed i hi m n' e₁] at hn'
    cases hn'; exact e₂
/-- Books that differ from given ones in their links alone, and have equal links. -/
def Linked (b : Book p.N π) (b₀ : Book p.N π.bare) (r : Rec p π) (u : Book p.N π × Rec p π) (u₀ : Book p.N π.bare) : Prop :=
  u.1.enrolled = b.enrolled ∧ u.1.signed = b.signed ∧ u.2 = r ∧ u₀.enrolled = b₀.enrolled ∧ u₀.signed = b₀.signed ∧ u₀.links = u.1.links
theorem each_coupled {n : ℕ} {f : Fin n → Code p π α} {f₀ : Fin n → Links.Code p π.bare α} {P : Fin n → α → Prop}
    {I : Book p.N π × Rec p π → Book p.N π.bare → Prop}
    (h : ∀ i u u₀, I u u₀ → Coupled (fun x y => x.1 = y.1 ∧ P i x.1 ∧ I x.2 y.2) 1 0 (law1 g z (f i) u) (lawR g z (f₀ i) u₀))
    {u u₀} (hI : I u u₀) :
    Coupled (fun x y => x.1 = y.1 ∧ (∀ i, P i (x.1 i)) ∧ I x.2 y.2) 1 0 (law1 g z (each n f) u) (lawR g z (each n f₀) u₀) := by
  induction n generalizing u u₀ with
  | zero => exact Coupled.pure ⟨rfl, fun i => i.elim0, hI⟩
  | succ n ih =>
    rw [each_succ, each_succ, law1, lawR, lawWith_seq, lawWith_seq]
    refine ((h 0 u u₀ hI).bind (k₂ := 1) (ε₂ := 0) fun x y ⟨e, hp, hi⟩ => ?_).mono (fun _ _ k => k) (by simp) (by simp)
    rw [lawWith_seq, lawWith_seq]
    refine ((ih (P := fun i => P i.succ) (fun i => h i.succ) hi).bind (k₂ := 1) (ε₂ := 0) fun x' y' ⟨e', hp', hi'⟩ => ?_).mono
      (fun _ _ k => k) (by simp) (by simp)
    exact Coupled.pure ⟨by rw [e, e'], fun i => Fin.cases hp hp' i, hi'⟩
theorem encaps_coupled (ek : π.kem.EK) {P : Option (π.kem.CT × Key) → Prop} (hP : ∀ e, P (some e)) {u u₀}
    {I : Book p.N π × Rec p π → Book p.N π.bare → Prop} (hI : I u u₀) :
    Coupled (fun x y => x.1 = y.1 ∧ P x.1 ∧ I x.2 y.2) 1 0 (law1 g z (some <$> closed (π.kem.encaps ek)) u)
      (lawR g z (some <$> closed (π.bare.kem.encaps ek)) u₀) := by
  rw [law1, lawR, lawWith_map, lawWith_map, closed_law, closed_law, PMF.map_comp, PMF.map_comp]
  exact ((Coupled.refl _).mono (fun a a' (e : a = a') => e ▸ ⟨rfl, hP a, hI⟩) le_rfl le_rfl).map
theorem link_coupled (hb : ∀ i, b₀.enrolled i = (b.enrolled i).map fun k => ((), k.2)) {j} (hj : j ∉ p.C) (l) {u u₀} (hI : Linked b b₀ r u u₀) :
    Coupled (fun x y => x.1 = y.1 ∧ (l ∉ p.C → x.1 = some ((z.link j l).1, (uniformKey p.C True z l (z.link j l).1).getD (z.link j l).2)) ∧
      Linked b b₀ r x.2 y.2) 1 0 (law1 g z (use (.link j l)) u) (lawR g z (Links.use (.link j l)) u₀) := by
  obtain ⟨a, r'⟩ := u
  rw [show law1 g z (use (.link j l)) (a, r') = _ from lawWith_call _ _ _,
    show lawR g z (Links.use (.link j l)) u₀ = _ from lawWith_call _ _ _]
  simp only [host1, fixedly, svc, service, serveWith, hj, if_false]
  by_cases hl : l ∈ p.C
  · simp only [hl, not_true, if_false]
    have e : u₀.enrolled l = (a.enrolled l).map fun k => ((), k.2) := by rw [hI.2.2.2.1, hb, ← hI.1]
    rw [e, hI.2.2.2.2.2]
    cases a.enrolled l with
    | none => exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, False.elim, hI⟩
    | some k =>
      simp only [Option.map_some, Option.elim]
      generalize hq : a.links.find? _ = o
      erw [hq]
      cases o with
      | some y => exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, False.elim, hI⟩
      | none =>
        simp only [fixed_map', fixed_closed, PMF.map_comp]
        exact ((Coupled.refl _).mono (fun c c' (e : c = c') => e ▸ ⟨rfl, False.elim, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
          rfl⟩) le_rfl le_rfl).map
  · simp only [hl, not_false_eq_true, if_true]
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, fun _ => rfl, hI⟩
theorem seeded_eq {M : Hellos p π} {M₀ : Members p} (h : ∀ i, (M₀ i).isSome = (M i).isSome) (j) : seeded M₀ j = seeded (listed M) j := by
  simp [seeded, listed, h]
end Gyre.Links.Hashed
