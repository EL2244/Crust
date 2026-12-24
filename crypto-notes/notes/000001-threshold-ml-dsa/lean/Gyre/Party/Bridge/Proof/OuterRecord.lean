import Gyre.Party.Bridge.Proof.Outer
/-! # The move record -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code)
variable {p : Setup} {κ : Fixed} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {gt : (x : In p (prims κ)) → x.Out}
  {z : Seeds p.N (prims κ)} {b : TBook p κ}

theorem bind_one {R₁ : α → β → Prop} {α' β' : Type} {R₂ : α' → β' → Prop} {a b} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Coupled R₁ 1 0 a b) (h : ∀ x y, R₁ x y → Coupled R₂ 1 0 (f x) (f' y)) : Coupled R₂ 1 0 (a.bind f) (b.bind f') := by
  simpa using c.bind h
theorem bitsOf_bij : Function.Bijective bitsOf :=
  ⟨fun a b e => List.ofFn_injective (by rw [← bytesOf_bitsOf, e, bytesOf_bitsOf]), fun k => ⟨_, keyOf_bytesOf k⟩⟩
theorem fixed_closed_each {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {n : ℕ} (l : PMF α) (f : α → β) :
    fixed g (Gyre.Keyed.closed (each n fun _ => (f <$> sample l : Prog Empty Gyre.Keyed.Nil β)) : Prog Q R _) = (each n fun _ => l).map (f ∘ ·) := by
  induction n with
  | zero => exact (congrArg PMF.pure (funext fun i => i.elim0)).trans (PMF.pure_map (f ∘ ·) Fin.elim0).symm
  | succ n ih =>
    simp only [each_succ, Gyre.Keyed.closed, via_bind, via_map, via_sample, fixed_bind'', fixed_map_sample, via_pure] at ih ⊢
    rw [ih, PMF.bind_map]
    show _ = PMF.map _ (l.bind fun a => (each n fun _ => l).bind fun v => .pure _)
    simp only [PMF.map_bind, PMF.bind_map, PMF.pure_map]
    exact congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl))))
/-- An enrolment draws the coins of its links. -/
theorem real_enrol (l vk ek) : realSvc z (.enrol l vk ek) b = if l ∈ p.C ∧ b.enrolled l = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek then
    (unif (Fin p.N → Seed32)).map fun c => ((), { b with
      enrolled := Function.update b.enrolled l (some (vk, ek))
      links := Function.update b.links l (some fun i => (prims κ).wrap ek (bitsOf (c i))) }) else .pure ((), b) := by
  simp only [realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith]
  split
  swap; · rfl
  rw [map_eq_pure_bind, fixed_bind'', funext fun _ : Fin p.N => (prims κ).encaps_eq ek, fixed_closed_each, ← unif_pi,
    ← unif_map_equiv (Equiv.piCongrRight fun _ : Fin p.N => Equiv.ofBijective _ bitsOf_bij), PMF.map_comp, PMF.bind_map]
  rfl
def Enrolled (z : Seeds p.N (prims κ)) {n : ℕ} (ι : Fin n → Party p) (vk : Party p → (prims κ).sig.PK) (ek : Party p → (prims κ).kem.EK) (b : TBook p κ)
    (f : Fin n → Option (Fin p.N → Seed32)) (r : (Fin n → Unit) × TBook p κ) : Prop :=
  (∀ l, (∀ k, ι k ≠ l) → r.2.enrolled l = b.enrolled l ∧ r.2.links l = b.links l) ∧ ∀ k, (ι k ∉ p.C → f k = none) ∧
    (ι k ∈ p.C → ∃ c ∈ f k, (∀ j ∉ p.C, (z.kem j).1 ≠ ek (ι k)) → r.2.enrolled (ι k) = some (vk (ι k), ek (ι k)) ∧
      r.2.links (ι k) = some fun i => (prims κ).wrap (ek (ι k)) (bitsOf (c i)))
theorem enrol_all {n : ℕ} (ι : Fin n → Party p) (inj : Function.Injective ι) (vk : Party p → (prims κ).sig.PK) (ek : Party p → (prims κ).kem.EK) (b : TBook p κ) (hb : ∀ k, b.enrolled (ι k) = none) :
    Coupled (Enrolled z ι vk ek b) 1 0
      (fixed (fun _ => ()) (each n fun k => if ι k ∈ p.C then some <$> sample (unif (Fin p.N → Seed32)) else pure none : Prog Empty (fun _ => Unit) _))
      (rc gt (realSvc z) (each n fun k => Gyre.Keyed.Typed.use (.enrol (ι k) (vk (ι k)) (ek (ι k)))) b) := by
  induction n generalizing b with
  | zero => exact Coupled.pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun k => k.elim0⟩
  | succ n ih =>
    have one : Coupled (fun f (r : Unit × TBook p κ) => (∀ l, ι 0 ≠ l → r.2.enrolled l = b.enrolled l ∧ r.2.links l = b.links l) ∧ (ι 0 ∉ p.C → f = none) ∧
        (ι 0 ∈ p.C → ∃ c ∈ f, (∀ j ∉ p.C, (z.kem j).1 ≠ ek (ι 0)) → r.2.enrolled (ι 0) = some (vk (ι 0), ek (ι 0)) ∧
          r.2.links (ι 0) = some fun i => (prims κ).wrap (ek (ι 0)) (bitsOf (c i)))) 1 0
        (fixed (fun _ => ()) (if ι 0 ∈ p.C then some <$> sample (unif (Fin p.N → Seed32)) else pure none : Prog Empty (fun _ => Unit) _))
        (realSvc z (.enrol (ι 0) (vk (ι 0)) (ek (ι 0))) b) := by
      rw [real_enrol]
      by_cases c : ι 0 ∈ p.C
      · rw [if_pos c, fixed_map_sample]
        split <;> rename_i d
        · exact Coupled.map ((Coupled.refl _).mono (fun a _ e => e ▸ ⟨fun l h => ⟨Function.update_of_ne h.symm .., Function.update_of_ne h.symm ..⟩,
            fun h => absurd c h, fun _ => ⟨a, rfl, fun _ => ⟨Function.update_self .., Function.update_self ..⟩⟩⟩) le_rfl le_rfl)
        · intro F F' _ hF
          rw [one_mul, add_zero, mean_pure, mean_map]
          exact mean_le _ fun a _ => hF _ _ ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => absurd c h, fun _ => ⟨a, rfl, fun h => absurd ⟨c, hb 0, h⟩ d⟩⟩
      · rw [if_neg c, if_neg fun d => c d.1]; exact Coupled.pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h => absurd h c⟩
    rw [← rc_use (gt := gt) (h := realSvc z)] at one
    simp only [each_succ, fixed_bind'', rc_bind]
    have ne (k : Fin n) : ι 0 ≠ ι k.succ := fun e => Fin.succ_ne_zero k (inj e).symm
    refine bind_one one fun f r ⟨h1, h2⟩ => bind_one (ih (fun k => ι k.succ) (fun _ _ e => Fin.succ_injective _ (inj e)) r.2
      fun k => (h1 _ (ne k)).1.trans (hb _)) fun v r' ⟨g1, g2⟩ => Coupled.pure ⟨fun l h => ?_, fun k => ?_⟩
    · exact ⟨(g1 l fun k => h _).1.trans (h1 l (h 0)).1, (g1 l fun k => h _).2.trans (h1 l (h 0)).2⟩
    · cases k using Fin.cases with
      | succ k => exact g2 k
      | zero =>
        refine ⟨h2.1, fun c => ?_⟩
        obtain ⟨a, ha, k⟩ := h2.2 c
        exact ⟨a, ha, fun h => ⟨(g1 _ fun k => (ne k).symm).1.trans (k h).1, (g1 _ fun k => (ne k).symm).2.trans (k h).2⟩⟩
theorem moves_record (c) : MoveMirrors (p := p) κ H E Ends (.record c) := moves_of fun gt gp ids z x d s b r m => by
  have same : (∀ i, Honest p i → i ∈ d.linked ∧ ∃ j ∈ Drawn.party p i, c.keys.getD (i - 1) [] = (show Bytes from (z.public j).1)) ↔
      ∀ i, Honest p i → i ∈ x.linked ∧ c.keys.getD (i - 1) [] = (identity p κ ids i []).vk := forall₂_congr fun i hi => by
    obtain ⟨j, -, e⟩ := honest_iff.1 hi
    obtain rfl := party_some.1 e
    rw [m.linked.1, (sk_eq r j _).2]; simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
  simp only [answerB, Drawn.answer, rt_get, same, m.record.1, ite_not]
  split <;> rename_i g
  swap
  · exact Coupled.pure (.inr ⟨rfl, m⟩)
  have hk (j) (hj : j ∉ p.C) : c.keys.getD j.val [] = (z.id j).1 := (g.2.2.2.2.2.2 (num j) ⟨j, hj, rfl⟩).2.trans (sk_eq r j _).2
  have e0 := m.empty g.1
  rw [(val_purpose c).step, (val_record c).step, rt_move]
  simp only [Gyre.Keyed.Typed.drive, m.record.2.1 g.1]
  split
  swap; · exact absurd hk ‹_›
  rw [rc_map, PMF.bind_map, fixed_bind'']
  refine bind_one (enrol_all (gt := gt) (z := z) id Function.injective_id (fun j => c.keys.getD j.val []) (fun j => c.linkKey (num j)) b
    fun _ => congrFun (m.book.1 g.1) _) fun f u ⟨_, h⟩ => Coupled.pure (.inr ⟨rfl, ?_⟩)
  exact { m with
    record := ⟨rfl, by simp⟩
    each := fun n _ _ y hy => by simp [e0] at hy
    empty := fun _ => e0
    seeds := fun j => ⟨(m.seeds j).1, fun l hl => by simp only [(h l).1 hl, Option.elim]; exact (m.seeds j).2 l hl⟩
    typed := fun _ e => by cases e; exact ⟨rfl, g.2.1, g.2.2.1, g.2.2.2.1, hk⟩
    book := ⟨fun e => (by cases e), fun _ e l hl ne => by
      cases e
      obtain ⟨a, ha, k⟩ := (h l).2 hl
      simp only [Option.mem_def.1 ha, Option.elim]; exact k ne⟩
    ground := fun e => absurd e0 e
    held := fun k hk => by obtain ⟨_, -, -, -, -, -, -, -, -, -, _, e, -⟩ := m.held k hk; rw [g.1] at e; cases e }
end Gyre.Party.Bridge
