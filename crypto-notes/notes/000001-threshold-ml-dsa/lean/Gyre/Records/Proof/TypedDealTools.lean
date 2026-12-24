import Gyre.Records.Proof.TypedAlgebra
import Gyre.Records.Proof.TypedSeats
import Gyre.Records.Proof.TypedLink
import Gyre.Records.Proof.TypedTools
/-! # Tools for the move deal: the check of a list, the meaning of a list, and the deal below -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem calm_vetted {o} (c task M a ob) : Calm o (vetted (p := p) (π := π) enc c task M a ob) :=
  Calm.bind (.each fun _ => .elim (.pure _) fun _ => calm_signedBy ..) fun _ =>
    Calm.bind (.each fun _ => .each fun _ => .elim (.pure _) fun _ => .map _ (calm_signedBy ..)) fun _ => trivial
/-- What the check of a list says, with the inputs that it hashed. -/
def Vetted (g : Tables p π) (z : Seeds p.N π) (enc : Use × Digest → Bytes) (b : Book p.N π) (r : Rec p π) (c : Record p π) (task : Digest)
    (M : Hellos p π) (ob : Party p → Sigs p π) : Prop :=
  (∀ i, ∀ m ∈ M i, Logged r (.hello task (num c.com i) m.1 m.2) (g.2 (.hash (.hello task (num c.com i) m.1 m.2))) ∧
    ∃ σ, holds z b c i (enc (.hello, g.2 (.hash (.hello task (num c.com i) m.1 m.2)))) σ) ∧
  ∀ l i, ∀ σ ∈ ob l i, Logged r (.objection (c.keys l) (c.vk i)) (g.2 (.hash (.objection (c.keys l) (c.vk i)))) ∧
    holds z b c l (enc (.objection, g.2 (.hash (.objection (c.keys l) (c.vk i))))) σ ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome
theorem Vetted.mono {c task M ob} (V : Vetted g z enc b r c task M ob) (L : Later r r') : Vetted g z enc b r' c task M ob :=
  ⟨fun i m hm => ⟨(V.1 i m hm).1.mono L, (V.1 i m hm).2⟩, fun l i σ hσ => ⟨(V.2 l i σ hσ).1.mono L, (V.2 l i σ hσ).2⟩⟩
theorem ev_vetted (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) (c task M a ob)
    (ok : (ev mat Γ H E g z b (vetted enc c task M a ob) r).1) (nb : ¬ (ev mat Γ H E g z b (vetted enc c task M a ob) r).2.2.bad) :
    Vetted g z enc b (ev mat Γ H E g z b (vetted enc c task M a ob) r).2 c task M ob := by
  unfold vetted at ok nb ⊢
  simp only [ev_bind, ev_pure] at ok nb ⊢
  obtain ⟨L₂, -⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (each p.N fun l => each p.N fun i =>
    (ob l i).elim (pure True) fun σ => (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome) <$> signedBy enc c l .objection
      (.objection (c.keys l) (c.vk i)) (some σ)) (r := (ev mat Γ H E g z b (each p.N fun i => (M i).elim (pure True) fun m =>
        signedBy enc c i .hello (.hello task (num c.com i) m.1 m.2) (a i)) r).2)
  have nb₁ := fun q => nb (L₂.bad q)
  have P₁ := ev_each_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
    (f := fun i => (M i).elim (pure True) fun m => signedBy enc c i .hello (.hello task (num c.com i) m.1 m.2) (a i)) (I := fun _ => True)
    (P := fun i v r => v → ∀ m ∈ M i, Logged r (.hello task (num c.com i) m.1 m.2) (g.2 (.hash (.hello task (num c.com i) m.1 m.2))) ∧
      ∃ σ, holds z b c i (enc (.hello, g.2 (.hash (.hello task (num c.com i) m.1 m.2)))) σ)
    (fun _ _ _ _ => trivial) (fun i v r r' q L hv m hm => ⟨(q hv m hm).1.mono L, (q hv m hm).2⟩)
    (fun i r hr _ nb hv m hm => by
      rw [Option.mem_def.1 hm] at nb hv ⊢
      simp only [Option.elim_some, ev_signedBy] at nb hv ⊢
      obtain ⟨σ, -, q⟩ := hv
      exact ⟨hash_logged F hr _ nb, σ, q⟩) h trivial nb₁
  have G₁ := (ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (each p.N fun i => (M i).elim (pure True)
    fun m => signedBy enc c i .hello (.hello task (num c.com i) m.1 m.2) (a i)) (r := r)).2 h nb₁
  refine ⟨fun i m hm => ?_, fun l i σ hσ => ?_⟩
  · obtain ⟨q₁, q₂⟩ := P₁ i (ok.1 i) m hm; exact ⟨q₁.mono L₂, q₂⟩
  · have P₂ := ev_each_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
      (f := fun l => each p.N fun i => (ob l i).elim (pure True) fun σ => (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome) <$>
        signedBy enc c l .objection (.objection (c.keys l) (c.vk i)) (some σ)) (I := fun _ => True)
      (P := fun l v r => ∀ i, v i → ∀ σ ∈ ob l i, Logged r (.objection (c.keys l) (c.vk i)) (g.2 (.hash (.objection (c.keys l) (c.vk i)))) ∧
        holds z b c l (enc (.objection, g.2 (.hash (.objection (c.keys l) (c.vk i))))) σ ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome)
      (fun _ _ _ _ => trivial) (fun l v r r' q L i hv σ hσ => ⟨(q i hv σ hσ).1.mono L, (q i hv σ hσ).2⟩)
      (fun l r hr _ nb i hv σ hσ => by
        have P₃ := ev_each_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
          (f := fun i => (ob l i).elim (pure True) fun σ => (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome) <$>
            signedBy enc c l .objection (.objection (c.keys l) (c.vk i)) (some σ)) (I := fun _ => True)
          (P := fun i v r => v → ∀ σ ∈ ob l i, Logged r (.objection (c.keys l) (c.vk i)) (g.2 (.hash (.objection (c.keys l) (c.vk i)))) ∧
            holds z b c l (enc (.objection, g.2 (.hash (.objection (c.keys l) (c.vk i))))) σ ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome)
          (fun _ _ _ _ => trivial) (fun i v r r' q L hv σ hσ => ⟨(q hv σ hσ).1.mono L, (q hv σ hσ).2⟩)
          (fun i r hr _ nb hv σ hσ => by
            rw [Option.mem_def.1 hσ] at nb hv ⊢
            simp only [Option.elim_some, ev_map, ev_signedBy] at nb hv ⊢
            obtain ⟨⟨σ', e, q⟩, q'⟩ := hv
            cases e
            exact ⟨hash_logged F hr _ nb, q, q'⟩) hr trivial nb
        exact P₃ i hv σ hσ) G₁ trivial nb
    exact P₂ l i (ok.2 l i) σ hσ
/-- An honest party objects to corrupt dealers alone. -/
theorem objected_corrupt (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {c : Record p π} {l i ek σ} (hl : l ∉ p.C)
    (S : Seated z.public c) (hi : i ∈ c.com.members) (W : Wf z.public mat Γ H E r'.1 r'.2) (L : Later r r')
    (lg : Logged r' (.objection ek (c.vk i)) (g.2 (.hash (.objection ek (c.vk i)))))
    (v : holds z b c l (enc (.objection, g.2 (.hash (.objection ek (c.vk i))))) σ) : i ∈ p.C := by
  obtain ⟨ek', vk, l', hj⟩ := h.books.honest F.inj hl v
  have e := (l'.mono L).eq W lg
  simp only [Node.objection.injEq] at e
  exact (S.corrupt hi).2 (e.2 ▸ hj)
/-- The pairs of listed objections. -/
def objs (ob : Party p → Sigs p π) : Finset (Party p × Party p) := {y | (ob y.1 y.2).isSome}
/-- The meaning of a list that passes its check. -/
theorem hash_list (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f}
    (T : Twins g z s.seeds s.approved r n x y f) {M : Hellos p π} {ob} (V : Vetted g z enc b r x.duty.who x.duty.task M ob)
    (hM : M x.party = some (x.nonce, x.spare.1)) (hin : ∀ i, (M i).isSome → i ∈ x.duty.who.com.members)
    (nb : ¬ (r.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com (objs ob))))).2.bad) :
    ∃ M₀, (r.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com (objs ob))))).1.listing (g.2 (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com (objs ob))))) =
        some ((y.job, M₀), (objs ob)) ∧
      (∀ i, (M₀ i).isSome = (M i).isSome) ∧ M₀ x.party = some n ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∀ k ∈ M₀ i, (i, enc₀ (.hello k y.job m.2)) ∈ b₀.signed := by
  set o : Finset (Party p × Party p) := objs ob with ho
  have L := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com o)))
  have good := next_good F.keeps h.good (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com o))) nb
  obtain ⟨k, γ, e⟩ := (hash_logged F h.good _ nb).get good
  generalize r.next z.public mat Γ H E g (.hash (.list x.duty.task (hellos x.duty.who.com M) (pairs x.duty.who.com o))) = r₁ at L good e nb
  have hello : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ n', r₁.1.get m.1 = some (.nonce n' i x.duty.task m.2) ∧ (i, enc₀ (.hello n' y.job m.2)) ∈ b₀.signed := by
    intro i hi m hm
    obtain ⟨lg, σ, hσ⟩ := V.1 i m hm
    obtain ⟨task', k', v, ek, n', j₀, l', e₁, e₂, e₃⟩ := h.books.honest F.inj hi hσ
    have q := l'.eq h.good.wf lg
    simp only [Node.hello.injEq] at q
    obtain ⟨rfl, -, rfl, rfl⟩ := q
    rw [T.duty.task] at e₂; cases e₂
    exact ⟨n', L.grows.get _ _ e₁, e₃⟩
  let named (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some (r₁.1.sized k).seen.length else
    (r₁.1.get m.1).bind fun | .nonce n i' task' ek => if i' = i ∧ task' = x.duty.task ∧ ek = m.2 then some n else none | _ => none
  have hnamed : ∀ i ∉ p.C, ∀ m n', r₁.1.get m.1 = some (.nonce n' i x.duty.task m.2) → named i m = some n' := fun i hi m n' e => by
    simp [named, hi, e]
  have hall : ∀ i, ∀ m ∈ M i, (named i m).isSome := fun i m hm => by
    by_cases hi : i ∈ p.C
    · simp [named, hi]
    · obtain ⟨n', e, -⟩ := hello i hi m hm; rw [hnamed i hi m n' e]; rfl
  have hco : o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome := by
    rcases o.eq_empty_or_nonempty with e | ⟨y', hy⟩
    · exact .inl e
    · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (by simpa [o, objs] using hy)
      obtain ⟨lg, v, -, h₂, h₃⟩ := V.2 _ _ σ hσ
      by_cases hl : y'.1 ∈ p.C
      · exact .inr ⟨_, hl, h₂⟩
      · exact .inr ⟨_, objected_corrupt F h hl T.seated (hin _ h₃) h.good.wf (.refl _) lg v, h₃⟩
  have hm : (r₁.1.sized k).members x.duty.task M o = some fun i => (M i).bind (named i) :=
    if_pos ⟨⟨x.party, by rw [hM]; rfl⟩, hco, hall⟩
  have ht : (r₁.1.sized k).task x.duty.task = some y.job := L.grows.task T.duty.task
  refine ⟨fun i => (M i).bind (named i), ?_, fun i => ?_, ?_, fun i hi m hm' n' hn' => ?_⟩
  · show (r₁.1.get _).bind _ = _
    have hp := pairs_read T.member.2.1 (o := o) fun y' hy => by
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (by simpa [o, objs] using hy)
      exact ⟨hin _ (V.2 _ _ σ hσ).2.2.2.1, hin _ (V.2 _ _ σ hσ).2.2.2.2⟩
    have hh := hellos_read T.member.2.1 hin
    unfold readPairs at hp
    unfold readHellos at hh
    rw [e]
    simp only [Core.meaning, ht, Option.bind_eq_bind, Option.bind_some, T.com, hp, hh, hm, and_self, if_true, Option.pure_def]
  · show ((M i).bind (named i)).isSome = _
    cases hi : M i with
    | none => rfl
    | some m => simpa [hi] using hall i m hi
  · show (M x.party).bind (named x.party) = _
    simp only [hM, Option.bind_some]; exact hnamed _ T.honest _ n (L.grows.get _ _ T.nonce)
  · obtain ⟨n'', e₁, e₂⟩ := hello i hi m hm'
    change (M i).bind (named i) = some n' at hn'
    rw [Option.mem_def.1 hm', Option.bind_some, hnamed i hi m n'' e₁] at hn'
    cases hn'; exact e₂
end Gyre.Records.Typed
