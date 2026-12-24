import Gyre.Keyed.Proof.TypedTail
/-! # The moves sums, coin, message and pass -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem mirrors_sums (F : Fine Γ z z' enc enc₀) (n o) : Mirrors mat Γ H E g z z' enc enc₀ (.sums n o) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.sums n o) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  generalize place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case sum v k =>
    dsimp only at hd ⊢
    split_ifs at hd ⊢
    · rw [Functor.map_map, law1_go]; exact goes F h A _ (.inl rfl) (by simp) (by rw [hd]; rfl)
    · exact stays F h A _ (by rw [hd]; rfl)
  all_goals exact stays F h A _ (by rw [hd]; rfl)
theorem mirrors_coin (F : Fine Γ z z' enc enc₀) (n) : Mirrors mat Γ H E g z z' enc enc₀ (.coin n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.coin n) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  generalize place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case coin k =>
    dsimp only at hd ⊢
    rw [law1_step (o := false) calm_ask, ev_quiet, val_coin A.script, Functor.map_map, law1_go]
    exact goes F h A _ (.inl rfl) (by simp) (by rw [hd]; exact lawR_calm (o := false) (.map _ (calm_askR _)) _)
  all_goals exact stays F h A _ (by rw [hd]; rfl)
theorem calm_allowed {o} (a k m) (σ : Option (Sigs p π)) : Calm o (allowed enc a k m σ) := by
  cases σ; exacts [.map _ (calm_hash _), (calm_hash _).bind fun _ => .map _ (.each fun _ => calm_checked ..)]
/-- A message that passes was approved by the caller or by enough parties. -/
theorem allowed_backed (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (T : Twins g s.approved r n x y f)
    {m σ r' name} (e : ev mat Γ H E g z b (allowed enc x.approved (name, x.key.2.2) m σ) r = (True, r')) (nb : ¬ r'.2.bad) :
    Backed s.approved x m := by
  intro hx
  obtain ⟨a, w, B, hj⟩ : ∃ a w B, y.job = .sign a w B := by
    have := T.job.1
    rcases hj : x.job with _ | _ <;> rw [hj] at this
    exacts [absurd hj hx, this.elim fun a q => ⟨a, _, _, q.2⟩]
  cases σ with
  | none =>
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    obtain ⟨m', l, q⟩ := T.approved _ (of_eq_true e₁)
    cases (l.mono (next_later F.keeps F.ok r _)).eq (next_good F.keeps F.ok h.good _ nb).wf (hash_logged F h.good _ nb)
    exact .inl q
  | some σ =>
    simp only [allowed, ev_bind, ev_hash, ev_map, ev_each b fun i => ev_checked i _ _ (σ i)] at e
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    have L := next_later (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps F.ok r (.hash (.approval (name, x.key.2.2) m))
    refine .inr ((of_eq_true e₁).trans ((card_le_card fun i hi => ?_).trans (card_union_le _ _)))
    by_cases hc : i ∈ p.C
    · exact mem_union_left _ hc
    · obtain ⟨_, -, v⟩ := (mem_filter.1 hi).2
      obtain ⟨k, m', rho, u, ⟨_, l⟩, q₁, q₂⟩ := h.books.honest F.inj hc v
      cases (l.mono L).eq (next_good F.keeps F.ok h.good _ nb).wf (hash_logged F h.good _ nb)
      obtain ⟨k₁, k₂, k₃⟩ := T.key _ _ _ hj
      rw [k₃] at q₁; cases q₁
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, k₁ ▸ k₂ ▸ q₂⟩)
theorem mirrors_message (F : Fine Γ z z' enc enc₀) (n m σ) : Mirrors mat Γ H E g z z' enc enc₀ (.message n m σ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.message n m) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  refine public_bind F h (calm_allowed ..) fun ok r' d' e nb L h' hf => ?_
  have A' := A.mono L hf
  generalize hpl : place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  by_cases q : ok
  swap
  · simp only [q, if_false]
    split <;> exact alike_pure fun _ => ⟨rfl, h'⟩
  simp only [q, if_true]
  cases c
  case ask k =>
    dsimp only at hd ⊢
    rw [Functor.map_map, law1_go]
    refine goes F h' A' _ (by cases σ; exacts [.inr rfl, .inl rfl]) (fun m' e' => ?_) (by rw [hd]; rfl)
    cases e'
    exact allowed_backed F h A.twins (eq_true q ▸ e) nb
  all_goals exact stays F h' A' _ (by rw [hd]; rfl)
theorem mirrors_pass (F : Fine Γ z z' enc enc₀) (n τ) : Mirrors mat Γ H E g z z' enc enc₀ (.pass n τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun c₀ x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, job, task, key, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fjob, ftask, fkey, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ key = fkey ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.2.2.symm, A.twins.face.2.2.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Keyed.Move.proc mv = n) h₁ h₂ h₃ h₄ =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h₁ h₂ h₃ h₄
  have hp := A.place
  simp only [step, running, Move.proc]
  refine public_bind F h (calm_vouching ..) fun w r' d' e nb L h' hf => ?_
  have A' := A.mono L hf
  have hw := ev_vouching (b := b) F h.good A.joined.batch A.script A.shape (by rw [e]; exact nb)
  rw [e] at hw
  replace hd := hd (.pass n (passed z enc b (fun _ => w) τ)) rfl (by simp) (by simp) (by simp) (by simp)
  simp only [Keyed.step, hp, Keyed.Move.proc] at hd
  rw [law2_bind, law2_own F (calm_proofs ..) h'.books h'.core, ev_proofs, PMF.pure_bind, h'.same]
  generalize place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case echo k =>
    dsimp only at hd ⊢
    rw [law1_step (o := false) (calm_valid ..), ev_valid F h'.books A'.twins A'.joined fun _ => hw]
    have hR := congrArg (lawR g z · b₀) hd
    have hs : w ∈ said ↔ Claim.vouch W ∈ said' := said_iff h'.good.wf A'.joined hw
    simp only [lawR_calm (o := false) (Calm.map _ (calm_validR ..)), evR_map, ← hs] at hR
    dsimp only
    split_ifs at hR ⊢
    · rw [Functor.map_map, law1_go]; exact goes F h' A' _ (.inl rfl) (by simp) hR
    · exact stays F h' A' _ hR
  all_goals exact stays F h' A' _ (by rw [hd]; rfl)
end Gyre.Keyed.Typed
