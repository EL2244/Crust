import Gyre.Records.Proof.TypedTail
/-! # The moves sums, coin, message and pass -/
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

theorem mirrors_sums (F : Fine Γ z z' enc enc₀) (n o) : Mirrors mat Γ H E g z z' enc enc₀ (.sums n o) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Records.Move.proc mv = n) h =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.sums n o) rfl trivial
  simp only [Records.step, hp, Records.Move.proc] at hd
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
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Records.Move.proc mv = n) h =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.coin n) rfl trivial
  simp only [Records.step, hp, Records.Move.proc] at hd
  generalize place Γ H E _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case coin k =>
    dsimp only at hd ⊢
    rw [law1_step (o := false) calm_ask, ev_quiet, val_coin A.script, Functor.map_map, law1_go]
    exact goes F h A _ (.inl rfl) (by simp) (by rw [hd]; exact lawR_calm (o := false) (.map _ (calm_askR _)) _)
  all_goals exact stays F h A _ (by rw [hd]; rfl)
theorem calm_allowed {o} (c a k m) (σ : Option (Sigs p π)) : Calm o (allowed enc c a k m σ) := by
  cases σ; exacts [.map _ (calm_hash _), (calm_hash _).bind fun _ => .map _ (.each fun _ => calm_checked ..)]
/-- A message that passes was approved by the caller or by enough members. -/
theorem allowed_backed (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (T : Twins g z s.seeds s.approved r n x y f)
    {m σ r'} (e : ev mat Γ H E g z b (allowed enc x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) m σ) r = (True, r'))
    (nb : ¬ r'.2.bad) : Backed s.approved x m := by
  intro hx
  obtain ⟨a, hj⟩ : ∃ a, y.job.name = some a := by
    have := T.duty.job
    rcases hj : x.duty.job with _ | _ | _ <;> rw [hj] at this hx
    exacts [absurd hx (by simp), by obtain ⟨a, _, -, q⟩ := this; exact ⟨a, by rw [q]; rfl⟩, absurd hx (by simp)]
  cases σ with
  | none =>
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    obtain ⟨m', l, q⟩ := T.approved _ (of_eq_true e₁)
    cases (l.mono (next_later F.keeps r _)).eq (next_good F.keeps h.good _ nb).wf (hash_logged F h.good _ nb)
    exact .inl q
  | some σ =>
    simp only [allowed, ev_bind, ev_hash, ev_map, ev_each b fun i => ev_checked x.duty.who i _ _ (σ i)] at e
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    have L := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r (.hash (.approval (x.duty.committee, x.duty.key.2.2) m))
    refine .inr ((of_eq_true e₁).trans ((card_le_card fun i hi => ?_).trans (card_union_le _ _)))
    by_cases hc : i ∈ p.C
    · exact mem_union_left _ (mem_inter.2 ⟨hc, (mem_filter.1 hi).1⟩)
    · obtain ⟨_, -, v⟩ := (mem_filter.1 hi).2
      obtain ⟨c, k, m', rho, u, l, q₁, q₂⟩ := h.books.honest F.inj hc v
      cases (l.mono L).eq (next_good F.keeps h.good _ nb).wf (hash_logged F h.good _ nb)
      rw [(T.duty.key a hj).2.1] at q₁; cases q₁
      exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hi).1, q₂⟩)
theorem mirrors_message (F : Fine Γ z z' enc enc₀) (n m σ) : Mirrors mat Γ H E g z z' enc enc₀ (.message n m σ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Records.Move.proc mv = n) h =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h
  have hp := A.place
  simp only [step, running, Move.proc]
  replace hd := hd (.message n m) rfl trivial
  simp only [Records.step, hp, Records.Move.proc] at hd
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
  refine active F h trivial fun x y f B M₀ sp V W A => ?_
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' ∧
      V.V = fV ∧ approved = fa ∧ duty = fduty ∧ j = fj := ⟨A.live, A.seen.1, A.seen.2, A.twins.party.1.symm, A.same.2.2.symm,
    A.twins.face.2.2.2.2.2.symm, A.twins.face.2.1.symm, A.twins.face.1.symm⟩
  have hd := fun mv (e : Records.Move.proc mv = n) h =>
    drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := mv) (e ▸ A.hy) A.members.1 h
  have hp := A.place
  simp only [step, running, Move.proc]
  refine public_bind F h (calm_vouching ..) fun w r' d' e nb L h' hf => ?_
  have A' := A.mono L hf
  have hw := ev_vouching (b := b) F h.good A.joined.batch A.script A.shape (by rw [e]; exact nb)
  rw [e] at hw
  replace hd := hd (.pass n (passed z enc b duty.who (fun _ => w) τ)) rfl trivial
  have hc : job'.com = duty.who.com := A.twins.com
  simp only [Records.step, hp, Records.Move.proc, hc] at hd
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
end Gyre.Records.Typed
