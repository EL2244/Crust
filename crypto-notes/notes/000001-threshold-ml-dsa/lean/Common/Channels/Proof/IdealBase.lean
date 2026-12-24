import Common.Channels.Proof.Core
/-! # Exact couplings, programs that make few kinds of calls, and acts on the board -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal

section Generic
variable {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}
/-- A coupling with no factor and no error. -/
abbrev Cp (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 0 p p'
theorem Cp.bind {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Cp Rel p p') (c₂ : ∀ a b, Rel a b → Cp Rel₂ (f a) (f' b)) : Cp Rel₂ (p.bind f) (p'.bind f') := by
  simpa using Coupled.bind c c₂
theorem Cp.imp {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Cp Rel p p') (h : ∀ a b, Rel a b → Rel' a b) :
    Cp Rel' p p' := c.mono h le_rfl le_rfl
theorem Cp.same {Rel : α' → β' → Prop} (p : PMF α) {f : α → PMF α'} {f' : α → PMF β'} (c : ∀ a, Cp Rel (f a) (f' a)) :
    Cp Rel (p.bind f) (p.bind f') := Cp.bind (Coupled.refl p) fun a _ e => e ▸ c a
/-- What holds on the support of the first distribution joins the relation. -/
theorem Cp.left {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Cp Rel p p') {P : α → Prop} (h : ∀ a ∈ p.support, P a) :
    Cp (fun a b => Rel a b ∧ P a) p p' := fun F F' h1 hF => by
  refine le_trans (mean_mono p fun a ha => (if_pos (h a ha)).ge)
    (c (fun a => if P a then F a else 0) F' (fun a => ?_) fun a b r => ?_)
  · split_ifs; exacts [h1 a, zero_le]
  · split_ifs with e; exacts [hF a b ⟨r, e⟩, zero_le]
/-- A draw on the right that nothing reads. -/
theorem Cp.drop {Rel : α → β → Prop} {p : PMF α} (q : PMF β') {f : β' → PMF β} (c : ∀ b ∈ q.support, Cp Rel p (f b)) :
    Cp Rel p (q.bind f) := fun F F' h1 hF => by
  rw [one_mul, add_zero, mean_bind, ← mean_const q (mean p F)]
  exact mean_mono q fun b hb => by simpa using c b hb F F' h1 hF
/-- On every path the program makes calls that meet `G` alone. -/
def Only (G : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only G (k b)
  | .ask x k => G x ∧ ∀ r, Only G (k r)
namespace Only
variable {G : Q → Prop}
theorem all (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem pure (a : α) : Only G (pure a : Prog Q R α) := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only G p) (hf : ∀ a, Only G (f a)) : Only G (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem map {p : Prog Q R α} (f : α → β) (hp : Only G p) : Only G (f <$> p) := hp.bind fun _ => trivial
theorem sample (p : PMF α) : Only G (sample p : Prog Q R α) := fun _ => trivial
theorem serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hh : ∀ x s, Only G (h x s)) (p : Prog Q' R' α) (s : σ) :
    Only G (p.serve h s) := by
  induction p generalizing s with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b s
  | ask x _ ih => exact (hh x s).bind fun r => ih r.1 r.2
end Only
/-- Two hosts that agree on the calls of a program, under an invariant. -/
theorem Cp.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {G : Q → Prop} {I : σ → σ' → Prop}
    (hh : ∀ x s t, G x → I s t → Cp (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) {p : Prog Q R α}
    (hp : Only G p) {s : σ} {t : σ'} (i : I s t) :
    Cp (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, i⟩
  | draw p k ih => exact Cp.same p fun b => ih b (hp b) i
  | ask x k ih => exact (hh x s t hp.1 i).bind fun r r' e => e.1 ▸ ih r.1 (hp.2 r.1) e.2
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    show Leaves _ ((h x s).bind _)
    generalize h x s = q
    induction q with
    | ret r => exact ih r.1 (hp r.1) r.2
    | draw _ _ ih' => exact ih'
    | ask _ _ ih' => exact ih'
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind' {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} (hp : Leaves P' p) {f : α → Prog Q R β}
    (hf : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun r => ih r (hp r)
end Generic

variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
/-- The board as a host of looks. -/
def lookH (x : Look ρ) (b : Board ρ) : PMF (x.Ans × Board ρ) := .pure (b.look bad x)
theorem law_onBoard {β γ : Type} (p : Looks ρ β) (b : Board ρ) (f : β × Board ρ → γ) :
    Draws.law (f <$> onBoard bad p b) = (lawWith (lookH bad) p b).map f := by
  induction p generalizing b with
  | ret a =>
    show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map, PMF.pure_map]
  | draw p k ih =>
    have e : Draws.law (f <$> onBoard bad (.draw p k) b) = p.bind fun a => Draws.law (f <$> onBoard bad (k a) b) := by
      show PMF.map _ (p.bind _) = _
      rw [PMF.map_bind]; rfl
    rw [e, lawWith, PMF.map_bind]; exact congrArg _ (funext fun a => ih a b)
  | ask x k ih =>
    rw [lawWith, lookH, PMF.pure_bind]; exact ih _ _
theorem law_pure {β : Type} (a : β) : Draws.law (pure a) = .pure a := by simp [Draws.law, PMF.pure_map]

/-! ## What the simulator's code calls and returns -/
theorem only_lookup {Q X Y : Type} {R : Q → Type} {G : Q → Prop} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) :
    Only G (lookup T x : Prog Q R _) := by
  unfold lookup; split
  exacts [trivial, (Only.sample _).map _]
theorem only_run {β : Type} {G : Look ρ → Prop} (s : Sim Γ) (c : Option τ.Id) (p : Γ.Code β) : Only G (s.run bad c p) := by
  refine Only.map _ (Only.serve (fun x z => ?_) _ _)
  cases x with
  | stream j x =>
    cases c with
    | none => exact trivial
    | some i =>
      simp only [serve]
      split_ifs
      exacts [trivial, trivial, (only_lookup _ _).map _]
  | G => exact (only_lookup _ _).map _
  | key => exact trivial
theorem leaves_run {β : Type} {P : β → Prop} (s : Sim Γ) (c : Option τ.Id) {p : Γ.Code β} (hp : Leaves P p) :
    Leaves (fun r => P r.1 ∧ r.2.loc = s.loc) (s.run bad c p) :=
  leaves_bind' (leaves_serve hp _ _) fun _ h => ⟨h, rfl⟩
theorem leaves_true {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
/-- A test changes the marks of failed checks alone, and a list of commitments passes only after the party's own. -/
theorem leaves_hear (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : Leaves (fun r => r.2.own = l.own ∧ r.2.got = l.got ∧
    r.2.used = l.used ∧ (r.1 → ∀ a ∈ e.releases, (l.own a).isSome ∧ l.got a = none)) (hear i l e) := by
  cases e with
  | none => exact ⟨rfl, rfl, rfl, False.elim⟩
  | commitments a L tags =>
    simp only [hear]
    split
    · split_ifs with h
      · exact ⟨rfl, rfl, rfl, False.elim⟩
      · refine leaves_bind _ fun ok => ⟨rfl, rfl, rfl, fun _ b hb => ?_⟩
        obtain rfl : a = b := Option.some.inj hb
        exact ⟨by simp [*], by simpa using (not_or.1 h).2⟩
    · exact ⟨rfl, rfl, rfl, False.elim⟩
  | passed a tags past =>
    simp only [hear]
    split_ifs
    exacts [⟨rfl, rfl, rfl, False.elim⟩, leaves_bind _ fun ok => ⟨rfl, rfl, rfl, fun _ _ hb => nomatch hb⟩]
  | openings a r tags =>
    simp only [hear]
    split
    · split_ifs
      · exact ⟨rfl, rfl, rfl, False.elim⟩
      · exact leaves_bind _ fun ok => leaves_bind _ fun xs => ⟨rfl, rfl, rfl, fun _ _ hb => nomatch hb⟩
    · exact ⟨rfl, rfl, rfl, False.elim⟩
end Common.Channels
