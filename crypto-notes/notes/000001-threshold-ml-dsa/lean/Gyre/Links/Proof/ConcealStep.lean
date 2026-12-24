import Gyre.Links.Proof.ConcealWalk
/-! # Shifting hidden keys: the moves -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Function
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {T₀ : Tab₂ p π}
  {m m' : Mem p π} {P : Pocket p π → Prop} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def Shift.proc (δ : Shift p π) (x : Proc p π) : Proc p π := x.members.elim x fun M => δ.at (x.job, M.1) x
def Shift.state (δ : Shift p π) (s : State p π) : State p π := { s with procs := s.procs.map δ.proc }
theorem Shift.set {s : State p π} {n : ℕ} {y : Proc p π} {M job} (h : y.members = some M) (j : y.job = job) :
    (δ.state s).procs.set n (δ.at (job, M.1) y) = (s.procs.set n y).map δ.proc := by
  simp only [Shift.state, List.map_set, Shift.proc, h, j, Option.elim]
/-- Equal replies, or a disclosure of a shifted key, and shifted states. -/
def Shift.After (δ : Shift p π) (tells : Prop) (r r' : Sent p π × State p π) : Prop :=
  (r'.1 = r.1 ∨ (tells ∧ r.1.keys ≠ [] ∧ r'.1.keys ≠ [])) ∧ r'.2 = δ.state r.2
theorem ite_state {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : State p π} (e : c' ↔ c) (h : c → a' = δ.state a) (h' : b' = δ.state b) :
    (if c' then a' else b') = δ.state (if c then a else b) := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.2 k), h k]
  · rw [if_neg k, if_neg (mt e.1 k), h']
namespace Sim₂
local notation "S" => Sim₂ δ z keys T₀ m m'
theorem step {s : State p π} {n x M} (hM : x.members = some M) (f : Fit δ keys (x.job, M.1) x)
    (out : ∀ i ∉ p.C, ∀ y ∈ s.dealer (x.job, M.1) i, ∀ l, drawn keys (x.job, M.1) i l = some (y.2.out l))
    (hC : ∀ l ∈ p.C, δ.D (x.job, M.1) x.party l = 0) (mv) :
    S (Good (readerAt z keys 1 m) enc s) (step enc Γ H E n x (x.job, M.1) M.2 mv s)
      (step enc Γ H E n (δ.at (x.job, M.1) x) (x.job, M.1) M.2 mv (δ.state s))
      (δ.After (mv.tells ∧ ∃ l, δ.D (x.job, M.1) x.party l ≠ 0)) := by
  have same {o t P} : S P (Pure.pure (o, s)) (Pure.pure (o, δ.state s)) (δ.After t) := pure ⟨.inl rfl, rfl⟩
  have put {y : Proc p π} (h : y.members = some M) (j : y.job = x.job) (d f) :
      (⟨(δ.state s).procs.set n (δ.at (x.job, M.1) y), d, f⟩ : State p π) = δ.state ⟨s.procs.set n y, d, f⟩ := by
    rw [Shift.set h j]; rfl
  have put₁ {a b c d e g h} : δ.state ⟨s.procs.set n ⟨x.party, x.job, x.spare, x.members, x.out, x.own, a, x.objected, x.keys, b, c, d, e⟩,
      g, h⟩ = ⟨(δ.state s).procs.set n (δ.at (x.job, M.1)
      ⟨x.party, x.job, x.spare, x.members, x.out, x.own, a, x.objected, x.keys, b, c, d, e⟩), g, h⟩ := (put (by exact hM) (by rfl) _ _).symm
  unfold Links.step
  rw [show place Γ H E (δ.state s) (δ.at (x.job, M.1) x) = place Γ H E s x from rfl]
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · next l t =>
    rw [show (δ.at (x.job, M.1) x).own = x.own from rfl]
    cases x.own.bind _ with
    | none => exact same
    | some w =>
      refine signedBy.bind (P' := fun a _ => (a → l ∈ p.C) ∧ True) (fun t a u g r => ⟨fun h => by_contra fun hl =>
        f.honest (g.signed l (.objection x.party) (r.signedBy h hl)), trivial⟩) fun a _ e => know fun hl => ?_
      subst e
      refine ite (fun _ => same) fun ha => (closed _).any fun e _ h => ?_
      subst h
      have : (δ.at (x.job, M.1) x).out l = x.out l := by simp [Shift.at, hC l (hl (not_not.1 ha))]
      rw [this]
      exact ((mask_open (.inl rfl)).map (Q' := Eq) fun _ _ e => by rw [e]).any fun _ _ e => pure ⟨.inl (by rw [e]), by dsimp only; exact (Eq.trans (by rfl) put₁.symm)⟩
  · exact ite (fun _ => sign.map fun _ _ e => ⟨.inl (by rw [e]), rfl⟩) fun _ => same
  · exact ite (fun _ => same) fun _ => (tagsOn f _).map fun _ _ e => ⟨.inl (by rw [e]), by dsimp only; exact (Eq.trans (by rfl) put₁.symm)⟩
  · refine (valid f _ _).map fun A _ e => ?_
    subst e
    by_cases h : Claim.vote ∈ x.said ∧ p.T ≤ (insert x.party A).card
    · rw [if_pos h, if_pos (by exact h)]
      refine ⟨?_, rfl⟩
      by_cases h0 : ∃ l, δ.D (x.job, M.1) x.party l ≠ 0
      · have := x.party.pos
        exact .inr ⟨⟨rfl, h0⟩, by simp; omega, by simp; omega⟩
      · push Not at h0
        exact .inl (by simp [Shift.at, h0])
    · rw [if_neg h, if_neg (by exact h)]; exact ⟨.inl rfl, rfl⟩
  · refine ite (fun _ => same) fun _ => ?_
    refine bind (P' := fun y _ => x.Keeps y.2 ∧ True) (test f out _ _ _ _) (fun _ _ _ _ r => ⟨r.leaves (test_keeps enc x ..), trivial⟩)
      fun y y' e => know fun k => pure ⟨.inl e.1, ?_⟩
    dsimp only; rw [e.2]; exact put (k.members.trans hM) k.job _ _
  · rw [show (δ.at (x.job, M.1) x).halted = x.halted from rfl, show (δ.at (x.job, M.1) x).script = x.script from rfl]
    split
    · next V _ hV =>
      split
      · refine ite (fun hg => (mapOn _ fun i hi => ?_).map fun _ _ e => ⟨.inl (by rw [e]), rfl⟩) fun _ => same
        split
        · next G hG => exact ite (fun _ => part f fun j hj => f.script V hV j ((hg i (List.mem_range.1 hi) G hG).1 hj)) fun _ => pure rfl
        · exact pure rfl
      · refine pure ⟨.inl rfl, ?_⟩; dsimp only; split; exacts [(Eq.trans (by rfl) put₁.symm), rfl]
      · exact coin.map fun _ _ e => ⟨.inl rfl, by subst e; exact (Eq.trans (by rfl) put₁.symm)⟩
      · exact (tagsOn f _).map fun _ _ e => ⟨.inl (by rw [e]), by dsimp only; exact (Eq.trans (by rfl) put₁.symm)⟩
      · refine (valid f _ _).map fun A _ e => ⟨.inl rfl, ?_⟩
        subst e; exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) rfl
      · exact pure ⟨.inl rfl, (Eq.trans (by rfl) put₁.symm)⟩
      · refine (tagsOn f _).any fun _ _ e => pure ⟨.inl (by rw [e]), ?_⟩
        exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) (Eq.trans (by rfl) put₁.symm)
      · refine (pure (Q := Eq) rfl).any fun _ _ e => pure ⟨.inl (by rw [e]), ?_⟩
        exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) (Eq.trans (by rfl) put₁.symm)
      · refine (valid f _ _).any fun A _ e => pure ⟨.inl rfl, ?_⟩
        subst e
        refine ite_state Iff.rfl (fun _ => ?_) rfl
        split <;> exact (Eq.trans (by rfl) put₁.symm)
      · exact same
    · exact same
theorem checkList {n x M e a b} : S P (checkList enc n x M e a b) (checkList enc n x M e a b) fun r r' =>
    r' = r.map fun links l => (links l).map fun w => (w.1, w.2.1, w.2.2 + δ.U z w.1 l w.2.1) := by
  refine (eachAny fun i => by cases M i; exacts [pure rfl, signedBy]).any fun ok _ h => (eachAny fun _ => signedBy).any fun ob _ h' => ?_
  subst h h'
  refine any (each (Q := fun l (a b : Option (π.kem.CT × Key)) => b = a.map fun c => (c.1, c.2 + δ.U z (decide (ob l)) l c.1))
    (fun _ _ _ _ _ _ => trivial) fun l => ite (fun h => (closed _).map fun _ _ e => by simp [e, Shift.U, h]) fun h => ?_) fun lk lk' h => pure ?_
  · simpa [h] using link
  · obtain rfl : lk' = _ := funext h
    simp only [Option.isSome_map]
    split
    · refine congrArg some (funext fun l => ?_)
      dsimp only
      cases M l <;> cases lk l <;> rfl
    · rfl
theorem rest {x : Proc p π} {M e links k} (own : ∀ l, drawn keys (x.job, M) x.party l = some (k l)) (idle : ∀ i, x.keys i = none)
    (hC : ∀ l ∈ p.C, δ.D (x.job, M) x.party l = 0)
    (h : ∀ l, ∀ w ∈ links l, l ∉ p.C → w.1 = false ∧ uniformKey p.C True z l w.2.1 = some w.2.2) :
    S P (dealRest enc x M e links k) (dealRest enc x M e (fun l => (links l).map fun w => (w.1, w.2.1, w.2.2 + δ.U z w.1 l w.2.1))
      fun l => k l + δ.D (x.job, M) x.party l) fun r r' => r'.1 = r.1 ∧ r'.2 = δ.at (x.job, M) r.2 := by
  unfold dealRest
  dsimp only
  refine any (eachAny fun l => kappa (k := k l) (l := l) (.inr (own l))) fun κ _ h1 => ?_
  refine any (eachAny fun l => (stream (k := k l) (l := l) (.inr (own l))).map fun _ _ e => by rw [e]) fun v _ h2 => ?_
  subst h1 h2
  unfold publish masked
  dsimp only
  refine any (eachAny fun l => ?_) fun w _ h3 => ?_
  · cases hl : links l with
    | none => exact pure rfl
    | some c =>
      by_cases hc : l ∈ p.C
      · simp only [Option.map_some, Option.elim, hC l hc, Shift.U, hc, not_true, and_false, if_false, add_zero]
        exact ((mask_open (.inr (.inl hc))).map (Q' := Eq) fun _ _ e => by rw [e]).map fun _ _ e => by rw [e]
      · obtain ⟨c1, c2, c3⟩ := c
        obtain ⟨rfl, a⟩ := h l _ hl hc
        exact ((mask_link hc a).map (Q' := Eq) fun _ _ e => by rw [e]; abel).map fun _ _ e => by rw [e]
  · subst h3
    refine any deal fun γ _ h4 => ?_
    subst h4
    refine sign.any fun σ _ h5 => pure ⟨by rw [h5], ?_⟩
    simp only [Shift.at, idle, Option.map_none]
    congr 1
    · refine List.filterMap_congr fun l _ => ?_
      rcases links l with _ | ⟨_ | _, c⟩ <;> simp [Shift.U]
    · exact funext idle
theorem drive {s : State p π} {mv : Move p π} (hk : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none)
    (f : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, Fit δ keys (x.job, M.1) x ∧ ∀ l ∈ p.C, δ.D (x.job, M.1) x.party l = 0)
    (out : ∀ sid, ∀ i ∉ p.C, ∀ y ∈ s.dealer sid i, ∀ l, drawn keys sid i l = some (y.2.out l)) :
    S (Good (readerAt z keys 1 m) enc s) (drive enc Γ H E mv s) (drive enc Γ H E mv (δ.state s))
      (δ.After (mv.tells ∧ ∃ x ∈ s.procs[mv.proc]?, ∃ M ∈ x.members, ∃ l, δ.D (x.job, M.1) x.party l ≠ 0)) := by
  have g : (δ.state s).procs[mv.proc]? = (s.procs[mv.proc]?).map δ.proc := List.getElem?_map
  have other (h1 : ∀ x, s.procs[mv.proc]? = some x → Links.drive enc Γ H E mv s =
        x.members.elim (Pure.pure ({}, s)) fun M => Links.step enc Γ H E mv.proc x (x.job, M.1) M.2 mv s)
      (h2 : ∀ x, (δ.state s).procs[mv.proc]? = some x → Links.drive enc Γ H E mv (δ.state s) =
        x.members.elim (Pure.pure ({}, δ.state s)) fun M => Links.step enc Γ H E mv.proc x (x.job, M.1) M.2 mv (δ.state s))
      (h3 : ∀ s : State p π, s.procs[mv.proc]? = none → Links.drive enc Γ H E mv s = Pure.pure ({}, s)) :
      S (Good (readerAt z keys 1 m) enc s) (Links.drive enc Γ H E mv s) (Links.drive enc Γ H E mv (δ.state s))
        (δ.After (mv.tells ∧ ∃ x ∈ s.procs[mv.proc]?, ∃ M ∈ x.members, ∃ l, δ.D (x.job, M.1) x.party l ≠ 0)) := by
    cases hx : s.procs[mv.proc]? with
    | none => rw [h3 _ hx, h3 _ (by rw [g, hx]; rfl)]; exact pure ⟨.inl rfl, rfl⟩
    | some x =>
      rw [h1 x hx, h2 _ (by rw [g, hx]; rfl)]
      cases hM : x.members with
      | none => simp only [Shift.proc, hM, Option.elim]; exact pure ⟨.inl rfl, rfl⟩
      | some M =>
        simp only [Shift.proc, hM, Option.elim, show (δ.at (x.job, M.1) x).members = some M from hM]
        exact (step hM (f x hx M hM).1 (out _) (f x hx M hM).2 mv).mono (fun _ => id) fun _ _ h =>
          ⟨h.1.imp_right fun h => ⟨⟨h.1.1, x, rfl, M, hM, h.1.2⟩, h.2⟩, h.2⟩
  cases mv with
  | enrol => exact enrol.map fun _ _ _ => ⟨.inl rfl, rfl⟩
  | start i job =>
    simp only [Links.drive]
    refine ite' (by simp [Shift.state, State.stored]) (fun _ => (closed _).any fun _ _ e => ?_) fun _ => pure ⟨.inl rfl, rfl⟩
    subst e
    rw [show (δ.state s).procs.length = s.procs.length from List.length_map _]
    exact sign.any fun _ _ e => pure ⟨.inl (by rw [e]), by simp [Shift.state, Shift.proc]⟩
  | deal n M e a b =>
    have : s.procs[n]? = none := hk.resolve_left fun h => h rfl
    simp only [Links.drive, Move.proc] at g ⊢
    simp only [g, this, Option.map_none]
    exact pure ⟨.inl rfl, rfl⟩
  | status n =>
    simp only [Links.drive, Move.proc] at g ⊢
    simp only [g]
    cases s.procs[n]? with
    | none => exact pure ⟨.inl rfl, rfl⟩
    | some x => exact pure ⟨.inl (by cases h : x.members <;> simp [Shift.proc, h, Shift.at, Shift.state]), rfl⟩
  | _ => exact other (fun x h => by simp only [Links.drive, h]) (fun x h => by simp only [Links.drive, h]) fun s h => by simp only [Links.drive, h]
end Sim₂
end Gyre.Links
