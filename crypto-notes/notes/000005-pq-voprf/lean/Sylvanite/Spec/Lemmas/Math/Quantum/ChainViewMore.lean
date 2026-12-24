import Sylvanite.Spec.Math.Quantum.ChainView
/-!
`Good` oracle tables (injective hash, no bad chain). Given `PosOk`, if a good table extends one where the verifier
accepts a statement in `A`, the extractor gives a witness.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum
variable {St Wit Coins Msg Part Leaf X D Lk : Type}

abbrev PL.S (p : PL St Msg Leaf D X Lk) : XQ D → Option (X × Lk) := fun q => p (.inr q)

variable [Fintype X] [Nonempty X] {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ}

/-- No collision and no bad chain. -/
def Good (r : Rbr P Rel ε a) (A : St → Prop) (p : PL St Msg Leaf D X Lk) : Prop :=
  p.H.Inj ∧ ∀ c o, p.S c = some o → ¬ BadAt r A p.H p.S c o.1

variable {r : Rbr P Rel ε a} {A : St → Prop}

theorem replay_lchain {H : HTab St (Lk × Msg) Leaf D} {S : XQ D → Option (X × Lk)} {st : St} {rt : D}
    {ms ms₀ : List Msg} {xs xs' : List X} {h h' : D} (c : LChain H S st rt ms₀ xs h)
    (e : Iop.replay (m := Option) (Oracle.link ⟨H, S⟩) h xs ms = some (h', xs')) :
    LChain H S st rt (ms₀ ++ ms) xs' h' := by
  induction ms generalizing ms₀ xs h with
  | nil =>
    simp only [Iop.replay, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa using c
  | cons m ms ih =>
    simp only [Iop.replay, Oracle.link, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.map_eq_map, Option.map_eq_some_iff] at e
    obtain ⟨x, ⟨⟨y, k⟩, e1, rfl⟩, h2, ⟨o, e2, e2'⟩, e3⟩ := e
    rw [e1] at e2
    cases e2
    simpa using ih (c.step e1 e2') e3

/-- If a good table extends one on which the verifier accepts, the extractor finds a witness. -/
theorem lemmaE [DecidableEq D] {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g)
    {p p₀ : PL St Msg Leaf D X Lk} (hg : Good r A p) (hle : ∀ q o, p₀ q = some o → p q = some o)
    {st π} (hA : A st) (hv : P.verify (m := Option) (Oracle.link ⟨p₀.H, p₀.S⟩) st π = some true) :
    Rel st (r.ext st (committedIn p.H P.logN π.rt) π.msgs
      (chals (Oracle.link ⟨p₀.H, p₀.S⟩) st π)) := by
  classical
  obtain ⟨h₀, h₁, h, xs, x, T, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    verify_opened P (H := (Oracle.link ⟨p₀.H, p₀.S⟩).hash) (Xt := (Oracle.link ⟨p₀.H, p₀.S⟩).xof)
      (fun x S e => (hp.shape x S e).2.2) hv
  have c : LChain p.H p.S st π.rt π.msgs xs h :=
    (by simpa using replay_lchain (.base e0 e1) e2 : LChain p₀.H p₀.S st π.rt π.msgs xs h).mono
      (fun q => hle (.inl q)) fun q => hle (.inr q)
  have hx : chals (Oracle.link ⟨p₀.H, p₀.S⟩) st π = xs := by
    simp only [chals, e0, e1, Option.bind_eq_bind, Option.bind_some]
    exact congrArg (fun o => (o.map Prod.snd).getD []) e2
  have hlen : xs.length = P.n := c.length_eq ▸ e6
  rw [hx]
  by_contra hr
  have ha := r.last st _ π.msgs xs e6 hlen e7 (fun i y hy hb => by
    obtain ⟨h', k, c', e⟩ := c.take hy
    have hi : i < xs.length := (List.getElem?_eq_some_iff.1 hy).1
    exact hg.2 _ _ e ⟨st, _, _, _, hA, c', rfl, by simp; omega, hb⟩) hr
  obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 e3
  refine hg.2 (.query h π.nonce) o (hle (.inr _) _ eo) ⟨st, _, _, _, hA, c, hlen, ha, e4, T, e5,
    fun i hi => ?_⟩
  obtain ⟨pt, d, h1, h2⟩ := e8 i hi
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ((hp.shape _ _ e5).2.2 i hi), pt,
    committedIn_eq hg.1 ⟨d, hle (.inl _) _ h1, ?_⟩⟩
  generalize 2 ^ P.logN + i = j at h2
  clear h1
  generalize π.rt = rt at h2
  induction h2 with
  | top => exact .top _
  | left a1 a2 _ ih => exact .left a1 (hle (.inl _) _ a2) ih
  | right a1 a2 _ ih => exact .right a1 (hle (.inl _) _ a2) ih

end Sylvanite.Nizk
