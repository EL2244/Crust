import Proof.Shrincs.Sign
import Proof.Shrincs.Family
/-! The game of Appendix G is not empty; it needs its rule on issued signatures and its bound on queries. Two signatures of
a one-time key give others. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys.Witness
open Scheme Key
variable {V U : Type} [Fintype V] [Inhabited V] [Finite U] {K : U → Key V}

abbrev Table (K : U → Key V) := ∀ u, (K u).Past
def runs {α} (w : ∀ u, (K u).World) (c : Comp (Call K) (Answer K) α) (s : Table K) : PMF (α × Table K) :=
  c.run (fun c s => pure (reply w c s)) s

section
omit [Fintype V] [Inhabited V] [Finite U]
variable {α β : Type} {w : ∀ u, (K u).World} {s : Table K}
theorem runs_pure {a : α} {o} : o ∈ (runs w (.pure a) s).support ↔ o = (a, s) := PMF.mem_support_pure_iff _ _
theorem runs_query (c) (k : Answer K c → Comp _ _ α) : runs w (.query c k) s = runs w (k (reply w c s).1) (reply w c s).2 :=
  PMF.pure_bind _ _
theorem runs_bind {c : Comp _ _ α} {f : α → Comp _ _ β} {o} : o ∈ (runs w (c >>= f) s).support ↔
    ∃ x ∈ (runs w c s).support, o ∈ (runs w (f x.1) x.2).support := by
  rw [runs, Comp.run_bind, PMF.mem_support_bind_iff]; rfl
end

omit [Fintype V] [Inhabited V] [Finite U] in
/-- A program that only queries the oracles of one key adds only queries to the record. -/
theorem runs_queries {α} (w : ∀ u, (K u).World) (u) (c : Comp (K u).In (K u).toScheme.Out α) :
    ∀ s o, o ∈ (runs w (c.subst fun i => Comp.ask (R := Answer K) ⟨u, .query i⟩) s).support →
      o.1 ∈ (c.eval (w u).H).support ∧ ∃ l : (K u).Past, o.2 u = l ++ s u ∧ ∀ e ∈ l, ∃ i, e.1 = .query i := by
  induction c with
  | pure a => intro s _ h; rw [runs_pure.1 h]; exact ⟨(PMF.mem_support_pure_iff _ _).2 rfl, [], rfl, by simp⟩
  | sample p k ih =>
    intro s o h
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b s o h).1⟩, (ih b s o h).2⟩
  | query i k ih =>
    intro s o h
    obtain ⟨a, l, b, c⟩ := ih _ _ o (runs_query (K := K) _ _ ▸ h)
    refine ⟨a, l ++ [⟨.query i, (w u).H i⟩], by simpa [reply, answer] using b, ?_⟩
    simpa [or_imp, forall_and] using c

omit [Fintype V] [Finite U] in
/-- What the end of a run does: the verifier's verdict, and no new request or demand. -/
theorem mem_play {A : Attacker K} {w o} (h : o ∈ (runs w (play A) fun _ => []).support) :
    ∃ s, (o.1.1, s) ∈ (runs w A fun _ => []).support ∧
    o.1.2 = verifyP (w o.1.1.1).H (roots (w o.1.1.1)) o.1.1.2.1 o.1.1.2.2 ∧
    ∀ e ∈ o.2 o.1.1.1, e ∈ s o.1.1.1 ∨ e.1 = .pub ∨ ∃ i, e.1 = .query i := by
  obtain ⟨⟨f, s⟩, a, h⟩ := runs_bind.1 h
  rw [check, Comp.ask_bind, runs_query] at h
  obtain ⟨⟨ok, s'⟩, b, h⟩ := runs_bind.1 h
  obtain rfl := runs_pure.1 h
  obtain ⟨c, l, d, e⟩ := runs_queries w f.1 _ _ _ b
  rw [ret_verify, PMF.mem_support_pure_iff] at c
  refine ⟨s, a, c, fun x hx => ?_⟩
  replace hx : x ∈ _ := d ▸ hx
  simp only [reply, Function.update_self, List.mem_append, List.mem_cons] at hx
  rcases hx with k | rfl | k
  exacts [.inr (.inr (e x k)), .inr (.inl rfl), .inl k]

theorem mem_game {A : Attacker K} {o} (h : o ∈ (game A).support) : ∃ w s, (o.1.1, s) ∈ (runs w A fun _ => []).support ∧
    o.1.2 = verifyP (w o.1.1.1).H (roots (w o.1.1.1)) o.1.1.2.1 o.1.1.2.2 ∧
    ∀ e ∈ o.2 o.1.1.1, e ∈ s o.1.1.1 ∨ e.1 = .pub ∨ ∃ i, e.1 = .query i :=
  let ⟨w, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; ⟨w, mem_play h⟩

theorem pr_one {α} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, E a) : Pr p E = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 h

/-- Asks for a stateless signature and hands it in. -/
def replay (u) (m : (K u).Msg) (σ₀ : (K u).Sig) : Attacker K :=
  .query ⟨u, .signL m⟩ fun a => .pure ⟨u, m, a.1.getD σ₀⟩
/-- Reads the oracles of one key in full. -/
def readAll (u) : Comp (K u).In (K u).toScheme.Out (∀ i, (K u).toScheme.Out i) := do
  let x ← each fun j => (fun y => (⟨_, y⟩ : Σ i, (K u).toScheme.Out i)) <$> Comp.ask ((Finite.equivFin (K u).In).symm j)
  pure fun i => if h : (x (Finite.equivFin _ i)).1 = i then h ▸ (x (Finite.equivFin _ i)).2 else
    (Classical.arbitrary (K u).World).H i
/-- Reads the oracles in full and hands in any signature that is accepted. -/
def reader (u) (m : (K u).Msg) (σ₀ : (K u).Sig) : Attacker K :=
  .query ⟨u, .pub⟩ fun pk => do
    let H ← (readAll u).subst fun i => Comp.ask (R := Answer K) ⟨u, .query i⟩
    pure ⟨u, m, if h : ∃ σ, verifyP H pk m σ = true then h.choose else σ₀⟩

omit [Finite U] in
theorem ret_readAll (u) (H) : Ret H (readAll (K := K) u) H := by
  refine (ret_each (a := fun j => ⟨_, H ((Finite.equivFin _).symm j)⟩) fun j => (Ret.ask H _).bind (by rfl)).bind ?_
  convert Ret.pure H _ using 1
  funext i
  have (j) (h : j = i) : h ▸ H j = H i := by subst h; rfl
  rw [dite_eq_left (Equiv.symm_apply_apply _ _), this]

variable (u : U) (m : (K u).Msg) (σ₀ : (K u).Sig) (signs : ∀ w : (K u).World, (answer w [] (.signL m)).1.isSome)
include signs

/-- Without the rule on issued signatures, one request wins. -/
theorem replay_passes : Pr (game (replay u m σ₀)) (fun o => o.1.2 = true ∧ ¬ Demanded (o.2 o.1.1.1)) = 1 := by
  refine pr_one fun ⟨⟨f, ok⟩, t⟩ h => ?_
  obtain ⟨w, s, a, b, c⟩ := mem_game h
  rw [replay, runs_query, runs_pure] at a
  obtain ⟨rfl, rfl⟩ := a
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 (signs (w u))
  refine ⟨b.trans ?_, fun ⟨x, hx, d⟩ => ?_⟩
  · simp only [reply, e, Option.getD_some]
    exact (answer_verifies (w u) [] m σ).1 _ (Prod.ext e rfl)
  · simpa [reply, d, Sigma.ext_iff] using c x hx

/-- Without the bound on queries, the game is won. -/
theorem reader_wins : Pr (game (reader u m σ₀)) Wins = 1 := by
  refine pr_one fun ⟨⟨f, ok⟩, t⟩ h => ?_
  obtain ⟨w, s, a, b, c⟩ := mem_game h
  rw [reader, runs_query] at a
  obtain ⟨⟨H, s'⟩, a', k⟩ := runs_bind.1 a
  obtain ⟨rfl, rfl⟩ := runs_pure.1 k
  obtain ⟨d, l, e, g⟩ := runs_queries w u _ _ _ a'
  rw [ret_readAll, PMF.mem_support_pure_iff] at d
  obtain rfl : H = _ := d
  obtain ⟨σ, i⟩ := Option.isSome_iff_exists.1 (signs (w u))
  have ex : ∃ σ, verifyP (w u).H (roots (w u)) m σ = true := ⟨σ, (answer_verifies (w u) [] m σ).1 _ (Prod.ext i rfl)⟩
  have only : ∀ x ∈ t u, x.1 = .pub ∨ ∃ i, x.1 = .query i := fun x hx => (c x hx).elim (fun j => by
    replace j : x ∈ _ := e ▸ j
    simp only [reply, Function.update_self, List.mem_append, List.mem_singleton] at j
    exact j.elim (fun j => .inr (g x j)) fun j => .inl (j ▸ rfl)) id
  refine ⟨b.trans ?_, fun ⟨x, hx, j⟩ => by simpa [j] using only x hx, ?_⟩
  · exact (congrArg (verifyP _ _ m) (dite_eq_left ex)).trans ex.choose_spec
  · rintro (⟨_, j⟩ | ⟨_, j⟩) <;> simpa using only _ j

omit signs

/-- SHRINCS signs, so both attackers succeed against it. -/
theorem shrincs_signs {n tree} (m) (w : (Shrincs.shrincs n tree).World) : (answer w [] (.signL m)).1.isSome := by
  simpa using congrArg Option.isSome (Shrincs.Reference.answer_signL w [] m (by simp [count]))

omit [Fintype V] [Finite U] in
/-- A one-time key that signs twice: from the values `v₁` and `v₂` that two signatures open, hashing forward signs every
`x` with an accepted counter whose digits lie above the lower of the two in each place. -/
theorem reuse_forges {K : Key V} (w : K.World) {k x c y y₁ y₂} {v₁ v₂ : K.Pos → V} (live : K.Live k)
    (h₁ : ∀ p ∈ order k y₁, v₁ p = val w p) (h₂ : ∀ p ∈ order k y₂, v₂ p = val w p)
    (hy : digitsP w.H k x c = some y) (above : ∀ j, K.digit k y₁ j ≤ K.digit k y j ∨ K.digit k y₂ j ≤ K.digit k y j) :
    layerP w.H k x (c, (List.ofFn fun j =>
      if K.digit k y₁ j ≤ K.digit k y j then evalP w.H v₁ (chain k j (K.digit k y₁ j) (K.digit k y j))
      else evalP w.H v₂ (chain k j (K.digit k y₂ j) (K.digit k y j))) ++ (siblings k).map v₁) = some (val w (K.top k)) := by
  convert layerP_links w live hy using 3
  rw [order, List.map_append, List.map_ofFn]
  congr 1
  · refine congrArg _ (funext fun j => ?_)
    split_ifs with e
    · exact evalP_chain w k j _ (h₁ _ (by simp [order])) _ e
    · exact evalP_chain w k j _ (h₂ _ (by simp [order])) _ ((above j).resolve_left e)
  · exact List.map_congr_left fun p hp => h₁ p (List.mem_append_right _ hp)

end Upgrade.ManyKeys.Witness
