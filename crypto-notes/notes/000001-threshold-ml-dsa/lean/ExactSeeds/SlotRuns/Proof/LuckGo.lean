import ExactSeeds.SlotRuns.Proof.LuckDefs
import ExactSeeds.SlotRuns.Proof.LuckPi
/-! A batch that goes on keeps the potential in the mean. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf leaves_then)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

section Values
variable {Q : Type} {R : Q → Type} {N : ℕ} {ρ : Rule} {σ : Slots} {A : Mat} {s : Pair} {b : ℕ} {r : BatchReq N} {z : ρ.Z}
  {named : ℕ → Vec 6 ℤ} {h h' : Held ρ}
/-- The draw of a batch reads the carried parts only. -/
theorem go_prog (e : ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b → h.kept x = h'.kept x ∧ h.fresh x = h'.fresh x) :
    lotOf b <$> (trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named h =
      lotOf b <$> (trueValues N ρ σ A s).go b r z named h' := by
  simp only [trueValues, map_bind, map_pure]
  refine bind_congr fun k => bind_congr fun f => bind_congr fun g => ?_
  have n (i : ℕ) : (if i < r.attempts.length then
        join (if (r.attempts.getD i default).1.1 = b then k (r.attempts.getD i default).1.2 else h.kept (r.attempts.getD i default).1)
          (if (r.attempts.getD i default).2.1 = b then f (r.attempts.getD i default).2.2 else h.fresh (r.attempts.getD i default).2)
        else 0) = if i < r.attempts.length then
        join (if (r.attempts.getD i default).1.1 = b then k (r.attempts.getD i default).1.2 else h'.kept (r.attempts.getD i default).1)
          (if (r.attempts.getD i default).2.1 = b then f (r.attempts.getD i default).2.2 else h'.fresh (r.attempts.getD i default).2)
        else 0 := by
    refine ite_congr rfl (fun l => ?_) fun _ => rfl
    have w : r.attempts.getD i default ∈ r.attempts := by simp [l]
    congr 1
    · exact ite_congr rfl (fun _ => rfl) fun q => (e .kept _ (List.mem_map_of_mem w) q).1
    · exact ite_congr rfl (fun _ => rfl) fun q => (e .fresh _ (List.mem_map_of_mem w) q).2
  simp only [lotOf, Held.nonce, ↓reduceIte, n]
/-- A batch that goes on sets its own values only. -/
theorem go_leaves : Leaves (fun y : Held ρ => (∀ x : Name, x.1 ≠ b → y.kept x = h.kept x ∧ y.fresh x = h.fresh x ∧ y.gate x = h.gate x ∧
      y.parts x = h.parts x ∧ y.slot x = h.slot x) ∧ ∀ x : Name, x.1 = b → y.parts x = r.attempts.getD x.2 default)
    ((trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named h) := by
  simp only [trueValues]
  refine leaves_then fun k => leaves_then fun f => leaves_then fun g => leaves_then fun ω => leaves_then fun ζ => ?_
  exact ⟨fun x n => by simp [n], fun x n => by simp [n]⟩
end Values

section Law
variable {b : ℕ} {r : BatchReq X.Γ.N} {z : X.ρ.Z} {named : ℕ → Vec 6 ℤ} {h h' y : Held X.ρ}
theorem goLaw_lot (e : ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b → h.kept x = h'.kept x ∧ h.fresh x = h'.fresh x) :
    (X.goLaw b r z named h).map (lotOf b) = (X.goLaw b r z named h').map (lotOf b) := by
  have key (h : Held X.ρ) : (X.goLaw b r z named h).map (lotOf b) = (lawWith X.below
      (lotOf b <$> (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h) (.start, fun _ => none)).map Prod.fst := by
    rw [lawWith_map, goLaw, PMF.map_comp, PMF.map_comp]; rfl
  rw [key, key, go_prog e]
theorem goLaw_rest (p : y ∈ (X.goLaw b r z named h).support) : (∀ x : Name, x.1 ≠ b → y.kept x = h.kept x ∧ y.fresh x = h.fresh x ∧
    y.gate x = h.gate x ∧ y.parts x = h.parts x ∧ y.slot x = h.slot x) ∧ ∀ x : Name, x.1 = b → y.parts x = r.attempts.getD x.2 default := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 p
  exact lawWith_leaves go_leaves _ w hw
end Law

/-- The event reads the draws of ripe offers only. -/
theorem merge_draws {σ} (p : Picks m st σ) {D D' : X.G.Dg → Lot} (e : ∀ g, (∃ b, Ripe m st g b) → D g = D' g) (h : Held X.ρ) :
    merge m h σ D = merge m h σ D' := by
  have s : source m σ D = source m σ D' := funext fun b => by
    unfold source
    refine ite_congr rfl (fun n => ?_) fun _ => rfl
    rcases p b with q | ⟨g, q, w⟩
    · rw [q, n]; rfl
    · rw [q, Option.map_some, Option.map_some, e g ⟨b, w⟩]
  unfold merge
  rw [s]
theorem lucky_draws {D D' : X.G.Dg → Lot} (e : ∀ g, (∃ b, Ripe m st g b) → D g = D' g) : Lucky μ m st T D ↔ Lucky μ m st T D' :=
  exists_congr fun _ => and_congr_right fun p => by rw [guess, guess, merge_draws p e]

theorem phi_go (G : Ground m st T) {g y r} {f : Held X.ρ → X.St} (o : m.offers g = some y) (e : m.reqs[y.b]? = some r)
    (p : Ripe m st g y.b) (hf : ∀ h, (f h).values = h ∧ ∀ b, Joined X.C (f h) b → Joined X.C st b) :
    mean (X.goLaw y.b r y.z y.named st.values) (fun h => Phi μ { m with digest := update m.digest y.b (some g) } (f h) T) ≤
      Phi μ m st T := by
  have law : lots m st.values g = (X.goLaw y.b r y.z y.named st.values).map (lotOf y.b) := by simp [lots, o, e]
  rw [Phi, mean_pi_update _ g, law, mean_map]
  refine mean_mono _ fun h hh => ?_
  obtain ⟨rest, own⟩ := goLaw_rest hh
  set m' : X.Mem := { m with digest := update m.digest y.b (some g) } with hm
  have ripe {g' b'} (q : Ripe m' (f h) g' b') : b' ≠ y.b ∧ g' ≠ g ∧ Ripe m st g' b' := by
    have n : b' ≠ y.b := fun c => by simpa [hm, c] using q.1
    obtain ⟨d, j, y', o', e'⟩ := q
    refine ⟨n, fun c => n ?_, by simpa [hm, n] using d, (hf h).2 _ j, y', o', e'⟩
    obtain rfl : y' = y := Option.some.inj (o'.symm.trans (c ▸ o))
    exact e'.symm
  rw [Phi, (hf h).1, mean_pi_congr (P' := lots m st.values) (fun g' => ∃ b', Ripe m' (f h) g' b') ?_
    fun D D' q => ind_congr (lucky_draws q)]
  · refine mean_ind_mono _ fun D _ ⟨σ, k, n⟩ => ?_
    have at' : σ y.b = some g := (k y.b).elim (fun q => by simpa [hm] using q) fun ⟨_, _, q⟩ => ((ripe q).1 rfl).elim
    refine ⟨σ, fun b => ?_, ?_⟩
    · by_cases c : b = y.b
      · exact c ▸ .inr ⟨g, at', p⟩
      · exact (k b).imp (fun q => by simpa [hm, c] using q) fun ⟨g', q, w⟩ => ⟨g', q, (ripe w).2.2⟩
    have here : source m' σ D y.b = none ∧ source m σ (update D g (lotOf y.b h)) y.b = some (lotOf y.b h) := by
      simp [source, hm, p.1, at']
    have away (b) (c : b ≠ y.b) : source m' σ D b = source m σ (update D g (lotOf y.b h)) b := by
      unfold source
      rw [show m'.digest b = m.digest b by simp [hm, c]]
      refine ite_congr rfl (fun d => ?_) fun _ => rfl
      rcases k b with q | ⟨g', q, w⟩
      · rw [q, show m'.digest b = none by simpa [hm, c] using d]; rfl
      · rw [q, Option.map_some, Option.map_some, update_of_ne (ripe w).2.1]
    have same : merge m' h σ D = merge m st.values σ (update D g (lotOf y.b h)) := by
      unfold merge
      congr 1 <;> funext x <;> by_cases c : x.1 = y.b
      any_goals (rw [away _ c]; simp only [rest x c]; done)
      any_goals (rw [c, here.1, here.2]; simp [lotOf, ← c]; done)
      · rw [c, here.1, here.2]
        simp [own x c, partsAt, c, e]
      · rw [away _ c, (rest x c).2.2.2.1]; rfl
    rw [(hf h).1, guess, same] at n
    exact n
  · rintro g' ⟨b', q⟩
    obtain ⟨-, -, -, j, y', o', rfl⟩ := ripe q
    obtain ⟨r', e', -⟩ := id j
    rw [← G.reqs] at e'
    have l (h : Held X.ρ) : lots m h g' = (X.goLaw y'.b r' y'.z y'.named h).map (lotOf y'.b) := by simp [lots, o', e']
    refine (l h).trans ((goLaw_lot fun k x hx c => ?_).trans (l _).symm)
    have n : x.1 ≠ y.b := fun c' => G.carried _ _ k j e' x hx c (c' ▸ p.1)
    exact ⟨(rest x n).1, (rest x n).2.1⟩
end ExactSeeds.SlotRuns.Proof.Setup
