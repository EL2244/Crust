import ExactSeeds.Robust.Proof.RulesAudits
import ExactSeeds.Robust.Proof.RulesGates
/-! # The invariants that need no premise on the values -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (leaves_mono leaves_serve)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

section Unread
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (I : ∀ j, Items st j) (R : ∀ j, Runs st j) (P : Errors C st)
include V hC I R P
/-- A batch may carry a kept part only if Shift never ran on the nonce of an attempt on it. -/
theorem Errors.unread {b B a y} (m : MayGo C cap st b B) (hy : y ∈ partsOf B.req .kept) (pa : PartOf st .kept a y) :
    st.errors a true = none := by
  by_contra e
  obtain ⟨r, i, w, s, φ, c, sn, hi, z⟩ := P a e
  obtain ⟨j, hj, hc⟩ := honest_online V hC c
  obtain ⟨x, hx, rfl, p⟩ := sn j hj hc
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨ps, -, d⟩ := ((R j).static hx).attempt a (List.mem_of_getElem? hi)
  have nb : Names st b .kept y := ⟨_, reqOf_eq m.1, hy⟩
  exact (R j).ahead hx ⟨i, w, s, φ, hi, p, z⟩ pa
    ((MayGo.joined m).join V hC I nb hc (by simp [((I j).part d ps pa).1])) (MayGo.not_going m) nb
end Unread
variable (C E) in
/-- The invariants of the bookkeeping that each step keeps, whatever it does to the values. -/
structure Core (st : State Γ τ) : Prop where
  batches : Batches C st
  items : ∀ j, Items st j
  parts : ∀ j, Parts st j
  owners : Owners C st
  runs : ∀ j, Runs st j
  gates : ∀ j, Gates E st j
  settles : Settles C st
  errors : Errors C st
  reveals : Reveals C E st
  audits : ∀ j, Audits E st j
  owned : ∀ x, st.errors x true ≠ none → ∃ y, st.owner y = some x
theorem Core.step (K : Core C E st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Next C cap E T st st') : Core C E st' := by
  have R j := (K.runs j).step K.batches (K.items j) h
  refine ⟨K.batches.step h, fun j => (K.items j).step h, fun j => (K.parts j).step K.batches (K.items j) h,
    K.owners.step V hC K.batches K.items K.parts h, R, fun j => (K.gates j).step (K.items j) (K.runs j) h, K.settles.step R h,
    K.errors.step h, K.reveals.step h, fun j => (K.audits j).step h, fun x e => ?_⟩
  rcases h.errors_back e with o | ⟨r, v, i, m, -, rfl, ow⟩
  · obtain ⟨y, hy⟩ := K.owned x o
    rcases h.go_cases with ⟨ow, -⟩ | ⟨b, B, G⟩
    · exact ⟨y, ow ▸ hy⟩
    · refine ⟨y, ?_⟩
      rw [G.owner]
      exact (if_neg fun n => o (K.errors.unread V hC K.items K.runs G.may n (K.owners.part hy).2)).trans hy
  · exact ow ▸ m.2.2.2
theorem Core.start (V : Γ.Valid) (hC : #C ≤ Γ.f) (x : τ) : Core C E (State.start x : State Γ τ) :=
  have r : Reach C 0 E (fun _ _ => 0) (State.start x) := .start _
  ⟨r.batches, r.items, r.parts, r.owners V hC, r.runs, r.gates, r.settles, r.errors, (r.passes V hC).reveals, r.audits,
    fun _ e => (e rfl).elim⟩
theorem Reach.core (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach C cap E T st) : Core C E st := by
  induction h with
  | start x => exact .start V hC x
  | step _ n _ ih => exact ih.step V hC n
/-- Each answer of the host keeps the invariants. -/
theorem core_host {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {ρ : Rule} {up : (y : Q₀) → Prog Q R (R₀ y)}
    {hash : Bytes → Prog Q R Out} {H : Bytes → Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ} (V : Γ.Valid) (hC : #C ≤ Γ.f)
    (hH : ∀ x, hash x = pure (H x)) (x) (st : State Γ τ) (K : Core C (hintOf H pk) st) :
    Leaves (fun y => Core C (hintOf H pk) y.2) (host Γ ρ C cap up hash pk val x st) := by
  refine leaves_mono (host_next C cap up pk val hH x st) ?_
  rintro y (e | n)
  exacts [e ▸ K, K.step V hC n]
/-- What follows from the invariants holds in each state of the game. -/
theorem always_of_core {P : (H : Bytes → Out) → (Γ : Profile) → (ρ : Rule) → Finset (Fin Γ.N) → Online.Key → State Γ (Held ρ) → Prop}
    (h : ∀ H Γ ρ C pk st, Γ.Valid → #C ≤ Γ.f → Core C (hintOf H pk) st → P H Γ ρ C pk st) : Always P :=
  fun H _ _ C _ _ _ _ B V hC => leaves_mono (leaves_serve (I := Core C (hintOf H _)) (core_host V hC fun _ => rfl) B (.start V hC _))
    fun _ K => h _ _ _ _ _ _ V hC K

/-! ## Gates and fresh parts -/

/-- Two runs of a party that have spent one gate are one run. -/
theorem Gates.same (G : Gates E st j) {r r' u u' g g' y} (h : HasSent st j r u) (h' : HasSent st j r' u')
    (s : Spends (stepAt E r u) g) (s' : Spends (stepAt E r' u') g') (hy : r.gates[g]? = some y)
    (hy' : r'.gates[g']? = some y) : r = r' ∧ ∃ w, u <+: w ∧ u' <+: w := by
  obtain ⟨x, hx, rfl, p⟩ := h
  obtain ⟨x', hx', rfl, p'⟩ := h'
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  obtain ⟨n', hx'⟩ := List.getElem?_of_mem hx'
  obtain rfl := G.once hx hx' ⟨u, g, p, s, hy⟩ ⟨u', g', p', s', hy'⟩
  obtain rfl : x = x' := by simpa [hx] using hx'
  exact ⟨rfl, _, p, p'⟩
theorem low_shape {r : Request Γ} {v a g} (e : stepAt E r v = .low a g) : Shape r v a g := shape_of e rfl
section Core
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (K : Core C E st)
include K
/-- All honest online parties have spent a gate before Low opens under it. -/
theorem Core.spends {r v a g} (k : Holds C st r v) (e : stepAt E r v = .low a g) :
    ∃ u, u <+: v ∧ Sent C st r u ∧ Spends (stepAt E r u) g ∧ spot (stepAt E r u) = some (a, g) := by
  obtain ⟨u, rfl, e', s⟩ := K.reveals.low k e
  refine ⟨u, List.prefix_append _ _, s, ⟨a, ?_⟩, by rw [e']; rfl⟩
  rw [e']; cases r.short <;> simp
include V hC
/-- An attempt opens its low part under one gate. -/
theorem Core.oneGate {r r' v v' a a' g g'} (k : Holds C st r v) (k' : Holds C st r' v') (e : stepAt E r v = .low a g)
    (e' : stepAt E r' v' = .low a' g') (eq : r.attempts[a]? = r'.attempts[a']?) : r = r' ∧ a = a' ∧ g = g' := by
  obtain ⟨u, -, s, -, f⟩ := K.spends k e
  obtain ⟨u', -, s', -, f'⟩ := K.spends k' e'
  obtain ⟨_, S⟩ := k.static K.runs
  obtain ⟨_, S'⟩ := k'.static K.runs
  obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := low_shape e
  obtain ⟨rfl, p, nd⟩ := one_chain V hC K.runs S.card S'.card s s' (List.mem_of_getElem? (name_of_lt l))
    (List.mem_of_getElem? (eq ▸ name_of_lt l))
  obtain rfl : a = a' := (List.getElem?_inj l nd).1 eq
  rcases p with p | p
  exacts [⟨rfl, rfl, (spotAt_match f f' p List.prefix_rfl).1 rfl⟩, ⟨rfl, rfl, (spotAt_match f f' List.prefix_rfl p).1 rfl⟩]
/-- A gate shows for one attempt. -/
theorem Core.oneReader {r r' v v' a a' g g'} (k : Holds C st r v) (k' : Holds C st r' v') (e : stepAt E r v = .low a g)
    (e' : stepAt E r' v' = .low a' g') (eq : r.gates[g]? = r'.gates[g']?) : r = r' ∧ a = a' ∧ g = g' := by
  obtain ⟨u, -, s, sp, f⟩ := K.spends k e
  obtain ⟨u', -, s', sp', f'⟩ := K.spends k' e'
  obtain ⟨_, S⟩ := k.static K.runs
  obtain ⟨_, S'⟩ := k'.static K.runs
  obtain ⟨_, _, _, _, _, _, -, l, -⟩ := low_shape e
  have hy := List.getElem?_eq_getElem l
  obtain ⟨j, x, y, hj⟩ := honest_meet V hC S.card S'.card
  obtain ⟨rfl, w, p, p'⟩ := (K.gates j).same (s j x hj) (s' j y hj) sp sp' hy (eq ▸ hy)
  obtain rfl : g = g' := (List.getElem?_inj l S.gates).1 eq
  exact ⟨rfl, (spotAt_match f f' p p').2 rfl, rfl⟩
/-- Two batches that all honest preparers have joined name no fresh part in common. -/
theorem Core.fresh {b b' x} (h : Joined C st b) (h' : Joined C st b') (n : Names st b .fresh x) (n' : Names st b' .fresh x) :
    b = b' := by
  obtain ⟨r, hr, hx⟩ := n
  obtain ⟨i, hi, jn, f⟩ := h.fits V hC K.items hr
  have o : (st.party i).joined x.1 ≠ none := by
    by_cases e : x.1 = b
    · exact e ▸ jn
    · simp [(f.old _ x hx e).2.1]
  exact (K.parts i).fresh jn (h'.join V hC K.items n' hi o) ⟨_, hr, hx⟩ n'
end Core
end ExactSeeds.Robust.Proof
