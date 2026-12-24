import Refine.GyreHelped.Proof.OracleMid
import Refine.GyreHelped.Proof.GameLinks
/-! # Chains of digests in a table -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ} {T T₂ : Table N} {ids ids₂ : List Name}

/-- No two digests in the table are equal. -/
def NoClash (T : Table N) : Prop := ∀ z z' v, T (.dig z) = some v → T (.dig z') = some v → z = z'
/-- The second table holds the digests of the first. -/
def Grows (T T₂ : Table N) : Prop := ∀ z v, T (.dig z) = some v → T₂ (.dig z) = some v
theorem Grows.refl (T : Table N) : Grows T T := fun _ _ h => h
theorem Grows.update (T : Table N) {z : Point} (h : T z = none) (v) : Grows T (update T z (some v)) := fun y w e => by
  rwa [update_of_ne fun t => by subst t; rw [h] at e; cases e]
/-- A place among the hand-offs, a message and replies. -/
abbrev Tr := ℕ × Bytes × List (List Fq)
def link (T : Table N) (ids : List Name) (t : Tr) : Option Bytes := ids[t.1]?.bind fun id => chainAt T id t.2.1 t.2.2
def tr1 (τ : Layer.D1) : Tr := (τ.1, τ.2, [])
def tr2 (τ : Layer.D2) : Tr := (τ.1, τ.2.1, [ofFn τ.2.2])
def tr3 (τ : Layer.D3) : Tr := (τ.1, τ.2.1, [ofFn τ.2.2.2.1 ++ ofFn τ.2.2.2.2, ofFn τ.2.2.1])
theorem tr1_inj : Injective tr1 := fun a b h => by
  simp only [tr1, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
theorem tr2_inj : Injective tr2 := fun a b h => by
  simp only [tr2, Prod.mk.injEq, List.cons.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (List.ofFn_injective h.2.2.1))
theorem tr3_inj : Injective tr3 := fun a b h => by
  simp only [tr3, Prod.mk.injEq, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := List.append_inj h.2.2.1 (by simp only [List.length_ofFn])
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext (List.ofFn_injective h.2.2.2.1) (Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2))))

theorem chainAt_mono (h : Grows T T₂) {id msg} : ∀ {l d}, chainAt T id msg l = some d → chainAt T₂ id msg l = some d
  | [], d, e => by
    obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [chainAt, h _ _ e1, Option.map_some]
  | r :: l, d, e => by
    obtain ⟨c, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    simp only [chainAt, chainAt_mono h e1, Option.bind_some, h _ _ e3, Option.map_some]
theorem link_mono (h : Grows T T₂) (h' : ids <+: ids₂) {t d} (e : link T ids t = some d) : link T₂ ids₂ t = some d := by
  obtain ⟨id, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨l, rfl⟩ := h'
  rw [link, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e1).1, e1]
  exact chainAt_mono h e2
theorem chainAt_inj [Wide] (h : NoClash T) {id id' msg msg'} : ∀ {l l' d}, chainAt T id msg l = some d → chainAt T id' msg' l' = some d →
    id = id' ∧ msg = msg' ∧ l = l'
  | [], [], d, e, e' => by
    obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨v', e2, e3⟩ := Option.map_eq_some_iff.1 e'
    have := h _ _ _ e1 (List.ofFn_injective e3 ▸ e2)
    simp only [firstInp, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at this
    obtain ⟨c1, c2, c3, c4⟩ := this
    exact ⟨Prod.ext (List.ofFn_injective c1) (Prod.ext (Fin.ext (le_inj id.2.1.2 id'.2.1.2 c2)) (Fin.ext (le_inj id.2.2.2 id'.2.2.2 c3))), c4, rfl⟩
  | [], r :: l, d, e, e' => by
    obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨c, -, e2⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨v', k2, e3⟩ := Option.map_eq_some_iff.1 e2
    obtain rfl := List.ofFn_injective e3
    exact absurd (show label "attempt" = label "reply" from congrArg Prod.fst (h _ _ _ e1 k2)) (by decide)
  | r :: l, [], d, e, e' => by
    obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 e'
    obtain ⟨c, -, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v', k2, e3⟩ := Option.map_eq_some_iff.1 e2
    obtain rfl := List.ofFn_injective e3
    exact absurd (show label "attempt" = label "reply" from congrArg Prod.fst (h _ _ _ e1 k2)) (by decide)
  | r :: l, r' :: l', d, e, e' => by
    obtain ⟨c, e0, e1⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, k1, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨c', e0', e2⟩ := Option.bind_eq_some_iff.1 e'
    obtain ⟨v', k2, e3⟩ := Option.map_eq_some_iff.1 e2
    obtain rfl := List.ofFn_injective e3
    have := h _ _ _ k1 k2
    simp only [nextInp, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, c2⟩ := this
    obtain ⟨a, b, rfl⟩ := chainAt_inj h e0 e0'
    exact ⟨a, b, by rw [three_inj c2]⟩
theorem link_inj [Wide] (h : NoClash T) (nd : ids.Nodup) {t t' d} (e : link T ids t = some d) (e' : link T ids t' = some d) : t = t' := by
  obtain ⟨id, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨id', e3, e4⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨rfl, a, b⟩ := chainAt_inj h e2 e4
  obtain ⟨l1, k1⟩ := List.getElem?_eq_some_iff.1 e1
  obtain ⟨l2, k2⟩ := List.getElem?_eq_some_iff.1 e3
  exact Prod.ext (nd.getElem_inj_iff.1 (k1.trans k2.symm)) (Prod.ext a b)
theorem link_idxOf {id msg l d} (h : id ∈ ids) (e : chainAt T id msg l = some d) : link T ids (ids.idxOf id, msg, l) = some d := by
  rw [link, List.getElem?_idxOf h]; exact e

theorem names_iff {x z} : Names T ids x z ↔ ∃ d, link T ids (tr3 x.1) = some d ∧ z = lockInp d x.2.1 x.2.2 := by
  simp only [Names, link, tr3, Option.mem_def, Option.bind_eq_some_iff]
  exact ⟨fun ⟨id, a, d, b, c⟩ => ⟨d, ⟨id, a, b⟩, c⟩, fun ⟨d, ⟨id, a, b⟩, c⟩ => ⟨id, a, d, b, c⟩⟩
theorem lockInp_inj [Wide] (hN : N ≤ 1024) {d d' : Bytes} {j j' : Fin N} {g g'} (h : lockInp d j g = lockInp d' j' g') :
    d = d' ∧ j = j' ∧ g = g' := by
  simp only [lockInp, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
  have := j.2
  have := j'.2
  refine ⟨h.1, Fin.ext (le_inj (n := 4) (by omega) (by omega) h.2.1), ?_⟩
  rw [← elem_coords g, List.ofFn_injective (three_inj h.2.2), elem_coords]
theorem Names.mono {x z} (n : Names T ids x z) (h : Grows T T₂) (h' : ids <+: ids₂) : Names T₂ ids₂ x z := by
  obtain ⟨d, e, rfl⟩ := names_iff.1 n
  exact names_iff.2 ⟨d, link_mono h h' e, rfl⟩
theorem Names.right {x z z'} (n : Names T ids x z) (n' : Names T ids x z') : z = z' := by
  obtain ⟨d, e, rfl⟩ := names_iff.1 n
  obtain ⟨d', e', rfl⟩ := names_iff.1 n'
  rw [Option.some.inj (e.symm.trans e')]
theorem Names.left [Wide] (hN : N ≤ 1024) (h : NoClash T) (nd : ids.Nodup) {x x' z} (n : Names T ids x z) (n' : Names T ids x' z) :
    x = x' := by
  obtain ⟨d, e, rfl⟩ := names_iff.1 n
  obtain ⟨d', e', k⟩ := names_iff.1 n'
  obtain ⟨rfl, a, b⟩ := lockInp_inj hN k
  exact Prod.ext (tr3_inj (link_inj h nd e e')) (Prod.ext a b)

/-- Reading keeps what the table holds, and leaves the chain in it. -/
theorem look_grows {z : Point} {r} (hr : r ∈ (lawOf (look z T)).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  rw [look_eq, lawOf_peek] at hr
  obtain ⟨e, k⟩ := mem_ro _ hr
  refine ⟨fun y w t => ?_, by rw [e, update_self]⟩
  rw [e]
  by_cases c : Point.dig y = z
  · subst c; rw [update_self, k w t]
  · rwa [update_of_ne c]
theorem chain_found {id msg} : ∀ {l} {T : Table N}, ∀ r ∈ (lawOf ((chain id msg l).serve look T)).support, chainAt r.2 id msg l = some r.1
  | [], T, r, hr => by
    simp only [chain, serve_seq, serve_call, serve_pure, lawOf, law_seq, PMF.mem_support_bind_iff, Env.law_pure,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    simp only [chainAt, (look_grows hy).2, Option.map_some]
  | a :: l, T, r, hr => by
    simp only [chain, serve_seq, serve_call, serve_pure, lawOf, law_seq, PMF.mem_support_bind_iff, Env.law_pure,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨c, hc, y, hy, rfl⟩ := hr
    simp only [chainAt, chainAt_mono (look_grows hy).1 (chain_found c hc), Option.bind_some, (look_grows hy).2, Option.map_some]

/-- The calls that read a digest, and those that read `G`. -/
def isDig : Point → Bool | .dig _ => true | _ => false
def isLock : Point → Bool | .head z => decide (z.1 = label "lock") | _ => false
theorem chain_reads {id msg} : ∀ l, (chain (N := N) id msg l).Calls isDig (l.length + 1) ∧ (chain (N := N) id msg l).Calls isLock 0
  | [] => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
  | a :: l => ⟨Prog.Calls.bind (chain_reads l).1 fun _ => ⟨le_rfl, fun _ => trivial⟩,
      Prog.Calls.bind (b := 0) (chain_reads l).2 fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem padFrom_spares {key j d} {o : Point → Bool} (h1 : ∀ z : Inp, z.1 = label "pad" → o (.head z) = false) (h2 : ∀ z, o (.tail z) = false) :
    ∀ l, (padFrom (N := N) key j d l).Calls o 0
  | [] => trivial
  | i :: l => Prog.Calls.bind (b := 0) (Prog.Calls.call_zero (h1 _ rfl) 0) fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.call_zero (h2 _) 0)
      fun _ => Prog.Calls.bind (b := 0) (padFrom_spares h1 h2 l) fun _ => Prog.Calls.pure _ 0
theorem padFrom_dig {key j d} (l) : (padFrom (N := N) key j d l).Calls isDig 0 := padFrom_spares (fun _ _ => rfl) (fun _ => rfl) l
theorem padFrom_lock {key j d} (l) : (padFrom (N := N) key j d l).Calls isLock 0 :=
  padFrom_spares (fun z h => by simp only [isLock, h]; decide) (fun _ => rfl) l
/-- Reading a table calls no host. -/
theorem serve_look {α σ Q : Type} {R : Q → Type} (p : Reading N α) (T : Table N) (h : (x : Q) → σ → Pg (R x × σ)) (m : σ) :
    (p.serve look T : Prog Q R _).serve h m = (·, m) <$> (p.serve look T : Pg _) := by
  have one (z : Point) (T : Table N) : (look z T : Prog Q R _).serve h m = (·, m) <$> (look z T : Pg _) := by
    unfold look; cases T z <;> rfl
  induction p using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih => simp only [serve_seq, serve_call, one, bind_map_left, ih, _root_.map_bind]
end Refine.GyreHelped
