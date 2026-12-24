import Runs.More
import Runs.Before
import Params
/-! Single calls: reveals, replies and constant time. -/
namespace MlDsa.Signer.Free
open Processor Lang
open OnProgram (entry fine)
attribute [local irreducible] Fips.keyGen Fips.sign Fips.signMu Fips.verify Spec.exec

theorem reveals (l : List (List Nat)) (a b : Bytes) :
    (l.map Ev.reveal ++ [.reply a b] : Lang.Events).filter (· matches .reveal _) = l.map .reveal := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (Ev.reveal x :: ·) ih
/-- **Each call ends with the reveals of the specification and the reply that f gives.** -/
theorem told (i : Bool) {e ins} (h : Fit e ins) {f : Orc (Bytes × Bytes)} {r} (g : Gives keccakOracle f r) {l : List (List Nat)}
    (m : marks keccakOracle (entry e) ins = l.map .reveal ++ [.reply r.1 r.2]) :
    Ends.Computes (signer entry i) entry e ins (do
      let l ← Spec.exec e ins
      let r ← f
      pure (l.filter (· matches .reveal _) ++ [.reply r.1 r.2])) :=
  Ends.computes (OnBinary.carried i) ((fine.refines _ e ins h).bind (g.bind (by rw [m, reveals]; rfl))) m
theorem refuses (i quick ext : Bool) (M sk rnd : Bytes) (h : sk.length ≠ Params.skBytes ∧ rnd.length = 32) :
    Ends.Computes (signer entry i) entry (.sign quick ext) [[], M, sk, rnd] (pure [.reply [] []]) :=
  have m := OnBinary.marks_refused keccakOracle M sk rnd h.2 h.1 quick ext
  Ends.computes (OnBinary.carried i) m (l := []) m
theorem verify (i : Bool) (pk M σ : Bytes) (h : IsBytes pk ∧ IsBytes M ∧ IsBytes σ) :
    Ends.Computes (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) () [pk, M, σ, []]
      ((Fips.verify pk M σ).map fun r => (if Params.readable pk M σ then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []]) := by
  obtain ⟨r, g, m⟩ := OnProgram.verify_is keccakOracle pk M σ h
  refine Ends.computes (verifier i) (m ▸ g.map _) (l := if Params.readable pk M σ then [σ] else [])
    (a := [if r = some true then 1 else 0]) (b := []) (m.trans ?_)
  split <;> rfl
/-- **Constant time**, up to the first reveal or reply that differs. -/
theorem alike (i : Bool) (O : Oracle) (e : Entry) (P : Place) (M sk sk' r r' : Bytes) (junk junk' : State → State) (s s' : State)
    (l l' : Lang.Events) (k : Nat) :
    let ins := [[], M, sk, r]
    let ins' := [[], M, sk', r']
    let c := (signer entry i).call entry e P ins junk
    let c' := (signer entry i).call entry e P ins' junk'
    let Same (R R' : Lang.Events → Prop) := ∃ u u', R u ∧ R' u' ∧ Ends.before k (u.map outside) = Ends.before k (u'.map outside)
    Fit e ins → Fit e ins' → (c true).Ready s ins → (c' true).Ready s' ins' → Gives O (Spec.exec e ins) l → Gives O (Spec.exec e ins') l' →
    (l.map outside).take k = (l'.map outside).take k → Same ((c true).Runs O s) ((c' true).Runs O s') ∧
      (∀ π, O = Sponge.sponge π → Same ((c true).RunsOn (OnBinary.place i) π s) ((c' true).RunsOn (OnBinary.place i) π s')) ∧
      (O = keccakOracle → Same ((c false).Runs O s) ((c' false).Runs O s')) := by
  intro ins ins' c c' Same f f' a a' g g' same
  have hl : sk.length = sk'.length ∧ r.length = r'.length := by
    cases e with
    | keygen =>
      obtain ⟨_, x, y, -⟩ := f
      obtain ⟨_, x', y', -⟩ := f'
      simp only [ins, ins', List.cons.injEq] at x x'
      rw [x.2.2.1, x'.2.2.1, x.2.2.2.1, x'.2.2.2.1]; exact ⟨rfl, y.trans y'.symm⟩
    | sign => exact ⟨(OnProgram.fit_sign f).1.trans (OnProgram.fit_sign f').1.symm, (OnProgram.fit_sign f).2.2.trans (OnProgram.fit_sign f').2.2.symm⟩
  have n : Ev.fault ∉ trace O (entry e) ins := fun m => OnProgram.no_fault O f (List.mem_filter.2 ⟨m, rfl⟩)
  have n' : Ev.fault ∉ trace O (entry e) ins' := fun m => OnProgram.no_fault O f' (List.mem_filter.2 ⟨m, rfl⟩)
  rw [g.unique (fine.refines O e ins f), g'.unique (fine.refines O e ins' f')] at same
  have S := Ends.simulated (OnBinary.carried i) fine.checked
  obtain ⟨u, p, q⟩ := (S e P [] M sk r junk s O a).1 n
  obtain ⟨u', p', q'⟩ := (S e P [] M sk' r' junk' s' O a').1 n'
  have quiet : ∀ t : Lang.Events, ∀ x ∈ (noLeak t).map outside, x.isLeak = false := fun t x m => by
    obtain ⟨y, w, rfl⟩ := List.mem_map.1 m
    have := (List.mem_filter.1 w).2
    cases y <;> first | rfl | cases this
  have z : Ends.before k (u.map outside) = Ends.before k (u'.map outside) := by
    rw [q, q', hl.1, hl.2]
    exact Ends.before_feed _ (Ends.before_sim O _ same (quiet _) (quiet _))
  have by_ : ∀ G, Ends.before k ((replace G u).map outside) = Ends.before k ((replace G u').map outside) := fun G => by
    rw [map_replace, map_replace, Ends.before_replace, Ends.before_replace, z]
  refine ⟨⟨u, u', p, p', z⟩, ?_, ?_⟩
  · rintro π rfl
    obtain ⟨w, v, x, y, rfl⟩ := (over i).1 π e P ins junk s a n
    obtain ⟨w', v', x', y', rfl⟩ := (over i).1 π e P ins' junk' s' a' n'
    cases y.unique p
    cases y'.unique p'
    exact ⟨_, _, x, x', by_ _⟩
  · rintro rfl
    obtain ⟨w, v, x, y, rfl⟩ := (carried i).2.1 e P ins junk s keccakOracle a n
    obtain ⟨w', v', x', y', rfl⟩ := (carried i).2.1 e P ins' junk' s' keccakOracle a' n'
    cases y.unique p
    cases y'.unique p'
    exact ⟨_, _, x, x', by_ _⟩
end MlDsa.Signer.Free
