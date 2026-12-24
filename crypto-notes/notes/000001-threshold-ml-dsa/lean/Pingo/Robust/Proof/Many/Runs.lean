import Pingo.Robust.Proof.Many.Side
import Pingo.Robust.Proof.Many.Lasting
import Pingo.Robust.Proof.Disputes.Runs
/-! Tools for the witnesses on many sets and records: a program under one name, and runs under lasting keys on a toy scheme. -/
noncomputable section
namespace Pingo.Robust.Proof.Many
open Finset Function Classical Common

section Names
variable {ι Q σ α : Type} {R : Q → Type}
/-- A program whose calls all go to the host with the name `i`. -/
def atName (i : ι) (p : Prog Q R α) : Prog (ι × Q) (fun x => R x.2) α := p.via fun x => call (R := fun x : ι × Q => R x.2) (i, x)

lemma atName_calls (i : ι) {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : Law.Calls o p m) : Law.Calls (fun x => o x.2) (atName i p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

lemma lawWith_atName [Fintype ι] (start : ι → PMF σ) (answer : ι → (x : Q) → σ → PMF (R x × σ)) (i : ι) (p : Prog Q R α) (s : ι → σ) :
    lawWith (sideBySide start answer).answer (atName i p) s = (lawWith (answer i) p (s i)).map fun r => (r.1, update s i r.2) := by
  induction p generalizing s with
  | ret a => simp only [atName, Prog.via, lawWith, PMF.pure_map, update_eq_self]; rfl
  | draw l k ih => exact (congrArg _ (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun r => (ih ..).trans ?_)) (PMF.map_bind ..).symm)
    simp only [update_self, update_idem]
    rfl
end Names

open Pair Pair.World Disputes
variable {N : ℕ} {S : Setting N} {W : World S} {K α : Type} {kid : S.Question → K} {keep : Option W.Record → W.Record → Option W.Record} {κ : K}
  {b b' b'' : plain.Book N} {ρ : K → Option W.Record} {s : W.State} {r : W.Record} {q : S.Question} {e : Bool} {cl pa : List (S.Question × Bool)}
abbrev Player (W : World S) (K : Type) := Prog (Empty ⊕ K × W.Act plain) (Two Nothing fun _ => Answer S plain)
/-- One act, under a name. -/
def actAt (κ : K) (x : W.Act plain) : Player W K (Answer S plain) := call (R := Two Nothing fun _ => Answer S plain) (.inr (κ, x))
/-- The rule of the game for records: the first one under a name stays. -/
abbrev stays (o : Option W.Record) (r : W.Record) : Option W.Record := o.or (some r)

variable (W kid keep) in
/-- The parties, with the rule `keep` for a record under a name. -/
def keeping : (x : Empty ⊕ K × W.Act plain) → (K → Option W.Record) × W.State →
    Code plain N Nothing (Two Nothing (fun _ => Answer S plain) x × (K → Option W.Record) × W.State)
  | .inr (κ, .record r), s => pure (.refused, update s.1 κ (keep (s.1 κ) r), s.2)
  | x, s => W.lasting kid x s
variable (W kid keep) in
/-- The game with these parties. -/
def playsBy (B : Player W K (Cert S plain)) : Code plain N Nothing (Cert S plain × ((K → Option W.Record) × W.State) × Prop) := do
  let (c, s) ← B.serve (keeping W kid keep) (fun _ => none, ⟨none, [], []⟩)
  pure (c, s, ← service (.check (S.party c.q c.e) (W.last c.q c.e c.k c.t) c.σ))
theorem playsBy_stays (B : Player W K (Cert S plain)) : playsBy W kid stays B = W.plays kid B := by
  rw [playsBy, show keeping W kid stays = W.lasting kid by
    funext x s
    rcases x with y | ⟨κ, _ | _ | _ | _ | _⟩ <;> rfl]
  rfl

theorem acts {x y u u'} {k : Answer S plain → Player W K α} {a} (one : Clean (keeping W kid keep (.inr (κ, x)) u) b (y, u') b')
    (rest : Clean ((k y).serve (keeping W kid keep) u') b' a b'') : Clean ((actAt κ x >>= k).serve (keeping W kid keep) u) b a b'' := one.bind rest
theorem keysAt {u} : Clean (keeping W kid keep (.inr (κ, .keys)) u) b (.keys fun _ => (), u) b := .keys .ret
theorem secretAt {u i} (h : i ∈ W.corrupt) : Clean (keeping W kid keep (.inr (κ, .secret i)) u) b (.secret (), u) { b with shown := insert i b.shown } :=
  (secret (test := id) h).map _
theorem recordAt : Clean (keeping W kid keep (.inr (κ, .record r)) (ρ, s)) b (.refused, update ρ κ (keep (ρ κ) r), s) b := .ret
theorem stepAt {x y s'} (h : ρ (kid x.question) = some r) (one : Clean (W.ends (RG := Nothing) r x s) b (y, s') b') :
    Clean (keeping W kid keep (.inr (κ, .step x)) (ρ, s)) b (y, ρ, s') b' := by
  simp only [keeping, World.lasting, h, Option.elim_some]
  exact one.map _
theorem complainAt (h : ρ (kid q) = some r) (st : r.Stands q true) : Clean (keeping W kid keep (.inr (κ, .step (.complain q))) (ρ, ⟨none, cl, pa⟩)) b
    (.signed (some (some (W.claim q true))), ρ, ⟨none, (q, true) :: cl, pa⟩) (signed b (S.party q true) (W.claim q true)) := by
  refine stepAt h ?_
  simp only [ends, if_pos st]
  exact .sign .ret
theorem ownerAt {σ} (h : ρ (kid q) = some r) (st : r.Stands q false) (c : Clean (service (.check (S.party q true) (W.claim q true) σ)) b True b) :
    Clean (keeping W kid keep (.inr (κ, .step (.gate q false σ))) (ρ, ⟨none, cl, pa⟩)) b
      (.signed (some (some (W.claim q false))), ρ, ⟨none, (q, false) :: cl, (q, false) :: pa⟩) (signed b (S.party q false) (W.claim q false)) := by
  refine stepAt h (c.bind ?_)
  rw [if_pos ⟨st, nofun, trivial⟩]
  exact .sign .ret
theorem otherAt {σ} (h : ρ (kid q) = some r) (st : r.Stands q true) (m : (q, true) ∈ cl)
    (c : Clean (service (.check (S.party q false) (W.claim q false) σ)) b True b) :
    Clean (keeping W kid keep (.inr (κ, .step (.gate q true σ))) (ρ, ⟨none, cl, pa⟩)) b
      (.value (S.base q + S.sum q (r.own q true) 0 (S.count q)), ρ, ⟨none, cl, (q, true) :: pa⟩) b := by
  refine stepAt h (c.bind ?_)
  rw [if_pos ⟨st, fun _ => m, trivial⟩]
  exact .ret
theorem opensAt {k} (h : ρ (kid q) = some r) (m : (q, e) ∈ pa) (hk : k < S.count q) :
    Clean (keeping W kid keep (.inr (κ, .step (.opens q e k))) (ρ, ⟨none, cl, pa⟩)) b
      (.opened (r.setting.opening q (r.own q e) k) (some (some (truth r q e k))), ρ, ⟨none, cl, pa⟩) (signed b (S.party q e) (truth r q e k)) := by
  refine stepAt h ?_
  simp only [ends]
  rw [if_pos ⟨m, hk⟩]
  exact .sign .ret
theorem played {B : Player W K (Cert S plain)} {c : Cert S plain} {u ok} (run : Clean (B.serve (keeping W kid keep) (fun _ => none, ⟨none, [], []⟩)) (book N) (c, u) b)
    (last : Clean (service (.check (S.party c.q c.e) (W.last c.q c.e c.k c.t) c.σ) : Code plain N Nothing _) b ok b) :
    Clean (playsBy W kid keep B) (book N) (c, u, ok) b :=
  run.bind (.bind last .ret)

end Pingo.Robust.Proof.Many
