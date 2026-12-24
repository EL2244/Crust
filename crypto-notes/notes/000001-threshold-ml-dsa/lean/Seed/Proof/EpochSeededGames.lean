import Seed.Proof.EpochSeededBase
/-! # The games between the hops, as hosts of the adversary's calls -/
noncomputable section
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
variable {w : World} {Φ : Type}

theorem exec_via {Q Q' σ α : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q') → σ → A' x × σ)
    (f : (x : Q) → Prog Q' A' (A x)) (p : Prog Q A α) (s : σ) :
    exec h (p.via f) s = exec (fun x s => exec h (f x) s) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact (exec_bind (f x) _ s).trans (ih _ _)
theorem only_via {Q Q' α : Type} {A : Q → Type} {A' : Q' → Type} {f : (x : Q) → Prog Q' A' (A x)}
    (hf : ∀ x, Only (fun _ => True) (f x)) {p : Prog Q A α} (hp : Only (fun _ => True) p) :
    Only (fun _ => True) (p.via f) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact hp.elim
  | ask x k ih => exact (hf x).bind fun a => ih a (hp.2 a)

variable (w Φ) in
abbrev Own := (w.Pr → Φ) × (w.Pr → w.Name → w.Bs) × w.Oracles Φ
variable (w Φ) in
abbrev All := (w.Seeds × w.KeysDraws) × Own w Φ
variable (w) in
abbrev St := (Option w.Run × Bool) × w.State
variable (w) in
abbrev Hosts := Option w.Run → (x : w.Inner) → w.State → x.Reply × w.State
def next (h : Hosts w) : w.Seeded Φ → St w → St w
  | .play x, u => (outer (h u.1.1) x u).2
  | .seedOf π, u => (u.1, onGame (.bared π) :: u.2.1, u.2.2)
  | _, u => u
def stAt (h : Hosts w) (xs : List (w.Seeded Φ)) : St w := xs.foldr (next h) ((none, false), ([], {}))
/-- The answer on the state u, with a for phase seeds, b for their fruit and c for a seed that is shown. -/
def shell (h : Hosts w) (a : w.S × Zp × w.Gs → Φ) (b : w.S × Zp × Φ → w.Ss × (w.Name → w.Bs)) (c : w.Pr → Option Φ)
    (u : St w) : (x : w.Seeded Φ) → x.Reply
  | .play x => (outer (h u.1.1) x u).1
  | .phase s i v => a (s, i, v)
  | .key s i v => (b (s, i, v)).1
  | .batch s i v n => if u.1.1 = none then none else some ((b (s, i, v)).2 n)
  | .seedOf π => c π
def hosts (seeds : Bool) (ψ : w.Pr → w.Ss) (d : w.SeedDraws) (e : w.KeysDraws) (X : w.Pr → w.Name → w.Bs) : Hosts w :=
  fun r => host seeds (phaseKeys ψ) ψ d (reseed e (batchSeeds e X r))
def shown (B : Finset w.Pr) (φ : w.Pr → Φ) (π : w.Pr) : Option Φ := if π ∈ B then some (φ π) else none
/-- The first process at the address that is in B and whose seed under g is the address's. -/
def seek {G : Type} (B : Finset w.Pr) (g : w.Pr → G) (a : w.S × Zp × G) : Option w.Pr :=
  (atPoint a.1 a.2.1).find? fun π => π ∈ B ∧ g π = a.2.2

variable (seeds : Bool)
abbrev realHosts (y : (w.Seeds × w.KeysDraws) × w.Oracles Φ) : Hosts w :=
  hosts seeds (fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2 y.1.2 fun π => (fruit y.1.1.2 y.2 π).2
def realRep (y : (w.Seeds × w.KeysDraws) × w.Oracles Φ) (xs : List (w.Seeded Φ)) : (x : w.Seeded Φ) → x.Reply :=
  let u := stAt (realHosts seeds y) xs
  shell (realHosts seeds y) y.2.1 y.2.2
    (shown (bk (phaseKeys fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2 u.2.1).exposedTail (phaseSeeds y.1.1.2 y.2)) u
/-- The answers with drawn seeds, where A and B hold the processes that are exposed, and exposed for tails. -/
def midAt (h : Hosts w) (A B : Finset w.Pr) (ω : All w Φ) (u : St w) : (x : w.Seeded Φ) → x.Reply :=
  shell h (fun a => ((seek A ω.1.1.2.2.1 a).map ω.2.1).getD (ω.2.2.2.1 a))
    (fun a => ((seek B ω.2.1 a).map fun π => (ω.1.1.1 π, ω.2.2.1 π)).getD (ω.2.2.2.2 a)) (shown B ω.2.1) u
abbrev midHosts (ω : All w Φ) : Hosts w := hosts seeds ω.1.1.1 ω.1.1.2 ω.1.2 ω.2.2.1
abbrev midSt (ω : All w Φ) (xs : List (w.Seeded Φ)) : St w := stAt (midHosts seeds ω) xs
abbrev midBook (ω : All w Φ) (xs : List (w.Seeded Φ)) := bk (phaseKeys ω.1.1.1) ω.1.1.2 (midSt seeds ω xs).2.1
def midRep (ω : All w Φ) (xs : List (w.Seeded Φ)) : (x : w.Seeded Φ) → x.Reply :=
  midAt (midHosts seeds ω) (midBook seeds ω xs).exposed (midBook seeds ω xs).exposedTail ω (midSt seeds ω xs)

theorem mem_atPoint {a : w.S} {i : Zp} {π : w.Pr} : π ∈ atPoint a i ↔ w.seed.attempt π = a ∧ w.seed.point π = i := by
  simp [atPoint]
theorem seek_some {G : Type} {B : Finset w.Pr} {g : w.Pr → G} {a π} (h : seek B g a = some π) :
    (w.seed.attempt π, w.seed.point π, g π) = a ∧ π ∈ B := by
  have h1 := mem_atPoint.1 (List.mem_of_find?_eq_some h)
  have h2 : π ∈ B ∧ g π = a.2.2 := of_decide_eq_true (List.find?_some (p := fun π => decide (π ∈ B ∧ g π = a.2.2)) h)
  exact ⟨Prod.ext h1.1 (Prod.ext h1.2 h2.2), h2.1⟩
theorem seek_none {G : Type} {B : Finset w.Pr} {g : w.Pr → G} {a} (h : seek B g a = none) (π)
    (e : (w.seed.attempt π, w.seed.point π, g π) = a) : π ∉ B := fun c => by
  subst e
  exact List.find?_eq_none.1 h π (mem_atPoint.2 ⟨rfl, rfl⟩) (decide_eq_true ⟨c, rfl⟩)
theorem seek_congr {G : Type} {B : Finset w.Pr} {g g' : w.Pr → G} (h : ∀ π ∈ B, g' π = g π) (a) :
    seek B g' a = seek B g a := congrArg (List.find? · _) (funext fun π => decide_eq_decide.2
      (and_congr_right fun c => by rw [h π c]))
/-- The session's calls only grow. -/
theorem stAt_suffix {h : Hosts w} (hh : ∀ r u σ, σ.1 <:+ (h r u σ).2.1) {xs ys : List (w.Seeded Φ)} (e : ys <:+ xs) :
    (stAt h ys).2.1 <:+ (stAt h xs).2.1 := by
  induction xs with
  | nil => rw [List.suffix_nil.1 e]
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 e with rfl | e
    · exact List.suffix_rfl
    refine (ih e).trans ?_
    cases x with
    | play x =>
      exact exec_inv (h := h (stAt h xs).1.1) (I := fun σ : w.State => (stAt h xs).2.1 <:+ σ.1)
        (fun u _ σ i => i.trans (hh _ u σ)) (only_all x _) List.suffix_rfl
    | seedOf π => exact List.suffix_cons _ _
    | _ => exact List.suffix_rfl

variable [Fintype Φ] [Nonempty Φ]
instance : Fintype (All w Φ) := .ofFinite _
instance : Nonempty (All w Φ) := ⟨(choice inferInstance, choice inferInstance)⟩
theorem sPlay_eq (𝒜 : w.SAdversary Φ) (E) : sPlay seeds 𝒜 E = (Tree.prob (realRep seeds) 𝒜
    fun a y xs => E a y.1.2 (stAt (realHosts seeds y) xs).2.2).toReal := by
  have one : ∀ (y : (w.Seeds × w.KeysDraws) × w.Oracles Φ) x (u : St w),
      let o := exec (deepHost y.1.1.2 y.2 seeds y.1.2) (outerS x u.1) u.2
      o.1.1 = shell (realHosts seeds y) y.2.1 y.2.2 (shown (bk (phaseKeys fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2
        u.2.1).exposedTail (phaseSeeds y.1.1.2 y.2)) u x ∧ (o.1.2, o.2) = next (realHosts seeds y) x u := by
    intro y x u
    cases x with
    | play x => simp only [outerS, exec_via]; exact ⟨rfl, rfl⟩
    | batch a i v n => simp only [outerS, shell]; split_ifs <;> exact ⟨rfl, rfl⟩
    | seedOf π =>
      have e1 : (deepHost y.1.1.2 y.2 seeds y.1.2 (.inner u.1.1 (.seed (onGame (.bared π)))) u.2).1 = some (decide (π ∈
        (bk (phaseKeys fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2 u.2.1).exposedTail)) := if_neg id
      simp only [outerS, exec_bind, deep, exec_call, e1, shell, shown]
      by_cases c : π ∈ (bk (phaseKeys fun π => (fruit y.1.1.2 y.2 π).1) y.1.1.2 u.2.1).exposedTail
      · rw [if_pos (by simp [c]), if_pos c]; exact ⟨rfl, rfl⟩
      · rw [if_neg (by simp [c]), if_neg c]; exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  refine (chance_served _ _ outerS (fun x s => ?_) (none, false) Prod.fst 𝒜 _).trans ?_
  · cases x with
    | play x => exact only_via (fun _ => only_call trivial) (only_all x s)
    | batch => exact only_ite _ trivial ((only_call trivial).map _)
    | seedOf => exact (only_call trivial).bind fun _ => only_ite _ ((only_call trivial).map _) trivial
    | _ => exact (only_call trivial).map _
  have st : ∀ (y : (w.Seeds × w.KeysDraws) × w.Oracles Φ) xs, run (fun x (u : St w) =>
      let o := exec (deepHost y.1.1.2 y.2 seeds y.1.2) (outerS x u.1) u.2; (o.1.1, o.1.2, o.2))
        ((none, false), ([], {})) xs = stAt (realHosts seeds y) xs := fun y xs =>
    congrArg (List.foldr · _ xs) (funext₂ fun x u => (one y x u).2)
  simp only [st]
  congr 2
  funext y xs x
  exact (one y x _).1
end Seed.EpochReal.World.Grow
