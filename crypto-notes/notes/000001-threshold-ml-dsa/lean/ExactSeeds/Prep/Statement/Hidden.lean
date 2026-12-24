import ExactSeeds.Prep.Statement.Ideal
/-! # What the preparation hides

By the definitions, the values that a batch draws or carries leave the preparation as points in results and at a spoil. The claims
below speak of the preparation alone, under an environment that makes neither call on any path. One result or one spoil under any
name ends them, and the simulator of `Realizes` has such paths. So they cannot be chained with `Realized`, and no claim says what
stays hidden beside results or after a spoil of another batch. -/
noncomputable section
namespace ExactSeeds.Prep
open Classical Common Batch
open SeedEngine (Setting)
open SeedEngine.Setting (User)

/-- **The call `look` reads no carried or drawn value.** Its answer stays the same under other values of batches, hidden streams,
carried values, values of outputs and results. -/
def Blind : Prop := ∀ (G : Setting) [G.Chosen] (M : G.Program → G.Matching) (N : ℕ) (L : Reading G N) (B : Batch.Program N) (A : Mat)
    (ρ : Rule) (s : G.Func) v v' (hid : G.Dg → G.Stream) (car : G.Dg → G.Cars)
    (made : G.Dg → (k : G.S) → G.Out k → Option (Option G.Address × (G.kind k).P)) (out : G.H → ℕ → G.Result),
  let s' : G.Func := { s with
    hid := hid
    records := fun rid => (s.records rid).map fun R => { R with car := car rid }
    made := fun g => (s.made g).map fun _ => made g
    stand := fun i n => match s.stand i n with | .passed _ => .passed (out i n) | y => y }
  Prod.fst <$> preparing M L B A ρ .look (s, v) = Prod.fst <$> preparing M L B A ρ .look (s', v')
/-- **Without results and spoils no value shows.** The view of an environment that reads no result and spoils no batch has the same
distribution under each matrix, each sorting, and each way to read requests, carried parts and values of outputs, if the same
public values name the same parts. So it is the view of a preparation that draws nothing and hands out zeros. -/
def Hidden : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (N : ℕ) (L L' : Reading G N)
    (B B' : Batch.Program N) (A A' : Mat) (ρ : Rule), L.gives = L'.gives →
  ∀ (α : Type) (E : Prog (G.User ⊕ Ask G ρ) (Two (User.Ans G) Ask.Ans) α),
    E.Calls (fun | .inl (.result ..) | .inr (.spoil _) => true | _ => false) 0 →
    (preparation X M L B A ρ).law E = (preparation X M L' B' A' ρ).law E
end ExactSeeds.Prep
