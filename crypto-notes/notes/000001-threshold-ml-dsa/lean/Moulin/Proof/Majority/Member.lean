import MoulinUnaided.Proof.Majority.Deal
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {α β : Type}

structure Body (G : Setup) where
  (cells : Fin 192 → Cell → Fp := 0) (vals : List Fp := []) (y : Party G → Fin 6 → Fp := 0) (coin : Party G → F4 := 0)
  (sums : Sums := 0) (deal : Party G → Dealing → Fp := 0) (last : Fin 3 → F4 := 0)
inductive Echo | one | two | four | gate
inductive Lists | none | said | coin
structure Sent (G : Setup) where
  (body : Own G → Body G := fun _ => {}) (echo : Option Echo := none) (lists : Lists := .none)
structure Got (G : Setup) where (body : Body G) (g : Coin)
inductive Flow (G : Setup) (β : Type) | done (b : β) | fail | fly (m : Sent G) (k : Got G → Flow G β)
def Flow.bind : Flow G α → (α → Flow G β) → Flow G β
  | done a, f => f a
  | fail, _ => fail
  | fly m k, f => fly m fun r => (k r).bind f
instance : Monad (Flow G) := { pure := .done, bind := Flow.bind }
def flight (m : Sent G) : Flow G (Got G) := .fly m .done
def require (p : Prop) : Flow G Unit := if p then .done () else .fail
structure Kept (G : Setup) where
  (out : Option Results) (h : Heard G) (cells : Fin 192 → Cell → Fp) (seen : List (Form × Fp)) (last : Own G → Fin 3 → F4)
variable (P : Plan G) (t : Task G) (j : Party G)

def Plan.shows : Rounds G β → Heard G → List (Form × Fp) → Flow G (β × Heard G × List (Form × Fp))
  | .done b, h, seen => .done (b, h, seen)
  | .step toss say v k, h, seen => let tells := say ∧ j ∈ t.new
    .fly { body := fun o => { vals := v.map (shareOf t j (P.shares t j o))
                              y := if tells then Pi.single j (said h.g o.given) else 0 }
           echo := if toss then some .four else none, lists := if tells then .said else .none } fun r =>
      if v.length ≤ r.body.vals.length then
        let h' : Heard G := ⟨if toss then r.g else h.g, if say then r.body.y else h.y, r.body.vals⟩
        shows (k h') h' (seen ++ v.zip r.body.vals)
      else .fail
def Plan.shown (cells : Fin 192 → Cell → Fp) (seen : List (Form × Fp)) : List (Form × Fp) :=
  P.squares.map (fun p => (one (.inr p), cells p.1 p.2)) ++ seen
def Plan.listing (v : ℕ) (e : Option Echo) : Flow G F4 :=
  .fly { body := fun o => { coin := if j ∈ dealers t then Pi.single j ((P.points t j o).coin v) else 0 }
         echo := e, lists := if j ∈ dealers t then .coin else .none } fun r => (listedValue t r.body.coin).elim .fail .done
def summing (f : Own G → Sums) : Flow G Sums := .fly { body := fun o => { sums := f o } } fun r => .done r.body.sums
def Plan.check (l : List (Form × Fp)) : Flow G (Own G → Fin 3 → F4) := do
  let a := P.points t j
  let r₀ ← P.listing t j 0 none
  let τ₂ ← summing fun o => o.weighted t j P.second (·.2.1) (P.second.masked (P.claim1 (a o) l r₀) (a o).mask2)
  let r₁ ← P.listing t j 1 (if t.to.isSome then some .two else none)
  let τ₄ ← summing fun o => o.weighted t j P.fourth (·.2.2) (P.fourth.masked (P.claim3 (a o) l r₀ τ₂ r₁) (P.mask4 (a o)))
  let r₂ ← P.listing t j 2 none
  require (∀ n ∈ Icc 1 P.k2, r₂ ≠ (n : F4))
  pure fun o => if j ∈ dealers t then let c := P.claim5 (a o) l r₀ τ₂ r₁ τ₄ r₂; ![c.x 0, c.y 0, c.z] else 0
def Plan.member : Flow G (Kept G) := do
  let _ ← flight {}
  let _ ← flight { body := fun o => { deal := P.entry t j o } }
  let r₃ ← flight { body := fun o => { cells := fun p c => if (p, c) ∈ P.squares then P.shares t j o (.inr (p, c)) else 0 }
                    echo := some .one }
  let (some out, h, seen) ← P.shows t j (P.run r₃.body.cells) ⟨0, 0, []⟩ [] | Flow.fail
  let last ← P.check t j (P.shown r₃.body.cells seen)
  pure ⟨some out, h, r₃.body.cells, seen, last⟩
def newcomer (ρ : ℕ) : Flow G (Kept G) := do
  let _ ← flight {}; let _ ← flight {}; let _ ← flight { echo := some .one }
  let r₄ ← flight { echo := some .four }
  let r₅ ← flight { body := fun o => { y := Pi.single j (said r₄.g o.given) }, lists := .said }
  require (OnePolynomial ρ (vec r₅.body.vals) r₅.body.y)
  let _ ← flight {}; let _ ← flight {}; let _ ← flight {}; let _ ← flight {}; let _ ← flight {}
  pure ⟨none, ⟨r₄.g, r₅.body.y, []⟩, 0, [], 0⟩
end Moulin.Engine.Maj
