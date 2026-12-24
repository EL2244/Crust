import Moulin.Proof.Majority.Game
import Moulin.Proof.Majority.Link.Key
open Common.Coin
noncomputable section
namespace Moulin.Engine.Maj.Dig
open Classical Finset Moulin.Engine.Maj.Keys
open _root_.Common (ofCoins Two Tab)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long σ I Q α : Type} {R : Q → Type}

inductive Deed (G : Setup) (It O : Type)
  | start (j : Party G) (t : Task G) | reply (c : ℕ) (r : Common G) (p : Private G)
  | gate (c : ℕ) (l : Party G → Fin 3 → F4) (rid : Piece) | net (r : ℕ) (j : Party G) (x : It) | relay (r : ℕ) (j : Party G) (L : List It)
  | turn (c : ℕ) (x : It) | other (y : O)
structure View (G : Setup) (It : Type) where
  (runs : List (Party G × Digest G × Option Echo)) (items : ℕ → Party G → List It) (waves : List (Party G × ℕ × List It))
abbrev Pairs (G : Setup) (V : Type) := Party G → Party G → V
structure Stack (G : Setup) (It Pad Share Long σ : Type) {Q : Type} (R : Q → Type) where
  (Out Other : Type) (free : Q → Bool) (act : Deed G It Other → Prog Q R (Option Out)) (look : Prog Q R (View G It))
  (said : Out → List ℕ) (last : Out → Fin 3 → F4) (padded : Out → Bool) (near : ℕ → It → It) (wave : It → Option (List ℕ × Common.Bytes))
  (listed : It → Party G → List ℕ) (len : Task G → ℕ) (made : List (Task G) → ℕ → List It → ℕ) (ring : ℕ → ℕ) (key : ℕ → Common.Bytes)
  (sealed : σ → Digest G → Party G → Party G → Engine.Dealt) (regate : Finset (Party G) → Pairs G (Pad × Share) → σ → Out × σ)
  (pads : σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → σ → Out × σ)
  (redeal : ℕ → Arcs G → Out × σ → Out × σ)
variable [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (B : Stack G It Pad Share Long σ R)

def ridOf (d : Digest G) : Piece := d.2.getLast?.elim 0 fun r => (Nat.ofDigits Moulin.P (r.body.vals.map ZMod.val) : ℕ)

variable (v : View G It)

variable (Λ : Game I R α) (B : Stack G It Pad Share Long Λ.σ R)
def merge {β : Type} (t : Task G) (π π₀ : Pairs G β) (a b : Party G) : β :=
  if a < b ∧ a ∈ t.old \ G.C ∧ b ∈ t.old \ G.C then π a b else π₀ a b

def run {β : Type} (p : Prog Q R β) (z : Λ.σ × Tab Λ.V) : PMF (β × Λ.σ × Tab Λ.V) := distM 0 (p.serve (Keys.below Λ).answer z)
def moved {O β : Type} (wave : It → Option (List ℕ × Common.Bytes)) : Deed G It O → List β → Option β
  | .net _ _ x, l => if (wave x).isSome then l.getLast? else none | .turn c _, l => l[c]? | _, _ => none
def Shifts {O : Type} (l l' : List (Party G × Digest G)) : Deed G It O → Prop
  | .start j t => l' = l ∨ l' = l ++ [(j, ⟨t, []⟩)]
  | .reply c r .. => l' = l ∨ ∃ y ∈ l[c]?, l' = l.set c (y.1, ⟨y.2.1, r :: y.2.2⟩)
  | _ => l' = l
def View.digs : List (Party G × Digest G) := v.runs.map fun y => (y.1, y.2.1)
structure Stack.Lawful (Good : Λ.σ → Prop) (view : Λ.σ → View G It) (Has : Λ.σ → Party G → Digest G → Prop) : Prop where
  init : ∀ r ∈ (distM 0 (Keys.below Λ).init).support, Good r.2.1 ∧ (view r.2.1).runs = [] ∧ ∀ g L, B.pads r.2.1 g L = none
  look : ∀ z, run Λ B.look z = .pure (view z.1, z)
  free : ∀ x z, B.free x → ∀ r ∈ (Λ.law x z).support, r.2.1 = z.1
  keeps : ∀ y z, Good z.1 → ∀ r ∈ (run Λ (B.act y) z).support, Good r.2.1 ∧ Shifts (view z.1).digs (view r.2.1).digs y ∧
    ∀ i d, Has z.1 i d → Has r.2.1 i d ∧ B.sealed r.2.1 d i = B.sealed z.1 d i
  has : ∀ c x q z, Good z.1 → ∀ r ∈ (run Λ (B.act (.reply c x q)) z).support, r.1.isSome →
    ∀ i d, (view r.2.1).runs[c]? = some (i, d, some .one) → Has r.2.1 i d
  forms : ∀ c x q z, Good z.1 → ∀ y ∈ (view z.1).runs[c]?, y.2.1.2 = [] → ∀ r ∈ (run Λ (B.act (.reply c x q)) z).support,
    (view r.2.1).digs ≠ (view z.1).digs → r.1.isSome ∧ x.nonces y.1 = .inl c
  deals : ∀ c x q z (P : Party G → Prop), Good z.1 → ∀ y ∈ (view z.1).runs[c]?, y.2.1.2 = [] →
    (∀ i, P i → Mates y.2.1.1 y.1 i ∧ i ∉ G.C ∧ ∀ y' ∈ (view z.1).runs, y'.1 = i → y'.2.1.rid ≠ Digest.rid ⟨y.2.1.1, [x]⟩) →
    let p := run Λ (B.act (.reply c x q)) z
    p = p.bind fun r => (r.1.filter fun _ => (view r.2.1).digs ≠ (view z.1).digs).elim (.pure r) fun o =>
      (Common.unif (Party G → Arc × Arc)).map fun π =>
        let o' := B.redeal c (fun i => if P i then some (π i) else none) (o, r.2.1); (some o'.1, o'.2, r.2.2)
  redeals : ∀ c π o s, view (B.redeal c π (o, s)).2 = view s ∧ B.pads (B.redeal c π (o, s)).2 = B.pads s
  gate : ∀ c l rid z, Good z.1 → ∀ y ∈ (view z.1).runs[c]?, ∀ π₀, let p := run Λ (B.act (.gate c l rid)) z
    p = p.bind fun r => if r.1.isSome then (Common.unif _).map fun π =>
      let o := B.regate y.2.1.1.old (merge y.2.1.1 π π₀) r.2.1; (some o.1, o.2, r.2.2) else .pure r
  regates : ∀ s P π, B.sealed (B.regate P π s).2 = B.sealed s
  repads : ∀ s g L j π, let o := B.repad g L j π s
    B.sealed o.2 = B.sealed s ∧ view o.2 = view s ∧ B.pads o.2 g L = some π ∧ B.padded o.1
  pads : ∀ y z, Good z.1 → ∀ r ∈ (run Λ (B.act y) z).support,
    match (moved B.wave y (view r.2.1).waves).filter fun _ => r.1.any B.padded with
    | none => B.pads r.2.1 = B.pads z.1
    | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → B.pads r.2.1 g' L' = B.pads z.1 g' L') ∧
      (∃ π ∈ B.pads r.2.1 g L, (∀ π₀ ∈ B.pads z.1 g L, π = π₀) ∧ ∃ o ∈ r.1, B.repad g L j π r.2.1 = (o, r.2.1)) ∧
      match y with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (view z.1).waves[c]?, g = w.2.1 | _ => True
  fresh : ∀ y z t, Good z.1 → let p := run Λ (B.act y) z
    p = p.bind fun r => match (moved B.wave y (view r.2.1).waves).filter fun w => r.1.any B.padded ∧ B.pads z.1 w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (Common.unif _).map fun π =>
        let o := B.repad g L j (merge t π ((B.pads r.2.1 g L).getD (Classical.arbitrary _))) r.2.1; (some o.1, o.2, r.2.2)

end Moulin.Engine.Maj.Dig
