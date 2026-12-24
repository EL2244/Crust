-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.Plan`.
import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open Moulin Moulin.Proof.Nonce MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup}

/-- A packed batch that passes the tests on tasks, on a valid setup. -/
structure Ok (t : Task G) : Prop where (setup : G.Ok) (task : t.Ok) (packed : t.slots ≠ 0)
/-- A claim for all such batches. -/
def Each (p : ∀ (G : Setup) (_ : Task G), Prop) : Prop := ∀ G t, Ok t → p G t

/-- The ranges of the sizes of a packed batch. -/
structure Sized (t : Task G) : Prop where
  sizes : 1 ≤ t.f ∧ 2 ≤ t.slots ∧ t.slots ≤ 63 ∧ 2 * deg t + 1 ≤ #t.parties ∧ #t.parties ≤ 128 ∧ 2 * t.f + 1 ≤ #t.holders ∧ t.holders ⊆ t.parties ∧
    t.dealers.toFinset ⊆ t.holders ∧ t.rounders ⊆ t.dealers.toFinset ∧ t.receivers = ∅
  units : 256 ≤ polysPerUnit t * t.slots ∧ polysPerUnit t * t.slots < 256 + t.slots ∧ 1 ≤ attemptGroups t ∧ attemptGroups t ≤ 16 ∧ t.attempts ≤ t.slots * attemptGroups t ∧ 4 ≤ t.audits ∧ t.candidates ≤ 40
  counts : t.slots * (count t false).1 ≤ 2 ^ 22 ∧ (count t true).1 ≤ 2 ^ 21 ∧ (count t true).2 ≤ (count t true).1 ∧
    (count t true).2 ≤ 2 ^ 18 ∧ (count t false).1 ≤ 2 ^ 21 ∧ coverDealings t ≤ 2 ^ 21 ∧ ∀ b, place t b 11 ≤ 2 ^ 22
  check : (plan t).products ≤ (plan t).k1 * (plan t).k2 ∧ (plan t).second.Ok ∧ (plan t).fourth.Ok ∧ (plan t).k1 + (plan t).k2 ≤ 3880
  claims : 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n + 256 * t.attempts + t.slots ≤ 2 ^ 22
def Sizes : Prop := Each fun _ t => Sized t

/-- The value x reads plain places below n alone, and none of the check's values. -/
def Plain (t : Task G) (n : ℕ) (x : Affine) : Prop :=
  ∀ v v' : Dealt, (∀ e < n, e < top t false ∨ (count t false).1 ≤ e → v' false e = v false e) → x v' = x v
/-- The value x reads kept places below n alone, and none of the check's values. -/
def KeptOnly (t : Task G) (n : ℕ) (x : Affine) : Prop :=
  ∀ v v' : Dealt, (∀ e < n, e < top t true ∨ mid t ≤ e ∧ e < (count t true).1 - 8 ∨ (count t true).1 ≤ e → v' true e = v true e) → x v' = x v
structure Shaped (t : Task G) (γ : ℕ → Broadcast G) : Prop where
  steps : ∀ n < 8, ∃ k, prog t n = .step (claimsAt t (n + 4)) k
  lengths : (∀ n ∈ Icc 3 11, (showsAt t (γ 3) n).length = openedIn t n) ∧ (checkedAt t γ 3).length = 2 * roots t ∧
    (∀ n ∈ Icc 4 11, (checkedAt t γ n).length = openedIn t n) ∧ (spent t γ).length = 256 * t.attempts
  products : ((checked t γ).map (·.pairs.length)).sum = 82 * polysPerVector t + 3457 * attemptGroups t ∧ products (spent t γ) = 2816 * t.attempts
  shows : ∀ n ∈ Icc 3 11, ∀ x ∈ showsAt t (γ 3) n, Plain t (place t false n) x.l ∧
    ∀ p ∈ x.pairs, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2
  checked : ∀ x ∈ checked t γ, Plain t (place t false 11) x.l ∧ (∀ s < t.slots, KeptOnly t (place t true 11) (x.z s)) ∧
    ∀ p ∈ x.pairs, Plain t (place t false 11) p.1 ∧ Plain t (place t false 11) p.2
  spent : ∀ x ∈ crossRelations t (γ 3), KeptOnly t (place t true 7) x.2 ∧ ∀ p ∈ x.1, KeptOnly t (place t true 7) p.1 ∧ KeptOnly t (place t true 7) p.2
  outs : ∀ x n, KeptOnly t (place t true 7) ((outs t γ).shared x n)
  once : ∀ n ∈ Icc 3 11, ∀ j < openedIn t n, coverOf t (γ 3) n j < width t * coverDealings t ∧
    ∀ n' ∈ Icc 3 11, ∀ j' < openedIn t n', coverOf t (γ 3) n j = coverOf t (γ 3) n' j' → n = n' ∧ j = j'
def Shapes : Prop := Each fun _ t => ∀ γ, Test t γ 3 → Shaped t γ

def Stages : Prop := Each fun G t => ∀ (P : Plan) i (d : Transcript G), d.task = t → let n := d.past.length; let p := P.party t i
  (n < 18 → Goes t d.reply n → (∃ k, p.after d.gots = .send (sentAt t d.reply i (n + 1)) k) ∧
    p.sent d.gots = (List.range' 1 (n + 1)).map (sentAt t d.reply i)) ∧
  (18 ≤ n → Goes t d.reply 17 → p.after d.gots = (if i ∈ t.holders then .done (ended t d.reply) else .fail) ∧
    p.sent d.gots = (List.range' 1 18).map (sentAt t d.reply i)) ∧
  (¬ Goes t d.reply (min n 17) → p.after d.gots = .fail)
def Causal : Prop := Each fun G t => ∀ γ i n (o o' : PartyState G), Goes t γ (n - 1) → o.streams = o'.streams → (3 ≤ n → o.dither = o'.dither) →
  (∀ b x, x < place t b n → o.received b i x = o'.received b i x) → (sentAt t γ i n).body o = (sentAt t γ i n).body o'

def moveAt (t : Task G) (δ : Bool → Vals) (b : Bool) (e : ℕ) : Vals := cut (count t b)
  (if b then zAt G t.committee e • δ true else fun n => ∑ s ∈ range t.slots, Zs t s e * δ false (t.slots * n + s))
def Shifts : Prop := Each fun G t => ∃ (shift : (Bool → Vals) →ₗ[Twin] Table G) (veil : (ℕ → Vals) →ₗ[Twin] Table G),
  (∀ δ i j u, (∀ b, u ≠ .point b) → shift δ i j u = 0) ∧ (∀ D i j u, u ≠ .deal false → veil D i j u = 0) ∧
  ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T δ, ∀ j ∈ t.parties \ G.corrupt, let o := S.holds T j
    (∀ b, entry t j (S.holds (T + shift δ) j) b = entry t j o b ∧
      (j ∈ dealtTo t b → points t j (S.holds (T + shift δ) j) b = points t j o b + moveAt t δ b (G.point j))) ∧
    ∀ D, Deg (#t.parties - 1) D → (∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0) →
      (∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n) →
      let o' := S.holds (T + shift δ + veil D) j
      toldCovers t j o' = toldCovers t j o ∧ ∀ n < width t * coverDealings t, covers t j o' n = covers t j o n + (D (G.point j) n).1

/-- What the check needs of its lists of relations. -/
structure Lists (t : Task G) (y : Course) : Prop where
  sizes : (y.l.map (·.pairs.length)).sum + polysPerUnit t + 1 ≤ (plan t).products ∧ products y.l' ≤ (plan t).products ∧
    2 * roots t + zeroed t 4 + polysPerVector t ≤ y.l.length
  reads : (∀ x ∈ y.l, Plain t (place t false 11) x.l ∧ (∀ s < t.slots, KeptOnly t (place t true 11) (x.z s)) ∧
    ∀ p ∈ x.pairs, Plain t (place t false 11) p.1 ∧ Plain t (place t false 11) p.2) ∧
    ∀ x ∈ y.l', KeptOnly t (place t true 11) x.1.2 ∧ ∀ p ∈ x.1.1, KeptOnly t (place t true 11) p.1 ∧ KeptOnly t (place t true 11) p.2
def Weighed : Prop := Each fun _ t => ∀ y V, Lists t y →
  #(Bad0 t y V) ≤ (y.l.length + y.l'.length + t.slots) * Fintype.card Kp ∧ #(Bad1 t y V) ≤ 2 * (plan t).k1 - 2 ∧
  #(Bad2 t y V) ≤ 2 * (plan t).k2 ∧
  (¬ Met t V y.l y.l' → y.σ ≠ 0 → gap5 t y V = 0 → (y.r₀.1, y.σ) ∈ Bad0 t y V ∨ y.r₁ ∈ Bad1 t y V ∨ y.r₂ ∈ Bad2 t y V)
def Complete : Prop := Each fun _ t => ∀ y V, Lists t y → Met t V y.l y.l' → y.σ ≠ 0 →
  (∀ e < 2 * (plan t).k1 - 2, nth y.τ₂ e = sum2 t y V e) → (∀ e < 2 * (plan t).k2, nth y.τ₄ e = sum4 t y V e) → gap5 t y V = 0
def Takes (t : Task G) (V U V' : Dealt) : Prop :=
  (∀ n, ¬ (top t true ≤ n ∧ n < mid t) → V' true n = U true n) ∧ (∀ n < 32, V' true (top t true + n) = V true (top t true + n)) ∧
  ∀ n, ¬ (top t false ≤ n / t.slots ∧ n / t.slots < (count t false).1 - 8) → V' false n = U false n
def Shows (t : Task G) (y : Course) (V V' : Dealt) : Prop :=
  (∀ e < 2 * (plan t).k1 - 2, sum2 t y V' e = sum2 t y V e) ∧ (∀ e < 2 * (plan t).k2, sum4 t y V' e = sum4 t y V e) ∧
  (∀ s < t.slots, (c₅ t y (atSlot t V' s) (slotAt s)).x 0 = (c₅ t y (atSlot t V s) (slotAt s)).x 0 ∧
    (c₅ t y (atSlot t V' s) (slotAt s)).y 0 = (c₅ t y (atSlot t V s) (slotAt s)).y 0) ∧
  (c₅' t y V').x 0 = (c₅' t y V).x 0 ∧ (c₅' t y V').y 0 = (c₅' t y V).y 0 ∧ (c₅' t y V').z = (c₅' t y V).z
def Changes : Prop := Each fun _ t => ∀ y V U, Lists t y → y.σ ≠ 0 → (∀ e ∈ Icc 1 (plan t).k2, y.r₂ ≠ (e : Kp)) →
  Met t V y.l y.l' → Met t U y.l y.l' → ∃! V', Takes t V U V' ∧ Shows t y V V'
def Curves (t : Task G) (x : ℕ → Dealt) (V : Dealt) : Prop :=
  (∀ b, Deg (degree t b) fun e => ofP (x e b)) ∧ (∀ n, x 0 true n = V true n) ∧ ∀ s < t.slots, ∀ n, x (slotAt s) false n = V false (t.slots * n + s)
def Summed : Prop := Each fun G t => ∀ y x V, Lists t y → Curves t x V → ∀ e,
  ∑ i ∈ t.parties, field2 t y (x (G.point i)) i e = sum2 t y V e ∧ ∑ i ∈ t.parties, field4 t y (x (G.point i)) i e = sum4 t y V e

def Kron : Prop := (∀ (x : ℕ → Fp) p, unmix (mix x) p = x p ∧ mix (unmix x) p = x p) ∧
  ∀ (x : ℕ → Fp) (g : Fin 11264), ∑ h : Fin 11264, (Hd g h : Fp) * x h =
    ∑ e ∈ range 44, (Pal (g / 256) e : Fp) * mix (fun v => x (256 * e + v)) (g % 256)
end MoulinHelped.Adaptive.Packed
