import Rep3.Spec.TwoLayers
/-! The traffic and the rounds of the gadget for two layers of S-boxes. -/
namespace Faest.Rep3
namespace TwoLayers
variable {α β ι : Type} {t₀ t n m : Nat}

inductive Cost (t₀ t : Nat) : Build α → Nat → Prop where
  | pure {a} : Cost t₀ t (.pure a) 0
  | gate {g : Gate} {k n} : (if g.masked then g.round = t ∧ g.field = .F16 else t₀ ≤ g.round ∧ g.round < t₀ + 3) →
    (∀ name, Cost t₀ t (k name) n) → Cost t₀ t (.gate g k) (g.bits + n)

theorem Cost.bind {b : Build α} {f : α → Build β} (h : Cost t₀ t b n) (k : ∀ a, Cost t₀ t (f a) m) : Cost t₀ t (b >>= f) (n + m) := by
  induction h with
  | pure => rw [Nat.zero_add]; exact k _
  | gate ok _ ih => rw [Nat.add_assoc]; exact .gate ok ih

theorem Cost.map {b : Build α} {f : α → β} (h : Cost t₀ t b n) : Cost t₀ t (b >>= fun a => Pure.pure (f a)) n :=
  h.bind (m := 0) fun _ => .pure

theorem Cost.cast {b : Build α} (h : Cost t₀ t b n) (e : n = m) : Cost t₀ t b m := e ▸ h

theorem Cost.each [DecidableEq ι] {other} {f : ι → Build α} {c : ι → Nat} (h : ∀ i, Cost t₀ t (f i) (c i)) :
    ∀ l, Cost t₀ t (Build.each other f l) (l.map c).sum
  | [] => .pure
  | i :: l => (h i).bind fun _ => (each h l).map

theorem Cost.each' [DecidableEq ι] {other} {f : ι → Build α} (h : ∀ i, Cost t₀ t (f i) n) (l) :
    Cost t₀ t (Build.each other f l) (n * l.length) := (Cost.each h l).cast (by simp [List.map_const', Nat.mul_comm])

theorem cost_mul (hn : n < 3) (F x y a) : Cost t₀ t (mul (t₀ + n) F x y a) F.size :=
  Cost.gate (g := ⟨t₀ + n, F, x, y, a, false, 0⟩) (n := 0) (by simpa using hn) fun _ => .pure

theorem cost_prepare (x y) : Cost t₀ t (prepare t₀ x y) 12 :=
  have h {x y a} : Cost t₀ t (mulBytes t₀ .F16 x y a) 4 := (cost_mul (n := 0) (by omega) .F16 ..).map
  h.bind (m := 8) fun _ => h.bind (m := 4) fun _ => h.map

theorem cost_publish (o x y a) : Cost t₀ t (publish t o x y a) 24 :=
  have g {x y a} : Cost t₀ t (maskedMul t o .F16 x y a) 8 :=
    Cost.gate (g := ⟨t, .F16, x, y, a, true, o⟩) (n := 0) (by simp) fun _ => .pure
  have h {x y a} : Cost t₀ t (maskedBytes t o .F16 x y a) 8 := g.map
  h.bind (m := 16) fun _ => h.bind (m := 8) fun _ => h.map

/-- 246 monomials. -/
theorem cost_monomials (r) : ∀ n, n ≤ 3 → Cost t₀ t (prepareMonomials t₀ r n) ([0, 28, 154, 246].getD n 0)
  | 0, _ => .pure
  | n + 1, h => by
    have b {x y a} : Cost t₀ t (mulBits (t₀ + n) x y a) 1 := (cost_mul h .F2 ..).map
    rw [prepareMonomials]
    refine ((cost_monomials r n (by omega)).bind fun _ => .each' (fun _ => b) _).cast ?_
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals decide +kernel

theorem cost_first (h) : Cost t₀ t (first t₀ t h) 270 := by
  unfold first; exact ((cost_monomials _ 3 (by omega)).bind (m := 24) fun _ => (cost_publish ..).map).cast rfl

theorem cost_E (x) : ∀ n, Cost t₀ t (publishE t x n) (24 * n)
  | 0 => .pure
  | n + 1 => by rw [publishE]; exact (cost_E x n).bind (m := 24) fun _ => (cost_publish ..).map

def termBits (i j : Nat) : Nat := (if j = i then 0 else if j = 6 then 0 else 12) + ((if j = i then 0 else 12) + 24)
def fBits : Nat → Nat | 0 => 0 | n + 1 => fBits n + ((toSix (6 - n)).map (termBits (6 - n))).sum

theorem cost_term (x e f i j) : Cost t₀ t (term t₀ t x e f i j) (termBits i j) := by
  unfold term termBits
  refine .bind ?_ fun _ => .bind ?_ fun _ => cost_publish ..
  · split; exact .pure; split; exact .pure; exact cost_prepare ..
  · split; exact .pure; exact cost_prepare ..

theorem cost_F (x e) : ∀ n, Cost t₀ t (publishF t₀ t x e n) (fBits n)
  | 0 => .pure
  | n + 1 => by rw [publishF, fBits]; exact (cost_F x e n).bind fun _ => (Cost.each (cost_term _ _ _ _) _).map

theorem cost_second (x) : Cost t₀ t (second t₀ t x) 1248 := by
  unfold second; exact ((cost_E x 6).bind fun e => (cost_F x e 7).map).cast (by decide +kernel)

end TwoLayers
open TwoLayers

theorem twoLayersCost : TwoLayersCost := by
  intro κ _ t₀ t l₁ l₂ h stage i
  have c : Cost t₀ t (twoLayers t₀ t l₁ l₂ h) (270 * l₁.boxes.length + 1248 * l₂.boxes.length) := by
    unfold twoLayers; exact (Cost.each' (fun _ => cost_first _) _).bind fun _ => .each' (fun _ => cost_second _) _
  generalize twoLayers t₀ t l₁ l₂ h = b, 270 * l₁.boxes.length + 1248 * l₂.boxes.length = n at c
  induction c generalizing i with
  | pure => exact ⟨rfl, nofun⟩
  | gate ok _ ih => exact ⟨congrArg (_ + ·) (ih _ (i + 1)).1, List.forall_mem_cons.2 ⟨ok, (ih _ (i + 1)).2⟩⟩

end Faest.Rep3
