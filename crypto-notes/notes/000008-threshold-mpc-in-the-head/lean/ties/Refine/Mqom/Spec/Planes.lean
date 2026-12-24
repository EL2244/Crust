import Refine.Mqom.Spec.Coordinator
import Selection.Spec.KeyCheck
/-!
# The maps that the MPC applies to shares

A shared value is a list of planes, and the MPC applies a map to each plane. The statements hold for any values in batches
of up to 2^16 trees, so for planes too. The terms that they give are additive in the secret arguments, by inspection.
The keys in `Grows` and the hashes in `Commits` are public calls.
-/
namespace Refine.Mqom
open Faest hiding Params PK
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Result Selection Selection.Mqom TfCore mqom mqom_threshold
open tf_core.bits (BitMatrix)
variable {P : Params}

/-- The factors of the two products whose sum is the tag. Squaring is additive. -/
def Factors : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt (w₁ w₂ ξ : K) rows, rows.val = [w₁, w₂, ξ] → ∃ x z,
  key.factors rows 0#usize = ok x ∧ key.factors rows 1#usize = ok z ∧ x.val = [ξ, ξ * ξ] ∧
  z.val = [ξ * ξ * (ξ * ξ) + w₁, w₂] ∧
  ξ * (ξ * ξ * (ξ * ξ) + w₁) + ξ * ξ * w₂ = (protocol P seeded n t corrupt).tag ⟨5, 0⟩ #v[w₁, w₂] ξ

/-- `b` is public. If `b = a + p` and the products are those of the multipliers with `p`, the result is the ticket. -/
def Macs : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt,
  let G := protocol P seeded n t corrupt
  ∀ (signers : List (Fin n)) (a b : Vector K 4) (c : Vector (Coins G) n) (z : Fin n → Vector K 4) (x : Slice K) y
    (products : Slice K) (keys : Slice (Std.Array K 7#usize)),
  signers.length ≤ 32 → x.val = a.toList → y.val = b.toList → products.val = signers.flatMap (z · |>.toList) →
  keys.val.map (·.val) = signers.map (fun j => c[j].δ.toList ++ [c[j].β]) →
  ∃ out, presign.coefficients x y products keys = ok out ∧
  out.val = a.toList ++ signers.flatMap (fun j => [G.mac c[j] b zeros + (z j).toList.sum, c[j].δ[4], c[j].δ[5]]) ∧
  ∀ p : Vector K 4, b = plus a p → (∀ j, z j = .ofFn fun e => c[j].δ[e.val] * p[e]) →
    out.val = pick (ticketRows signers) (G.ticket a c)

/-- Keys, the map `ψ`, siblings, and the sums of first children in trees with `pairs` of them. -/
def Grows : Prop :=
  (∀ P salt (e depth : Usize) h, e.val < P.tau → depth.val + h = P.ell → P.tau ≤ 17 → P.ell ≤ 11 →
    tree.key salt e (.Derive depth) = ok (nodeKey P salt e.val h)) ∧
  (∀ salt (e : Usize) (j : U8) (b : Usize), e.val < 17 → j.val < 2 → b.val < 3 →
    tree.key salt e (.Commit j) = ok (tweak salt j.val e.val) ∧
    tree.key salt e (.Expand b) = ok (tweak salt 3 (e.val + 64 * b.val))) ∧
  (∀ M l, BitMatrix.to_elements M = ok l → ∃ N l', forest.psi M = ok N ∧ N.to_elements = ok l' ∧ l'.val = l.val.map psi) ∧
  (∀ (left parents : Slice K), left.length = parents.length → left.length ≤ 2 ^ 30 → ∃ l,
    forest.children left parents = ok l ∧ l.val = (left.val.zip parents.val).flatMap fun (c, u) => [c, c + u]) ∧
  ∀ M l (trees : Usize) (levels : List (List (K × K))) pairs, BitMatrix.to_elements M = ok l → 0 < trees.val →
    levels.length = trees.val → (∀ x ∈ levels, x.length = pairs) → l.val = levels.flatten.flatMap (fun (c, d) => [c, d]) →
    ∃ N l', forest.left_sums M trees = ok N ∧ N.to_elements = ok l' ∧ l'.val = levels.map fun x => (x.map (·.1)).sum

/-- The sums of `line`, for the trees of a batch. -/
def Lines : Prop := ∀ P p (trees : List (Tree Leaf P.ell)) (streams : Slice (Std.Array K 3#usize)),
  Set P p → trees.length ≤ 2 ^ 16 →
  streams.val.map (·.val) = trees.flatMap (·.toList.map fun s => [s.seed, s.w, s.v]) →
  let mask (weight : Nat → L P → L P) (t : Tree Leaf P.ell) : K :=
    ⟨pack (n := P.eta) (.ofFn fun c => t.total fun i s => weight i (elem (maskShare P s.w s.v).val c)) 128⟩
  ∃ sums x u, line.of_trees p streams = ok (sums, x, u) ∧ sums.val = trees.map (fun t => (t.map (·.w)).sum) ∧
  bits x.val = (List.finRange P.n).flatMap (fun c => trees.flatMap fun t =>
    toBits (t.total fun i s => omega i * coord s.seed s.w c).val) ∧
  u.val = trees.flatMap fun t => [mask (omega · * ·) t, mask (fun _ y => y) t]

/-- The products of the public equations with many vectors, and the key as such a vector. -/
def Multiplies : Prop := ∀ P p D seed, Set P p → ∃ eqs E, equations.expand p seed = ok eqs ∧
  Gives D ((scheme P).others (Selection.Mqom.equations (dig seed))) E ∧ eqs.length = P.m ∧
  (∀ x : Digest, ∃ l, field.embed_all x.to_slice = ok l ∧ Lanes l.val 1 fun _ => solution (P := P) (keyOf x)) ∧
  ∀ count v (l : Slice U16), 0 < count → count ≤ 2 ^ 16 → Lanes l.val count v → ∃ s, equations.Vectors.new p.field l = ok s ∧
  ∀ (i : Fin P.m) q, eqs.val[i.val]? = some q → ∃ a b c,
  s.times q = ok a ∧ Lanes a.val count (fun e => mulVec E[i].A (v e)) ∧
  s.times_transpose q = ok b ∧ Lanes b.val count (fun e => .ofFn fun c => dot (E[i].A.map (·[c])) (v e)) ∧
  s.dot_b q = ok c ∧ Words c.val count (fun e => dot E[i].b (v e)) ∧ Words q.b.val 64 (E[i].b.getD · 0)

/-- The matrices come from the public commitments. The rows of `z₀` and `z₁` are secret. -/
def Batches : Prop := ∀ P p D (coms : List Digest) (matrices : Slice (alloc.vec.Vec U16)) (M₀ M₁ : BitMatrix)
    (z₀ z₁ : Nat → Vector (L P) P.m), Set P p → coms.length ≤ 2 ^ 16 →
  List.Forall₂ (fun c m => hash.batching_matrix p c = ok m) coms matrices.val →
  (∀ e < coms.length, e < M₀.rows ∧ e < M₁.rows ∧ bits (M₀.rowBytes e) = toBits (pack (z₀ e) 256) ∧
    bits (M₁.rowBytes e) = toBits (pack (z₁ e) 256)) →
  ∃ out, ∃ Γ : Nat → Vector (Vector (L P) P.m) P.eta, presign.batched p p.field matrices M₀ M₁ = ok out ∧
  (∀ e (h : e < coms.length), Gives D ((scheme P).others (gamma (dig coms[e]))) (Γ e)) ∧
  out.val = (List.range coms.length).flatMap fun e => [⟨pack (mulVec (Γ e) (z₀ e)) 128⟩, ⟨pack (mulVec (Γ e) (z₁ e)) 128⟩]

/-- The public calls on what the MPC opens: `com₁`, and a matrix for any commitment. -/
def Commits : Prop := ∀ P p D salt (coms : Vector (Tree (K × K) P.ell) P.tau) (aux : Vector K P.tau) (leaves : Slice U8)
    (a : Slice K), Set P p → bits leaves.val = coms.toList.flatMap (·.toList.flatMap pairBits) → a.val = aux.toList →
  (∃ out, hash.commitments p salt leaves a = ok out ∧ out.length = P.tau ∧ ∀ (e : Fin P.tau) c, out.val[e.val]? = some c →
    Gives D ((scheme P).others (lineCommit salt e coms[e] aux[e])) (dig c)) ∧
  ∀ c, ∃ m, hash.batching_matrix p c = ok m

end Refine.Mqom
