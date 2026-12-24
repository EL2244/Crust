import Refine.Pingo.Proof.Plays.Tape
/-! # Trees and foldings under the table -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ} {b : ℕ} {res : Option (Coins × Dig)} {v : Vault Γ}

def node (nm : Bytes) (p : ℕ) (x y : Dig) : Dig := fix 64 (digest cshake "pingo/node" [nm, le 4 p, ofFn x, ofFn y])
def treeF (nm : Bytes) (leaf : ℕ → Dig) : ℕ → ℕ → Dig
  | 0, p => leaf p
  | d + 1, p => node nm p (treeF nm leaf d (2 * p)) (treeF nm leaf d (2 * p + 1))
def pathF (nm : Bytes) (leaf : ℕ → Dig) : ℕ → ℕ → ℕ → List Dig
  | 0, _, _ => []
  | n + 1, d, p => treeF nm leaf d (p ^^^ 1) :: pathF nm leaf n (d + 1) (p / 2)
def climbF (nm : Bytes) : ℕ → Dig → List Dig → Dig
  | _, x, [] => x
  | p, x, y :: l => climbF nm (p / 2) (if p % 2 = 0 then node nm (p / 2) x y else node nm (p / 2) y x) l
theorem pathF_length (nm leaf) : ∀ n d p, (pathF nm leaf n d p).length = n
  | 0, _, _ => rfl
  | n + 1, d, p => by simp [pathF, pathF_length nm leaf n]
theorem tree_pure (nm leaf) : ∀ d p, tree (Pingo.nodeOf nm) leaf d p = pure (treeF nm leaf d p)
  | 0, _ => rfl
  | d + 1, p => by simp only [tree, tree_pure nm leaf d]; rfl
theorem path_pure (nm leaf) : ∀ n d p, path (Pingo.nodeOf nm) leaf n d p = pure (pathF nm leaf n d p)
  | 0, _, _ => rfl
  | n + 1, d, p => by simp only [path, tree_pure, path_pure nm leaf n]; rfl
theorem climb_pure (nm) : ∀ l p x, climb (Pingo.nodeOf nm) p x l = pure (climbF nm p x l)
  | [], _, _ => rfl
  | y :: l, p, x => by
    simp only [climb, climbF]
    split <;> exact climb_pure nm l _ _
theorem root_eq (K : Signer Γ) (nm l) : K.root nm l = treeF nm (leavesAt l K.depth) K.depth 1 := sure_of (by rw [tree_pure]; rfl)
theorem pathOf_eq (K : Signer Γ) (nm l k) : K.pathOf nm l k = pathF nm (leavesAt l K.depth) K.depth 0 (2 ^ K.depth + k) :=
  sure_of (by rw [path_pure]; rfl)
variable (pid : Dig) (n : Serial) (i : Party Γ)
theorem does_node (p x y) : Act' W b res (_root_.Pingo.nodeOf pid n i p x y) v (node (World.named pid n i) p x y) v := does_dig _
theorem does_tree (leaf) : ∀ d p, Act' W b res (tree (_root_.Pingo.nodeOf pid n i) leaf d p) v (treeF (World.named pid n i) leaf d p) v
  | 0, _ => Does.ret _ _
  | d + 1, p => (does_tree leaf d _).seq ((does_tree leaf d _).seq (does_node pid n i _ _ _))
theorem does_path (leaf) : ∀ m d p, Act' W b res (path (_root_.Pingo.nodeOf pid n i) leaf m d p) v (pathF (World.named pid n i) leaf m d p) v
  | 0, _, _ => Does.ret _ _
  | m + 1, d, p => (does_tree pid n i leaf d _).seq ((does_path leaf m _ _).seq (Does.ret _ _))
theorem does_climb : ∀ l p x, Act' W b res (climb (_root_.Pingo.nodeOf pid n i) p x l) v (climbF (World.named pid n i) p x l) v
  | [], _, _ => Does.ret _ _
  | y :: l, p, x => by
    simp only [climb, climbF]
    split <;> exact (does_node pid n i _ _ _).seq (does_climb l _ _)
theorem leaves_placed {l y} (h : W.Leaves l y) : leavesAt l W.L.depth = placed W.L y := by
  funext p
  rw [h, leavesAt, placed]
  split
  · rename_i c
    rw [List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (c.trans W.L.size.2))
  · exact List.getD_eq_default _ _ (by simp; omega)

theorem fold_both : ∀ (n l : ℕ) (X Y : ℕ → F) (μ : Fin n → F × F) (h : Dig), ∃ t s,
    Common.fixed (folds 0) ((Folding.fold n X Y μ).serve (Folding.chain (S := shape 0)) (l, h)) = pure (t, s) ∧
    Can W.oracle ((Folding.fold n X Y μ).serve (Folding.chain (S := Γ.shape)) (l, h)) (t, s)
  | 0, _, _, _, _, _ => ⟨_, _, rfl, Can.ret _⟩
  | n + 1, l, X, Y, μ, h => by
    let u := Folding.sent (2 ^ n) X Y (μ 0)
    let r : Dig × F := folds 0 (.level l h u)
    obtain ⟨t, s, e1, e2⟩ := fold_both n (l + 1) (Folding.halve (2 ^ n) r.2 X) (Folding.halve (2 ^ n) r.2 Y) (Fin.tail μ) r.1
    refine ⟨t.cons u r.2, s, ?_, Does.seq (Does.ask (x := u) ((Can.ask (g := W.oracle) (.level l h u)).on _)) (Does.seq e2 (Does.ret _ _))⟩
    have aux : ∀ (p : Prog (F × F) (fun _ => F) (Folding.Shown F n)) (f : Folding.Shown F n → Folding.Shown F (n + 1)) z,
        Common.fixed (folds 0) ((p >>= fun x => pure (f x)).serve (Folding.chain (S := shape 0)) z) =
          (Common.fixed (folds 0) (p.serve (Folding.chain (S := shape 0)) z)).map fun y => (f y.1, y.2) := by
      intro p f
      induction p with
      | ret x => intro z; exact (PMF.pure_map (fun y : _ × _ => (f y.1, y.2)) (x, z)).symm
      | draw q k ih => intro z; exact (congrArg q.bind (funext fun y => ih y z)).trans (PMF.map_bind ..).symm
      | ask x k ih => intro z; exact ih _ _
    exact (aux _ (Folding.Shown.cons u r.2) (l + 1, r.1)).trans (by rw [e1]; exact PMF.pure_map _ _)
theorem fixed_map {Q α β : Type} {R : Q → Type} (g : (q : Q) → R q) (f : α → β) (p : Prog Q R α) :
    Common.fixed g (f <$> p) = (Common.fixed g p).map f := by
  induction p with
  | ret x => exact (PMF.pure_map _ _).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_seq {Q α β : Type} {R : Q → Type} (g : (q : Q) → R q) (p : Prog Q R α) (f : α → Prog Q R β) {a} (h : Common.fixed g p = pure a) :
    Common.fixed g (p >>= f) = Common.fixed g (f a) := by
  have : Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := by
    clear h
    induction p with
    | ret x => exact (PMF.pure_bind x fun a => Common.fixed g (f a)).symm
    | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask x k ih => exact ih _
  rw [this, h]; exact PMF.pure_bind _ _
theorem levels_both : ∀ (r l : ℕ) (h : Dig) (u : Fin r → F × F), ∃ t,
    Common.fixed (folds 0) (Folding.levels (S := shape 0) r l h u) = pure t ∧ Can W.oracle (Folding.levels (S := Γ.shape) r l h u) t
  | 0, _, _, _ => ⟨_, rfl, Can.ret _⟩
  | r + 1, l, h, u => by
    let a : Dig × F := folds 0 (.level l h (u 0))
    obtain ⟨t, e1, e2⟩ := levels_both r (l + 1) a.1 (Fin.tail u)
    exact ⟨_, fixed_seq (folds 0) _ _ e1, (Can.ask (g := W.oracle) (.level l h (u 0))).seq (e2.seq (Can.ret _))⟩
/-- The coins of a proof are those of the tie's oracle. -/
theorem coins_both (y : _root_.Pingo.First Γ) (y' : First) (e : W.oracle (.first y) = folds 0 (.first y')) (u : Fin 9 → F × F) (x : F) :
    ∃ c, Can W.oracle (Folding.coins (S := Γ.shape) ⟨y, u, x⟩) c ∧
      sure (Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨y', u, x⟩)) = ⟨c.h, c.w, c.s, c.γ⟩ := by
  let a : Dig × (Fin 37 → F) := folds 0 (.first y')
  obtain ⟨t, e1, e2⟩ := levels_both (W := W) 9 0 a.1 u
  refine ⟨⟨t.1, a.2, t.2, folds 0 (.last (t.1 (Fin.last 9)) x)⟩, ((Can.ask (g := W.oracle) (.first y)).to e).seq
    (e2.seq ((Can.ask (g := W.oracle) (.last (t.1 (Fin.last 9)) x)).seq (Can.ret _))), sure_of (fixed_seq (folds 0) _ _ e1)⟩
end Pl

end Refine.Pingo
