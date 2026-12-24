import Pingo.Game.Wire.Logic

/-! # Pingo: what the real vault answers on a table

Code that reads tapes and oracles alone has a certain value. A signer reads a fixed value on the tapes of the sets that hold it,
and no formula of this signer uses these values. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β ι : Type}

/-- The values that place `j` reads: `d` for the sets that hold it. -/
def seenBy (j : Place Γ) (d : α) (r : Sets Γ.row.T Γ.row.f → α) (U : Sets Γ.row.T Γ.row.f) : α := if j ∈ U.1 then d else r U
section Seen
variable (j i : Place Γ) (d : α) (r : Sets Γ.row.T Γ.row.f → α)
theorem without_seen {R : Type} [Zero R] (φ : α → R) : without j (fun U => φ (seenBy j d r U)) = without j fun U => φ (r U) := by
  funext U; by_cases h : j ∈ U.1 <;> simp [without, seenBy, h]
theorem point_seen (φ : α → F) : Γ.places.point (fun U => φ (seenBy j d r U)) j = Γ.places.point (fun U => φ (r U)) j :=
  sum_congr rfl fun U h => by simp only [seenBy, if_neg (mem_filter.1 h).2]
theorem point_without_seen (φ : α → F) :
    Γ.places.point (without i fun U => φ (seenBy j d r U)) j = Γ.places.point (without i fun U => φ (r U)) j :=
  sum_congr rfl fun U h => by simp only [without, seenBy, if_neg (mem_filter.1 h).2]
theorem pieces_seen (T : Tapes Γ) (Y : Layout Γ) (x : Masked Γ) : (without j fun U =>
    Masks.read (x.size + 43) (Masks.fill (seenBy j default (cellsAt T Y (.piece x)) U)) 0) = without j (piecesAt T Y x) :=
  without_seen j _ _ fun a => Masks.read _ (Masks.fill a) 0
end Seen

/-- The folding on the table, from level `l` and the digest `h`. -/
def foldOn (g : Table Γ) : (n l : ℕ) → Dig → (ℕ → F) → (ℕ → F) → (Fin n → F × F) → Folding.Shown F n
  | 0, _, _, X, _, _ => ⟨Fin.elim0, Fin.elim0, X 0⟩
  | n + 1, l, h, X, Y, μ =>
    let v := Folding.sent (2 ^ n) X Y (μ 0); let a : Dig × F := g (.level l h v)
    (foldOn g n (l + 1) a.1 (Folding.halve (2 ^ n) a.2 X) (Folding.halve (2 ^ n) a.2 Y) (Fin.tail μ)).cons v a.2
/-- The proof of step 8 on the table, for the radius `ϱ`. -/
def proofOn (g : Table Γ) (T : Tapes Γ) (κ : Fin 128 → ℤ) (Y : Layout Γ) (j : Place Γ) (n : Name Γ) (P : Relation.Public) (a : Secret Γ)
    (ϱ : ℤ) : Option Proof :=
  let r := Relation.masks j (masksAt T Y n j)
  ((⟨κ, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩ : Squares.Secrets).entries Γ.row P).bind fun val =>
    let v := val.masked r
    if v.Lengths Γ.row then
      let h : Dig × (Fin 37 → F) := g (.first ⟨n, P.sent, v.leaf, v.later⟩)
      let μ m := value (without j (foldsAt T Y n m))
      let c := claim (Γ := Γ) P (val.map Int.cast) (μ none) h.2
      let t := foldOn g 9 0 h.1 c.X c.Y (levels μ)
      some ⟨a.salt, [], v.leaf, v.later, t.v, t.x⟩
    else none

namespace Ctx
variable (X : Ctx Γ) (Y : Layout Γ) (j : Place Γ) (w : Ideal Γ)
section Reads
variable {X w}
theorem real_each {i n} {f : Fin n → Code Γ α} {a : Fin n → α} (h : ∀ k, X.real i (f k) w = .pure (a k, w)) :
    X.real i (each n f) w = .pure (a, w) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, real_bind, h, PMF.pure_bind, real_bind, ih fun k => h k.succ, PMF.pure_bind, real_pure]
    exact congrArg (fun v => PMF.pure (v, w)) (Fin.cons_self_tail a)
theorem real_every [Fintype ι] {i} {f : ι → Code Γ α} {a : ι → α} (h : ∀ k, X.real i (f k) w = .pure (a k, w)) :
    X.real i (every f) w = .pure (a, w) := by
  rw [every, real_map, real_each fun k => h _, PMF.pure_map]
  exact congrArg (fun v => PMF.pure (v, w)) (funext fun k => by simp)
end Reads
theorem real_read {i G} (h : i ∈ G) (c : Cell Γ) : X.real i (ask (.read G c)) w = .pure (w.tapes G c, w) := by
  rw [real_ask]; simp [Ideal.answer, h]
theorem real_cells (c : Cell Γ) : X.real (Y.S j) (cells Y c) w = .pure (seenBy j default (cellsAt w.tapes Y c), w) :=
  real_every fun U => by
    rw [real_ask]; by_cases h : j ∈ U.1 <;> simp [Ideal.answer, Layout.group, Seeds.group, seenBy, cellsAt, h]
theorem real_pieces (x : Masked Γ) : X.real (Y.S j) (pieces Y x) w = .pure
    (fun U => Masks.read (x.size + 43) (Masks.fill (seenBy j default (cellsAt w.tapes Y (.piece x)) U)) 0, w) := by
  rw [pieces, real_map, real_cells, PMF.pure_map]
theorem real_pairs (c : Cell Γ) : X.real (Y.S j) (pairs Y j c) w = .pure (pairAt w.tapes Y c j, w) :=
  real_every fun _ => X.real_read w (mem_insert_self _ _) c
theorem real_bits (pid b k p) : X.real (Y.S j) (bits Y pid b k p) w =
    .pure (fun l => seenBy j default (bitsAt w.tapes Y pid b k p l), w) := real_every fun _ => X.real_cells Y j w _
theorem real_foldsOf (n) : X.real (Y.S j) (foldsOf Y n) w = .pure (fun m => seenBy j default (foldsAt w.tapes Y n m), w) :=
  real_every fun _ => X.real_cells Y j w _
/-- The masks as place `j` reads them: they give its own masks and its points. -/
theorem real_masksOf (n : Name Γ) (p : Place Γ) : ∃ r, X.real (Y.S j) (masksOf Y n (turnOf j n.b) p) w = .pure (r, w) ∧
    Relation.masks j r = Relation.masks j (masksAt w.tapes Y n p) ∧
    ∀ v, Relation.points Γ.places p r v j = Relation.points Γ.places p (masksAt w.tapes Y n p) v j := by
  refine ⟨_, by
    rw [masksOf, real_bind, real_every fun _ => X.real_pieces Y j w _, PMF.pure_bind, real_bind,
      real_every fun _ => X.real_pieces Y j w _, PMF.pure_bind, real_bind, real_every fun _ => X.real_pieces Y j w _, PMF.pure_bind,
      real_bind, real_bits, PMF.pure_bind, real_pure], ?_, fun v => congrArg v.unmasked ?_⟩
  · ext e : 2
    exacts [congrArg value (without_seen j _ _ fun a => Masks.read _ (Masks.fill a) 0),
      congrArg value (without_seen j _ _ fun a => Masks.read _ (Masks.fill a) 0),
      congrArg value (without_seen j _ _ fun a => Masks.read _ (Masks.fill a) 0),
      congrArg value (without_seen j _ _ fun a : Bool => (a.toNat : ℤ))]
  · ext e : 2
    exacts [point_without_seen j p _ _ fun a => ((Masks.read _ (Masks.fill a) 0 : ℤ) : F),
      point_without_seen j p _ _ fun a => ((Masks.read _ (Masks.fill a) 0 : ℤ) : F),
      point_without_seen j p _ _ fun a => ((Masks.read _ (Masks.fill a) 0 : ℤ) : F),
      point_without_seen j p _ _ fun a : Bool => ((a.toNat : ℤ) : F)]
theorem real_point (x : Item Γ) : X.real (Y.S j) (x.point Y j) w = .pure (x.pointAt w.tapes Y j, w) := by
  obtain ⟨r, e, -, h⟩ := X.real_masksOf Y j w x.name x.p
  have k (m) := point_without_seen j x.p default (foldsAt w.tapes Y x.name m) id
  rw [Item.point, real_bind, e, PMF.pure_bind, real_bind, real_foldsOf, PMF.pure_bind, real_pure, h]
  simp only [id] at k
  simp only [k]; rfl
theorem fixed_fold (g : Table Γ) (n l h U V μ) : ∃ e, fixed g ((Folding.fold n U V μ).serve (Folding.chain (S := Γ.shape)) (l, h)) =
    .pure (foldOn g n l h U V μ, e) := by
  induction n generalizing l h U V with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨e, k⟩ := ih (l + 1) (g (.level l h (Folding.sent (2 ^ n) U V (μ 0)))).1
      (Folding.halve (2 ^ n) (g (.level l h (Folding.sent (2 ^ n) U V (μ 0)))).2 U)
      (Folding.halve (2 ^ n) (g (.level l h (Folding.sent (2 ^ n) U V (μ 0)))).2 V) (Fin.tail μ)
    exact ⟨e, ((congrArg (fixed g) (serve_seq (Folding.chain (S := Γ.shape)) (Folding.fold n _ _ _) _ _)).trans (fixed_seq ..)).trans
      ((congrArg (PMF.bind · _) k).trans (PMF.pure_bind ..))⟩

variable (A : Mat) (part : Finset (Party Γ) → Part) (v : Vault Γ)
theorem real_fresh : X.real (Y.S j) (v.answer A part Y j .fresh) w = (Common.unif Salt).map fun x => ((x, v), w) := rfl
theorem real_start (h : Y.S j ∉ X.C) (pid) : X.real (Y.S j) (v.answer A part Y j (.start pid)) w =
    .pure (((), v), { w with started := fun p M i => w.started p M i ∨ (p, M, i) = (pid, Y, Y.S j) }) := by
  rw [Vault.answer, real_map, real_ask, PMF.pure_map]
  refine congrArg (fun k => PMF.pure (((), v), { w with started := k })) ?_
  funext p M i
  by_cases e : i = Y.S j <;> simp [e, h, eq_comm]
theorem real_result (pid) : X.real (Y.S j) (v.answer A part Y j (.result pid)) w =
    .pure (((w.passed pid Y (Y.S j)).map (w.coins pid Y, ·), v), w) := rfl
theorem real_kappa (pid n) : X.real (Y.S j) (v.answer A part Y j (.kappa pid n)) w = .pure ((fun t =>
    (part (Y.team n)).kappa t + value (without j (piecesAt w.tapes Y (.kappa pid n (Y.S j) t))), v), w) := by
  rw [Vault.answer, real_map, real_every fun _ => X.real_pieces Y j w _, PMF.pure_map]
  simp only [pieces_seen]
theorem real_leaf (pid b k) : X.real (Y.S j) (v.answer A part Y j (.leaf pid b k)) w =
    Γ.draws.fix.bind fun a => (Common.unif Salt).map fun salt => let x : Secret Γ := { leaf := a.1, salt, held := a.2 }
      ((X.g (.other (.digest (.leaf pid b k (Y.S j) salt (maskedLeaf w.tapes Y pid b j x)))), v.put b k x), w) := by
  rw [Vault.answer, real_bind, real_every fun _ => X.real_pieces Y j w _, PMF.pure_bind, real_bind, real_sample,
    PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  simp only [comp, pieces_seen]; rfl
theorem real_toss (lst) : X.real (Y.S j) (v.answer A part Y j (.point lst)) w =
    .pure ((Γ.places.point (tossAt w.tapes Y lst) j, v), w) := by
  rw [Vault.answer, real_map, real_cells, PMF.pure_map]
  exact congrArg (fun k => PMF.pure ((k, v), w)) (point_seen j _ _ id)
theorem real_commit (pid b) : X.real (Y.S j) (v.answer A part Y j (.commit pid b)) w = (Common.unif Sd).map fun sd =>
    ((X.g (.other (.digest (.commit pid b (Y.S j) sd))), { v with sd := update v.sd b sd }), w) := rfl
theorem real_padded (pid) {b k a} (e : v.att b k = some a) (ω) : X.real (Y.S j) (v.answer A part Y j (.cells pid b k ω)) w =
    (Γ.draws.commit A (part (Y.team b)) ω a.leaf a.held).map fun y =>
      ((JointTest.cells (image A (JointTest.parts y.1)) + (show Pad 10 from X.g (.other (.pad pid b (Y.S j) (v.sd b) k))),
        v.put b k { a with nonce := y.1, held := y.2 }), w) := by
  rw [Vault.answer, e]; rfl
theorem real_gate (ct i) : X.real (Y.S j) (v.answer A part Y j (.gate ct i)) w =
    .pure ((w.tapes {Y.S j, i} (.gate ct (Y.S j) i), v), w) := by
  rw [Vault.answer, real_map, X.real_read w (mem_insert_self _ _), PMF.pure_map]
theorem real_reply (ct b) : X.real (Y.S j) (v.answer A part Y j (.reply ct b)) w =
    .pure ((v.sd b + ∑ p, if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then (show Sd from
      X.g (.other (.cover ct (Y.S p) (Y.S j) (w.tapes {Y.S p, Y.S j} (.gate ct (Y.S p) (Y.S j)))))) else 0, v), w) := by
  rw [Vault.answer, real_map, real_every (a := fun p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then (show Sd from
      X.g (.other (.cover ct (Y.S p) (Y.S j) (w.tapes {Y.S p, Y.S j} (.gate ct (Y.S p) (Y.S j)))))) else 0) fun p => ?_, PMF.pure_map]
  split
  · rw [real_bind, X.real_read w (by simp), PMF.pure_bind, real_ora]
  · rfl
theorem real_score (pid) {b k a} (e : v.att b k = some a) (c) : X.real (Y.S j) (v.answer A part Y j (.score pid b k c)) w =
    (Γ.draws.score (part (Y.team b)) c a.held).map fun y =>
      ((Coin.shown y.1 (Coin.mask j (bitsAt w.tapes Y pid b k j)), v.put b k { a with held := y.2, score := y.1 }), w) := by
  have k : Coin.mask j (fun l => seenBy j default (bitsAt w.tapes Y pid b k j l)) = Coin.mask j (bitsAt w.tapes Y pid b k j) :=
    sum_congr rfl fun l _ => by simp only [maskBit, bitSum, without_seen j _ _ fun a : Bool => a.toNat]
  rw [Vault.answer, e, Option.elim_some, real_bind, real_sample, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  simp only [comp, real_bind, real_bits, PMF.pure_bind, real_pure, k]
theorem real_prove {n : Name Γ} {a} (e : v.att n.b n.k = some a) (P) : X.real (Y.S j) (v.answer A part Y j (.prove n P)) w =
    (Γ.draws.radius a.held).map fun ϱ => ((proofOn X.g w.tapes (part (Y.team n.b)).kappa Y j n P a ϱ, v), w) := by
  obtain ⟨r, er, hr, -⟩ := X.real_masksOf Y j w n j
  have k (m) := without_seen j default (foldsAt w.tapes Y n m) id
  simp only [id] at k
  rw [Vault.answer, e, Option.elim_some, real_map, prove, real_bind, real_sample, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun ϱ => ?_)
  simp only [proofOn]
  rw [← hr]
  simp only [comp, real_bind, er, PMF.pure_bind]
  generalize Squares.Secrets.entries _ _ _ = o
  rcases o with _ | val
  · exact PMF.pure_map ..
  simp only [Option.elim_some, Option.bind_some]
  split
  · rw [real_bind]
    refine (congrArg (PMF.map _) (PMF.pure_bind ..)).trans ?_
    rw [real_bind, real_foldsOf, PMF.pure_bind, real_bind, real_onOracles]
    simp only [k]
    obtain ⟨u, eu⟩ := fixed_fold X.g 9 0 _ _ _ _
    rw [eu, PMF.pure_map, PMF.pure_bind, real_pure, PMF.pure_map]
  · exact PMF.pure_map ..
theorem real_answer (vw ct) (b k : Serial) (c γ x) : X.real (Y.S j) (v.answer A part Y j (.answer vw ct b k c γ x)) w = .pure
    (((fun p => if Pingo.Keeps p then some (Scene.partAt w.tapes Y ⟨ct, k, γ, x⟩ vw (Γ.seat j b p) j) else none,
      if Γ.Active b j then some (Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt w.tapes Y (.mask vw))
        (if j ∈ Γ.keepers b then (show Vec 5 Fq from X.g (.other (.lock vw (Y.S j) (keyAt w.tapes Y vw j)))) else 0)
        (modq (JointTest.parts ((v.att b k).elim 0 (·.nonce))).1 + scale c (part (Y.team b)).share) j) else none), v), w) := by
  have pads {R : Type} [AddCommGroup R] (D : Finset (Place Γ)) (m : Place Γ → Place Γ → R) (e : ∀ l, m l j = m j l) :
      Seeds.pads D (across j (m j)) j = Seeds.pads D m j :=
    sum_congr rfl fun l _ => by by_cases q : l = j <;> simp [across, q, e]
  have pair (c : Cell Γ) (l) : pairAt w.tapes Y c l j = pairAt w.tapes Y c j l := by rw [pairAt, pairAt, pair_comm]
  have last (z) : X.real (Y.S j) (do
      let Δ ← every fun p => (x p).point Y j
      (fun y => ((y, z), v)) <$> every fun p => if Pingo.Keeps p then do
        let i := Γ.seat j b p
        let key ← cells Y (.elem (.key vw (Y.S i))); let blind ← cells Y (.elem (.blind vw (Y.S i)))
        let pad ← pairs Y j (.elem (.pad vw (Y.S i)))
        pure (some (Seeds.part Γ.places i key blind (across j pad) j (Folding.total γ Δ)))
      else pure none : Code Γ (Act.Ans (.answer vw ct b k c γ x) × Vault Γ)) w = .pure (((fun p =>
        if Pingo.Keeps p then some (Scene.partAt w.tapes Y ⟨ct, k, γ, x⟩ vw (Γ.seat j b p) j) else none, z), v), w) := by
    rw [real_bind, real_every fun p => X.real_point Y j w _, PMF.pure_bind, real_map, real_every (a := fun p =>
      if Pingo.Keeps p then some (Scene.partAt w.tapes Y ⟨ct, k, γ, x⟩ vw (Γ.seat j b p) j) else none) fun p => ?_, PMF.pure_map]
    split
    · simp only [real_bind, real_cells, real_pairs, PMF.pure_bind, real_pure, Seeds.part, Scene.partAt]
      exact congrArg (fun a => PMF.pure (some a, w)) (congrArg₂ (· + ·) (congrArg₂ (fun a b => _ * (a + b * _))
        (point_without_seen j _ _ _ id) (point_seen j _ _ id)) (pads (R := F) _ (pairAt w.tapes Y (.elem (.pad vw _))) (pair _)))
    · rfl
  have q (u y : Vec 5 Fq) : Seeds.response (Γ.actives b) (Γ.keepers b) (across j (pairAt w.tapes Y (.mask vw) j)) u y j =
      Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt w.tapes Y (.mask vw)) u y j :=
    congrArg (y + · + _) (pads (R := Vec 5 Fq) (Γ.actives b) (pairAt w.tapes Y (.mask vw)) (pair _))
  rw [Vault.answer]
  split
  · rw [real_bind, real_pairs, PMF.pure_bind]
    split
    · rw [real_bind, real_cells, PMF.pure_bind, real_bind, real_ora, PMF.pure_bind]
      refine (last _).trans ?_
      have := without_seen j default (cellsAt w.tapes Y (.elem (.key vw (Y.S j)))) id
      simp only [id] at this
      dsimp only
      rw [this]; exact congrArg (fun a => PMF.pure (((_, some a), v), w)) (q _ _)
    · refine (last _).trans ?_
      dsimp only
      exact congrArg (fun a => PMF.pure (((_, some a), v), w)) (q _ _)
  · exact last _
end Ctx
end Pingo.Game
