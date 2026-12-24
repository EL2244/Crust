import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Routed
import Glaze.Game.Quantum.At228.Proof.Argument.Blinded
/-! # Reads and writes of the simulator under fixed oracles, and zero knowledge of one block -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Top fixed_map fixed_seq given_holds mean_bijective)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Cells
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open At228.Argument
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (G : (z : All Γ) → z.Ans) (k : Bench Γ)

/-! ## Reads -/
theorem noDraw_read (z : Ora₃ Γ) : NoDraw (sunk (k.read z)) := by
  have salt {X : Type} (o : Option (B32 × X × Dig)) (x s) (c : Option B32 → Cell Γ) : NoDraw (sunk (salted o x s c)) := by
    unfold salted
    generalize Option.filter _ o = o'
    rcases o' with _ | y
    · exact fun _ => trivial
    · rw [Option.elim_some]; split_ifs; exacts [trivial, fun _ => trivial]
  cases z with
  | leaf b p x s => rw [Bench.read]; cases short b; exacts [fun _ => trivial, by rw [Option.elim_some]; exact salt ..]
  | entries b j x s => rw [Bench.read]; split_ifs; cases short b; exacts [fun _ => trivial, by rw [Option.elim_some]; exact salt .., fun _ => trivial]
  | block b root t => rw [Bench.read]; cases short b <;> exact fun _ => trivial
  | tree l r => rw [Bench.read]; cases (List.range 18).findSome? (k.path · (l, r)); exacts [fun _ => trivial, trivial]
  | finish t q v n => rw [Bench.read]; generalize Option.filter _ _ = o; cases o <;> exact fun _ => trivial
  | _ => exact fun _ => trivial
/-- The oracles of the argument, as a bench shows them. -/
def seen (z : Ora₃ Γ) : z.Ans := Hop.eval G (sunk (k.read z))
theorem fixed_read (z : Ora₃ Γ) : fixed G (sunk (k.read z)) = .pure (seen G k z) := Hop.fixed_eval G (noDraw_read k z)
theorem fixed_reads (p : Code₃ Γ α) : fixed G (sunk (k.reads p)) = fixed (seen G k) p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext ih)
  | ask z f ih =>
    show fixed G (sunk (k.read z >>= fun r => k.reads (f r))) = _
    rw [sunk, via_bind, fixed_seq]
    exact (congrArg (PMF.bind · _) (fixed_read G k z)).trans ((PMF.pure_bind ..).trans (ih _))
/-- The oracles that give challenges. -/
def chal (z : Ora₃ Γ) : z.Ans := G (.inl (.inl z))
theorem seen_chal (h : k.toil = fun _ => none) {z : Ora₃ Γ} (c : IsChallenge z) : seen G k z = chal G z := by
  cases z with
  | finish t q v n => unfold seen; rw [Bench.read, h]; rfl
  | degree | mix | points => rfl
  | _ => exact c.elim

/-! ## Writes -/
def put : (Σ z : Ora₃ Γ, z.Ans) → Bench Γ
  | ⟨.leaf b p x salt, d⟩ => { k with leaf := update k.leaf (b, p) (some (salt, x, d)) }
  | ⟨.entries b j x salt, d⟩ => { k with entries := update k.entries (b, j) (some (salt, x, d)) }
  | _ => k
theorem put_toil (y) : (put k y).toil = k.toil := by obtain ⟨z, v⟩ := y; cases z <;> rfl
/-- The host of a program that reads and writes, while the work has no tries of its own. -/
def quill : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Bench Γ → Deep Γ (Two Ora₃.Ans (fun _ => Unit) y × Bench Γ)
  | .inl z, g => (·, g) <$> g.read z
  | .inr y, g => pure ((), put g y)
theorem pen_false (p : Pen Γ α) : k.pen false p = p.serve quill k := by
  unfold Bench.pen
  congr 1
  funext y g
  rcases y with z | ⟨z, v⟩ <;> cases z <;> first | rfl | simp [quill]
theorem pen_reading (p : Code₃ Γ α) : k.pen false (reading p) = (·, k) <$> k.reads p := by
  rw [pen_false, reading, serve_via]
  simp only [serve_call, quill]
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [Bench.reads, serve_seq, serve_sample, via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [Bench.reads, serve_seq, serve_call, via_bind, via_call, bind_map_left, _root_.map_bind, ih]
def penned : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Bench Γ → PMF (Two Ora₃.Ans (fun _ => Unit) y × Bench Γ)
  | .inl z, g => .pure (if IsChallenge z then chal G z else seen G g z, g)
  | .inr y, g => .pure ((), put g y)
/-- The distribution of result and bench. -/
def inked (p : Pen Γ α) (k : Bench Γ) : PMF (α × Bench Γ) := lawWith (penned G) p k
theorem fixed_pen (h : k.toil = fun _ => none) (p : Pen Γ α) : fixed G (sunk (k.pen false p)) = inked G p k := by
  rw [pen_false, sunk, via_serve, Common.fixed_serve]
  refine (lawWith_congr (Inv := fun g : Bench Γ => g.toil = fun _ => none) (fun y g hg => ?_) (fun y g hg r hr => ?_) p h).symm
  · rcases y with z | y
    · refine Eq.trans ?_ ((congrArg (fixed G) (via_map ..)).trans ((fixed_map ..).trans
        ((congrArg (PMF.map _) (fixed_read G g z)).trans (PMF.pure_map ..)))).symm
      rw [penned]
      split_ifs with c
      · rw [seen_chal G g hg c]
      · rfl
    · rfl
  · rcases y with z | y <;> rw [(PMF.mem_support_pure_iff ..).1 hr]
    · exact hg
    · exact (put_toil ..).trans hg
theorem inked_toil (p : Pen Γ α) : ∀ r ∈ (inked G p k).support, r.2.toil = k.toil :=
  lawWith_inv (Inv := fun g : Bench Γ => g.toil = k.toil) (fun y g hg r hr => by
    rcases y with z | y <;> rw [(PMF.mem_support_pure_iff ..).1 hr]
    · exact hg
    · exact (put_toil ..).trans hg) p rfl
theorem inked_same {p p' : Pen Γ α} (e : p.Same p') : inked G p k = inked G p' k := e ..
theorem inked_pure (a : α) : inked G (pure a) k = .pure (a, k) := rfl
theorem inked_seq (p : Pen Γ α) (f : α → Pen Γ β) : inked G (p >>= f) k = (inked G p k).bind fun r => inked G (f r.1) r.2 := lawWith_seq ..
theorem inked_map (f : α → β) (p : Pen Γ α) : inked G (f <$> p) k = (inked G p k).map fun r => (f r.1, r.2) := lawWith_map ..
theorem inked_draw (l : PMF α) (f : α → Pen Γ β) : inked G (sample l >>= f) k = l.bind fun a => inked G (f a) k := rfl
theorem inked_challenge {z : Ora₃ Γ} (h : IsChallenge z) (f : z.Ans → Pen Γ β) :
    inked G (reading (ora₃ z) >>= f) k = inked G (f (chal G z)) k := by
  have : inked G (reading (ora₃ z)) k = .pure (chal G z, k) := by rw [inked, reading, ora₃, via_call, lawWith_call, penned, if_pos h]
  rw [inked_seq, this, PMF.pure_bind]
theorem inked_write (z : Ora₃ Γ) (v : z.Ans) (f : Unit → Pen Γ β) : inked G (writing z v >>= f) k = inked G (f ()) (put k ⟨z, v⟩) :=
  PMF.pure_bind ..
theorem inked_work (t q v tries n) (f : ℕ × Finset (Fin 8192) → Pen Γ β) :
    inked G (reading (work t q v tries n) >>= f) k = inked G (f (workOf (chal G) t q v tries n)) k := by
  induction tries generalizing n with
  | zero => rfl
  | succ tries ih =>
    rw [work, reading_seq, LawfulMonad.bind_assoc, inked_challenge G k (z := .finish t q v n) trivial, workOf]
    split_ifs
    · rfl
    · exact ih _

/-! ## One block -/
variable (b : Name Γ) (ds : Fin 8192 → Dig) (f : Front) (d : Dig) (s : Shown)
/-- The end of an opening, for the salt of the leaf, the combined values, the start of the work and the shown entries. -/
def closing (m : Told) (salt : B32) (v₂ : Fin 7 → Fin 4 → Fin 32 → Score) (n : ℕ) (a : Fin 8192 → Top) : PMF ((Opened × B32 × Proof) × Bench Γ) :=
  let t := startOf b s f m.1 m.2.1; let q := m.2.2.1; let w := workOf (chal G) t q (m.2.2.2, v₂) (2 ^ 20) n
  (inked G (each 8192 fun p => openAt b ds f w.2 (leafValues (chal G (.degree b f.tree.top)) f.test (chal G (.points t q)) (m.2.2.2, v₂)) p (a p))
    (put k ⟨.entries b (s.1 % Γ.ρ.K) m.1 salt, d⟩)).map fun r => ((m.1, salt, ⟨f.tree.top, f.test, m.2.1, q, (m.2.2.2, v₂), w.1, r.1⟩), r.2)
/-- The rest of an opening, once the columns have fixed their messages. -/
def after (m : Told) : PMF ((Opened × B32 × Proof) × Bench Γ) :=
  (Common.unif B32).bind fun salt => (Common.unif (Fin 7 → Fin 4 → Fin 32 → Score)).bind fun v₂ => (Common.unif (Fin (2 ^ 63))).bind fun n =>
    (Common.unif (Fin 8192 → Top)).bind (closing G k b ds f d s m salt v₂ n)
theorem inked_fake (hb : b.2.2 = s.1 / Γ.ρ.K) :
    inked G (fakeOpen ds f d b s) k = (At228.Argument.drawn b s f (fun t => chal G (.mix t)) fun t q => chal G (.points t q)).bind (after G k b ds f d s) := by
  obtain ⟨id, i, n⟩ := b
  obtain rfl : n = s.1 / Γ.ρ.K := hb
  unfold fakeOpen Faked.prove At228.Argument.drawn after closing
  simp only [Option.elim_some, _root_.map_bind, inked_draw, unif_prod (α := Opened) (β := B32), PMF.bind_bind, PMF.bind_map, comp_def, inked_write,
    inked_challenge _ _ (z := .mix _) trivial, inked_challenge _ _ (z := .points _ _) trivial, inked_work, inked_challenge _ _ (z := .degree _ _) trivial]
  refine congrArg _ (funext fun leaf => ?_)
  iterate 3 refine (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  rw [inked_seq, inked_same _ _ (loop_fake _ ds f _ (leafValues _ _ _ _)), inked_draw, PMF.bind_bind]
  rfl
theorem inked_half (hg : ∀ z, chal G z ∈ z.law.support) (x : Opened) (w : Spot → Score) (z : Sealed) (last : ∀ g, 236 ≤ g.val → z.col g = 0)
    (masks : z.mask = (remask z (chal G (.degree b f.tree.top)) f.test).mask) :
    let m := told b s f x w (fun t => chal G (.mix t)) (fun t q => chal G (.points t q)) z.col
    inked G (halfOpen z ds f d b s x w) k =
      (Common.unif B32).bind fun salt => (Common.unif (Fin (2 ^ 63))).bind fun n => closing G k b ds f d s m salt
        (fun i k u => ∑ r, chal G (.points (startOf b s f m.1 m.2.1) m.2.2.1) i ^ r.val * z.more u k r) n
        (topsOf z.col fun u k r => z.more u k (r.castLE (by norm_num))) := by
  intro m
  unfold halfOpen Sealed.prove
  simp only [reading_seq, reading_sample, reading_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, inked_draw, inked_write,
    inked_challenge _ _ (z := .mix _) trivial, inked_challenge _ _ (z := .points _ _) trivial, inked_work]
  refine congrArg _ (funext fun salt => congrArg _ (funext fun n => ?_))
  rw [inked_seq, loop_half b ds f _ (leafValues (chal G (.degree b f.tree.top)) f.test (chal G (.points (startOf b s f m.1 m.2.1) m.2.2.1))
    (m.2.2.2, fun i k u => ∑ r, chal G (.points (startOf b s f m.1 m.2.1) m.2.2.1) i ^ r.val * z.more u k r)) _ _ _ fun p => by
      rw [masks]
      exact leafValues_true z last _ _ (points_apart _ hg (startOf b s f m.1 m.2.1) m.2.2.1).1 (points_ne _ hg _ _) p, topsOf_row]
  unfold closing
  simp only [m, told, startOf, inked_pure, PMF.map, comp_def]
theorem closing_congr (m salt v₂ n) {a a' : Fin 8192 → Top}
    (h : ∀ p ∈ (workOf (chal G) (startOf b s f m.1 m.2.1) m.2.2.1 (m.2.2.2, v₂) (2 ^ 20) n).2, a p = a' p) :
    closing G k b ds f d s m salt v₂ n a = closing G k b ds f d s m salt v₂ n a' := by
  unfold closing
  refine congrArg (fun l => PMF.map _ (inked G (each 8192 l) _)) (funext fun p => ?_)
  unfold openAt
  split_ifs with c
  · rw [h p c]
  · rfl
theorem inked_honest (hg : ∀ z, chal G z ∈ z.law.support) (x : Opened) (w : Spot → Score) (col) (last : ∀ g, 236 ≤ g.val → col g = 0) :
    ((Common.unif (Fin 32 → Rows)).bind fun more => (Common.unif Test).bind fun mask => (Common.unif (Fin 8192 → B32)).bind fun salt =>
      inked G (halfOpen (remask ⟨col, more, mask, salt⟩ (chal G (.degree b f.tree.top)) f.test) ds f d b s x w) k) =
    after G k b ds f d s (told b s f x w (fun t => chal G (.mix t)) (fun t q => chal G (.points t q)) col) := by
  have half (more mask salt) := inked_half G k b ds f d s hg x w (remask ⟨col, more, mask, salt⟩ (chal G (.degree b f.tree.top)) f.test) last (by
    conv_rhs => rw [remask, remask_row]
    rfl)
  simp only [half]
  simp only [remask, PMF.bind_const]
  generalize told b s f x w (fun t => chal G (.mix t)) (fun t q => chal G (.points t q)) col = m
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun salt => ext_mean fun φ => ?_))
  simp only [mean_bind]
  refine (mean_bijective (split_more (points_apart _ hg (startOf b s f m.1 m.2.1) m.2.2.1).1 (points_ne _ hg _ _)) fun y =>
    mean (Common.unif (Fin (2 ^ 63))) fun n => mean (closing G k b ds f d s m salt y.1 n (topsOf col y.2)) φ).trans ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun v₂ _ => (mean_comm ..).trans (mean_congr _ fun n _ => ?_)
  exact mean_tops col (workOf_card _ hg ..) (fun a => mean (closing G k b ds f d s m salt v₂ n a) φ) fun a a' h => by
    rw [closing_congr G k b ds f d s m salt v₂ n h]
/-- The honest opening with late columns has the distribution of the simulated one, together with the bench. -/
theorem inked_blind (hg : ∀ z, chal G z ∈ z.law.support) {x : Leaf} {y κ} (hb : b.2.2 = s.1 / Γ.ρ.K) (hw : Solves Γ.ρ s (x.witness y))
    (hκ : x.1.κ = κ) (φ) : mean (inked G (fakeOpen ds f d b s) k) φ =
      mean (sealedBy (chal G) κ b f) fun z => mean (inked G (halfOpen z ds f d b s x.entries (x.witness y)) k) φ := by
  subst hκ
  rw [inked_fake G k b ds f d s hb, ← At228.Argument.columns.2 Γ b s f x y _ _ hw (points_apart _ hg), PMF.bind_map, ← mean_bind, sealedBy, PMF.bind_map]
  unfold sealing
  simp only [Ladder.pmf_bind, Ladder.pmf_pure, PMF.bind_bind, PMF.pure_bind, comp_def]
  exact congrArg (mean · φ) (bind_congr_support _ fun col hc => (inked_honest G k b ds f d s hg _ _ col (given_holds (At228.Argument.columns.1 _) hc).2.2).symm)

end Glaze.Game.At228.Quantum.Argument.Cells
