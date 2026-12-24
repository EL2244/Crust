import Refine.GlazeLasting.Proof.Session.Read
import Refine.GlazeLasting.Proof.Use.Ring
import Refine.GlazeLasting.Proof.Use.Streams
/-! # Tests that open a step, and facts that all steps use -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open MoulinUnaided.Wire (Parties Form Route)
open GlazeLasting.Ring (each)

variable {α β γ δ : Type}
theorem go_ok (y : α) (g : α → Go β) : (liftM (Except.ok y : Except error.Abort α) >>= g) = g y := rfl
theorem go_err (e : error.Abort) (g : α → Go β) : (liftM (Except.error e : Except error.Abort α) >>= g).run = some (.error e) := rfl
theorem go_opt (o : Option α) (g : α → Go β) : (liftM o >>= g).run = o >>= fun y => (g y).run := by cases o <;> rfl
theorem go_pure (y : α) : (pure y : Go α).run = some (.ok y) := rfl
/-- A call that may refuse, against its text. -/
theorem gate {x : Result (core.result.Result α error.Abort)} {t : Except error.Abort β} {Q : α → β → Prop} (hx : x ⦃ r => Alike Q r t ⦄)
    {k : _ → Result γ} {g : β → Go δ} {R : γ → Except error.Abort δ → Prop}
    (stop : ∀ e, t = .error e → k (.Break (.Err e)) ⦃ r => R r (.error e) ⦄) (pass : ∀ a b, t = .ok b → Q a b → Runs (k (.Continue a)) (g b).run R) :
    Runs (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k) (liftM t >>= g).run R := by
  refine Runs.step (spec_mono hx fun r hr => ?_)
  rcases r with a | e <;> rcases t with e' | b <;> simp only [Alike] at hr
  · rw [branch_ok, bind_tc_ok, go_ok]; exact pass a b rfl hr
  · rw [branch_err, bind_tc_ok, go_err, hr]; exact stop _ rfl
theorem alike_of {r : core.result.Result Unit error.Abort} {t} (h : outcome id r = t) : Alike (fun _ _ => True) r t := by
  subst h; cases r <;> simp [outcome, Alike]
theorem check_alike (e) (b : Bool) {p : Prop} (h : b = true ↔ p) : error.check e b ⦃ r => Alike (fun _ _ => True) r (need p e) ⦄ := by
  rw [check_eq]; cases b
  · rw [need_neg (by simpa using h)]; simp [Alike]
  · rw [need_pos (h.1 rfl)]; simp [Alike]
theorem need_ok {p : Prop} {e u} (h : need p e = .ok u) : p := by unfold need at h; split at h <;> [assumption; cases h]
theorem due_alike {Q : α → β → Prop} {o : Option α} {x : Option β} (h : Option.Rel Q o x) :
    core.option.Option.ok_or o error.Abort.State ⦃ r => Alike Q r (due x) ⦄ := by
  cases h <;> simp_all [core.option.Option.ok_or, due, Alike]
theorem due_ok {x : Option α} {a} (h : due x = .ok a) : x = some a := by cases x <;> simp_all [due]
def ended (s : session.Session) : session.Session := { s with stage := session.ENDED }
/-- The turn of a step. -/
theorem turn_gate {s : session.Session} {σ : Sess} (hs : s.stage.val = σ.stage) (n : U8) {k : session.Session → _ → Result γ} {g : Unit → Go δ}
    {R : γ → Except error.Abort δ → Prop} (stop : ∀ e, k (ended s) (.Break (.Err e)) ⦃ r => R r (.error e) ⦄)
    (pass : σ.stage = n.val → Runs (k (ended s) (.Continue ())) (g ()).run R) :
    Runs (do let (r, s') ← session.Session.turn s n
             let cf ← core.result.Result.Insts.CoreOpsTry.branch r
             k s' cf) (liftM (σ.turn n.val) >>= g).run R := by
  unfold session.Session.turn
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair]
  exact gate (check_alike _ _ (by rw [← hs]; simp only [decide_eq_true_eq]; exact ⟨congrArg _, UScalar.eq_of_val_eq⟩)) (fun e _ => stop e)
    fun _ _ h _ => pass (need_ok h)
theorem stopped {σ : Sess} {p} (hq : planOf p = σ.plan) {k} {R : α → β → Prop} {s : session.Session} (h : s.stage = session.ENDED) (hp : s.plan = p) (e) :
    Goes σ k R (.Err e) s (.error e) := ⟨rfl, fun _ _ => ⟨by simp [h, session.ENDED, U8.rMax], hp ▸ hq⟩⟩
theorem went {σ k} {R : α → β → Prop} {s a b σ'} (h : R a b) (h' : SessionIs s σ') (t : σ.Then k σ') : Goes σ k R (.Ok a) s (.ok (b, σ')) :=
  ⟨⟨h, h', t⟩, nofun⟩

/-! ## Lengths of what is sent -/
theorem sent_plain {R f} {ps : Parties} {j} (hj : j < ps.signers.length) (hR : R = .summed ∨ ∃ a b, R = .products a b) :
    MoulinUnaided.Wire.len ((Plan.field R f).sent ps j) = f.len := by
  rcases hR with rfl | ⟨a, b, rfl⟩ <;>
    simp [Plan.field, MoulinUnaided.Wire.Field.sent, Parties.places, hj, MoulinUnaided.Wire.Field.entryOf, MoulinUnaided.Wire.len]
theorem sent_handed {n} {ps : Parties} {j} (hj : j < ps.signers.length) :
    MoulinUnaided.Wire.len ((Plan.field .handed (.bytes n)).sent ps j) = (ps.signers.length - 1) * n := by
  have := others_length hj
  simp [Plan.field, MoulinUnaided.Wire.Field.sent, Parties.places, Parties.others, hj, MoulinUnaided.Wire.Field.entryOf, MoulinUnaided.Wire.len, Form.len, Form.bytes,
    show ((List.range ps.signers.length).erase j).length = ps.signers.length - 1 by omega, show (n * 8 + 7) / 8 = n by omega]
theorem hand_length (π : Pairs) (j step ctx m) : (π.hand j step ctx m).length = m.length + 32 := by simp [Pairs.hand, Pairs.tag, Mldsa.read]
theorem flat_length {l : List α} {f : α → List β} {n} (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.forall_mem_cons] at h; simp [h.1, ih h.2, Nat.succ_mul, Nat.add_comm]
theorem one_vec (v : alloc.vec.Vec U8) : owned (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [v]))).val = [bytes v.val] := by
  simp [alloc.slice.Slice.into_vec, owned]

/-! ## Lists by element and place -/
theorem each_get [Inhabited α] {n j i : ℕ} (f : ℕ → ℕ → α) (hi : i < 256) (h : 256 * j + i < n) : (each n f)[256 * j + i]! = f j i := by
  simp [each, h, show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega]
theorem each_succ (j : ℕ) (f : ℕ → ℕ → α) : each (256 * (j + 1)) f = each (256 * j) f ++ (List.range 256).map (f j) := by
  unfold each
  rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi; simp [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega]
theorem each_zero {Z : Type} {f : Z → Result Z} (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (hf x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem array_wipe {Z : Type} {N} (i : zeroize.Zeroize Z) (hf : ∀ x, i.zeroize x ⦃ _ => True ⦄) (a : Std.Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize i a ⦃ _ => True ⦄ := spec_bind (each_zero hf _) fun _ _ => (spec_ok _).2 trivial
theorem vec_wipe {Z : Type} (i : zeroize.Zeroize Z) (hf : ∀ x, i.zeroize x ⦃ _ => True ⦄) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := spec_bind (each_zero hf _) fun _ _ => (spec_ok _).2 trivial
theorem zq_wipe (x) : (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes).zeroize x ⦃ _ => True ⦄ := by
  show zq.Zq.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
  unfold zq.Zq.Insts.CoreDefaultDefault.default; simp [core.default.DefaultArray.default]
theorem cols_wipe (x) : Array.Insts.ZeroizeZeroize.zeroize (N := 31#usize) (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes) x ⦃ _ => True ⦄ :=
  array_wipe _ zq_wipe x
/-- The sizes of chains. -/
theorem chain_sizes : 155 * ((Moulin.Sampler.weights 18 (185 * 2 ^ 42)).sum : ℤ) < 2 ^ 59 ∧ 155 * ((Moulin.Sampler.weights 23 (185 * 2 ^ 56)).sum : ℤ) < 2 ^ 80 ∧
    155 * ((Moulin.Sampler.weights 44 (190 * 2 ^ 114)).sum : ℤ) < 2 ^ 140 ∧ 155 * ((Moulin.Sampler.weights 39 (208 * 2 ^ 99)).sum : ℤ) < 2 ^ 140 := by
  decide +kernel
theorem chain_length [moulin_core.Ext] (key l k n last count) : (Draws.chain key l k n last count).length = count := by simp [Draws.chain]

end Refine.GlazeLasting.Session
