import Refine.Gyre.Proof.Accepts
import Refine.Gyre.Proof.Keys
/-! # The end of key generation, and the completion with short masks -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt nth_val pack unpack)
open Mldsa (Poly AllRed Red vq rq fv)
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {f : ℕ → Fq} {n : ℕ}

theorem opens_then {α : Type} {v : ℕ → Fq} {k : (ℕ → Fq) → Gyre.Circuit.Circ Fq α} {call : Result field.Shares}
    {P : Slice U32 → List Fq → Gyre.Circuit.Circ Fq α → Prop} (h1 : call ⦃ r => Has r.val n v ⦄)
    (h2 : ∀ (o : Slice U32) (w : List Fq), Reads o.val n (w.getD · 0) → P o w (k (w.getD · 0))) :
    Opens (Gyre.Circuit.opens 0 0 n v >>= k) n call P :=
  ⟨(List.range n).map v, fun w => k (w.getD · 0), rfl, by simp, spec_mono h1 fun _ h => holds_range.2 h,
    fun o w ho hw => h2 o w (hw ▸ ho.reads)⟩
theorem seed_of_spec {o : Slice U32} (ho : Reads o.val 16 f) :
    finish.seed_of o ⦃ seed => Rust.fixed 32 seed.val = fun j : Fin 32 => Fin.ofNat 256 (unpack 2 256 f j) ⦄ := by
  unfold finish.seed_of finish.seed_of_loop
  refine index_loop _ (fun k (x : Array U8 32#usize) => ∀ j < 2 * k, (x.val[j]!).val = unpack 2 256 f j) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro j it it' x hj e h
    have hj : j.val < 16 := hj
    simp only [finish.seed_of_loop.body, e, bind_tc_ok]
    refine spec_bind (read_slice ho rfl hj) fun y hy => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x1, ex1⟩
    refine spec_bind (read_slice ho rfl hj) fun z hz => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨x2, ex2⟩
    have c3 : i3.val = i1.val := by rw [e3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 256; omega)
    have c9 : i9.val = i6.val := by rw [e9, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 256; omega)
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [ex2, Mldsa.set_get x1 i8 i9 k (by show _ < 32; omega), ex1, Mldsa.set_get x i2 i3 k (by show _ < 32; omega)]
    split_ifs with c c'
    · rw [c9, e6, e5, hz.val, unpack, show k / 2 = j.val by omega, show k % 2 = 1 by omega, pow_one]
    · rw [c3, e1, hy.val, unpack, show k / 2 = j.val by omega, show k % 2 = 0 by omega, pow_zero, Nat.div_one]
    · exact h k (by omega)
  · intro it it' x e h
    simp only [finish.seed_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, funext fun j => Fin.ext ?_⟩
    have hl : j.val < x.val.length := by rw [x.property]; exact j.2
    have := h j.val j.2
    rw [getElem!_pos x.val j.val hl] at this
    rw [Fin.val_ofNat, ← this, Nat.mod_eq_of_lt (by scalar_tac)]
    exact bytes_getD hl
theorem public_vector_spec {a : mldsa.ring.Matrix} {s1 s2 : Slice U32} {u : Vec 5 Fq} {v : Vec 6 Fq} (ha : Shaped a)
    (h1 : Reads s1.val 1280 (nth u)) (h2 : Reads s2.val 1536 (nth v)) :
    finish.public_vector a s1 s2 ⦃ r => Has r.val 1536 (nth (matAct (matrixOf a) u + v)) ⦄ := by
  have hN := N2_val
  unfold finish.public_vector finish.public_vector_loop
  refine spec_bind (apply_spec ha h1) fun w hw => ?_
  rw [show (fun c : Fin (5 * 256) => nth u c) = u from funext (nth_val u)] at hw
  generalize matAct (matrixOf a) u = y at hw ⊢
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val 1536 fun c => if c < k then nth (y + v) c else nth y c) _ _ _ _
    (by simp) (hw.congr fun c _ => (if_neg (by simp)).symm) ?_ ?_
  · intro c it it' o hc e h
    simp only [finish.public_vector_loop.body, e, bind_tc_ok]
    refine spec_bind (read_vec h.reads rfl (by omega)) fun x hx => spec_bind (read_slice h2 rfl (by omega)) fun z hz =>
      spec_bind (add_is hx hz) fun s hs => ?_
    refine write_vec h (i := c) (by omega) hs (fun s => ok (cont (it', s))) fun s' hs' => ?_
    refine (spec_ok _).2 ⟨_, rfl, hs'.congr fun k _ => ?_⟩
    by_cases ek : k = c.val
    · rw [ek, Function.update_self, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), nth_add]
    · rw [Function.update_of_ne ek]; exact if_congr (by omega) rfl rfl
  · intro it it' o e h
    simp only [finish.public_vector_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun c hc => if_pos (by omega)⟩
attribute [local irreducible] List.range Gyre.Circuit.opens
/-- The second part of `Generates`. -/
theorem key_finishes (rho : field.Shares) (s1 s2 : Slice U32) (k : Gyre.Circuit.Material Fq)
    (h0 : Holds rho.val (List.ofFn k.rho)) (h1 : Holds s1.val (List.ofFn k.s1)) (h2 : Holds s2.val (List.ofFn k.s2)) :
    Opens (Gyre.Circuit.keyFinish E k) 16 (.ok rho) fun o _ c => finish.seed_of o ⦃ seed =>
      mldsa.sample.expand_a .MlDsa65 seed ⦃ a => Opens c 1536 (finish.public_vector a s1 s2) fun _ t c =>
        c = .ret (Rust.fixed 32 seed.val, (t.getD · 0)) ⦄ ⦄ := by
  unfold Gyre.Circuit.keyFinish
  refine opens_then ((spec_ok _).2 (holds_ofFn.1 h0)) fun o w ho => spec_mono (seed_of_spec ho) fun seed hs => ?_
  obtain ⟨a, e, ha, -⟩ := spec_imp_exists (Mldsa.expand_a_spec .MlDsa65 seed)
  have hp := public_vector_spec ha (holds_ofFn.1 h1).reads (holds_ofFn.1 h2).reads
  rw [← E_eq e] at hp
  rw [e, spec_ok, ← hs]
  exact opens_then hp fun _ _ _ => rfl
open Classical in
/-- The rounds after the challenge, for the high bits `w₁`. -/
def later (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Gyre.Circuit.Ready Fq) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    Gyre.Circuit.Circ Fq (Option Sig) :=
  Gyre.Circuit.opens 0 0 2816 (joined (r.xi + 8 • scale (cOf mu w1) s1) (r.x - 16 • scale (cOf mu w1) (t - A.app s1))) >>= fun o =>
    if Gyre.Online.Passes t (cOf mu w1) (w1, fun i => o i, fun k => o (1280 + k)) then
      Gyre.Circuit.opens 0 0 640 (pack 2 1024 (r.m + Gyre.Circuit.const 288)) >>= fun o' =>
        pure (some (Gyre.Online.signature A t (ctOf mu w1) (cOf mu w1) (w1, fun i => o i, fun k => o (1280 + k))
          fun i => (unpack 2 1024 o' i : ℤ) - 288))
    else pure none
attribute [local irreducible] sampleInBall take w1Encode Gyre.Online.Passes Gyre.Online.signature pack unpack scale Mat.app
theorem finish_eq (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Gyre.Circuit.Ready Fq) (mu : Bytes) :
    Gyre.Circuit.finish H A t s1 r mu = Gyre.Circuit.opens 0 0 308 (pack 5 16 (r.e - 1)) >>= fun o =>
      later A t s1 r mu fun k => (unpack 5 16 o k : ℕ) + 1 - (r.d k).val := by
  have e : ((fun k => t k • (1 : Fq)) - matAct A s1) = t - A.app s1 := by
    rw [Gyre.Circuit.matAct_eq]; exact congrArg (· - A.app s1) (funext fun k => mul_one _)
  unfold Gyre.Circuit.finish later joined
  simp only [Gyre.Circuit.scaleAct_eq, e]
theorem finishes : Finishes := by
  intro key rho t share s1 hk hs
  refine spec_mono (transformed_spec hk (holds_ofFn.1 hs).reads) fun hat hh ready r mu ⟨h1, h2, _, h4, h5, h6⟩ => ?_
  rw [finish_eq]
  refine opens_then (digits_spec (holds_ofFn.1 h5).reads) fun o₁ w₁ ho₁ =>
    spec_mono (challenge_spec mu (reads_deref (holds_ofFn.1 h6).reads) ho₁) fun ch hc => ?_
  simp only [nth_val] at hc
  generalize (fun k : Fin (6 * 256) => ((unpack 5 16 (w₁.getD · 0) k : ℕ) : ZMod 16) + 1 - (r.d k).val) = w1 at hc ⊢
  unfold later
  refine opens_then (responses_spec hc (reads_deref hh.reads) (holds_ofFn.1 h1).reads (holds_ofFn.1 h4).reads) fun o₂ w₂ ho₂ =>
    spec_mono (accepts_spec hk hc ho₂) fun pass hp => ?_
  cases pass with
  | true =>
    rw [if_pos rfl, if_pos (hp.1 rfl)]
    exact opens_then (mask_spec (holds_ofFn.1 h2).reads) fun o₃ w₃ ho₃ => ⟨_, rfl, signature_spec hk hc ho₂ ho₃⟩
  | false => rw [if_neg (by simp), if_neg fun h => Bool.false_ne_true (hp.2 h)]; rfl
end Refine.Gyre
