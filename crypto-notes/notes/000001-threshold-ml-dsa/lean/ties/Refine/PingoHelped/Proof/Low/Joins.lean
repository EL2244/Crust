import Refine.Pingo.Proof.Draws.Joined
import Refine.Pingo.Proof.Steering.Own
import Refine.PingoHelped.Proof.Low.Nonce
/-! # The draws and the rotation, apart from a key -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo hiding up128 set_get
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs)
open List (ofFn)
namespace Jn
open Refine.Pingo.Dr Refine.Pingo.Ow
variable [Ext] (hw : Words64) {O : Outside} {r : Coin.Row} {T : latent.Twist → Squares.Vectors} {S : ℕ → Shaped}
  {A : Vector (Vector Fips204.Rq 5) 6} (ht : ∀ tr b k p, ∀ w ∈ O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w))
include hw
theorem own_fix (d f i) (hd : Gives d f i) : Runs (latent.fix d) ((own O r T S (Fips204.toMat A)).fix f i) fun r y => r.1 = y.1 ∧ Gives r.2 f y.2 ∧
    (∀ a ∈ r.1.a.val, |a.val| ≤ 2 ^ 14) ∧ r.1.u.val < 2 ^ 32 := by
  simp only [own, on_stream hd]
  refine runs_map ((fixes hw d f i hd).mono fun r y _ ⟨h1, h2, _, h4, h5⟩ => ⟨fixed_eq h1, h2, fun a ha => ?_, h1.2.2 ▸ h5⟩)
  obtain ⟨t, e⟩ := mem_of h1.2.1 ha; exact e ▸ h4 t
include ht
theorem drew {x w} (h : (own O r T S (Fips204.toMat A)).Drew x w) : (∃ hat : Fin 257 → ℤ, IntsAre x.direction.val hat ∧
    ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧ x.u.val < 2 ^ 32) ∧ w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w) := by
  obtain ⟨⟨f, i, j, e⟩, tr, b, k, p, e'⟩ := h
  obtain ⟨⟨d, hd⟩, e⟩ := of_stream e
  obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨r, h1, -, h2, -, h3⟩ := runs_some (fixes hw d f i hd) e
  cases e1
  rw [← fixed_eq h1]
  exact ⟨⟨_, h1.1, h2, h1.2.2 ▸ h3⟩, ht tr b k p w e'⟩
theorem own_latent (d f i x w) (hd : Gives d f i) (h : (own O r T S (Fips204.toMat A)).Drew x w) :
    Runs (latent.draw d x w) ((own O r T S (Fips204.toMat A)).latent x w f i) fun r y =>
    r.1 = y.1 ∧ Gives r.2 f y.2 ∧ r.1.g.length = 257 ∧ r.1.shell.val = Scores.shell (Scores.rank x.u.val w.shift.val) ∧
    Squares.least r.1.shell.val ≤ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends r.1.shell.val ∧
    ∀ v ∈ r.1.g.val, |v.val| < 2 ^ 96 := by
  obtain ⟨⟨hat, h1, h2, h3⟩, h4, h5⟩ := drew hw ht h
  have := latents hw d f i x w hat (T w) hd h1 h2 h3 h4 h5
  rw [← fn_of h1] at this
  simp only [own, on_stream hd]
  refine runs_map (this.mono fun r y hy ⟨a1, a2, a3, a4, a5⟩ => ⟨latent_eq a1, a2, len_of a1.2.2, ?_, by rw [a1.1, a1.2.1]; exact a3,
    by rw [a1.1, a1.2.1]; exact a4, fun v hv => ?_⟩)
  · obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 hy
    rw [a1.1, ← e]
  · obtain ⟨t, e⟩ := mem_of a1.2.2 hv
    have := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans_lt a5
    exact e ▸ abs_lt_of_sq_lt_sq (this.trans (by norm_num)) (by norm_num)
theorem own_nonce {d0 s p t n} (hr : OnRow d0 r) (p1 : Prompt) (p2 : Samples s d0 p A) (p3 : IsShape t r (S n)) (d f i) (l : glaze.latent.Latent)
    (g : Slice I128) (hd : Gives d f i) (hg : g.val = l.g.val.take 256)
    (h : ∃ x w f i j, (own O r T S (Fips204.toMat A)).Drew x w ∧ (own O r T S (Fips204.toMat A)).latent x w f i = some (l, j)) :
    Runs (glaze_helped.nonce.build d s p t g) ((own O r T S (Fips204.toMat A)).nonce n l f i) fun r y => Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧
      r.1.cells.length = 6 ∧ (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧ r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧
      y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq) := by
  obtain ⟨x, w, f', i', j, h, e⟩ := h
  obtain ⟨⟨hat, h1, h2, h3⟩, h4, h5⟩ := drew hw ht h
  obtain ⟨⟨d', hd'⟩, e⟩ := of_stream e
  obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
  rw [fn_of h1] at e
  obtain ⟨r', a1, -, -, -, a5⟩ := runs_some (latents hw d' f' i' x w hat (T w) hd' h1 h2 h3 h4 h5) e
  have hl : IsLatent l y.1 := by cases e1; exact latent_eq a1 ▸ a1
  obtain ⟨q1, q2⟩ := (nonces hw d0 r hr).2 s p A t (S n) d f i g y.1.2.2 p2 p3 hd (by rw [hg, ← show ints l.g.val = _ from hl.2.2]; exact List.map_take) a5
  simp only [own, fn_of hl.2.2]
  refine runs_map ?_
  rcases e2 : nonceAt r (S n) (Fips204.toMat A) y.1.2.2 f i with _ | z
  · exact q1 p1 e2
  refine Runs.some (spec_mono (q2 z e2) ?_)
  rintro ⟨r', d''⟩ ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨b1, b2.ge.trans' (by norm_num), b5, fun p' hp v hv => ?_, ?_, funext fun k => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
    have ha' : a < 11 := by scalar_tac
    have hc' : c < 256 := by simpa using hc
    have := b4 ⟨256 * a + c, by omega⟩
    rw [← b3, joined] at this
    dsimp only at this
    rw [show (256 * a + c) / 256 = a by omega, show (256 * a + c) % 256 = c by omega, getElem!_pos r'.y.val a ha,
      getElem!_pos (r'.y.val[a]).val c hc] at this
    exact this.trans (by norm_num)
  · dsimp only; rw [b6]
  · rw [← b3]; rfl
omit ht
variable [Nonempty Scores.KeptWords] (hp : Proposes)
include hp
theorem own_twist (hm : Matrices) (tr b k p) : Runs (latent.twist tr b k p) (twistOf (bytes tr.val) b.val k.val p.val) fun r y =>
    r = y ∧ r.shift.val < 2 ^ 32 ∧ latent.Twist.void r = .ok (decide (vecOf r).Void) ∧ (decide (vecOf r).Void = false → latent.Twist.matrix r ⦃ m =>
      ints m.val = (ofFn fun i => ofFn ((vecOf r).matrix i)).flatten ∧ ∀ i j, |(vecOf r).matrix i j| < 2 ^ 25 ⦄) := by
  unfold twistOf
  split
  · rename_i h
    have g := h.choose_spec
    obtain ⟨g1, g2, g3⟩ := gave_has hp hw g
    rw [gave_code g]
    refine .ok ⟨rfl, g1, g3, fun v => ?_⟩
    have v : ¬ (vecOf h.choose).Void := of_decide_eq_false v
    refine spec_mono (hm _ _ _ _ _ _ (gave_code g) g2 v) fun m e => ?_
    exact ⟨e, matrix_lt _ g2.1 v⟩
  · rename_i h
    have q := twists hp hw tr b k p
    dsimp only at q
    generalize vectorsAt _ = o at q
    rcases o with _ | T
    · exact q
    · obtain ⟨w, e, -⟩ := spec_imp_exists q
      exact absurd ⟨w, tr, b, k, p, rfl, rfl, rfl, rfl, e⟩ h
theorem own_vectors (tr b k p w) (hw' : w ∈ twistOf tr b k p) : w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (vecOf w) := by
  unfold twistOf at hw'
  split at hw'
  · cases hw'
    obtain ⟨g1, g2, -⟩ := gave_has hp hw (Exists.choose_spec ‹_›)
    exact ⟨g1, g2⟩
  · cases hw'
omit hp [pingo.Ext] [Nonempty Scores.KeptWords] in
theorem own_table {d p k T} (hr : OnRow d r) (hk : IsPublicKey p k) (e : steer.Table.new p d.row.dev2 = .ok T) : SteersAs T k r.dev2 ∧ r.active < 2 ^ 16 := by
  have d2 := (by decide +kernel : ∀ r ∈ PingoHelped.rows, 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16) r hr.2
  have hs := steers hw _ k _ r.dev2 hr.1.dev2 d2.1 d2.2.1 hk
  rw [e] at hs
  exact ⟨(spec_ok T).1 hs, d2.2.2⟩
end Jn

end Refine.PingoHelped
