import Extraction.Record
import Extraction.Simulator
/-! Theorem 13. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)]
omit [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] in
lemma tbl_add (f) {g J T} (a : g ∈ S.π.van J) (b : ∀ p ∈ T, S.π.r g p = 0) : S.tbl (f + g) J T = S.tbl f J T := by
  refine Prod.ext (funext fun z => ?_) (funext fun p => ?_) <;> simp only [tbl] <;> split_ifs with c
  · simp [(S.van_iff J g).1 a z c]
  · rfl
  · simp [b p c]
  · rfl
omit [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] in
lemma call_ne {M : Type} {J : M → Finset Pt} {T f m' m} (h : S.call J T f m' m ≠ 0) : m' = (m, S.tbl f (J m) (T m)) :=
  by_contra fun c => h (if_neg c)
omit [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] in
lemma call_reads {M : Type} (J : M → Finset Pt) (T) : S.π.Reads (S.call J T) J T (fun m => J m.1) fun m => T m.1 :=
  ⟨fun f g m' m a b => by rw [call, call, S.tbl_add f a b], fun f m' m h => by rw [S.call_ne h]; exact ⟨rfl, rfl⟩⟩
omit [Fintype W] [Fintype (Φ →ₗ[F] Y)] in
lemma call_iso {M : Type} [Fintype M] (J : M → Finset Pt) (T f) : (S.call J T f)ᴴ * S.call J T f = 1 := by
  ext m m'
  rw [mul_apply, sum_eq_single (m', S.tbl f (J m') (T m')) (fun x _ c => by simp [call, c]) (by simp), one_apply]
  by_cases c : m = m'
  · simp [call, c]
  · simp [call, c, Ne.symm c]
omit [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] in
lemma entries_le (D : DB S.cl Y) : #(S.entries D) ≤ #(dom none D) :=
  card_le_card_of_injOn some (fun w h => by
    obtain ⟨a, b⟩ := (mem_filter.1 h).2
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 b
    have := (q_some e).2
    rw [a] at this
    simpa [dom] using this) fun _ _ _ _ => Option.some.inj
/-- Theorem 13. -/
theorem extraction {κ : ℕ} {Non M : Type} [Fintype Non] [Nonempty Non] [Fintype M] (nn' : Non → Dig) {log : M → Finset W}
    {j N' k0 n : ℕ} {t η : ℝ} {v} (run : Run S.π S.cl S.out ∅ (S.ok (κ := κ) nn') M log j t N' v)
    (J : M → Finset Pt) (T : M → Finset Cu) (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co))
    (wt : ∀ m, S.π.weight S.cl (S.out (log m)) (J m) (T m) ≤ k0) (hn : j + k0 ≤ n) (room : n + S.Z.O.u ≤ S.π.n0) (room0 : n + k0 ≤ S.π.n0)
    (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η) (hN : ∀ d, P (fun v => nn' v = d) ≤ η)
    (small : (n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk log J T claims n v ≤
      (N' * √(n * η) + √(kappa (t + √k0) n N' k0 (S.π.iota * S.Z.O.u + 1) S.Z.O.ε η
        ((n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η) ((3 * n + S.Z.O.u' : ℕ) * η))) ^ 2 := by
  have η0 := hδ0.trans hδ
  have c := core_dom (S.ana n hB hη hδ0 hδ) (ok := S.ok (κ := κ) nn') (fun l q k ⟨a, e, h⟩ => e ▸ ask_ok nn' a l n hB hη hδ0 hδ hN h) run
    (S.call J T) (J := J) (S := T) (J' := fun m => J m.1) (S' := fun m => T m.1) (log' := fun m => log m.1) (S.call_reads J T)
    (S.call_iso J T) (fun f m' m h => by rw [S.call_ne h]) wt hn room room0 (fun m f => S.tbl f (J m.1) (T m.1) = m.2)
    (fun f m' m h => by rw [S.call_ne h]) (fun m f g a b h => (S.tbl_add f a b).trans h) (S.record log J T claims n hB hη hδ0 hδ)
    S.eps0 η0 (by positivity) (le_mul_of_one_le_left η0 (by exact_mod_cast (by omega))) small
  refine le_trans (cut_mono fun x _ a => ?_) c
  refine a.imp (fun ⟨k, m, ac, nd⟩ e => nd ?_) fun a => a.trans_le (S.entries_le _)
  exact dag rfl (fun _ => star_none (Option.map_eq_none_iff.1 e)) k (List.mem_filter.2 ⟨m, by simpa using ac⟩)
end Sys
end QueryPcd
