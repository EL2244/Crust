import MoulinMajority.WithoutKeyFile.Approvals.Statement.Given
import MoulinMajority.WithoutKeyFile.Proof.Approvals.All
open Common.Hop MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Byte MoulinMajority.WithoutKeyFile.Approvals.Join
open Common (Layer Game Nothing Gains Sends onBelow)
open Common.Hop (play second)
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {α : Type} (k : Kit G)

def EndsOn (out : α → D G (Bool × Win)) (last : LayerOutput G α → State G → X Bool) (win : Prop) (A : (Party G → Bytes) → Prog (Call G) Reply α) : Prop :=
  ∀ o h pk a z, Path (Takes k o h) (A pk) ({ pk := pk }, { pk := pk }, .init) a z →
    ∀ r (z' : Hosts G × St G), Path (Makes k o h) (out a z.1) z.2 (r, z'.1) z'.2 → let b := r.getD (false, .shareModQ 0 0)
      true ∈ (fixed o (last (a, b, z'.1) z'.2.2.2)).support → Clash h z'.1.seen ∨ win ∧ fixed o (adversaryWins false b.2 z'.2.2.2) = pure true
variable {out : α → D G (Bool × Win)} {last : LayerOutput G α → State G → X Bool} in
theorem split_path (win : Prop) (small : Small out) (A) (ends : EndsOn k out last win A) {M : ℕ} (hM : Common.Sends isOra A M) :
    (game last).chance (reduced (k := k) ((approvalLayer k out).run A)) ≤
      (if win then (game (adversaryWins false)).chance (reduced (k := k) fun i => (·.2.1.2) <$> (approvalLayer k out).run A i) else 0) +
        (Join.flat k (clashL (32 * (M + 1)))).chance (beneath k ((approvalLayer k out).run A)) := by
  set B := (approvalLayer k out).run A
  rw [reduced_eq, reduced_eq, ideal_eq, ideal_eq, Join.flat, Join.flat, Join.flat, chance_on, chance_on, chance_on,
    play_eq, play_eq, play_eq, run_map, bind_map_left]
  refine ((fixes _ _ _ _ _ _ _ (laws Cell.law Ora.law) (firstL k) (hostL k) (fun _ _ => pure true) (beneath k B)).2.2 _
    (runL k B >>= fun r => second (adversaryWins false r.1.2.1.2 r.2.2.2)) (runL k B >>= fun r => clashL (32 * (M + 1)) r.1 r.2)
    (if win then 1 else 0) 0 (by split_ifs <;> simp) (by simp) fun g => ?_).trans (le_of_eq (by split_ifs <;> simp))
  have e (p : Lc (LayerOutput G α × HiddenStore G × GameState G)) (f : _ → Lc Bool) : fixed g (p >>= f) true = avg (fixed g p) fun r => fixed g (f r) true := by
    rw [fixed_bind]; exact PMF.bind_apply ..
  rw [e, e, e, add_zero]
  unfold avg
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  simp only [mul_left_comm (if win then (1 : ℝ≥0∞) else 0), ← mul_add]
  refine avg_le_avg fun r m => ?_
  obtain ⟨len, pk, s', u⟩ := at_run k g B (seen_run k out A small hM) r m
  rw [show B pk = _ from gate_run k out A pk] at u
  obtain ⟨y, z₁, u, v⟩ := Join.path_bind u
  obtain ⟨b, v, w⟩ := path_map v
  rw [fixed_second, fixed_second]
  by_cases c : true ∈ (fixed (oOf g) (last r.1 r.2.2.2)).support
  · rcases ends _ _ pk y.1 _ (path_serve (b := y.1) (s' := y.2) u) b.1 (b.2, s', r.2.2) v (by rw [w] at c; exact c) with d | ⟨d, d'⟩
    · rw [clash_read g r.2 len (by rw [w]; exact d), PMF.pure_apply_self]
      exact (PMF.coe_le_one ..).trans le_add_self
    · rw [if_pos d, one_mul, show fixed (oOf g) (adversaryWins false r.1.2.1.2 r.2.2.2) = pure true by rw [w]; exact d']
      exact (PMF.coe_le_one ..).trans (le_of_eq_of_le (PMF.pure_apply_self _).symm le_self_add)
  · exact ((PMF.apply_eq_zero_iff _ _).2 c).trans_le zero_le
def noted : Prog (Call G) Reply Unit → List (Call G) → Prog (Call G) Reply (List (Call G))
  | .ret _, l => .ret l
  | .draw p f, l => .draw p fun b => noted (f b) l
  | .ask x f, l => .ask x fun y => noted (f y) (if taken x y then l ++ [x] else l)
theorem noting_run (A : (Party G → Bytes) → Prog (Call G) Reply Unit) : noting.run A = fun i => noted (A i) [] := by
  funext i
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  show ((A i).serve (noting (G := G)).host [] >>= fun r => pure r.2) = _
  generalize ([] : List (Call G)) = l
  induction A i generalizing l with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext fun b => ih b l)
  | ask x g ih => exact congrArg (Prog.ask (Sum.inl x)) (funext fun y => ih y _)
theorem calls_noted {c : Call G → Bool} {p : Prog (Call G) Reply Unit} {n l} (u : Law.Calls c p n) : Law.Calls c (noted p l) n := by
  induction p generalizing n l with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (u b m)
  | ask x f ih => exact ⟨u.1, fun y => ih y (u.2 y)⟩
theorem counts_noted (A : (Party G → Bytes) → Prog (Call G) Reply Unit) (v : Gains) (hv : v.Bounds isOra A) : v.Bounds isOra (noting.run A) := by
  have := (tools.passes _ _ _ _ _ _ _ _ (noting (G := G)) isOra isOra id fun x s h => by
    have e : ∀ y, taken x y = false := by
      rcases x with w | x
      · cases h
      · cases x <;> first | exact fun _ => rfl | cases h
    exact ⟨.ask (.inl x) .ret, by simp only [noting, e]; rfl, fun n => ⟨h, le_rfl, fun _ => trivial⟩⟩).1 ⟨[]⟩ A v 0
    (Count.own_zero (L := noting (G := G)) (c := onBelow isOra) (o := isOra) (Inv := fun _ => True)
      ⟨fun _ => trivial, fun x s h _ => ⟨(show (isOra x).toNat ≤ 0 by simpa using h), fun _ => trivial⟩, fun _ _ _ => trivial⟩ A) hv
  rwa [show v.under id 0 = v by cases v; simp [Gains.under]] at this
theorem rare_noted (hk : k.Ok) {last : LayerOutput G (List (Call G)) → State G → X Bool}
    (ends : ∀ A : (Party G → Bytes) → Prog (Call G) Reply Unit, EndsOn k (fun _ => pure (true, .shareModQ 0 0)) last False fun i => noted (A i) []) :
    RareNoted k last := by
  have small : Small (G := G) fun _ : List (Call G) => pure (true, .shareModQ 0 0) := small_of fun _ _ => cnt_pure _
  have each (A : (Party G → Bytes) → Prog (Call G) Reply Unit) (v : Gains) (M : ℕ) (hv : v.Bounds isOra A) (hM : Common.Sends isOra A M) :
      let B := (approvalLayer k fun _ => pure (true, .shareModQ 0 0)).run (noting.run A); let w := v.under id (2 ^ 5 * (M + 2))
      Close (k := k) last w (M + 2) B (w.collide 2 (calls (M + 2)) (1 / 2 ^ 512)) := by
    have hM' : Common.Sends isOra (noting.run A) M := noting_run A ▸ fun i => calls_noted (hM i)
    obtain ⟨a, b⟩ := gate_counts k _ _ small v M (counts_noted A v hv) hM'
    exact Byte.close_mono ((linked G k _ last hk).1 _ _ _ a b)
      ((split_path k False small _ (noting_run A ▸ ends A) hM').trans (by simpa using Join.clash_le k hk _ _ M a b))
  exact ⟨each, fun A n M hn hM => each A _ M ((tools.meets _ _ _ _ _).1 A n hn) hM, fun A n d h M hA hM =>
    each A.shadow _ M ((tools.meets _ _ _ _ _).2 A n d h hA) hM⟩
end MoulinMajority.WithoutKeyFile.Approvals.Exact
