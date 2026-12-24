import MoulinMajority.Proof.Forms
import MoulinMajority.Proof.Combined.Low
import MoulinMajority.Proof.Combined.Watch
import Refine.MoulinMajorityFull.Proof.Game.WideJoin
/-! # The combined game at level 0, bounded by key-only forgery -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Approvals MoulinMajority.Approvals.Join MoulinMajority.Linking
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common Common.Hop Shared.Gauss.Tidy Shared.Gauss.Four _root_.Real
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Chain (eCell)
open MoulinMajority.KeyOnly (Counts stock)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {all : Bool}

structure Finer (v : Gains) : Prop where
  search : ∀ n ≤ 2 ^ 160, max 0 (v.search 2 n (1 / 2 ^ 512)) ≤ 1 / 2 ^ 290
  fresh : ∀ n ≤ 2 ^ 160, ∀ m ≤ 2 ^ 64, let E := v.freshE 2 n m eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 2 n m eCell ≤ √E
theorem finer_mixed {q d h : ℕ} (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 181) : Finer (Mix.mixed q d h) := by
  have q1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have h1 : (h : ℝ) ≤ 2 ^ 181 := by exact_mod_cast hh
  refine ⟨fun n l => max_le (by positivity) ?_, fun n l m l' => ⟨?_, ?_, le_rfl⟩⟩ <;> simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]
  · have n1 : (n : ℝ) ≤ 2 ^ 160 := by exact_mod_cast l
    have a : √((n + 2 * h) * (1 / 2 ^ 512)) ≤ (1 / 2 ^ 150 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ (2 ^ 160 + 2 * 2 ^ 181) * (1 / 2 ^ 512 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    have b : √(2 * d * q * (1 / 2 ^ 512)) ≤ (1 / 2 ^ 149 : ℝ) := root_le (by norm_num) <|
      calc _ ≤ 2 * 2 ^ 32 * 2 ^ 180 * (1 / 2 ^ 512 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    calc _ ≤ (1 / 2 ^ 150 + 2 * (1 / 2 ^ 149) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  · unfold eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := 2 * q + (n + 2 * h)) (by omega) l'
    exact_mod_cast this
theorem finer_counted {h : ℕ} (hh : h ≤ 2 ^ 181) : Finer (Gains.counted h) := by
  have h1 : (h : ℝ) ≤ 2 ^ 181 := by exact_mod_cast hh
  refine ⟨fun n l => max_le (by positivity) ?_, fun n l m l' => ⟨?_, ?_, sqrt_nonneg _⟩⟩ <;> simp only [Gains.counted, Nat.cast_ofNat]
  · have n1 : (n : ℝ) ≤ 2 ^ 160 := by exact_mod_cast l
    calc _ ≤ (2 * 2 ^ 181 + 2 ^ 160) * (1 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · unfold eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := 2 * h + n) (by omega) l'
    exact_mod_cast this

theorem wins_le_stock {A : Adversary G Win} (h : ∀ i, Tidy' (fun _ => True) (Counts all) (A i)) :
    (MoulinMajority.game (adversaryWins false)).chance A ≤ (MoulinMajority.game (stock all false)).chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [MoulinMajority.game, MoulinMajority.game]
  refine (last_le'' _ (l' := fun a z => stock all false a z.2) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ _ => ends_any _)
    (fun g o z c _ => le_trans ?_ le_self_add) h).trans_eq (by rw [chance_false, add_zero])
  simp only [stock, c, decide_true, Bool.and_true, id_map', le_refl]
theorem tidy_reduced {E : Win → Prop} {B : ByteAdversary G Win} (h : ∀ i, Tidy' (fun _ => True) E (B i)) (i) :
    Tidy' (fun _ => True) E (reduced (k := k) B i) := by
  rw [MoulinMajority.reduced, tools.composes, tools.composes]
  refine tidy_run' _ (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun _ _ e => e) (fun i => ?_) i
  refine tidy_run' _ (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun _ _ e => e) (fun i => ?_) i
  exact tidy_run' _ (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun _ _ e => e) h i

/-- The sum over the keys. -/
def total (G : Setup) (all : Bool) (A : Adversary G Win) : ℝ :=
  ∑ κ ∈ range G.maxKeys, (1.07 * (MoulinMajority.KeyOnly.advantage G all κ A + 1 / 2 ^ 290) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
theorem low {D : (Party G → Bytes) → Prog (Call G) Approvals.Reply (End G)} {v : Gains} {M M' : ℕ} {q d h : ℝ} (ok : k.Ok) (caps : Caps k M')
    (hM : M + 2 ≤ 2 ^ 80 + 2 ^ 9) (hv : v.Bounds Approvals.isOra D) (hs : Sends Approvals.isOra D M)
    (fine : Fine (v.under id (2 ^ 5 * (M + 2))) q d h) (finer : Finer (v.under id (2 ^ 5 * (M + 2))))
    (tidy : ∀ i, Tidy' (fun _ => True) (Counts all) ((·.2.1.2) <$> (approvalLayer k fun o => tested o.1).run D i)) :
    (shut k).chance ((above k (lost 0)).run ((approvalLayer k fun o => tested o.1).run D)) ≤
      total G all (reduced (k := k) fun i => (·.2.1.2) <$> (approvalLayer k fun o => tested o.1).run D i) + 1 / 2 ^ 85 := by
  have hnb : G.maxRuns ≤ 2 ^ 64 := by unfold Caps at caps; tauto
  have hR : G.maxKeys ≤ 2 ^ 23 := by unfold Caps at caps; tauto
  have hB : G.maxBatches ≤ 2 ^ 64 := by unfold Caps at caps; tauto
  have hN : G.maxAttempts ≤ 2 ^ 60 := by unfold Caps at caps; tauto
  set B := (approvalLayer k fun o : End G => tested o.1).run D
  set w := v.under id (2 ^ 5 * (M + 2))
  obtain ⟨c, m⟩ := gate_counts k _ D small_tested v M hv hs
  obtain ⟨c', m'⟩ := counts_map _ (·.2.1.2) _ _ c m
  have l := Linking.Join.lower_part k (lost 0) Linking.joined Linking.placing Linking.stepped Linking.kept Linking.clash Linking.hit Linking.counts ok c m
  have two := reduced_union (k := k) B (last := lost 0) (l₁ := gated') (fun _ => ()) (l₂ := inconsistent)
    (fun _ _ => drawless_map _ (drawless_wins ..)) (fun _ s => drawless_broken s) fun g o s t => by
      have := told_zero g o s
      rw [lost_iff] at t; rw [gated_iff]; tauto
  have one := split_le k True small_tested (gated_ends (wired cored) ok) D hs
  rw [if_pos trivial] at one
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok _ w (M + 2) c' m'
  have win := (MoulinMajority.KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2 + 2)) hR hB (by omega) (by omega) _ _ hu hs' (e := 1 / 2 ^ 290)
    (fun j hj => by rw [CleanOnBytes.staged_search]; exact finer.search _ (by omega))
    (fun j hj => by
      rw [(CleanOnBytes.staged_fresh _ _ j G.maxAttempts _).1, (CleanOnBytes.staged_fresh _ _ j G.maxAttempts _).2]
      exact finer.fresh _ (by omega) _ (by omega)) all).2
  rw [Byte.staged_collide] at win
  have st := wins_le_stock (tidy_reduced (k := k) tidy)
  have key := security.2.1 G (reduced (k := k) fun i => (fun _ => ()) <$> B i) ok.1
  have cl := Approvals.Join.clash_le k ok B w M c m
  have n := (big_le hM).2
  have s := fine.slack n
  have e := (le_max_right ..).trans (fine.collide _ n)
  have e' := (le_max_right ..).trans (fine.collide (1024 * (2 ^ 30 * (M + 2 + 2) + 2) + 2 ^ 3 * (M + 2 + 2)) (by omega))
  have f : (G.maxRuns : ℝ) / 2 ^ 329 ≤ 1 / 2 ^ 89 := floor_le hnb
  have f' := keys_le hR
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + 1 / 2 ^ 100 + (1 / 2 ^ 89 + 1 / 2 ^ 123) + 1 / 2 ^ 99 ≤ 1 / 2 ^ 85 := by norm_num
  unfold MoulinMajority.KeyOnly.bound at win
  unfold checkError at key
  unfold total
  exact l.trans ((add_le_add (two.trans (add_le_add (one.trans (add_le_add (st.trans win) cl)) key)) s).trans (by linarith))
theorem whole_le (ok : k.Ok) {n M : ℕ} (caps : Caps k M) {B : CombinedAdversary G} {v : Gains} {q d h : ℝ} (hv : v.Bounds Play.isOra B)
    (hs : Sends Play.isOra B M) (top : Fine v q d h)
    (fine : ∀ s t, s + t ≤ 2 ^ 161 → Fine ((v.under id s).under id t) q d h ∧ Finer ((v.under id s).under id t))
    (tidy : ∀ i, Tidy' (fun _ => True) (Counts all) ((·.2.1.2) <$> front k n B i)) :
    (whole k 0).chance (met k n B) ≤ (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 +
      √(ManyKeys.advantage k ((safe k false).run ((probed k 0).run (front k n B))) + h / 2 ^ 254 + 1 / 2 ^ 82 +
        total G all (reduced (k := k) fun i => (·.2.1.2) <$> front k n B i))) ^ 2 := by
  have hM : M ≤ 2 ^ 73 := by unfold Caps at caps; tauto
  obtain ⟨s1, g1, -⟩ := met_holds G k n M B ok hs
  obtain ⟨a, b⟩ := gate_counts k _ _ (small_tested (G := G)) _ _ (g1 v hv) s1
  obtain ⟨f, f'⟩ := fine (2 ^ 22 * (M + 2)) (2 ^ 5 * (2 ^ 7 * (M + 2) + 2)) (by omega)
  have o := top.odd (calls (2 ^ 10 * (M + 2))) (by unfold calls; omega)
  have l := low ok caps (by omega) (g1 v hv) s1 f f' tidy
  set X := total G all (reduced (k := k) fun i => (·.2.1.2) <$> front k n B i)
  replace l : _ ≤ X + _ := l
  refine (figure_of (e := X - lattice G 0) (Y := 0) split counted union probeLow ok a b caps (by omega) f le_rfl
    (l.trans_eq (by rw [add_sub_cancel])) (chance_nonneg ..) ((watched G k 0 n M B v ok hv hs).trans (add_le_add le_rfl (by
      linarith [show (2 : ℝ) * (1 / 2 ^ 93) = 1 / 2 ^ 92 by norm_num])))).trans_eq ?_
  show (_ + √(_ + (X - lattice G 0) + lattice G 0)) ^ 2 = _
  rw [add_assoc _ (X - _), sub_add_cancel]
  rfl
end Refine.MoulinMajorityFull.KeyOnly
