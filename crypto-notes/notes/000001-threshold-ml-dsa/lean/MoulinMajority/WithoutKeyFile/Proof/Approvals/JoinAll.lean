import MoulinMajority.Proof.ByteReduced
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinClash
open Common.Hop MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Join
open Classical Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (play)
open Common.Hop (second)
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} (k : Kit G)

def beneath (B : ByteAdversary G α) := (vault true (Party G → Bytes) α).run ((wire k α).run B)
theorem reduced_eq (B : ByteAdversary G α) : reduced (k := k) B = (relay k α).run (beneath k B) := by
  unfold reduced beneath; rw [tools.composes, tools.composes]
theorem beneath_eq (B : ByteAdversary G α) (pk) :
    beneath k B pk = (Prod.fst <$> (B pk).serve (Wires.answer k) { pk := pk }).via (Vault.answer true) := by
  rw [beneath, vault_run, wire_run]
theorem beneath_map (B : ByteAdversary G α) (f : α → β) (pk) : beneath k (fun i => f <$> B i) pk = f <$> beneath k B pk := by
  rw [beneath_eq, beneath_eq, Mch.serve_map, ← Hop.via_map, Functor.map_map, Functor.map_map]
def runL (B : ByteAdversary G α) : Lc (α × HiddenStore G × GameState G) := firstL k >>= fun y => (beneath k B y.1).serve (hostL k) y.2
theorem play_eq (B : ByteAdversary G α) (l : α → HiddenStore G × GameState G → Lc Bool) :
    play (firstL k) (hostL k) l (beneath k B) = runL k B >>= fun r => l r.1 r.2 := (Law.bind_assoc ..).symm
theorem run_map (B : ByteAdversary G α) (f : α → β) : runL k (fun i => f <$> B i) = (fun r => (f r.1, r.2)) <$> runL k B := by
  simp only [runL, beneath_map, Mch.serve_map]; exact (Law.bind_assoc ..).symm
theorem at_run (g : Tables) (B : ByteAdversary G α) {P : α → Prop} (sure : ∀ pk, Sure P (B pk)) : At g (fun r => P r.1 ∧ ∃ pk s',
    Path (Makes k (oOf g) (hOf g)) (B pk) ({ pk := pk }, .init) r.1 (s', r.2.2)) (runL k B) := by
  refine at_bind (at_first k g) fun y e => ?_
  rw [beneath_eq, Mch.serve_via]
  have u₀ : Sure P (Prod.fst <$> (B y.1).serve (Wires.answer k) { pk := y.1 }) :=
    sure_bind (sure_serve (sure y.1) (Wires.answer k) { pk := y.1 }) fun _ v => v
  have u := at_sure (g := g) (sure_serve u₀ (hostV k) y.2)
  intro r m
  obtain ⟨b, v, w⟩ := path_map (at_path (·.2) (at_vault k) _ y.2 r m)
  exact ⟨u r m, y.1, b.2, by rw [w, ← e]; exact path_serve v⟩

variable {out : α → D G (Bool × Win)} {last : LayerOutput G α → State G → X Bool}
theorem split_le (win : Prop) (small : Small out) (ends : Ends k out last win) (A) {M : ℕ} (hM : Sends isOra A M) :
    (game last).chance (reduced (k := k) ((approvalLayer k out).run A)) ≤
      (if win then (game (adversaryWins false)).chance (reduced (k := k) fun i => (·.2.1.2) <$> (approvalLayer k out).run A i) else 0) +
        (flat k (clashL (32 * (M + 1)))).chance (beneath k ((approvalLayer k out).run A)) := by
  set B := (approvalLayer k out).run A
  rw [reduced_eq, reduced_eq, ideal_eq, ideal_eq, flat, flat, flat, chance_on, chance_on, chance_on,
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
  obtain ⟨y, z₁, u, v⟩ := path_bind u
  obtain ⟨b, v, w⟩ := path_map v
  have reach := reach_path (.first pk) (path_serve (b := y.1) (s' := y.2) u)
  rw [fixed_second, fixed_second]
  by_cases c : true ∈ (fixed (oOf g) (last r.1 r.2.2.2)).support
  · rcases ends _ _ _ reach y.1 b.1 (b.2, s', r.2.2) v (by rw [w] at c; exact c) with d | ⟨d, d'⟩
    · rw [clash_read g r.2 len (by rw [w]; exact d), PMF.pure_apply_self]
      exact (PMF.coe_le_one ..).trans le_add_self
    · rw [if_pos d, one_mul, show fixed (oOf g) (adversaryWins false r.1.2.1.2 r.2.2.2) = pure true by rw [w]; exact d']
      exact (PMF.coe_le_one ..).trans (le_of_eq_of_le (PMF.pure_apply_self _).symm le_self_add)
  · exact ((PMF.apply_eq_zero_iff _ _).2 c).trans_le zero_le
theorem clash_le (hk : k.Ok) (B : ByteAdversary G (LayerOutput G α)) (w : Gains) (M : ℕ) (hv : w.Bounds ByteMove.isOra B) (hM : Sends ByteMove.isOra B (M + 2)) :
    (flat k (clashL (32 * (M + 1)))).chance (beneath k B) ≤ w.collide 2 (calls (M + 2)) (1 / 2 ^ 512) := by
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wire k (LayerOutput G α)) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k _)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ B w _ (Count.wire_own_ora k hk B _ hM) hv
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) true (Party G → Bytes) (LayerOutput G α)) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) true _ _)
  have B2 := P2.1 ⟨()⟩ ((wire k _).run B) _ 0 (Count.own_zero (Count.vault_steps (G := G) true _ _) _) B1
  refine (clash_bound k _ _ _ (calls (M + 2) - 2 ^ 3 * (M + 2 + 2)) _ B2 (Count.low_sends true k hk B _ hM) (by unfold calls; omega)).trans
    (le_of_eq ?_)
  show w.collide (2 * 1) (_ + 1 * 0 + 1 * _) _ = _
  congr 1; unfold calls; omega
def mapping (f : α → β) : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (ByteMove.Reply (G := G)) β where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x s := .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure (f a)
theorem mapping_run (B : ByteAdversary G α) (f : α → β) : (mapping f).run B = fun i => f <$> B i := by
  funext i
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  show ((B i).serve (mapping f).host () >>= fun r => pure (f r.1)) = _
  induction B i with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext ih)
  | ask x g ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem counts_map (B : ByteAdversary G α) (f : α → β) (v : Gains) (M : ℕ) (hv : v.Bounds ByteMove.isOra B) (hM : Sends ByteMove.isOra B M) :
    v.Bounds ByteMove.isOra (fun i => f <$> B i) ∧ Sends ByteMove.isOra (fun i => f <$> B i) M := by
  refine ⟨?_, fun i => Law.calls_map.2 (hM i)⟩
  have := (tools.passes _ _ _ _ _ _ _ _ (mapping (G := G) f) ByteMove.isOra ByteMove.isOra id fun x s h =>
    ⟨.ask (.inl x) .ret, rfl, fun n => ⟨h, le_rfl, fun _ => trivial⟩⟩).1 ⟨()⟩ B v 0
    (Count.own_zero (L := mapping (G := G) f) (c := onBelow ByteMove.isOra) (o := ByteMove.isOra) (Inv := fun _ => True)
      ⟨fun _ => trivial, fun x s h _ => ⟨(show x.isOra.toNat ≤ 0 by simpa using h), fun _ => trivial⟩, fun _ _ _ => trivial⟩ B) hv
  rwa [mapping_run, show v.under id 0 = v by cases v; simp [Gains.under]] at this
end MoulinMajority.WithoutKeyFile.Approvals.Join
namespace MoulinMajority.WithoutKeyFile.Approvals
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals.Join
open Common (Gains Sends)
theorem joined : Joined := by
  intro linked bound G k α out last hk small
  have rare (x : Gains → ℕ → ByteAdversary G Win → ℝ) (win : Prop) (ends : Ends k out last win)
      (u : ∀ w M A, w.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
        (if win then (game (adversaryWins false)).chance (reduced (k := k) A) else 0) ≤ x w M A) : Rare k out last x := by
    have each (A) (v : Gains) (M : ℕ) (hv : v.Bounds isOra A) (hM : Sends isOra A M) :
        let B := (approvalLayer k out).run A; let w := v.under id (2 ^ 5 * (M + 2))
        Close (k := k) last w (M + 2) B (x w (M + 2) (fun i => (·.2.1.2) <$> B i) + w.collide 2 (calls (M + 2)) (1 / 2 ^ 512)) := by
      obtain ⟨a, b⟩ := gate_counts k out A small v M hv hM
      obtain ⟨a', b'⟩ := counts_map _ (·.2.1.2) _ _ a b
      exact Byte.close_mono ((linked G k _ last hk).1 _ _ _ a b)
        ((split_le k win small ends A hM).trans (add_le_add (u _ _ _ a' b') (clash_le k hk _ _ M a b)))
    exact ⟨each, fun A n M hn hM => each A _ M ((tools.meets _ _ _ _ _).1 A n hn) hM, fun A n d h M hA hM =>
      each A.shadow _ M ((tools.meets _ _ _ _ _).2 A n d h hA) hM⟩
  refine ⟨fun e => rare _ False e fun _ _ _ _ _ => by simp, fun e a a1 a2 => rare _ True e fun w M A hv hM => ?_⟩
  obtain ⟨hu, hs⟩ := Byte.reduced_counts G k Win hk A w M hv hM
  rw [if_pos trivial]
  exact ((bound G a hk.1 a1 a2).1 (reduced (k := k) A) _ (2 ^ 30 * (M + 2)) hu hs).2
end MoulinMajority.WithoutKeyFile.Approvals
