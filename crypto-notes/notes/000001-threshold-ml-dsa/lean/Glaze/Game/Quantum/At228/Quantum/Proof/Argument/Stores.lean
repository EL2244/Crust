import Glaze.Game.Quantum.At228.Quantum.Statement.Stores
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Probes
import Glaze.Game.Quantum.Proof.Argument.Stores
/-! # The classical queries of the reduction -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (eight_le)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (first fold_paid paid_zero)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Quantum.Argument.Reduce
export Glaze.Game.Quantum.Argument.Reduce (Capped Lands claim_capped climb_paid follow_capped grow_paid isQuery lands_map lands_then seq_to serve_in)
end Glaze.Game.At228.Quantum.Argument.Reduce
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument.Host Hybrid Hybrid.Count
open _root_.Quantum.Extract (Call Slot)
variable {Γ : Setting} {α Z Q : Type} {V : Z → Type} (g : Bench Γ) (C : Finset (Party Γ.ρ))
attribute [local irreducible] each HashTree.grow HashTree.climb work
theorem read_one (z : Ora₃ Γ) : Paid (fun _ => 1) (ora₃ z) 1 := Count.one _ le_rfl
theorem node_one (l r) : Paid (fun _ => 1) (ora₃ (Γ := Γ) (.node l r)) 1 := read_one _
theorem tree_one (l r) : Paid (fun _ => 1) (ora₃ (Γ := Γ) (.tree l r)) 1 := read_one _
theorem check_reads (o : Opening) (r : Root Γ) {B} (hB : depth Γ B ≤ 73) (s) : Paid (fun _ => 1) (o.check r B s) 114840 :=
  seq 1 114839 le_rfl (read_one _) fun _ => seq (depth Γ B) 114766 (by omega) (climb_paid tree_one ..) fun _ =>
    seq (depth Γ B) 114693 (by omega) (climb_paid tree_one ..) fun _ => Count.rest (
      seq 1 114692 le_rfl (read_one _) fun _ => seq 1 114691 le_rfl (read_one _) fun _ => seq 1 114690 le_rfl (read_one _) fun _ =>
      seq 1 114689 le_rfl (read_one _) fun _ => seq 1 (8192 * 14) le_rfl (read_one _) fun _ => Count.rest (loop fun _ => elim trivial fun _ =>
        seq 1 13 le_rfl (read_one _) fun _ => climb_paid node_one ..) fun _ => trivial) fun _ => trivial
theorem front_reads (n : Name Γ) (x t) : Paid (fun _ => 1) (front n x t) 8193 := by
  unfold front
  exact seq (2 ^ 13 - 1) 2 le_rfl (grow_paid node_one ..) fun _ => seq 1 1 le_rfl (read_one _) fun _ => Count.rest (read_one _) fun _ => trivial
theorem plant_reads (d x p top) : Paid (fun _ => 1) (plant (Γ := Γ) d x p top) (2 ^ d - 1) := by
  induction d generalizing x p top with
  | zero => trivial
  | succ d ih =>
    have := Nat.two_pow_pos d
    refine Count.free (draw _) fun _ => ?_
    dsimp only
    split <;> exact seq _ (2 ^ d - 1) (by omega) (ih ..) fun _ => Count.rest (grow_paid tree_one ..) fun _ => trivial
/-- A query of a cell costs 1. -/
def query : Call (Cell Γ) (Tag Γ) Q → ℕ | .hash _ => 1 | _ => 0
theorem read_query (z : Ora₃ Γ) : Paid query (g.read z) 1 := by
  obtain ⟨c, e, h⟩ | ⟨v, h⟩ | ⟨-, y, e, h⟩ := read_form g z <;> rw [h]
  exacts [map (Count.one _ le_rfl), trivial, map (Count.one _ (Nat.zero_le _))]
theorem reads_query {p : Code₃ Γ α} {n} (h : Paid (fun _ => 1) p n) : Paid query (g.reads p) n := via (read_query g) h
theorem made_query (hK : 8 ≤ Γ.ρ.K) (r) {B} (l : B * Γ.ρ.K < 2 ^ 16) : Paid query (g.made r B) (2 ^ 26 + 2 ^ 17) := by
  have l₁ := Nat.mul_le_mul_left B hK
  have l₂ : 2 ^ depth Γ B ≤ 2 ^ 17 := Nat.pow_le_pow_right two_pos (Nat.clog_le_of_le_pow (by omega))
  exact seq (B * 8193) (2 ^ depth Γ B - 1) (by omega) (loop fun _ => Count.free (draw _) fun _ => Count.free (draw _) fun _ => map (reads_query g (front_reads ..)))
    fun _ => Count.free (draw _) fun _ => Count.rest (reads_query g (plant_reads ..)) fun _ => trivial
theorem look_query (r B) : Paid query (g.look C r B) 0 := by
  refine elim (map ?_) fun _ => trivial
  split
  swap; · trivial
  refine Count.free (loop_free fun _ => Count.free (via (c := fun _ => 0) (fun x => Count.one (c := query) (.extract x) le_rfl) (paid_zero _)) fun _ => map ?_)
    fun _ => trivial
  exact elim trivial fun _ => map (Count.one _ le_rfl)
/-- The reads of a simulated opening. -/
def penReads : Ora₃ Γ ⊕ (Σ z : Ora₃ Γ, z.Ans) → ℕ | .inl _ => 1 | .inr _ => 0
theorem work_reads (t : Start Γ) (q v n s) : Paid (fun _ => 1) (work t q v n s) n := by
  induction n generalizing s with
  | zero => unfold work; trivial
  | succ n ih => unfold work; exact seq 1 n (by omega) (read_one _) fun _ => by split; exacts [trivial, ih _]
theorem reading_reads {p : Code₃ Γ α} {n} (h : Paid (fun _ => 1) p n) : Paid penReads (reading p) n := via (fun _ => Count.one _ le_rfl) h
theorem opening_query (id i s) : Paid query (g.opening id i s) (2 ^ 20 + 3) := by
  refine elim trivial fun m => serve (c := penReads) (fun x s => ?_) ?_ _
  · rcases x with z | ⟨z, v⟩ <;> cases z <;> first | trivial | exact map (read_query ..)
  exact elim trivial fun _ => Count.free (draw _) fun _ => Count.free (Count.one _ le_rfl) fun _ => Count.free (draw _) fun _ =>
    seq 1 (2 ^ 20 + 2) le_rfl (reading_reads (read_one _)) fun _ => Count.free (draw _) fun _ =>
    seq 1 (2 ^ 20 + 1) le_rfl (reading_reads (read_one _)) fun _ => Count.free (draw _) fun _ => Count.free (draw _) fun _ =>
    Count.free (draw _) fun _ => seq (2 ^ 20) 1 le_rfl (reading_reads (work_reads ..)) fun _ =>
    Count.rest (reading_reads (read_one _)) fun _ => Count.free (loop_free fun _ => by
      split; exacts [Count.free (draw _) fun _ => Count.free (Count.one _ le_rfl) fun _ => trivial, trivial]) fun _ => trivial
theorem bench_query {p : Deep Γ α} {n} (h : Paid query p n) : Paid query (bench (V := V) p) n :=
  via (fun x => by cases x <;> exact Count.one _ le_rfl) h
theorem boarded_query (p : OnBoard Γ α) : Paid query (boarded (V := V) p) 0 := by
  unfold boarded; refine via (c := fun _ => 0) (fun x => ?_) (paid_zero p); exact ⟨le_rfl, fun _ => trivial⟩
theorem behind_query (hK : 8 ≤ Γ.ρ.K) (i s x y) : Paid query (behind (V := V) i s g x y) (2 ^ 26 + 2 ^ 17) := by
  cases x <;> cases y <;> first | trivial | skip
  · refine map ?_
    split; exacts [bench_query (made_query g hK _ ‹_›), trivial]
  · exact Count.free (boarded_query _) fun _ => elim trivial fun _ => (bench_query (opening_query ..)).mono (by norm_num)
theorem ahead_query (hN : Γ.ρ.N ≤ 20) (hK : 8 ≤ Γ.ρ.K) (i) {s : State₂ Γ} (h : Capped s.2) (os x) : Paid query (ahead (V := V) C i s os g x) (20 * 114840) := by
  have fold {β : Type} {f : β → Party Γ.ρ → OnBench V Γ β} (h : ∀ s x, Paid query (f s x) 114840) (s) :=
    (fold_paid h (List.finRange Γ.ρ.N) s).mono (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN))
  cases x with
  | pool2 id lines =>
    refine map (elim trivial fun p => ?_)
    split
    · refine fold (fun _ _ => ?_) _
      split
      · exact Count.free (bench_query (look_query ..)) fun _ => Count.free (boarded_query _) fun _ => trivial
      · trivial
    · trivial
  | answer id j r =>
    rw [ahead_answer]
    refine map (fold (fun _ _ => ?_) _)
    unfold vetting; split
    · refine (seq_to (boarded_query _) ((claim_capped h ..).via _) fun o small => ?_).mono (Nat.zero_add _).le
      split
      · rename_i p _
        have l₁ := Nat.mul_le_mul_left (p.size / Γ.ρ.K) hK; have l₂ := Nat.div_mul_le_self p.size Γ.ρ.K; have l₃ : p.size ≤ 2 ^ 72 := small _ rfl
        refine Count.rest (bench_query (reads_query g (check_reads _ _ (Nat.clog_le_of_le_pow (by omega)) _))) fun _ => ?_
        split
        · exact Count.free (boarded_query _) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | _ => trivial
theorem ahead_keeps (i s os) {x} (hx : ∀ id S B, x = .pool1 id S B → B * Γ.ρ.K ≤ 2 ^ 72) :
    Lands (fun u => ∀ id S B, u.1 = .pool1 id S B → B * Γ.ρ.K ≤ 2 ^ 72) (ahead (V := V) C i s os g x) := by
  cases x <;> first | exact hx | exact lands_map fun _ => nofun
omit g
theorem measurer_query (hN : Γ.ρ.N ≤ 20) (hK : 8 ≤ Γ.ρ.K) {Qa : ℕ} (hQ : Qa ≤ 2 ^ 72) (Qs Qr : ℕ) (k x u) (h : ∀ i, Capped (u.2.1 i).2) :
    Paid query (measurer (V := V) C Qa Qs Qr k x u) (if isQuery x then 1 else 2 ^ 27) ∧
      Lands (fun r => ∀ i, Capped (r.2.2.1 i).2) (measurer (V := V) C Qa Qs Qr k x u) := by
  obtain ⟨w, st, d⟩ := u
  have keep (i) (s : State₂ Γ) (c : Capped s.2) (l) : Capped (update st i s l).2 := by
    by_cases a : l = i
    · subst a; rwa [update_self]
    · rw [update_of_ne a]; exact h l
  rcases x with x | z
  swap; · exact ⟨map (Count.one _ (Nat.zero_le _)), lands_map fun _ => h⟩
  cases x with
  | oracle y =>
    rcases y with y | y | y <;> refine ⟨map ?_, lands_map fun _ => h⟩
    exacts [(boarded_query _).mono (Nat.zero_le _), (boarded_query _).mono (Nat.zero_le _), bench_query (read_query ..)]
  | corrupt i => exact ⟨trivial, h⟩
  | ideal c x => exact ⟨(map (boarded_query _)).mono (Nat.zero_le _), lands_map fun _ => h⟩
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine ⟨Paid.mono (m := 0) (Count.free (boarded_query _) fun _ => ?_) (Nat.zero_le _), lands_then fun _ => ?_⟩
      · split; exacts [Count.free (boarded_query _) fun _ => trivial, trivial]
      · split; exacts [lands_then fun _ => keep _ _ (h i), h]
    · rw [measurer_step]; split
      swap; · exact ⟨trivial, h⟩
      rename_i may
      refine ⟨seq _ (2 ^ 26 + 2 ^ 17) (by simp [Move.isOracle]) (ahead_query _ C hN hK _ (h i) ..) fun _ => Count.free (boarded_query _) fun _ =>
        Count.free (boarded_query _) fun _ => Count.free (boarded_query _) fun _ => Count.rest (behind_query _ hK ..) fun _ => trivial, ?_⟩
      refine (ahead_keeps _ C _ _ _ fun id S B e => ?_).bind fun u hu => lands_then fun _ => lands_then fun _ =>
        ((follow_capped k (h i) hu _).via _).bind fun r hr => lands_then fun _ => keep _ _ hr
      split at e
      · cases e; simp
      · subst e
        exact le_trans (Finset.single_le_sum (f := fun p : B32 × ℕ => p.2 * Γ.ρ.K) (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self (id, B) _)) (may.2.1.trans hQ)
end Reduce
open Reduce Hybrid Hybrid.Count _root_.Quantum in
theorem stores : Stores := by
  intro Γ C Qa Qs Qr Z V 𝒜 q d h M row hQ cnt x
  have m := measures Γ C Qa Qs Qr Z V 𝒜 q d h M row cnt x
  refine ⟨caps_of_skel m ?_, (congrArg (fun o => Tree.Caps o _ _ q d _) (funext fun y => by cases y <;> rfl)).mp m⟩
  refine calls (c := query) (fun y => by cases y <;> rfl) ?_
  rw [skel_served]
  refine (Count.rest (f := fun r => pure r.1) (serve_in (I := fun u : _ × (Party Γ.ρ → State₂ Γ) × Bench Γ => ∀ i, Capped (u.2.1 i).2)
    (measurer_query C (rows_le row).1 (At228.Argument.eight_le row) hQ _ _ _) (two _ _ (cnt.1.2 _).skel (cnt.2 _)) fun _ _ _ e => ?_) fun _ => trivial).mono ?_
  · cases e
  · omega
end Glaze.Game.At228.Quantum.Argument
