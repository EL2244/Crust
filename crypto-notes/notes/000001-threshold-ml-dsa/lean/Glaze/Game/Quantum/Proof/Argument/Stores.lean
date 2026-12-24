import Glaze.Game.Quantum.Statement.Stores
import Glaze.Game.Quantum.Proof.Argument.Probes
/-! # The classical queries of the reduction -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Argument.Host Hybrid Hybrid.Count
open _root_.Quantum.Extract (Call Slot)
section Rules
variable {Q Q' α β δ σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {P : α → Prop} {P' : β → Prop} {a b n : ℕ}
/-- Each branch ends in `P`. -/
def Lands (P : α → Prop) : Prog Q R α → Prop
  | .ret x => P x
  | .draw _ k => ∀ y, Lands P (k y)
  | .ask _ k => ∀ r, Lands P (k r)
theorem Lands.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Lands P p) (h' : ∀ x, P x → Lands P' (f x)) : Lands P' (p >>= f) := by
  induction p with
  | ret x => exact h' x h
  | draw _ _ ih => exact fun y => ih y (h y)
  | ask _ _ ih => exact fun r => ih r (h r)
theorem lands_all (p : Prog Q R α) : Lands (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem lands_then {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ x, Lands P' (f x)) : Lands P' (p >>= f) := (lands_all p).bind fun x _ => h x
theorem lands_map {p : Prog Q R α} {f : α → β} (h : ∀ x, P' (f x)) : Lands P' (f <$> p) := lands_then (f := fun x => pure (f x)) h
theorem Lands.via {p : Prog Q R α} (h : Lands P p) (g : (x : Q) → Prog Q' R' (R x)) : Lands P (p.via g) := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun y => ih y (h y)
  | ask x _ ih => exact lands_then (p := g x) fun r => ih r (h r)
theorem seq_to {p : Prog Q R α} {f : α → Prog Q R β} (hp : Paid c p a) (l : Lands P p) (hf : ∀ x, P x → Paid c (f x) b) : Paid c (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x l).mono (Nat.le_add_left ..)
  | draw _ _ ih => exact fun y hy => ih y (hp y hy) (l y)
  | ask x _ ih => have := hp.1; exact ⟨by omega, fun r => (ih r (hp.2 r) (l r)).mono (by omega)⟩
theorem serve_in {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Paid c' (h x s) (c x) ∧ Lands (I ·.2) (h x s))
    {p : Prog Q R α} (hp : Paid c p n) {s : σ} (hs : I s) : Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (hp y hy) hs
  | ask x k ih => have := hp.1; exact (seq_to (hh x s hs).1 (hh x s hs).2 fun r j => ih r.1 (hp.2 r.1) j).mono (by omega)
variable {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Paid c (node l r) 1)
include hn
theorem grow_paid (d x) : Paid c (HashTree.grow node d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    have := Nat.two_pow_pos d
    exact seq _ (2 ^ d - 1 + 1) (by omega) (ih _) fun _ => seq _ 1 le_rfl (ih _) fun _ => Count.rest (hn _ _) fun _ => trivial
theorem climb_paid (d p x s) : Paid c (HashTree.climb node d p x s) d := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact seq d 1 le_rfl (ih _ _) fun _ => elim trivial fun _ => map (by split <;> exact hn _ _)
end Rules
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
/-- No pool in the view of a party is larger than the cap. -/
def Capped (r : Rounds Γ) : Prop := ∀ id, ∀ p ∈ r id, p.size ≤ 2 ^ 72
theorem claim_capped {s : State₂ Γ} (h : Capped s.2) (id j l ℓ) : Lands (fun o => ∀ y ∈ o, y.1.size ≤ 2 ^ 72) (claimOf s id j l ℓ) := by
  unfold claimOf; split
  · exact lands_map fun _ _ e => Option.some.inj e ▸ h id _ ‹_›
  · exact nofun
theorem follow_capped (k) {r : Rounds Γ} (h : Capped r) {x} (hx : ∀ id S B, x = .pool1 id S B → B * Γ.ρ.K ≤ 2 ^ 72) (y) : Lands Capped (follow k r x y) := by
  have change (id : B32) (f : Round Γ → Round Γ) (e : ∀ p, (f p).size = p.size) : Capped (update r id ((r id).map f)) := fun id' p m => by
    by_cases a : id' = id
    · subst a; rw [update_self] at m; obtain ⟨p', m', rfl⟩ := Option.mem_map.1 m; exact e p' ▸ h _ _ m'
    · rw [update_of_ne a] at m; exact h _ _ m
  cases x <;> cases y <;> first | exact h | exact change _ _ fun _ => rfl | skip
  · intro id' p m
    rename_i id _ _ _
    by_cases a : id' = id
    · subst a; rw [update_self] at m; cases m; exact hx _ _ _ rfl
    · rw [update_of_ne a] at m; exact h _ _ m
  · have pick {β : Type} {o : Option β} {a : OnBoard Γ (Rounds Γ)} {f} (ha : Lands Capped a) (hf : ∀ z, Lands Capped (f z)) : Lands Capped (o.elim a f) := by
      cases o; exacts [ha, hf _]
    exact pick h fun _ => lands_then fun _ => lands_then fun _ => lands_then fun _ => change _ _ fun _ => rfl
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
    (measurer_query C (rows_le row).1 (Game.Argument.eight_le row) hQ _ _ _) (two _ _ (cnt.1.2 _).skel (cnt.2 _)) fun _ _ _ e => ?_) fun _ => trivial).mono ?_
  · cases e
  · omega
end Glaze.Game.Quantum.Argument
