import LargeRobust.Proof.Adapt
import LargeRobust.Proof.Vault
import LargeTables.Proof.Signer.Counts
import Common.Ladder.Main

/-! # What the flag tells, the counts of calls, and the theorem -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Costs costs_iff bits smoothFactor)
open MoulinCores.Join
open LargeTables (Profile loss)
open LargeTables.Signer.Counting (costs_each elim_of price costs_simHost)
open OutsideTables (After Runs)
open LargeFew (Tells)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {α : Type}
attribute [local irreducible] pick sampleInBall w1Encode MoulinTables.firstAdmitted

/-! ## The flag -/
def logged (W : Wires p) : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) (Prop × List Bytes)
  | .inr .key, s, Φ => ∀ r, Φ r (s.1 ∨ r ≠ none, s.2)
  | .inr (.complete l), s, Φ => ∀ r, Φ r (s.1, l.msg :: s.2)
  | _, s, Φ => ∀ r, Φ r s
theorem logged_mono : (logged W).Mono := by
  rintro (x | x) s Φ Φ' h a
  · exact fun r => h _ _ (a r)
  · cases x <;> exact fun r => h _ _ (a r)
theorem tells_serve {Φ : α → Prop × List Bytes → Prop} {F : α × Link W → (Bytes × Sig) × Prop} (hF : ∀ r s, Φ r.1 s → (F r).2 → s.1 ∧ (F r).1.1 ∉ s.2)
    {c : Code W α} {s} {k : Prop} {l} (h : Runs (logged W) Φ c s) (hk : s.1 → k) (hl : ∀ m ∈ l, m ∈ s.2) (t : Link W) : Tells (F <$> c.serve adapt t) k l := by
  induction c generalizing s k l t with
  | ret a => exact fun ok => ⟨hk (hF (a, t) s h ok).1, fun m => (hF (a, t) s h ok).2 (hl _ m)⟩
  | draw q f ih => exact fun b => ih b (h b) hk hl t
  | ask x f ih =>
    rcases x with x | x
    · exact fun r => ih r (h r) hk hl t
    cases x with
    | key => exact fun r => ih r (h r) (fun i => i.imp_left hk) hl t
    | nonce | kit | coin | commit | plus => exact fun r => ih r (h r) hk hl t
    | response | onP | onB => exact ih _ (h _) hk hl t
    | complete L =>
      simp only [Prog.serve, adapt]
      rcases t.coins L.coin with _ | x
      exacts [fun r => ih r (h r) hk (fun m e => List.mem_cons.2 ((List.mem_cons.1 e).imp_right (hl m))) _, ih x (h x) hk (fun m e => List.mem_cons_of_mem _ (hl m e)) t]
    | toss n =>
      simp only [Prog.serve, adapt]
      rcases t.coins n with _ | x
      exacts [fun r => ih r (h r) hk hl _, ih x (h x) hk hl t]
    | number a κ c d =>
      simp only [Prog.serve, adapt]
      rcases t.values κ with _ | x
      · cases d; exacts [fun r => ih _ (h _) hk hl _, fun _ r => ih _ (h _) hk hl _]
      · exact ih x (h x) hk hl t
    | verdict a κ c D | bit a κ c D =>
      simp only [Prog.serve, adapt, Link.verdict]
      rcases t.verdicts a with _ | x
      exacts [fun r => ih _ (h _) hk hl _, ih _ (h _) hk hl t]
theorem tells (ok : Bounded W C C') (A : Adversary W (Bytes × Sig)) : Tells (adapted C C' Q A) False [] := by
  refine tells_serve (F := fun r => (r.1.1, r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed)) (fun r s z y => ⟨z.2.1 y.1, fun m => y.2 (z.2.2 _ m)⟩) (around_runs ok logged_mono (fun B s => (B.key ≠ none → s.1) ∧ ∀ m ∈ s.2, m ∈ B.signed)
    (fun _ _ _ h _ => h) (fun B s _ h => ?_) A (s := (False, [])) ⟨fun e => e rfl, nofun⟩) id (fun _ => id) _
  have ite {t : Prop} {B' : Book W} (a : B'.key = B.key) (b : B'.signed = B.signed) :
      ((if t then B' else B).key ≠ none → s.1) ∧ ∀ m ∈ s.2, m ∈ (if t then B' else B).signed := by split_ifs; exacts [a ▸ b ▸ h, h]
  exact ⟨fun _ q => q.rest.2.2.2.2.2.1 ▸ q.rest.2.2.2.2.2.2.2 ▸ h, fun _ _ => ⟨.inr, h.2⟩, fun _ _ _ => h, fun _ _ _ => h, fun _ _ _ => h, fun _ _ _ _ _ _ => h,
    fun _ _ _ _ => h, fun _ _ _ _ _ => ⟨h.1, fun m e => List.mem_cons.2 ((List.mem_cons.1 e).imp_right (h.2 m))⟩,
    fun _ _ _ _ _ _ _ => pick_runs logged_mono (fun _ _ => True) (fun _ _ _ a r => a r trivial) fun _ _ _ _ _ _ _ _ _ => ⟨fun _ => h, fun _ _ _ _ _ _ => h⟩,
    fun _ _ _ _ _ _ _ _ => ite rfl rfl, fun _ _ _ _ _ _ _ _ _ _ => h, fun _ _ _ _ _ _ _ _ => ite rfl rfl, fun _ _ _ _ _ _ _ => ⟨fun _ => h, fun _ _ _ => h⟩,
    fun _ _ _ _ _ _ _ => h, fun _ _ _ _ _ => ite rfl rfl, fun _ _ _ _ _ _ _ => h, fun _ _ _ _ _ => h⟩

/-! ## Counts -/
section Counts
variable {j a b : ℕ}
def weight (j a b : ℕ) : Bytes ⊕ Ask W → ℕ | .inl _ => j | .inr (.plus ..) => a | .inr _ => b
def names : Call W → Bool | .plus .. | .number .. => true | _ => false
theorem costs_pick (k l t) : Costs (weight j a b) (pick (W := W) k l t) (a + 34 * j) := by
  have hh (x) : Costs (weight j a b) (hash (W := W) x) j := Costs.call le_rfl
  unfold pick
  refine (Costs.call le_rfl).bind (fun y => Costs.bind (a := j + j) (b := 16 * (j + j)) ?_ (fun mu => Costs.map (costs_each fun _ => Costs.map ?_)) (by omega)) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
theorem costs_step (x : Call W) (B : Book W) : Costs (weight j a b) (B.step C C' Q x) (a * (names x).toNat + 34 * j + 2 * b) := by
  have v {y : Ask W} (e : weight j a b (.inr y) = b) {β : Type} {f : y.Reply → β} {n} : Costs (weight j a b) (f <$> vault y) (n + 2 * b) := Costs.map (Costs.call (by omega))
  have meets {i w c P} {β : Type} {f : Prop → β} {n} : Costs (weight j a b) (f <$> Book.meets (W := W) C' i w c P) (n + 2 * b) :=
    Costs.map (Costs.ite (Costs.call (Nat.le_add_left _ _ |>.trans' (by simp only [weight]; omega))) trivial)
  unfold Book.step
  split
  swap
  · split
    · exact Costs.ite trivial (v rfl)
    · trivial
  cases x with
  | nonce | kit | coin => exact Costs.ite trivial (v rfl)
  | commit | pass | finish | help => exact Costs.ite (v rfl) trivial
  | plus => exact Costs.map (Costs.call (by simp only [weight, names, Bool.toNat_true]; omega))
  | list => exact Costs.ite (Costs.ite (v rfl) trivial) trivial
  | number =>
    refine elim_of (P := (Costs _ · _)) trivial fun o => Costs.ite ((costs_pick ..).bind (b := 0 + 2 * b) (fun c => ?_) (by simp [names])) trivial
    exact elim_of (P := (Costs _ · _)) trivial fun r => elim_of (P := (Costs _ · _)) trivial fun c => Costs.ite (v rfl) trivial
  | release => exact elim_of (P := (Costs _ · _)) trivial fun o => elim_of (P := (Costs _ · _)) trivial fun c => Costs.ite meets trivial
  | ask => exact elim_of (P := (Costs _ · _)) trivial fun r => elim_of (P := (Costs _ · _)) trivial fun y => elim_of (P := (Costs _ · _)) trivial fun c =>
      Costs.ite (v rfl) trivial
  | burn => exact Costs.ite trivial (elim_of (P := (Costs _ · _)) trivial fun c => elim_of (P := (Costs _ · _)) trivial fun P => Costs.ite meets trivial)
  | dispute =>
    refine Costs.ite (Costs.ite ((Costs.call le_rfl).bind (b := b) (fun _ => Costs.bind (a := b) (b := 0) ?_ (fun _ => trivial) le_rfl) ?_) (v rfl)) trivial
    · exact elim_of (P := (Costs _ · _)) trivial fun c => Costs.map (Costs.call le_rfl)
    · simp only [weight]; omega
  | _ => trivial
theorem costs_adapt {c : Bytes ⊕ LargeTables.Ask p → ℕ} (h₁ : ∀ x, c (.inl x) ≤ j) (h₂ : ∀ t l i, c (.inr (.plus t l i)) ≤ a)
    (h₃ : ∀ x, (∀ t l i, x ≠ .plus t l i) → c (.inr x) ≤ b) (x : Bytes ⊕ Ask W) (s : Link W) : Costs c (adapt x s) (weight j a b x) := by
  have verdict {a κ e D} : Costs c (s.verdict a κ e D) b := elim_of (P := (Costs _ · _)) (Costs.map (Costs.call (h₃ _ nofun))) fun _ => trivial
  rcases x with x | x
  · exact (Costs.call (h₁ x)).map
  cases x with
  | plus => exact Costs.map (Costs.call (h₂ ..))
  | key | nonce | kit | coin | commit => exact Costs.map (Costs.call (h₃ _ nofun))
  | complete => exact elim_of (P := (Costs _ · _)) (Costs.map (Costs.call (h₃ _ nofun))) fun _ => trivial
  | toss => exact elim_of (P := (Costs _ · _)) (Costs.sample _ _).map fun _ => trivial
  | number =>
    exact elim_of (P := (Costs _ · _)) ((Costs.sample _ 0).bind (b := b) (fun _ => Costs.ite
      ((Costs.map (Costs.call (h₃ (.number ..) fun _ _ _ e => by cases e))).bind (b := 0) (fun _ => trivial) le_rfl) trivial) (Nat.zero_add b).le) fun _ => trivial
  | verdict => exact verdict
  | bit => exact verdict.map
  | _ => trivial
theorem costs_adapted {c : Bytes ⊕ LargeTables.Ask p → ℕ} (h₁ : ∀ x, c (.inl x) ≤ j) (h₂ : ∀ t l i, c (.inr (.plus t l i)) ≤ a)
    (h₃ : ∀ x, (∀ t l i, x ≠ .plus t l i) → c (.inr x) ≤ b) {A : Adversary W α} {h m g : ℕ} (hA : A.Calls h m g) :
    Costs c ((around C C' Q A).serve adapt {}) (j * h + (34 * j + 2 * b) * m + a * g) := by
  refine Costs.serve (costs_adapt h₁ h₂ h₃) (Costs.serve (c := Sum.elim (fun _ => j) fun x => a * (names x).toNat + 34 * j + 2 * b) ?_
    (((Costs.two hA.1 hA.2.1 j (34 * j + 2 * b)).add ((costs_iff.2 hA.2.2).times a)).mono ?_ le_rfl) _) _
  · rintro (x | x) B; exacts [(Costs.call le_rfl).map, (costs_step x B).map]
  · rintro (x | x)
    · simp
    · cases x <;> simp [names] <;> omega
end Counts
theorem names_le {A : Adversary W α} {h m g : ℕ} (hA : A.Calls h m g) : A.Calls h m m := by
  refine ⟨hA.1, hA.2.1, costs_iff.1 ((costs_iff.2 hA.2.1).mono ?_ le_rfl)⟩
  rintro (x | x); exacts [le_rfl, Bool.toNat_le _]

/-! ## The theorem -/
theorem forger_eq (A : Adversary W (Bytes × Sig)) : toNma (LargeTables.bare p) (Prod.fst <$> adapted C C' Q A) = forger C C' Q A := by
  funext k; rw [forger, adapted, Functor.map_map]
theorem unforgeable : Unforgeable := by
  intro p W C C' Q A h m g a ok hQ calls
  have v := (game_le ok A).trans (Below.vault_le p Q _ h m g ok.ok.base hQ (keeps ok A) (tells ok A)
    (costs_iff.1 ((costs_adapted (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) calls).map.le (by omega)))
    (costs_iff.1 ((costs_adapted (j := 0) (a := 1) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (names_le calls)).map.le (by omega)))
    (costs_iff.1 ((costs_adapted (j := 0) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun x e => by cases x <;> first | rfl | exact (e _ _ _ rfl).elim) calls).map.le (by omega))))
  rw [forger_eq] at v
  refine ⟨v, v.trans (add_le_add_right ?_ _)⟩
  have y : 0 ≤ endTerm C C' Q A h m := by
    have := bits_pos 512
    have : 0 ≤ World.rom.nma65 true (forger C C' Q A) := ENNReal.toReal_nonneg
    unfold endTerm; positivity
  calc _ ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max (endTerm C C' Q A h m) (bits a)) :=
        mul_le_mul (LargeTables.Signer.Join.factor_le hQ) (LargeTables.Signer.Join.power_le y) (Real.rpow_nonneg y _) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]
theorem toLattices : ToLattices := by
  intro p W C C' Q A h m g a ok hQ calls
  refine ⟨fun k => costs_iff.1 ((Costs.serve (costs_simHost k) (costs_adapted (c := price) (j := 1) (a := 0) (b := 32) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun x _ => by cases x <;> simp [price]) calls).map _).map.le (by omega)), ?_⟩
  have k := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forger C C' Q A)).1 Ladder.Main.worlds.1.1
  refine (unforgeable p W C C' Q A h m g a ok hQ calls).2.trans ?_
  gcongr
  unfold endTerm MoulinTables.latticeTerm
  linarith

end LargeRobust
