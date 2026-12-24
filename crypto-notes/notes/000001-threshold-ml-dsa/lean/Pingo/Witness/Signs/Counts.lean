import Pingo.Witness.Signs.Coordinator
import Pingo.Statement.Sized

/-! # Pingo: the counts of the coordinator for the game with the engine -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Game.Engine
open Pingo.Engine.Setting

section General
variable {Q Q' α β ι σ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {p : Prog Q R α} {n m : ℕ}
theorem weighs_mono (h : Weighs w p n) (l : n ≤ m) : Weighs w p m := weighs_iff.2 (tallies_mono (weighs_iff.1 h) l)
theorem weighs_pure (a : α) : Weighs w (pure a : Prog Q R α) n := trivial
theorem weighs_call {x : Q} (h : w x ≤ n) : Weighs w (call x : Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem weighs_bind {f : α → Prog Q R β} (h : Weighs w p n) (hf : ∀ a, Weighs w (f a) m) : Weighs w (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact weighs_mono (hf a) (Nat.le_add_left _ _)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem weighs_map {f : α → β} (h : Weighs w p n) : Weighs w (f <$> p) n := weighs_bind (m := 0) h fun _ => trivial
theorem weighs_each {f : Fin m → Prog Q R α} (h : ∀ i, Weighs w (f i) n) : Weighs w (each m f) (m * n) := by
  induction m with
  | zero => trivial
  | succ m ih => exact weighs_mono (weighs_bind (h 0) fun _ => weighs_map (ih fun i => h i.succ)) (by rw [add_one_mul, add_comm])
theorem weighs_every [Fintype ι] {f : ι → Prog Q R α} (c : Fintype.card ι ≤ m) (h : ∀ i, Weighs w (f i) n) : Weighs w (every f) (m * n) :=
  weighs_mono (weighs_map (weighs_each fun _ => h _)) (Nat.mul_le_mul_right _ c)
theorem weighs_below {k : Serial} {z : α} {f : Serial → Prog Q R α} (h : ∀ i, Weighs w (f i) n) : Weighs w (below k z f) (k * n) :=
  weighs_map (weighs_each fun _ => h _)
theorem weighs_ite {c : Prop} [Decidable c] {q : Prog Q R α} (h : Weighs w p n) (h' : Weighs w q n) : Weighs w (if c then p else q) n := by
  split_ifs; exacts [h, h']
theorem weighs_elim {o : Option β} {f : β → Prog Q R α} (h : Weighs w p n) (h' : ∀ b, Weighs w (f b) n) : Weighs w (o.elim p f) n := by
  cases o; exacts [h, h' _]
theorem weighs_via {u : Q' → ℕ} {k : (x : Q) → Prog Q' R' (R x)} (hk : ∀ x, Weighs u (k x) (w x)) (h : Weighs w p n) :
    Weighs u (p.via k) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have := weighs_bind (f := fun r => (f r).via k) (hk x) fun r => ih r (h.2 r)
    rwa [Nat.add_sub_cancel' h.1] at this
theorem calls_of_weighs {o : Q → Bool} (h : Weighs (fun x => (o x).toNat) p n) : Law.Calls o p n := calls_iff.2 (weighs_iff.1 h)
/-- A record whose potential pays for each call. -/
theorem tallies_paid {u : Q → σ → ℕ × σ} {P : Q → Prop} {I : σ → Prop} {φ : σ → ℕ}
    (step : ∀ x s, P x → I s → I (u x s).2 ∧ (u x s).1 + φ (u x s).2 ≤ φ s) (o : Only P p) {f : α → Prog Q R β}
    (hf : ∀ a s, I s → Tallies u (f a) s (φ s)) {s} (i : I s) : Tallies u (p >>= f) s (φ s) := by
  induction p generalizing s with
  | ret a => exact hf a s i
  | draw p k ih => exact fun b _ => ih b (o b) i
  | ask x k ih =>
    have := step x s o.1 i
    exact ⟨by omega, fun r => tallies_mono (ih r (o.2 r) this.1) (by omega)⟩
end General

variable {Γ : Family} {κ : Arith Γ} (J : Job Γ) {α β ι : Type}
/-- Calls of oracles for a block: four for the content, the covers, the pads and the steering of each attempt, the view and the locks. -/
def blockCalls : ℕ := 5 + Γ.row.active * (Γ.row.T + 1) + J.L.size * (Γ.row.active + 128)
/-- **The counts**, with at most 35 rounds of the engine. -/
def counts : Budget where
  q := 38 + J.L.blocks * blockCalls J
  m := 41 * Γ.row.T + J.L.blocks * (4 * Γ.row.active + 2 * Γ.row.T)
  n := Γ.row.T
  w := Γ.row.T * (J.L.blocks * J.L.size)
  a := J.L.blocks * J.L.size
  s := J.L.blocks * Γ.row.active
  r := J.L.blocks * Γ.row.T

/-! ## One walk for all weights -/
section Walk
variable {J} {u : Move (scheme Γ) → ℕ} {q m s r n : ℕ}
theorem weighs_needs {v : ι → Option β} {z : α} {k : (ι → β) → Net Γ α} (h : ∀ y, Weighs u (k y) n) : Weighs u (needs v z k) n := by
  unfold needs; split_ifs; exacts [h _, trivial]
theorem weighs_round [Fintype ι] {c k who x} {read : Said Γ → Option β} (hc : Fintype.card ι ≤ c) (h : ∀ i, u (.step i k x) ≤ n) :
    Weighs u (J.round (ι := ι) k who x read) (c * n) := weighs_every hc fun _ => weighs_map (weighs_call (h _))
attribute [local irreducible] Weighs every below
variable (o : ∀ z, u (.oracle z) ≤ q)
include o
theorem weighs_oracle (z : Other Γ) : Weighs u (Honest.oracle z) q := weighs_call (o (.other z))
theorem weighs_standard {p : Common.P α} (h : Weighs (fun _ => q) p n) : Weighs u (standard p) n :=
  weighs_via (fun y => weighs_oracle o (.fips y)) h
variable (plain : ∀ i y, (∀ b k o, y ≠ .prove b k o) → (∀ b k c o π, y ≠ .answer b k c o π) → u (.step i 0 (.inr y)) ≤ m)
include plain
theorem weighs_readying (pid dg d v) : Weighs u (readying J pid dg d v) (2 * Γ.row.T * m + 2 * q) :=
  weighs_needs fun _ => weighs_mono (weighs_bind (weighs_round (Fintype.card_fin _).le fun _ => plain _ _ nofun nofun) fun _ =>
    weighs_needs fun _ => weighs_bind (weighs_round (Fintype.card_fin _).le fun _ => plain _ _ nofun nofun) fun _ =>
    weighs_needs fun _ => weighs_bind (weighs_oracle o _) fun _ => weighs_bind (weighs_oracle o _) fun _ => weighs_pure (n := 0) _)
    (le_of_eq (by ring))
theorem weighs_opening (p x b) : Weighs u (J.opening p x b) ((3 * Γ.row.active + Γ.row.T) * m +
    (4 + Γ.row.active * Γ.row.T + J.L.size * (Γ.row.active + 128)) * q) := by
  have c : Fintype.card {j : Place Γ // ¬ Γ.Active b j} ≤ Γ.row.T := (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  have e := (Fintype.card_fin Γ.row.active).le
  have one (y : Bytes) : Weighs (fun _ => q) (call y : Common.P _) q := weighs_call le_rfl
  unfold Job.opening
  exact weighs_mono (weighs_bind (weighs_round e fun _ => plain _ _ nofun nofun) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_oracle o _) fun _ => weighs_bind (weighs_standard o (weighs_bind (one _) fun _ => weighs_bind (one _) fun _ =>
      weighs_pure (n := 0) _)) fun _ => weighs_bind (weighs_oracle o _) fun _ =>
    weighs_bind (weighs_round c fun _ => plain _ _ nofun nofun) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_round e fun _ => plain _ _ nofun nofun) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_every e fun _ => weighs_every c fun _ => weighs_ite (weighs_oracle o _) (weighs_pure _)) fun _ =>
    weighs_bind (weighs_round e fun _ => plain _ _ nofun nofun) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_below fun _ => weighs_bind (weighs_every e fun _ => weighs_oracle o _) fun _ => weighs_map (weighs_standard o
      (weighs_bind (weighs_each fun _ => one _) fun _ => weighs_bind (weighs_each fun _ => weighs_map (one _)) fun _ =>
        weighs_pure (n := 0) _))) fun _ => weighs_pure (n := 0) _) (le_of_eq (by ring))
variable (prove : ∀ i b k o, u (.step i 0 (.inr (.prove b k o))) ≤ s) (answer : ∀ i b k c o π, u (.step i 0 (.inr (.answer b k c o π))) ≤ r)
include prove answer
omit plain in
theorem weighs_closing (b y k c) : Weighs u (J.closing b y k c) (Γ.row.active * s + Γ.row.T * r + (1 + Γ.row.active) * q) :=
  weighs_mono (weighs_bind (weighs_round (Fintype.card_fin _).le fun _ => prove ..) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_round (Fintype.card_fin _).le fun _ => answer ..) fun _ => weighs_needs fun _ =>
    weighs_bind (weighs_call (o (.view _))) fun _ => weighs_bind (weighs_every (Fintype.card_fin _).le fun _ =>
      weighs_ite (weighs_oracle o _) (weighs_pure _)) fun _ => weighs_pure (n := 0) _) (le_of_eq (by ring))
theorem weighs_blocks (p x l) : Weighs u (J.blocks p x l) (l.length *
    ((3 * Γ.row.active + Γ.row.T) * m + Γ.row.active * s + Γ.row.T * r + blockCalls J * q)) := by
  induction l with
  | nil => exact weighs_pure _
  | cons b l ih =>
    refine weighs_mono (weighs_bind (weighs_bind (weighs_opening o plain p x b) fun _ => weighs_elim (weighs_pure _) fun _ =>
      weighs_elim (weighs_pure _) fun _ => weighs_closing o prove answer ..) fun _ => weighs_ite (weighs_pure _) (weighs_map ih)) (le_of_eq ?_)
    rw [List.length_cons, blockCalls]; ring
theorem weighs_rest (sign : ∀ i t, u (.step i 1 (.inl (.sign t))) ≤ m) (p pid dg d v) : Weighs u (readying J pid dg d v >>= signing J p)
    (3 * Γ.row.T * m + 2 * q + J.L.blocks * ((3 * Γ.row.active + Γ.row.T) * m + Γ.row.active * s + Γ.row.T * r + blockCalls J * q)) := by
  refine weighs_mono (weighs_bind (m := Γ.row.T * m + J.numbers.length *
    ((3 * Γ.row.active + Γ.row.T) * m + Γ.row.active * s + Γ.row.T * r + blockCalls J * q)) (weighs_readying o plain ..) fun y => ?_) (le_of_eq ?_)
  rotate_left
  · rw [Job.numbers, List.length_ofFn]; ring
  cases y
  case ready => exact weighs_bind (weighs_round (Fintype.card_fin _).le fun _ => sign ..) fun _ => weighs_map (weighs_blocks o plain prove answer ..)
  all_goals exact weighs_pure _
end Walk

section Whole
variable {J} {w : Move (whole κ) → ℕ} {q m n s r : ℕ}
theorem weighs_ring {x} (h : ∀ i j, w (.step i 0 (x j)) ≤ n) : Weighs w (round κ J x) (Γ.row.T * n) :=
  weighs_every (Fintype.card_fin _).le fun _ => weighs_map (weighs_call (h _ _))
attribute [local irreducible] Weighs
theorem weighs_coordinate (few : last (G := κ.own) (κ.lay J.L) ≤ 35) (o : ∀ z, w (.oracle z) ≤ q)
    (start : ∀ i, w (.step i 0 (.inl (.other (some J.L)))) ≤ n) (sign : ∀ i t, w (.step i 1 (.inl (.sign t))) ≤ m)
    (plain : ∀ i y, (∀ b k o, y ≠ .old (.prove b k o)) → (∀ b k c o π, y ≠ .old (.answer b k c o π)) → w (.step i 0 (.inr y)) ≤ m)
    (prove : ∀ i b k o, w (.step i 0 (.inr (.old (.prove b k o)))) ≤ s)
    (answer : ∀ i b k c o π, w (.step i 0 (.inr (.old (.answer b k c o π)))) ≤ r) (p) : Weighs w (coordinate κ J p)
      (Γ.row.T * n + 40 * Γ.row.T * m + 38 * q +
        J.L.blocks * ((3 * Γ.row.active + Γ.row.T) * m + Γ.row.active * s + Γ.row.T * r + blockCalls J * q)) := by
  have ask z : Weighs w (query κ z) q := weighs_call (o z)
  have reply i e : w (.step i 0 (.inr (.reply e))) ≤ m := plain _ _ nofun nofun
  have verdict i e : w (.step i 0 (.inr (.verdict e))) ≤ m := plain _ _ nofun nofun
  have coins i e : w (.step i 0 (.inr (.old (.coins e)))) ≤ m := plain _ _ nofun nofun
  have ring k v y : Weighs w (rounds κ J k v y) (k * (Γ.row.T * m + q)) := by
    induction k generalizing v y with
    | zero => exact weighs_pure _
    | succ k ih =>
      exact weighs_mono (weighs_bind (weighs_ring fun _ _ => reply ..) fun _ => weighs_bind (ask _) fun _ =>
        ih _ _) (le_of_eq (by ring))
  let u : Move (scheme Γ) → ℕ := fun | .oracle z => w (.oracle (.inl z)) | .step i k x => w (.step i k (x.map id .old)) | _ => 0
  refine weighs_mono (weighs_bind (weighs_bind (weighs_ring fun _ _ => start _) fun _ => weighs_bind
    (weighs_ring fun _ _ => coins ..) fun _ => weighs_bind (ask _) fun _ => weighs_bind
    (weighs_mono (ring ..) (Nat.mul_le_mul_right _ few)) fun _ => weighs_bind (weighs_ring fun _ _ => verdict ..) fun _ =>
    weighs_pure (n := 0) _) fun _ => weighs_via (w := u) (fun x => ?_) (weighs_rest (fun _ => o _)
      (fun _ _ a b => plain _ _ (fun _ _ _ e => a _ _ _ (Inbound.old.inj e)) fun _ _ _ _ _ e => b _ _ _ _ _ (Inbound.old.inj e))
      prove answer sign ..)) (le_of_eq (by ring))
  cases x with
  | oracle z => exact weighs_call le_rfl
  | step i k x => exact weighs_map (weighs_call le_rfl)
  | _ => exact weighs_pure _
end Whole

/-! ## The attempts count once -/
/-- The move names no other layout, and no other list of step 2. -/
def Names (L : Layout Γ) (list : Place Γ → Salt) (x : Move (whole κ)) : Prop :=
  (∀ i n M, x = .step i n (.inl (.other (some M))) → M = L) ∧ ∀ i n y, x = .step i n (.inr (.old (.coins y))) → y = list
/-- The attempts that are still to count. -/
def owed (L : Layout Γ) (list : Place Γ → Salt) (t : Named Γ) : ℕ := if (L, list) ∈ t.2 then 0 else L.blocks * L.size
theorem names_paid {L : Layout Γ} {list} (x : Move (whole κ)) (t : Named Γ) (h : Names L list x)
    (I : ∀ i n M, t.1 i n = some (.other (some M)) → M = L) : let a := (plainStep x).elim (0, t) (naming · t)
    (∀ i n M, a.2.1 i n = some (.other (some M)) → M = L) ∧ a.1 + owed L list a.2 ≤ owed L list t := by
  rcases x with _ | ⟨i, k, c | y⟩ | _ | _ <;> try exact ⟨I, (Nat.zero_add _).le⟩
  · refine ⟨fun i' k' M e => ?_, (Nat.zero_add _).le⟩
    simp only [plainStep, Sum.map_inl, id, Option.elim, naming] at e
    split_ifs at e
    · by_cases a : i' = i
      · subst a
        by_cases v : k' = k
        · subst v
          simp only [update_self, Option.some.injEq] at e
          exact h.1 _ _ _ (by rw [e])
        · simp only [update_self, update_of_ne v] at e
          exact I _ _ _ e
      · rw [update_of_ne a] at e
        exact I _ _ _ e
    · exact I _ _ _ e
  · rcases y with y | _ | _ <;> try exact ⟨I, (Nat.zero_add _).le⟩
    cases y <;> try exact ⟨I, (Nat.zero_add _).le⟩
    cases h.2 _ _ _ rfl
    simp only [plainStep, Sum.map_inr, Option.elim, naming, Inbound.plain]
    rcases e : t.1 i k with _ | _ | _ | _ | _ | _ | M <;> try exact ⟨I, (Nat.zero_add _).le⟩
    cases I _ _ _ e
    exact ⟨I, by simp [owed]⟩
variable {J}
theorem tallies_coordinate (p) : Tallies (fun x s => (plainStep x).elim (0, s) (naming · s)) (coordinate κ J p) (fun _ _ => none, ∅)
    (J.L.blocks * J.L.size) := by
  have ring {P : Move (whole κ) → Prop} {x} (h : ∀ i j, P (.step i 0 (x j))) : Only P (round κ J x) :=
    only_every fun _ => only_map (Within.call (h _ _))
  have ask list z : Only (Names J.L list) (query κ z) := Within.call ⟨nofun, nofun⟩
  have more list k v y : Only (Names J.L list) (rounds κ J k v y) := by
    induction k generalizing v y with
    | zero => exact only_pure _
    | succ k ih => exact only_bind (ring fun _ _ => ⟨nofun, nofun⟩) fun _ => only_bind (ask _ _) fun _ => ih ..
  let P : Move (scheme Γ) → Prop := fun | .step _ _ (.inl (.other _)) | .step _ _ (.inr (.coins _)) => False | _ => True
  have rest pid dg d v : Only P (readying J pid dg d v >>= signing J p) :=
    only_bind (only_readying (fun _ => trivial) (fun _ y _ a _ => by cases y <;> first | trivial | exact a _ rfl) ..) fun m => by
      cases m
      case ready => exact only_bind (only_round fun _ => trivial) fun _ => only_map (only_blocks (fun _ => trivial)
        (fun _ y _ e => by cases y <;> cases e <;> trivial) ..)
      all_goals exact only_pure _
  rw [coordinate, engine, bind_assoc]
  refine tallies_paid (P := fun x => ∃ i, x = .step i 0 (.inl (.other (some J.L)))) (φ := fun _ => J.L.blocks * J.L.size)
    (I := fun t : Named Γ => ∀ i n M, t.1 i n = some (.other (some M)) → M = J.L)
    (fun x t ⟨i, e⟩ I => ⟨(names_paid (list := 0) x t (e ▸ ⟨fun _ _ _ e => by cases e; rfl, nofun⟩) I).1, e ▸ (Nat.zero_add _).le⟩)
    (ring fun i _ => ⟨i, rfl⟩) (fun a t I => ?_) nofun
  rw [← bind_pure (_ >>= _)]
  refine tallies_mono (tallies_paid (names_paid (list := fun j => bytesIn (a j).1)) ?_ (fun _ _ _ => by trivial) I) (by rw [owed]; split_ifs <;> simp)
  refine only_bind (only_bind (ring fun _ _ => ⟨nofun, fun _ _ _ e => by cases e; rfl⟩) fun _ => only_bind (ask _ _) fun _ =>
    only_bind (more ..) fun _ => only_bind (ring fun _ _ => ⟨nofun, nofun⟩) fun _ => only_pure _) fun _ => (rest ..).via fun x hx => ?_
  rcases x with z | ⟨i, k, x⟩ | _ | _
  · exact ask _ (.inl z)
  · refine only_map (Within.call ⟨fun _ _ _ e => ?_, fun _ _ _ e => ?_⟩) <;> rcases x with x | x <;> cases e <;> exact hx.elim
  all_goals exact only_pure _

/-- **The coordinator keeps these counts.** -/
theorem covers {C} (h : κ.Runs J.L C) : (counts J).Covers (network κ J) := fun v => by
  have walk := @weighs_coordinate Γ κ J
  have few := last_le h.on
  refine ⟨calls_of_weighs (weighs_mono (walk (q := 1) (m := 0) (n := 0) (s := 0) (r := 0) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_),
    calls_of_weighs (weighs_mono (walk (q := 0) (m := 1) (n := 1) (s := 1) (r := 1) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_),
    calls_of_weighs (weighs_mono (walk (q := 0) (m := 0) (n := 1) (s := 0) (r := 0) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_),
    weighs_mono (walk (q := 0) (m := 0) (n := J.L.blocks * J.L.size) (s := 0) (r := 0) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_, tallies_coordinate _,
    calls_of_weighs (weighs_mono (walk (q := 0) (m := 0) (n := 0) (s := 1) (r := 0) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_),
    calls_of_weighs (weighs_mono (walk (q := 0) (m := 0) (n := 0) (s := 0) (r := 1) few ?_ ?_ ?_ ?_ ?_ ?_ _) ?_)⟩
  all_goals first
    | (intros; exact le_rfl)
    | (rw [counts]; exact le_of_eq (by ring))
    | (rintro _ (y | _ | _) a b <;> [cases y; skip; skip] <;> first | exact le_rfl | exact (a _ _ _ rfl).elim | exact (b _ _ _ _ _ rfl).elim)
/-- **So does the form that outputs its signature.** -/
theorem covers_signer {C} (h : κ.Runs J.L C) : (counts J).Covers (signer κ J) := fun v =>
  let ⟨a, b, c, d, e, f, g⟩ := covers h v
  ⟨calls_map a _, calls_map b _, calls_map c _, weighs_map d, tallies_map e _, calls_map f _, calls_map g _⟩
/-- **The counts lie within both sets of caps**, on each row and for each pool. -/
theorem counts_capped {C} (h : κ.Runs J.L C) : (counts J).relayed.Capped Γ.row.T Γ.row.active ∧
    (counts J).relayed.Capped (Γ.row.T - Γ.row.f) (min Γ.row.active (Γ.row.T - Γ.row.f)) := by
  have z := Coin.Proof.rowSizes.2 _ h.1
  have hT := z.corrupt; have hA := z.active
  have b := J.L.blocks.2; have s := J.L.size.2; have a := h.2.2.2.2
  have c : blockCalls J ≤ 5 + 17 * 18 + 2 ^ 16 * 145 :=
    add_le_add (add_le_add le_rfl (Nat.mul_le_mul (by omega) (by omega))) (Nat.mul_le_mul (by omega) (by omega))
  have q := Nat.mul_le_mul b.le c
  have m : J.L.blocks.val * (4 * Γ.row.active + 2 * Γ.row.T) ≤ 2 ^ 16 * 102 := Nat.mul_le_mul b.le (by omega)
  have w : Γ.row.T * (J.L.blocks.val * J.L.size) ≤ 17 * 2 ^ 16 := Nat.mul_le_mul (by omega) a
  have p : J.L.blocks.val * Γ.row.active ≤ 2 ^ 16 * 17 := Nat.mul_le_mul b.le (by omega)
  have r : J.L.blocks.val * Γ.row.T ≤ 2 ^ 16 * 17 := Nat.mul_le_mul b.le (by omega)
  simp only [Budget.Capped, Budget.relayed, counts]
  omega
end Pingo.Witness.Signs
