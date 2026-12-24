import Ml87.Glaze.Centred.Game.Proof.Generated.PickFits
import Ml87.Glaze.Centred.Statement.Offered
-- A copy of `Glaze.Centred.Game.Proof.Generated.PickCount` at the constants of ML-DSA-87.
/-! # The calls of the guess: one step of a party makes at most `2³⁰` calls of oracles -/
noncomputable section
namespace Glaze.Game.Generated.Pick
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Hybrid Hybrid.Count Named
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R}

/-! ## Invariants and prices -/
/-- Coins are taken only from a pool of fewer than `2¹⁶` attempts. -/
def Took : (x : Ask₂ Γ) → x.Ans → Prop | .take _ _ B, r => r ≠ none → B.size < 2 ^ 16 | _, _ => True
def ok₂ : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Two (Hashes₂ Γ) Ask₂.Ans y → Prop | .inl _, _ => True | .inr x, r => Took x r
def ok₃ : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) → Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) y → Prop
  | .inl _, _ => True | .inr x, r => Took x.1 r
def cost₁ : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl _ | .inr (.twist ..) => 1 | .inr (.join ..) => 2 ^ 21 | .inr (.enter ..) => 3 * 2 ^ 27 + 2 | .inr (.prove ..) => 2 ^ 21 + 1
  | .inr (.check ..) => 2 ^ 17 + 1 | _ => 0
def cost₂ : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → ℕ
  | .inl _ => 1 | .inr (.commit ..) => 3 * 2 ^ 27 | .inr (.prove ..) => 2 ^ 21 | .inr (.verify ..) => 2 ^ 17 | _ => 0
def ok₇ : (y : Hash₇ Γ ⊕ Ask₃ Γ) → Two (Hashes₇ Γ) (fun x : Ask₃ Γ => x.1.Ans) y → Prop | .inl _, _ => True | .inr x, r => Took x.1 r
def cost₇ : Hash₇ Γ ⊕ Ask₃ Γ → ℕ | .inl _ => 1 | .inr _ => 0
def cost₃ : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ → ℕ | .inl _ => 1 | .inr _ => 0
def Dealt (z : Ideal Γ) : Prop := ∀ id, ∀ p ∈ z.coins id, p.order.size < 2 ^ 16
def Sized (s : Rounds Γ) : Prop := ∀ id, ∀ p ∈ s id, p.size < 2 ^ 16
def Small (f : B32 → Shape) : Prop := ∀ id, Slim (f id)
theorem put {ι β : Type} [DecidableEq ι] {P : β → Prop} {f : ι → Option β} (h : ∀ i, ∀ p ∈ f i, P p) (j : ι) {b : β} (hb : P b) :
    ∀ i, ∀ p ∈ update f j (some b) i, P p := fun i => by
  rw [update_apply]; split
  · rintro _ ⟨⟩; exact hb
  · exact h i

theorem ideal_keeps {bad c} {x : Ask₂ Γ} {z} (h : Dealt z) : ∀ r ∈ (ideal₂ bad c x z).support, Took x r.1 ∧ Dealt r.2 := by
  have sure {x : Ask₂ Γ} {a : x.Ans × Ideal Γ} (ha : Took x a.1 ∧ Dealt a.2) : ∀ r ∈ (pure a : PMF _).support, Took x r.1 ∧ Dealt r.2 :=
    fun r hr => by rwa [(PMF.mem_support_pure_iff ..).1 hr]
  cases x with
  | make id S B last named => exact sure (x := .make ..) ⟨trivial, by
      dsimp only; split
      · next t => exact put h id t.2.2.2.1
      · exact h⟩
  | take id S B =>
    simp only [ideal₂]; split
    · next i p e =>
      split
      · next t =>
        intro r hr
        obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨fun _ => t.2.1 ▸ h id p e, put h id (h id p e)⟩
      · exact sure (x := .take ..) ⟨fun e => (e rfl).elim, h⟩
    · exact sure (x := .take ..) ⟨fun e => (e rfl).elim, h⟩
  | commit id e =>
    cases c
    · exact sure (x := .commit ..) ⟨trivial, h⟩
    · intro r hr; obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨trivial, h⟩
  | bind r e => exact sure (x := .bind ..) ⟨trivial, h⟩
  | accept r => exact sure (x := .accept ..) ⟨trivial, h⟩
  | prove r s radius => exact sure (x := .prove ..) ⟨trivial, by dsimp only; split <;> exact h⟩
  | verify r s => exact sure (x := .verify ..) ⟨trivial, h⟩

/-! ## The layers of a step -/
variable (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388) (K : ∀ r, 3 ≤ (Γ.row r).K)
theorem proving_paid {α : Type} {p : Code₃ Γ α} {n} (h : Paid (fun _ => 1) p n) : Paid cost₃ (proving p) n := via (fun _ => one _ le_rfl) h
include K in
theorem argue_fits (i : Party Γ.ρ) (os y) (s : Kept × Option Opening) (h : Small s.1.1) :
    Fits ok₃ cost₃ (argue (Γ := Γ) i os y s) (cost₂ y) fun r => ok₂ y r.1 ∧ Small r.2.1.1 := by
  rcases y with (x | z) | x
  · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  cases x with
  | take id S B =>
    refine .map (.one _ le_rfl) fun r t => ⟨t, fun id' => ?_⟩
    dsimp only; split
    · exact h id'
    · rw [update_apply]; split; exacts [⟨t ‹_›, (mul_comm ..).trans_le (Nat.mul_le_mul_left _ (K _))⟩, h id']
  | commit id e => exact .mapped (proving_paid (pool_paid (h id) ..)) fun _ => ⟨trivial, h⟩
  | prove r c radius => exact .mapped (elim trivial fun _ => proving_paid (prove_paid ..)) fun _ => ⟨trivial, h⟩
  | verify r c =>
    rw [argue]; cases os r.2.1
    · exact ⟨trivial, h⟩
    · exact .mapped (proving_paid (check_paid (h r.1) ..)) fun _ => ⟨trivial, h⟩
  | _ => exact ⟨trivial, h⟩
theorem ora₂_paid (z : Ora₂ Γ) : Paid cost₂ (ora₂ z) 1 := one _ le_rfl
include hN in
theorem adapt_fits (i pair sent x) (s : Rounds Γ) {G : Prop} (h : G → Sized s) :
    Fits ok₂ cost₂ (adapt i pair sent x s) (cost₁ x) fun r => True ∧ (G → Sized r.2) := by
  rcases x with (x | z) | x
  · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  cases x with
  | join id S B =>
    refine .seq 0 (2 ^ 21) le_rfl (.one _ le_rfl) fun u t => ?_
    cases u with
    | none => exact ⟨trivial, h⟩
    | some u =>
      have lt : B.size < 2 ^ 16 := t nofun
      exact .after _ 0 le_rfl (loop_le (2 ^ 16) 25 lt.le (by norm_num) fun _ => members hN 1 le_rfl fun _ => ora₂_paid _) fun _ =>
        ⟨trivial, fun g => put (h g) id lt⟩
  | toss => simp only [adapt]; exact ⟨trivial, h⟩
  | enter id e =>
    simp only [adapt, Ask.pool]; cases hp : s id with
    | none => exact ⟨trivial, h⟩
    | some p =>
      exact .after (3 * 2 ^ 27) 2 le_rfl (one _ le_rfl) fun _ => .after 0 2 le_rfl (draw _) fun _ => .after 0 2 le_rfl (draw _) fun _ =>
        .after 1 1 le_rfl (ora₂_paid _) fun _ => .after 1 0 le_rfl (ora₂_paid _) fun _ => ⟨trivial, fun g => put (h g) id (h g id p hp)⟩
  | check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt]; generalize s _ = p; cases p
    · exact ⟨trivial, h⟩
    · dsimp only; cases sent l
      · exact ⟨trivial, h⟩
      · exact .after 1 (2 ^ 17) (by simp [cost₁]) (ora₂_paid _) fun _ => .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  | prove =>
    simp only [adapt]; generalize s _ = p; cases p
    · exact ⟨trivial, h⟩
    · exact .after 1 (2 ^ 21) (by simp [cost₁]) (ora₂_paid _) fun _ => .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  | _ =>
    simp only [adapt]; generalize s _ = p; cases p
    · exact ⟨trivial, h⟩
    · first | exact ⟨trivial, h⟩ | exact .mapped (ora₂_paid _) fun _ => ⟨trivial, h⟩
include hN hK
theorem operate_paid (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s : Vault Γ × D.Store) :
    Paid cost₁ (D.operate k i x s) (Count.weight 1 1 0 (2 ^ 17 + 1) (2 ^ 29) x) := by
  obtain ⟨s, t⟩ := s
  cases x with
  | hash x => exact map (map (one _ le_rfl))
  | ora z => cases z <;> exact map (map (one _ le_rfl))
  | join id S B =>
    refine seq (2 ^ 21) (3 * 2 ^ 27 + 2) (by simp [Count.weight]) (one _ le_rfl) fun _ => ?_
    split
    · refine free (draw _) fun _ => ?_
      dsimp only; split
      · exact rest (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | tag id => exact map (map (one _ (Nat.zero_le _)))
  | commit id S B b =>
    refine free (draw _) fun _ => seq 1 776 (by simp [Count.weight]) (one _ le_rfl) fun _ => rest (loop_le 388 2 (hK _) le_rfl fun _ => ?_) fun _ => trivial
    refine seq 1 1 le_rfl (one _ le_rfl) fun _ => ?_
    split
    · exact free (draw _) fun _ => rest (one _ le_rfl) fun _ => trivial
    · trivial
  | «open» id b v => trivial
  | score id S B n c =>
    refine free (one _ le_rfl) fun _ => ?_
    split
    · exact map (draw _)
    · trivial
  | prove id n ct c o => exact map (one _ (by simp [Count.weight, cost₁]))
  | check id x => exact map (map (one _ le_rfl))
  | respond id S n ct c os =>
    exact rest (rest (members hN 1 (by simp [Count.weight]) fun _ => one _ le_rfl) fun _ => trivial) fun _ => trivial
theorem inner_fits (i run) (y : Inner Γ) (t : D.Store) :
    Fits ok₂ cost₂ (D.inner i run y t) (2 ^ 29 + 2 ^ 22) fun r => Sized y.2.2.2 → Sized r.1.2.2 :=
  ((Fits.of_paid (P := fun _ => True) ((serve (operate_paid hN hK _ i) (controlled hN hK ..) _).mono (by norm_num)) fun _ => trivial).serve
    (ok := fun _ _ => True) (I := fun t => Sized y.2.2.2 → Sized t) (fun x s => adapt_fits hN i _ y.1 x s) id).map fun _ r => r.2
omit hK in
theorem next_fits (tr pair i) (p : Round Γ) (x) (h : p.size < 2 ^ 16) :
    Fits ok₂ cost₂ (p.next tr pair i x) (2 ^ 17) fun r => ∀ y ∈ r, y.2.size < 2 ^ 16 := by
  have all {β : Type} {S d} {f : Party Γ.ρ → Calls₂ Γ β} (hf : ∀ l, Paid cost₂ (f l) 1) : Paid cost₂ (forMembers S d f) 25 := members hN 1 le_rfl hf
  cases x with
  | pool2 id lines =>
    rw [Round.next]; split
    · exact .after 0 0 (by omega) (members_free fun _ => one _ le_rfl) fun _ => by rintro _ ⟨⟩; exact h
    · nofun
  | pool3 id secrets =>
    refine .after 25 2 (by omega) (all fun _ => ora₂_paid _) fun _ => ?_
    split
    · exact .after 1 1 le_rfl (ora₂_paid _) fun _ => .after 1 0 le_rfl (ora₂_paid _) fun _ => by rintro _ ⟨⟩; exact h
    · nofun
  | pool5 id secrets =>
    refine .after 25 (1 + (p.size * 1 + 27)) (by omega) (all fun _ => ora₂_paid _) fun _ => ?_
    split
    · exact .after _ _ le_rfl (ora₂_paid _) fun _ => .after _ _ le_rfl (loop fun _ => ora₂_paid _) fun _ => .after 1 26 le_rfl (ora₂_paid _) fun _ =>
        .after 25 1 le_rfl (all fun _ => ora₂_paid _) fun _ => .after 0 1 le_rfl (draw _) fun _ => .after 1 0 le_rfl (ora₂_paid _) fun _ => by
          rintro _ ⟨⟩; exact h
    · nofun
  | pool4 | pool6 => refine .ret ?_; split; exacts [by rintro _ ⟨⟩; exact h, nofun]
  | pool7 => refine .after 25 0 (by omega) (all fun _ => ora₂_paid _) fun _ => .ret ?_; split; exacts [by rintro _ ⟨⟩; exact h, nofun]
  | _ => nofun
theorem step₂_fits (i run x) (s : State₂ Γ) (t : D.Store) (h : Sized s.2) :
    Fits ok₂ cost₂ (D.step₂ i run x s t) (2 ^ 29 + 2 ^ 23) fun r => Sized r.1.2.2 := by
  let ok : (y : _) → Steps.Ans Γ y → Prop | .inl y, r => ok₂ y r | .inr y, r => Sized y.2.2.2 → Sized r.2.2
  let c : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → ℕ | .inl y => cost₂ y | .inr _ => 2 ^ 29 + 2 ^ 22
  refine (Fits.serve (ok := ok) (c := c) (I := fun _ => True) (P := fun r => Sized r.2.2) (fun
    | .inl y, _, _ => .map (.one _ le_rfl) fun _ e => ⟨e, trivial⟩
    | .inr y, _, _ => (inner_fits hN hK ..).mono le_rfl fun _ e => ⟨e, trivial⟩) ?_ trivial).mono le_rfl fun _ e => e.1
  have step {β : Type} (y : Inner Γ) (h : Sized y.2.2.2) {f : Said Γ × State₂ Γ → β × State₂ Γ} (e : ∀ r, (f r).2 = r.2) :
      Fits ok c (f <$> call (R := Steps.Ans Γ) (.inr y)) (2 ^ 29 + 2 ^ 22) fun r => Sized r.2.2 := .map (.one _ le_rfl) fun r t => e r ▸ t h
  have pool (id : B32) (x : In₂ Γ) : Fits ok c (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) (2 ^ 18)
      fun r => Sized r.2.2 := by
    refine .via (ok := ok₂) (c := cost₂) (fun _ => .one _ le_rfl) ?_
    cases e : s.2 id with
    | none => exact h
    | some p =>
      refine .after 1 (2 ^ 17) (by norm_num) (map (one _ le_rfl)) fun _ => .map (next_fits hN _ _ i p x (h id p e)) fun r t => ?_
      cases r; exacts [h, put h id (t _ rfl)]
  rcases x with t | x
  · exact (step _ h fun _ => rfl).mono (by norm_num) fun _ => id
  cases x with
  | pool7 id x => exact .seq _ _ (by norm_num) (pool ..) fun _ t => step _ t fun _ => rfl
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact (pool ..).mono (by norm_num) fun _ t => t
  | _ => exact (step _ h fun _ => rfl).mono (by norm_num) fun _ t => t

/-- What a party keeps is small. -/
def Keeps (s : D.scheme.State) : Prop := Sized s.1.1.2 ∧ Small s.1.2.1
include K in
theorem step₃_fits (i run x) (s : D.scheme.State) (h : Keeps s) :
    Fits ok₃ cost₃ (D.scheme.step i run x () s) (2 ^ 29 + 2 ^ 23) fun r => Keeps r.2 := by
  dsimp only; split
  · exact h
  · exact ((step₂_fits hN hK i run _ _ _ h.1).serve (argue_fits K i _) h.2).map fun _ t => t
omit hN hK

/-! ## Files and names -/
theorem install_paid (a r file kept) : Paid (fun _ => 1) (install Γ a r file kept) (2 ^ 20) := by
  have asked (z) : Paid (fun _ => 1) (ora₇ z) 1 := one _ le_rfl
  unfold install; split
  swap; trivial
  refine seq 1 (4096 * 129 + 1 + 1) (by norm_num) (asked _) fun _ => seq _ 1 le_rfl (elim ?_ fun _ => trivial) fun _ => elim trivial fun _ => map (asked _)
  refine seq (4096 * 129) 1 le_rfl (loop fun _ => seq 1 128 le_rfl (asked _) fun _ => ?_) fun _ => by split; exacts [map (asked _), trivial]
  refine rest (seq (64 * 1) (64 * 1) le_rfl (loop fun _ => one _ le_rfl) fun _ => rest (loop fun _ => map (one _ le_rfl)) fun _ => trivial) fun p => ?_
  cases p <;> trivial
theorem outward_paid (s : Shelf) (x : In₇ Γ) (y) : Paid (fun _ => 1) (s.outward x y) 1 := by
  unfold Shelf.outward; split
  · trivial
  · split; exacts [map (one _ le_rfl), trivial]
  · trivial
theorem wrapped_fits {Q σ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {c : Q → ℕ} {P : σ → Prop} {m : ℕ} (a)
    {pub : {β : Type} → Public₇ β → Prog Q R β} {below} {same : σ} (s : Shelf) (x : Command (types Γ) ⊕ In₇ Γ)
    (hp : ∀ {β} {p : Public₇ β} {n}, Paid (fun _ => 1) p n → Paid c (pub p) n) (hb : ∀ y, Fits ok c (below y) m fun r => P r.2) (h : P same) :
    Fits ok c (wrapped a pub below same s x) (m + 2 ^ 20) fun r => P r.2.1 := by
  have other (x : In₇ Γ) : Fits ok c ((s.inward x).elim (pure (Said₇.inner (.inner .refused, none), same, s)) fun y => do
      let r ← below (.inr y); (fun z => (Said₇.inner z.1, r.2, z.2)) <$> pub (s.outward x r.1)) (m + 2 ^ 20) fun r => P r.2.1 := by
    cases s.inward x
    · exact h
    · exact .seq m 1 (by omega) (hb _) fun _ t => .mapped (hp (outward_paid ..)) fun _ => t
  rcases x with t | x
  · exact ((hb _).mono (by omega) fun _ => id).map fun _ t => t
  cases x
  · exact .mapped ((hp (install_paid ..)).mono (by omega)) fun _ => h
  all_goals exact other _
include hN hK K
theorem step₇_fits (i run x) (s : (scheme₇ D).State) (h : Keeps s.1) :
    Fits ok₇ cost₇ ((scheme₇ D).step i run x () s) (2 ^ 30) fun r => Keeps r.2.1 := by
  refine ((wrapped_fits (m := 2 ^ 29 + 2 ^ 23) (P := Keeps) _ _ _ (fun hp => via (fun y => ?_) hp) (fun y => ?_) h).mono (by norm_num)
    fun _ => id).map fun _ t => t
  · cases y <;> exact one _ le_rfl
  · refine (Fits.via (fun z => ?_) (step₃_fits hN hK K i run y _ h)).map fun _ t => t
    rcases z with z | ⟨z, hz⟩
    · exact .one _ le_rfl
    · cases z <;> first | exact .one _ le_rfl | cases hz

/-! ## The game -/
def Good (g : Config (signing D).scheme) : Prop := (∀ i, Keeps (g.state i).1) ∧ Dealt g.shared
theorem answer_fits (M : Model (signing D).scheme) (x) (g) (h : Good g) :
    Fits (fun _ _ => True) (fun _ => 1) (M.answer x g) (2 ^ 30) fun r => Good r.2 := by
  have ideal (bad c) (x : Ask₃ Γ) (z) (h : Dealt z) (m) :
      Fits (fun _ _ => True) (fun _ => 1) ((signing D).scheme.ideal bad c x z) m fun r => Took x.1 r.1 ∧ Dealt r.2 :=
    (Fits.draw _).mono le_rfl (ideal_keeps h)
  cases x with
  | oracle z => exact .mapped (one _ (by norm_num)) fun _ => h
  | corrupt i => refine .ret ?_; split <;> exact h
  | ideal c x => rw [Model.answer]; split; exacts [(ideal _ _ _ _ h.2 _).map fun _ t => ⟨h.1, t.2⟩, h]
  | step i run x =>
    rw [Model.answer]; split
    swap; exact h
    have step := step₇_fits hN hK K i run x (g.state i) (h.1 i)
    refine .after 0 _ le_rfl (draw _) fun _ => .seq _ 0 le_rfl (step.serve (I := Dealt) (fun y z hz => ?_) h.2) fun r t => ⟨fun l => ?_, t.2⟩
    · rcases y with y | y
      · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, hz⟩
      · exact ideal _ _ _ _ hz _
    · simp only [update_apply]; split; exacts [t.1, h.1 l]
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) {R : ℕ}
theorem offering_fits (X : Fin R → Drawn Γ.ρ) (x) (g : Configs D R) (h : ∀ r, ∀ c ∈ g r, Good c) : Fits (fun _ _ => True) (fun _ => 1) (offering test C n Qr X x g)
    (if x.isLeft then 1 else 2 ^ 30) fun r => True ∧ ∀ l, ∀ c ∈ r.2 l, Good c := by
  rcases x with z | ⟨r, x | i⟩
  · exact .mapped (one _ le_rfl) fun _ => ⟨trivial, h⟩
  swap; exact ⟨trivial, h⟩
  refine .map (P := fun y => ∀ c ∈ y.2, Good c) ?_ fun y t => ⟨trivial, fun l => ?_⟩
  swap
  · simp only [update_apply]; split; exacts [t, h l]
  have h := h r
  generalize g r = c at h
  rcases x with x | w <;> cases c
  · cases x
    · exact .mapped (one _ (by norm_num)) nofun
    all_goals nofun
  · exact (answer_fits hN hK K _ x _ (h _ rfl)).map fun _ t => by rintro _ ⟨⟩; exact t
  · rintro _ ⟨⟩; exact ⟨fun _ => ⟨nofun, fun _ => ⟨Nat.two_pow_pos _, le_rfl⟩⟩, nofun⟩
  · exact h
omit K hN hK
theorem rows_three : ∀ ρ ∈ rows, 3 ≤ ρ.K := by decide +kernel
theorem picking_calls [NeZero R] (U) (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) {A : Chooser D R} (cnt : A.Calls n.q n.qM) (e) :
    Law.Calls (Late.isOracle _) (picking test C U n Qr A e) (guessed n).q ∧ Law.Calls (! Late.isOracle _ ·) (picking test C U n Qr A e) n.qM := by
  obtain ⟨hN, hK⟩ := sized_le row sized
  have both (E k k') := two k k' (cnt E).1 (show Law.Calls (!Sum.isLeft ·) (A E) n.qM from
    (funext fun x => by cases x <;> rfl : Sum.isRight = (!Sum.isLeft ·)) ▸ (cnt E).2)
  refine ⟨calls (fun _ => rfl) ?_, calls (fun _ => rfl) ?_⟩ <;>
    refine free (draw _) fun r => free (draw _) fun X => free (draw _) fun ψ => map ?_
  · refine ((Fits.of_paid (P := fun _ => True) (both _ 1 (2 ^ 30)) fun _ => trivial).serve (ok := fun _ _ => True)
      (I := fun g => ∀ r, ∀ c ∈ g r, Good c) (fun x g h => ?_) nofun).paid.mono (by simp [guessed])
    have here (x) := (offering_fits hN hK (fun r => rows_three _ (sized r)) test C n Qr X x g h).via (ok' := fun _ _ => True)
      (c' := fun x => (Late.isOracle (signing D).scheme x).toNat) (g := fun z => call (R := Late.Reply (signing D).scheme) (.inl (.oracle z))) fun _ => .one _ le_rfl
    rcases x with z | ⟨r', (y | v) | i⟩
    · exact here _
    all_goals simp only [picker]; split; swap; exact here _
    · exact .mapped (one _ ((Bool.toNat_le _).trans (by norm_num))) fun _ => ⟨trivial, h⟩
    · exact .mapped (one _ (Nat.zero_le _)) fun _ => ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
  · refine (serve (fun x g => ?_) (both _ 0 1) _).mono (by simp)
    have here (x m) : Paid (fun x => (! Late.isOracle (signing D).scheme x).toNat) ((offering test C n Qr X x g).via
      fun z => call (R := Late.Reply (signing D).scheme) (.inl (.oracle z))) m := by
        refine (via (fun _ => ?_) (paid_zero _)).mono (Nat.zero_le _)
        exact one _ le_rfl
    rcases x with z | ⟨r', (y | v) | i⟩
    · exact here ..
    all_goals simp only [picker]; split; swap; exact here ..
    · exact map (one _ (Bool.toNat_le _))
    · exact map (one _ le_rfl)
    · trivial

end Glaze.Game.Generated.Pick
