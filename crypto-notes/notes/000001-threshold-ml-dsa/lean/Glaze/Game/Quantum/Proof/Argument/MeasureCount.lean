import Glaze.Game.Quantum.Proof.Argument.MeasureTools
import Glaze.Game.Quantum.Proof.Argument.BoardLink
import Glaze.Game.Proof.Argument.Counted
import Glaze.Game.Proof.Argument.RareWork
import Common.Tools.Given
/-! # Counts of queries and extractions in world four, and the marks of cells -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Measure
open Common hiding Vec
open Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call Plan Slot)
open Finset hiding image
open Game.Argument (Costs Few IsChallenge Sized costs_tree costs_front costs_check)
variable {Γ : Setting} {α β : Type}

section General
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {o : Q → Bool} {c : Q' → Bool}
theorem calls_none_serve (step : ∀ x s, ¬ o x → Law.Calls c (H x s) 0) {p : Prog Q R α} (u : Law.Calls o p 0) (s) : Law.Calls c (p.serve H s) 0 := by
  induction p generalizing s with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (u b hb) s
  | ask x k ih =>
    have e : ¬ o x := fun e => by simpa [e] using u.1
    exact Hop.calls_add (m := 0) (step x s e) fun r => ih r.1 (by simpa using u.2 r.1) r.2
/-- A marked call costs `v` and another `w`, beside what a budget on the state pays. -/
theorem calls_budget (Inv : σ → Prop) (left : σ → ℕ) {v w : ℕ}
    (step : ∀ x s, Inv s → Law.Spends c (H x s) ((if o x then v else w) + left s) fun r k => Inv r.2 ∧ left r.2 ≤ k)
    {p : Prog Q R α} {h m s} (hh : Law.Calls o p h) (hm : Law.Calls (!o ·) p m) (i : Inv s) : Law.Calls c (p.serve H s) (v * h + w * m + left s) := by
  induction p generalizing h m s with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (hh b hb) (hm b hb) i
  | ask x k ih =>
    have a := hh.1; have a' := hh.2; have b := hm.1; have b' := hm.2; have st := step x s i
    refine Law.calls_bind.2 ?_
    cases e : o x <;> simp only [e, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, if_true, Bool.false_eq_true,
      if_false] at a a' b b' st
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' b
      exact Hop.Pass.spends_up st (by rw [Nat.mul_add]; omega) fun r j j' u l =>
        Law.calls_mono (ih r.1 (a' _) (b' _) u.1) (by simp only [Nat.mul_add, Nat.add_sub_cancel] at l ⊢; omega)
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' a
      exact Hop.Pass.spends_up st (by rw [Nat.mul_add]; omega) fun r j j' u l =>
        Law.calls_mono (ih r.1 (a' _) (b' _) u.1) (by simp only [Nat.mul_add, Nat.add_sub_cancel] at l ⊢; omega)
theorem plain_seq {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (u : Law.Plain o p a) (v : ∀ y, Law.Plain o (f y) b) :
    Law.Plain o (p >>= f) (a + b) := u.bind v
theorem plain_each {n k : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Plain o (f i) k) : Law.Plain o (each n f) (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (plain_seq (h 0) fun _ => plain_seq (b := 0) (ih fun i => h i.succ) fun _ => by trivial).mono (by ring_nf; omega)
end General

/-! ## Marks and plans -/
theorem rare : Extract.Rare (mark (Γ := Γ)) (1 / 2 ^ 384) := by
  refine ⟨by positivity, fun c τ => ?_⟩
  let key : Tag Γ → Seed := fun | .leaf _ _ d | .entries _ _ d | .node d | .block _ d => d | .tree d => narrow d
  have e (y) : key (mark c y) = narrow y := by rcases c with _ | _ | _ | _ | _ <;> rfl
  have : Common.mean (Common.unif Dig) (fun y => ind (mark c y = τ)) ≤ ENNReal.ofReal (1 / 2 ^ 384) := by
    refine (mean_ind_mono _ fun y _ (h : mark c y = τ) => (show narrow y ∈ ({key τ} : Finset Seed) by simp [← h, e])).trans ?_
    refine (Game.Argument.mean_narrow fun u => ind (u ∈ ({key τ} : Finset Seed))).le.trans ((Game.Argument.mean_seed _).trans (le_of_eq ?_))
    rw [card_singleton, Nat.cast_one, one_mul, one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [Textbook.pr_eq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
theorem plain_ask {t : Tag Γ} {f : Option (Cell Γ) → Plan (Cell Γ) (Tag Γ) α} {k} (h : ∀ r, Law.Plain (fun _ => true) (f r) k) :
    Law.Plain (fun _ => true) (call (R := fun _ => Option (Cell Γ)) t >>= f) (k + 1) := ⟨rfl, k.succ_pos, h⟩
theorem plain_descend (d p x) : Law.Plain (fun _ => true) (descend (Γ := Γ) d p x) d := by
  induction d generalizing p x with
  | zero => trivial
  | succ d ih =>
    refine plain_ask fun r => ?_
    split
    · split_ifs <;> exact ih ..
    · trivial
theorem plain_unfold {δ : Type} (tag : δ → Tag Γ) (kids d x) : Law.Plain (fun _ => true) (unfold tag kids d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    refine (plain_ask (k := 2 ^ d - 1 + (2 ^ d - 1 + 0)) fun r => ?_).mono (by have := Nat.two_pow_pos d; omega)
    split
    · exact (ih _).bind fun _ => (ih _).bind fun _ => trivial
    · trivial
attribute [local irreducible] each unfold descend in
theorem plain_measure (r : Root Γ) {B : ℕ} (low : depth Γ B ≤ 17) (b) : Law.Plain (fun _ => true) (measure r B b) (16401 + Γ.ρ.K * 18) := by
  unfold measure
  refine plain_seq (a := 17 + (2 ^ 13 - 1 + (8192 * 1 + 0) + 1)) (plain_seq ((plain_descend ..).mono low) fun _ => ?_) fun _ =>
    plain_seq (b := 0) (plain_each fun k => plain_seq (a := 17) (b := 1) ((plain_descend ..).mono low) fun _ => ?_) fun _ => ?_
  rotate_right
  · trivial
  · split
    · refine plain_ask fun _ => ?_
      split
      · refine plain_seq (plain_unfold ..) fun ds => plain_seq (a := 8192 * 1) (b := 0) (plain_each fun p => ?_) fun _ => ?_
        swap; · trivial
        cases ds p
        exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
      · trivial
    · trivial
  · split
    · split_ifs
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
    · trivial

/-! ## Calls over a table -/
variable (a : (z : Apart Γ) → Apart.Ans z)
/-- Over the table `a`, the code makes at most `n` calls that `c` marks. -/
def Makes (c : Call (Cell Γ) (Tag Γ) Empty → Bool) (p : Deep Γ α) (n : ℕ) : Prop := Law.Calls c (p.via (tabled a)) n
abbrev isHash {Q : Type} (x : Call (Cell Γ) (Tag Γ) Q) : Bool := x matches .hash _
abbrev isExtract {Q : Type} (x : Call (Cell Γ) (Tag Γ) Q) : Bool := x matches .extract _
variable {a} {c : Call (Cell Γ) (Tag Γ) Empty → Bool} {n k : ℕ}
namespace Makes
theorem mono {p : Deep Γ α} (h : Makes a c p n) (l : n ≤ k) : Makes a c p k := Law.calls_mono h l
theorem pure (x : α) : Makes a c (Pure.pure x : Deep Γ α) n := trivial
theorem bind {p : Deep Γ α} {f : α → Deep Γ β} (h : Makes a c p n) (h' : ∀ x, Makes a c (f x) k) : Makes a c (p >>= f) (n + k) := by
  unfold Makes; rw [via_bind]; exact Hop.calls_add h h'
theorem map {p : Deep Γ α} {f : α → β} (h : Makes a c p n) : Makes a c (f <$> p) n := by
  unfold Makes; rw [via_map]; exact Law.calls_map.2 h
theorem draw {l : PMF α} {f : α → Deep Γ β} (h : ∀ x, Makes a c (f x) n) : Makes a c (sample l >>= f) n := fun x _ => h x
theorem each {j} {f : Fin j → Deep Γ α} (h : ∀ i, Makes a c (f i) n) : Makes a c (Common.each j f) (j * n) := by
  unfold Makes; rw [via_each]; exact Hop.calls_each h
end Makes
theorem makes_read (g : Bench Γ) (z) (h : ∀ x, (c (.hash x)).toNat ≤ n) : Makes a c (g.read z) n :=
  Extract.calls_slot (slot_tabled a (Board.slot_read g z)) h fun _ u => Law.calls_mono (u.calls_any _) (Nat.zero_le _)
theorem extracts_reads (g : Bench Γ) (p : Code₃ Γ α) : Makes a isExtract (g.reads p) 0 := by
  unfold Makes Bench.reads; rw [via_via]
  exact Hop.calls_via (k := 0) (calls_none p) fun z => makes_read g z fun _ => le_rfl
theorem hashes_reads (law : ∀ z, a z ∈ (Apart.law z).support) (g : Bench Γ) {p : Code₃ Γ α} (h : Costs Few p n) : Makes a isHash (g.reads p) n := by
  have fin (z : Apart Γ) (w : Fin 4096 × Finset (Fin 8192)) (u : w ∈ (given (Common.unif _) fun x : Fin 4096 × Finset (Fin 8192) => #x.2 = 27).support) :
      #w.2 ≤ 27 := by
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp)
    exact (given_passes (test := fun x : Fin 4096 × Finset (Fin 8192) => #x.2 = 27)
      (event_ne_zero_iff.2 ⟨(0, S), hS, PMF.mem_support_uniformOfFintype _⟩) u).le
  have few (z : Ora₃ Γ) : Leaves (Few z) ((g.read z).via (tabled a)) := by
    cases z with
    | finish t q v j =>
      unfold Bench.read; dsimp only
      cases Option.filter _ _
      exacts [fin (.inl (.finish t q v j)) _ (law (.inl (.finish t q v j))), fin (.inr (t.1, 0)) _ (law (.inr _))]
    | _ => exact Hop.leaves_true _
  induction p generalizing n with
  | ret => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask z f ih =>
    unfold Makes
    rw [show g.reads (.ask z f) = g.read z >>= fun r => g.reads (f r) from rfl, via_bind]
    exact Law.calls_bind.2 (Hop.Pass.spends_up (Hop.spends_of (makes_read g z (n := 1) fun _ => le_rfl) (few z)) h.1
      fun r j j' u l => (ih r (h.2 r u)).mono (by omega))
/-- A read of a digest by a program with writes. -/
def Digest (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) : Bool := y.elim (fun z => decide ¬ IsChallenge z) fun _ => false
theorem makes_pen {o : Ora₃ Γ ⊕ (Σ z : Ora₃ Γ, z.Ans) → Bool} (h : ∀ (g : Bench Γ) z, ¬ o (.inl z) → Makes a c (g.read z) 0) (t) {p : Pen Γ α}
    (u : Law.Calls o p 0) (g : Bench Γ) : Makes a c (g.pen t p) 0 := by
  unfold Makes Bench.pen; rw [via_serve]
  refine calls_none_serve ?_ u g
  rintro (z | ⟨z, d⟩) g e <;> cases z <;> first | trivial | exact (h _ _ e).map
theorem hashes_challenge (g : Bench Γ) (z) (e : ¬ Digest (.inl z)) : Makes a isHash (g.read z) 0 := by
  cases z with
  | finish t q v j => unfold Bench.read; dsimp only; cases Option.filter _ _ <;> trivial
  | degree | mix | points => trivial
  | _ => simp [Digest, IsChallenge] at e
theorem digest_work (t : Start Γ) (q v tries j) : (reading (work t q v tries j)).Calls Digest 0 := by
  induction tries generalizing j with
  | zero => trivial
  | succ tries ih =>
    refine ⟨by simp [Digest, IsChallenge], fun w => ?_⟩
    show (reading (if w.1 = 0 then pure (j, w.2) else work t q v tries (j + 1))).Calls Digest _
    split_ifs
    exacts [trivial, (ih _).mono (Nat.zero_le _)]
attribute [local irreducible] each work HashTree.path leafValues in
theorem digest_prove (m : Faked) (id : B32) (i : Party Γ.ρ) (s) : (m.prove id i s).Calls Digest 0 := by
  have one {z : Ora₃ Γ} (h : IsChallenge z) : (reading (ora₃ z)).Calls Digest 0 := ⟨by simp [Digest, h], fun _ => trivial⟩
  have put (z : Ora₃ Γ) (v) : (writing z v).Calls Digest 0 := .call_zero rfl 0
  unfold Faked.prove
  dsimp only
  cases m.block (s.1 / Γ.ρ.K)
  · trivial
  refine .sample_bind fun _ => (put ..).bind (b := 0) fun _ => .sample_bind fun _ => (one (by trivial)).bind (b := 0) fun _ =>
    .sample_bind fun _ => (one (by trivial)).bind (b := 0) fun _ => .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ =>
    (digest_work ..).bind (b := 0) fun _ => (one (by trivial)).bind (b := 0) fun _ =>
    Prog.Calls.bind_le (b := 0) (.each (a := 0) fun _ => .ite (.sample_bind fun _ => ?_) (.pure _ _)) (fun _ => .pure _ _) (by simp)
  exact (put ..).bind (b := 0) fun _ => .pure _ _
attribute [local irreducible] HashTree.grow in
theorem costs_plant (d x p top) : Costs Few (plant (Γ := Γ) d x p top) (2 ^ d - 1) := by
  induction d generalizing x p top with
  | zero => trivial
  | succ d ih =>
    refine .draw fun u => .mono (b := 2 ^ (d + 1) - 1) (a := 2 ^ d - 1 + (2 ^ d - 1 + 0)) ?_ (by omega)
    dsimp only
    split_ifs <;> exact (ih ..).bind fun _ => (Costs.grow costs_tree ..).bind fun _ => trivial
attribute [local irreducible] each plant front Makes Opening.check Faked.prove
theorem makes_made {j l} (g : Bench Γ) (r : Root Γ) (B) (h : ∀ b x t, Makes a c (g.reads (front b x t)) j)
    (h' : ∀ x p top, Makes a c (g.reads (plant (depth Γ B) x p top)) l) : Makes a c (g.made r B) (B * j + l) := by
  unfold Bench.made
  refine Makes.bind (Makes.each fun _ => .draw fun _ => .draw fun _ => .map (h ..)) fun _ => .draw fun _ => ?_
  exact Makes.bind (k := 0) (h' ..) fun ⟨_, _⟩ => .pure _
theorem extracts_run (z : Noted Γ) (x s) : Makes a isExtract (runFake true true z x s) 0 := by
  cases x with
  | commit id i B e =>
    exact Makes.map (.draw fun _ => .map ((makes_made _ _ B (fun _ _ _ => extracts_reads _ _) fun _ _ _ => extracts_reads _ _).mono (by simp)))
  | accept => exact .pure _
  | prove id i y r =>
    simp only [runFake]
    cases s.1.faked (id, i)
    · exact .pure _
    · dsimp only [Option.elim]; split_ifs
      exacts [(makes_pen (fun g z _ => makes_read g z fun _ => le_rfl) _ (calls_none _) _).map, .pure _]
  | verify => exact (extracts_reads _ _).map
theorem depth_le (K : 8 ≤ Γ.ρ.K) {B} (lt : B * Γ.ρ.K < 2 ^ 16) : depth Γ B ≤ 17 := by
  have := Nat.mul_le_mul_left B K
  exact Nat.clog_le_of_le_pow (by omega)
theorem hashes_run (law : ∀ z, a z ∈ (Apart.law z).support) (K : 8 ≤ Γ.ρ.K) {C cap} {z : Noted Γ} (small : Sized z) {x} (may : z.Allows C cap x) (s) :
    Sized (z.after x) ∧ ∃ n, Makes a isHash (runFake true true z x s) (512 + 4096 * n) ∧ n + (cap - (z.after x).count) ≤ cap - z.count := by
  cases x with
  | commit id i B e =>
    refine ⟨small.update may.2.2.2.1, B * Γ.ρ.K, Makes.map (.draw fun _ => .map ((makes_made _ _ B (fun _ _ _ => hashes_reads law _ (costs_front _ _ _))
      fun _ _ _ => hashes_reads law _ (costs_plant _ _ _ _)).mono ?_)), by have := may.2.2.2.2.1; simp only [Noted.after]; omega⟩
    have := Nat.mul_le_mul_left B K
    have := may.2.2.1
    have : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have : 2 ^ depth Γ B ≤ 2 ^ (depth Γ B - 1 + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  | accept r B => exact ⟨small.update may.1, 0, .pure _, (Nat.zero_add _).le⟩
  | prove id i y r =>
    refine ⟨small, 0, ?_, (Nat.zero_add _).le⟩
    simp only [runFake]
    cases s.1.faked (id, i)
    · exact .pure _
    · dsimp only [Option.elim]; split_ifs
      exacts [(makes_pen hashes_challenge _ (digest_prove _ _ _ _).law _).map.mono (Nat.zero_le _), .pure _]
  | verify r y o =>
    refine ⟨small, 0, Makes.map ((hashes_reads law _ (costs_check _ _ _ _)).mono ?_), (Nat.zero_add _).le⟩
    have : depth Γ ((z.size r.1).getD 0) ≤ 17 := depth_le K (by
      cases e : z.size r.1
      · simp
      · exact small _ _ e)
    omega
end Glaze.Game.Quantum.Argument.Measure
