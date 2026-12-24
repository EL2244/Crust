import RobustTools.Proof.BatchAcrossIdeal
/-! Bounds on the growth of a quantity along a program, and the calls of the middle world of the wider engine. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
open SeedEngine.Proof.Game.ToIdeal SeedEngine.Proof.Game.Count

section Triples
variable {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (J : ℕ → σ → Prop)
/-- The program moves the family of invariants up by at most the number, and its result meets the test. -/
def Tri (p : Prog Q R α) (n : ℕ) (post : α → Prop) : Prop :=
  ∀ k s, J k s → ∀ r ∈ (lawWith h p s).support, J (k + n) r.2 ∧ post r.1
variable {h J}
namespace Tri
theorem pure {a : α} {post : α → Prop} (e : post a) : Tri h J (Pure.pure a) 0 post := fun k s hs r hr => by
  rw [mem_lawWith_pure.1 hr]; exact ⟨hs, e⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} {P : α → Prop} {P' : β → Prop} (hp : Tri h J p a P)
    (hf : ∀ x, P x → Tri h J (f x) b P') : Tri h J (p >>= f) (a + b) P' := fun k s hs r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have := hp k s hs x hx
  rw [← Nat.add_assoc]
  exact hf x.1 this.2 _ _ this.1 r hr
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} {P : α → Prop} {P' : β → Prop} (hp : Tri h J p a P) (hf : ∀ x, P x → P' (f x)) :
    Tri h J (f <$> p) a P' := hp.bind (b := 0) fun x hx => pure (hf x hx)
theorem first {p : Prog Q R α} {f : α → Prog Q R β} {b : ℕ} {P : α → Prop} {P' : β → Prop} (hp : Tri h J p 0 P)
    (hf : ∀ x, P x → Tri h J (f x) b P') : Tri h J (p >>= f) b P' := Nat.zero_add b ▸ hp.bind hf
theorem last {p : Prog Q R α} {f : α → Prog Q R β} {a : ℕ} {P : α → Prop} {P' : β → Prop} (hp : Tri h J p a P)
    (hf : ∀ x, P x → Tri h J (f x) 0 P') : Tri h J (p >>= f) a P' := hp.bind (b := 0) hf
theorem weaken {p : Prog Q R α} {a : ℕ} {P P' : α → Prop} (hp : Tri h J p a P) (e : ∀ x, P x → P' x) : Tri h J p a P' :=
  fun k s hs r hr => (hp k s hs r hr).imp_right (e _)
theorem ite {c : Prop} [Decidable c] {p q : Prog Q R α} {a : ℕ} {P : α → Prop} (hp : c → Tri h J p a P) (hq : ¬ c → Tri h J q a P) :
    Tri h J (if c then p else q) a P := by split; exacts [hp ‹_›, hq ‹_›]
theorem sample (l : PMF α) : Tri h J (Common.sample l) 0 fun _ => True := fun k s hs r hr => by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨hs, trivial⟩
theorem mono (up : ∀ k k' s, k ≤ k' → J k s → J k' s) {p : Prog Q R α} {a b : ℕ} {P : α → Prop} (hp : Tri h J p a P) (e : a ≤ b) :
    Tri h J p b P := fun k s hs r hr => (hp k s hs r hr).imp_left (up _ _ _ (by omega))
theorem via (up : ∀ k k' s, k ≤ k' → J k s → J k' s) {Z : Type} {V : Z → Type} {g : (z : Z) → Prog Q R (V z)} {b : ℕ}
    (hg : ∀ z, Tri h J (g z) b fun _ => True) {p : Prog Z V α} {m : ℕ} (hp : p.Calls (fun _ => true) m) {P : α → Prop}
    (hl : Common.Leaves P p) : Tri h J (p.via g) (m * b) P := by
  induction p generalizing m with
  | ret a => exact (pure hl).mono up (Nat.zero_le _)
  | draw l f ih => exact (sample l).first fun x _ => ih x (hp x) (hl x)
  | ask z f ih =>
    have one : 1 ≤ m := hp.1
    refine ((hg z).bind fun x _ => ih x (hp.2 x) (hl x)).mono up (le_of_eq ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le one
    simp [Nat.add_mul]
theorem free {Z : Type} {V : Z → Type} {g : (z : Z) → Prog Q R (V z)} (hg : ∀ z, Tri h J (g z) 0 fun _ => True) (p : Prog Z V α) :
    Tri h J (p.via g) 0 fun _ => True := by
  induction p with
  | ret a => exact pure trivial
  | draw l f ih => exact (sample l).first fun x _ => ih x
  | ask z f ih => exact (hg z).first fun x _ => ih x
end Tri

/-- A quantity that grows by a weight for each class of calls. -/
theorem grows_sum {ι : Type} (I : Finset ι) (c : ι → Q → Bool) (w : ι → ℕ) (up : ∀ k k' s, k ≤ k' → J k s → J k' s)
    (hh : ∀ x k s, J k s → ∀ r ∈ (h x s).support, J (k + ∑ i ∈ I, w i * (c i x).toNat) r.2) {p : Prog Q R α} {m : ι → ℕ}
    (hp : ∀ i ∈ I, p.Calls (c i) (m i)) {k : ℕ} {s : σ} (hs : J k s) : ∀ r ∈ (lawWith h p s).support, J (k + ∑ i ∈ I, w i * m i) r.2 := by
  induction p generalizing m k s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact up _ _ _ (Nat.le_add_right _ _) hs
  | draw l f ih =>
    intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (fun i hi => hp i hi b) hs r hb
  | ask x f ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine up _ _ _ (le_of_eq ?_) (ih y.1 (fun i hi => (hp i hi).2 _) (hh x k s hs y hy) r hb)
    rw [Nat.add_assoc, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [← Nat.mul_add, Nat.add_sub_cancel' (hp i hi).1])
end Triples

variable {y₀ : G.Entry} {X : G.Profile} {M : G.Program → G.Matching} {b : Bool} {u : G.User → Bool}

variable (G) in
/-- The calls of the hash in one step of a party. -/
abbrev stepCalls : ℕ := 2 + (Fintype.card G.H + 1) * parts G.deep

theorem calls_takes₀ (hX : X.Ok M) {s : G.Sim} (hs : Parsed X s) {i : G.H} {n : ℕ} {c : G.Copy} (hc : s.runs i n = .live c) (e : G.Str) :
    (takes₀ X M s i n c e).Calls (marks b u) (stepCalls G * b.toNat) := by
  have hP := layers_le hX (hs _ _ _ (.inr hc))
  unfold takes₀
  dsimp only
  split
  · split
    · refine (calls_advance calls_hash hP _ _ _ _).bind_le (b := parts G.deep * b.toNat) (fun o => ?_) (le_of_eq (by ring))
      cases o with
      | none => trivial
      | some v =>
        dsimp only
        split
        · exact calls_then (calls_then (calls_follows₀ ..) fun _ => calls_spoils₀ ..) fun _ =>
            calls_sends₀ (L := { c with view := v }) _ _ _ _ hP _
        · exact calls_then trivial fun _ => calls_sends₀ (L := { c with view := v }) _ _ _ _ hP _
    · trivial
  · trivial

/-- The marked calls for one call of the wider engine. -/
def costP (y₀ : G.Entry) (b : Bool) (u : G.User → Bool) : Plus G → ℕ
  | .hash _ => b.toNat
  | .draw i => (u (.draw i)).toNat
  | .start i x p => (u (.start i x p)).toNat
  | .result i n => (u (.result i n)).toNat
  | .enter i n => (u (.give i n fun _ => y₀)).toNat + parts G.deep * b.toNat
  | .hear i n _ => (u (.give i n fun _ => y₀)).toNat + stepCalls G * b.toNat
  | _ => 0

theorem calls_plusMid (hX : X.Ok M) (c : Plus G) {s : G.Sim × Aux G} (hs : Parsed X s.1) :
    (plusMid y₀ X M c s).Calls (marks b u) (costP y₀ b u c) := by
  obtain ⟨s, a⟩ := s
  cases c with
  | hash z => exact ⟨by simp [marks, hashes, costP], fun _ => trivial⟩
  | fix k => exact (calls_front₀ hX (.fix k) hs).map
  | draw i => exact ⟨le_rfl, fun _ => trivial⟩
  | result i n => exact ⟨le_rfl, fun _ => trivial⟩
  | start i x priv =>
    simp only [plusMid, plusFront, via_bind, via_call]
    refine calls_last (Prog.Calls.call _) fun o => ?_
    split
    · rw [via_map]; exact (calls_acts (calls_started ..)).map
    · trivial
  | enter i n =>
    simp only [plusMid]
    split
    · split
      · exact Prog.Calls.map ((Prog.Calls.call _).bind fun _ => calls_join hX hs i n _)
      · trivial
    · trivial
  | hear i n e =>
    simp only [plusMid]
    split
    · next c hc =>
      split
      · exact (Prog.Calls.call _).bind fun _ => (calls_takes₀ hX hs hc e).map
      · trivial
    · trivial
  | finish i n =>
    simp only [plusMid, plusFront]
    split
    · split
      · rw [via_map]; exact (calls_acts (calls_verdict ..)).map
      · trivial
    · trivial
  | spoil P rid =>
    simp only [plusMid]
    split
    · split
      · exact (calls_spoils₀ ..).map
      · trivial
    · trivial
  | _ => trivial

end RobustTools.Proof.Batch
