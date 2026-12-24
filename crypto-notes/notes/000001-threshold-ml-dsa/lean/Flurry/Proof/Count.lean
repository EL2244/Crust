import Flurry.Proof.CountSim
import Common.OracleGames.Proof.CountLaw
import Common.Basic
import Common.Oracle
import Common.MLDSA
import Common.Prog
import Common.Dist
import Common.Hardness
import Common.Laws
/-! # Hosts: the simulator is pointwise, and each reduction calls H a bounded number of times -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {Q Q' Z Z' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
namespace Count
section
variable {o : Q → Bool} {c : Code G σ R} {a k r : ℕ} (h : Parts o c a k r)
include h
theorem Parts.H (x : GIn G) : ACalls o (c.callG x) 0 := fun s => Law.calls_map.2 (h.h x s)
theorem Parts.fips (y : Bytes) (s : σ) : Law.Calls o (c.callH y s) a := Law.calls_map.2 (h.f y s)
theorem Parts.pads (S st sd d) : ACalls o (c.pads S st sd d) 0 :=
  each0 fun _ => .ite _ (bind0 (h.H _) fun _ => bind0 (.test _) fun _ => .pure _) (.pure _)
theorem Parts.turns (y : Key G) : ACalls o (c.turns y) 0 := (h.H _).map _
theorem Parts.spins (ct : Request G) : ACalls o (c.spins ct) 0 := (h.H _).map _
theorem Parts.muOf (pk msg : Bytes) (s : σ) : Law.Calls o (muOf c.callH pk msg s) (a + a) :=
  calls_add (h.fips _ s) fun _ => calls_add (b := 0) (h.fips _ _) fun _ => trivial
theorem Parts.recompute (pk : PK) (msg sig) (s : σ) : Law.Calls o (recompute c.callH pk msg sig s) (3 * a) :=
  Law.calls_mono (calls_add (h.muOf pk.encode msg s) fun _ => calls_add (b := 0) (h.fips _ _) fun _ => trivial) (by omega)
theorem Parts.reading (A : Mat) (E : Forgery G → Prop → Read → Mem G → σ → α) (rho f s) :
    Law.Calls o (reading c A E rho f s) (7 * a) :=
  Law.calls_mono (calls_add (calls_add (h.recompute _ _ _ s) fun _ => calls_add (b := 0) (h.fips _ _) fun _ => trivial)
    fun _ => calls_add (b := 0) (h.recompute _ _ _ _) fun _ => trivial) (by omega)
/-- A call of a hash costs at most a, and a request at most 2 a + k + r. -/
theorem Parts.step (rho A) (x : Call G) : ACalls o (step c rho A x) (if x.isHash then a else 2 * a + k + r) := by
  cases x with
  | g x => exact fun s => Law.calls_mono (Law.calls_map.2 (h.h x s.2)) (Nat.zero_le _)
  | h y => exact fun s => Law.calls_map.2 (h.f y s.2)
  | name i p => exact .mono (bind0 .mem fun _ => .put _) (Nat.zero_le _)
  | peek => exact .mono .mem (Nat.zero_le _)
  | offer grp i =>
    exact .mono (bind0 .mem fun _ => bind0 (.test _) fun _ => bind0 (h.offer _ _ _).sec fun _ => bind0 (.put _) fun _ =>
      .pure _) (Nat.zero_le _)
  | «open» n e sum =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => bind0 (h.H _).sec fun _ =>
      bindLast (h.open _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _) (show k ≤ 2 * a + k + r by omega)
  | finish κ sp sum =>
    refine .mono (bind0 .mem fun _ => bind0 (.need _) fun y => ?_) (Nat.zero_le _)
    cases y.done
    · exact bind0 (h.pads _ _ _ _).sec fun _ => bind0 (h.turns _).sec fun _ => bind0 (h.keep _ _ _ _ _ _).sec fun _ =>
        bind0 (.put _) fun _ => .pure _
    · exact .pure _
  | agree κ j =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => bind0 (h.give _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _) (Nat.zero_le _)
  | vouch κ =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => .put _)
      (Nat.zero_le _)
  | check κ tag =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ =>
      bind0 (each0 fun _ => .ite _ (h.take _ _ _ _ _) (.pure _)).sec fun _ => bind0 (.test _) fun _ => .put _) (Nat.zero_le _)
  | commit κ =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (h.commit _ _).sec fun _ => bind0 (.put _) fun _ =>
      .pure _) (Nat.zero_le _)
  | reveal κ τ salt S L sum msg =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (.test _) fun _ => (ACalls.lift (h.muOf _ _)).sec.bind fun _ => bindLast (h.reveal _ _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _) (show a + a + r ≤ 2 * a + k + r by omega)
  | answer τ sd =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (.put _) fun _ => bind0 (h.pads _ _ _ _).sec fun _ => bind0 (h.spins _).sec fun _ =>
      (ACalls.lift (h.fips _)).sec.bind fun _ => bindLast (ACalls.lift (h.fips _)).sec fun _ => bind0 (h.H _).sec fun _ =>
      bind0 (h.answer _ _ _ _ _ _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _) (show a + a ≤ 2 * a + k + r by omega)
  | enter grp i e ds sum v =>
    exact .mono (bind0 .mem fun _ => bind0 (.test _) fun _ => bind0 (h.turns _).sec fun _ =>
      bind0 (h.enter _ _ _ _ _ _ _).sec fun _ => bind0 (.put _) fun _ => .pure _) (Nat.zero_le _)
  | give κ j nu γ =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.test _) fun _ => bind0 (h.give _ _ _ _).sec fun _ =>
      bind0 (.put _) fun _ => .pure _) (Nat.zero_le _)
  | take κ J γ tag =>
    exact .mono (bind0 .mem fun _ => bind0 (.need _) fun _ => bind0 (.need _) fun _ =>
      bind0 (each0 fun _ => .ite _ (h.take _ _ _ _ _) (.pure _)).sec fun _ => bind0 (.put _) fun _ => .pure _)
      (Nat.zero_le _)
end
/-- A host that spends a on a marked call and b on any other. -/
theorem serve_calls {m : Q → Bool} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {a b : ℕ}
    (hh : ∀ x s, Law.Calls o (h x s) (if m x then a else b)) {p : Prog Q R α} {q n : ℕ} (hq : p.Calls m q)
    (hn : p.Calls (!m ·) n) (s : σ) : Law.Calls o (p.serve h s) (a * q + b * n) := by
  induction p generalizing q n s with
  | ret _ => trivial
  | draw _ k ih => exact fun y _ => ih y (hq y) (hn y) s
  | ask x k ih =>
    refine Law.calls_mono (calls_add (hh x s) fun r => ih r.1 (hq.2 r.1) (hn.2 r.1) r.2) ?_
    have h1 := hq.1; have h2 := hn.1
    cases hx : m x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 h2 ⊢
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
      simp [Nat.mul_add]; omega
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp [Nat.mul_add]; omega
theorem aside_calls {o : Z → Bool} (ν : (z : Z') → PMF (V' z)) {p : Prog (Z ⊕ Z') (Two V V') α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside ν p) n := by
  refine Law.calls_map.2 ?_
  generalize (fun _ => none : (z : Z') → Option (V' z)) = T
  induction p generalizing n T with
  | ret _ => trivial
  | draw _ k ih => exact fun y hy => ih y (h y hy) T
  | ask x k ih =>
    cases x with
    | inl z => exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    | inr z =>
      refine Law.calls_mono (calls_add (a := 0) ?_ fun r => ih r.1 (h.2 r.1) r.2) (by simp)
      simp only [keeps]
      split
      · trivial
      · exact fun _ _ => trivial
theorem simulate_calls {o : Z → Bool} {A : Mat} {core : Core G V} (h : Parts (below o G) (sim A core) 1 0 1)
    {𝒜 : Player G (Forgery G)} {q qS qD v : ℕ} (hq : ∀ rho A, (𝒜 rho A).Calls Call.isHash q) (hs : Sends 𝒜 qS qD v)
    (E : Forgery G → Prop → Read → Mem G → Kept G → α) : Law.Calls o (simulate A core 𝒜 E) (q + 3 * qS + 7) :=
  aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
    (serve_calls (fun x s => h.guard.step rho A x s) (hq rho A) (hs rho A).1 _) fun _ =>
    calls_add (b := 0) (h.reading A E rho _ _) fun _ => trivial) (by omega))
theorem putOff_calls {o : Q → Bool} (i : Slot G) (K) (n) : Law.Calls o (putOff (R := R) i K) n := fun _ _ => trivial
theorem call_once {o : Q → Bool} (x : Q) : Law.Calls (R := R) o (call x) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem solo_parts (A : Mat) (make : Maker) : Parts (below (fun _ => true) G) (sim A (solo make)) 1 0 1 :=
  sim_parts (l := 0) _ A (solo make) (fun _ => call_once _) (fun _ _ _ _ _ _ => trivial) (fun _ _ => putOff_calls _ _ _)
    (fun _ _ _ _ _ _ => trivial) le_rfl
theorem pooled_parts (A : Mat) : Parts (below Sum.isLeft G) (sim A (pooled A)) 1 0 1 :=
  sim_parts (l := 0) _ A (pooled A) (fun _ => call_once _) (fun _ _ _ _ => trivial)
    (fun _ _ => Law.calls_map.2 (call_once _)) (fun _ _ _ _ => And.intro le_rfl fun _ => trivial) le_rfl
theorem leaking_parts (A : Mat) (τ t) : Parts (below Sum.isLeft G) (sim A (leaking A τ t)) 1 0 1 :=
  sim_parts (l := 0) _ A (leaking A τ t) (fun _ => call_once _)
    (fun _ K => by dsimp only [leaking]; split_ifs; exacts [trivial, fun _ _ _ _ => trivial])
    (fun _ _ => putOff_calls _ _ _)
    (fun _ _ _ _ => by dsimp only [leaking]; split_ifs; exacts [And.intro le_rfl fun _ => trivial, fun _ _ => trivial]) le_rfl
theorem readH_plain (x : GIn G) (K : Kept G) : Law.Plain (fun _ => true) (readG (V := V) x K) 2 := by
  cases x with
  | commit st sd =>
    show Law.Plain _ ((K.cells (st, sd)).elim _ _) 2
    cases K.cells (st, sd)
    · exact ⟨rfl, by decide, fun _ => ⟨rfl, by decide, fun _ => trivial⟩⟩
    · trivial
  | _ => exact ⟨rfl, by decide, fun _ => trivial⟩
theorem plain_map {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Plain o p n) (f : α → β) : Law.Plain o (f <$> p) n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw _ _ _ => exact h
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem beside_calls {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) {p : Beside R α} {n : ℕ} (c : Law.Calls Sum.isLeft p n) (s : σ) :
    Law.Calls (fun _ => true) (beside h p s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (c b hb) s
  | ask x k ih =>
    rcases x with y | x
    · exact ⟨c.1, fun r => ih r (c.2 r) s⟩
    · exact fun r _ => ih r.1 (c.2 r.1) r.2
theorem hosts : Hosts := by
  refine fun G => ⟨fun Z V A rho core hf x s hx => ?_, fun 𝒜 q qS qD v hq hs E τ a t => ⟨?_, ?_, ?_⟩⟩
  · cases x with
    | g x => exact ⟨some <$> readG x s.2, plain_map (readH_plain x s.2) _, (Functor.map_map some (·, s) (readG x s.2)).symm⟩
    | h y =>
      refine ⟨some <$> readH core.h y s.2, plain_map ?_ _, (Functor.map_map some (·, s) (readH core.h y s.2)).symm⟩
      unfold readH
      cases s.2.set y
      · exact (hf y).mono one_le_two
      · trivial
    | _ => cases hx
  · exact fun _ _ => beside_calls _ (simulate_calls (pooled_parts a.2) hq hs _) _
  · exact fun _ _ _ _ => beside_calls _ (simulate_calls (leaking_parts a.2 τ _) hq hs _) _
  · exact simulate_calls (solo_parts a.2 _) hq hs _
end Count
end Flurry
