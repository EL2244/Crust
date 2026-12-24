import Flurry.Proof.BaseStep
import Common.Prog
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.OracleGames.Proof.CountLaw
import Common.Laws
/-! # Properties that pass from the parts of a code to its steps: counts, frames and the growth of records -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- A bound for each part of a code. -/
structure Costs where (h f offer «open» keep enter commit reveal answer give take : ℕ)
/-- The bound for a step. -/
def Costs.step (b : Costs) : Call G → ℕ
  | .g _ => b.h | .h _ => b.f | .offer .. => b.offer | .open .. => b.h + b.open | .finish .. => G.N * b.h + b.h + b.keep
  | .commit _ => b.commit | .reveal .. => 2 * b.f + b.reveal | .answer .. => G.N * b.h + 2 * b.h + 2 * b.f + b.answer
  | .enter .. => b.h + b.enter | .give .. => b.give | .take .. => G.N * b.take
  | .agree .. => b.give | .check .. => G.N * b.take | _ => 0
/-- A property of acts with a count, which binds add. -/
structure Graded (P : ℕ → (α : Type) → Act σ R α → Prop) : Prop where
  need : ∀ α (o : Option α), P 0 α (need o)
  bind : ∀ α β (p : Act σ R α) (f : α → Act σ R β) a b, P a α p → (∀ x, P b β (f x)) → P (a + b) β (p >>= f)
  mono : ∀ α (p : Act σ R α) a b, P a α p → a ≤ b → P b α p
/-- Each part of the code has the property with its bound. The first two lines are the calls with and without note. -/
structure Parts (P : ℕ → (α : Type) → Act σ R α → Prop) (c : Code G σ R) (b : Costs) (m : Mem G) : Prop where
  h : ∀ x, P b.h _ (c.callG x) ∧ P b.h _ (act fun s => (·, s) <$> c.g x s)
  f : ∀ y, P b.f _ (liftM (c.callH y)) ∧ P b.f _ (act fun s => (·, s) <$> c.h y s)
  offer : ∀ grp i, P b.offer _ (c.offer m grp i)
  «open» : ∀ o k, P b.open _ (c.open m o k)
  keep : ∀ κ k r w sum, P b.keep _ (c.keep m κ k r w sum)
  enter : ∀ κ k r w sum v, P b.enter _ (c.enter m κ k r w sum v)
  commit : ∀ k, P b.commit _ (c.commit m k)
  reveal : ∀ τ k a ct, P b.reveal _ (c.reveal m τ k a ct)
  answer : ∀ τ k a ct w e β, P b.answer _ (c.answer m τ k a ct w e β)
  give : ∀ k j x, P b.give _ (c.give m k j x)
  take : ∀ k j x tag, P b.take _ (c.take m k j x tag)
theorem lift_bind (p : StateT σ (Prog Q R) α) (f : α → StateT σ (Prog Q R) β) :
    (liftM (p >>= f) : Act σ R β) = liftM p >>= fun a => liftM (f a) := monadLift_bind ..
theorem lift_muOf (c : Code G σ R) (pk msg : Bytes) : (liftM (muOf c.callH pk msg) : Act σ R Bytes) =
    liftM (c.callH pk) >>= fun o => liftM (c.callH (take 64 o ++ msg)) >>= fun o' => pure (take 64 o') := by
  simp only [muOf, lift_bind]; rfl
theorem inner_h (c : Code G σ R) (rho A m x) : inner c rho A m (.g x) =
    act (fun s => (·, s) <$> c.g x s) >>= fun v => pure (v, m) := by
  funext s; refine Eq.symm ((act_run_bind s _ _).trans ?_); rw [act_act_run, Functor.map_map, bind_map_left]; rfl
theorem inner_f (c : Code G σ R) (rho A m y) : inner c rho A m (.h y) =
    act (fun s => (·, s) <$> c.h y s) >>= fun v => pure (v, m) := by
  funext s; refine Eq.symm ((act_run_bind s _ _).trans ?_); rw [act_act_run, Functor.map_map, bind_map_left]; rfl
section
variable {P : ℕ → (α : Type) → Act σ R α → Prop} (hP : Graded P)
include hP
theorem Graded.pure (a : α) : P 0 α (pure a) := hP.need _ (some a)
theorem Graded.front {p : Act σ R α} {f : α → Act σ R β} {b : ℕ} (h : P 0 α p) (h' : ∀ x, P b β (f x)) : P b β (p >>= f) :=
  hP.mono _ _ _ _ (hP.bind _ _ _ _ _ _ h h') (by omega)
theorem Graded.back {p : Act σ R α} {a : ℕ} (h : P a α p) (e : α → β) : P a β (p >>= fun x => Pure.pure (e x)) :=
  hP.bind _ _ _ _ _ 0 h fun _ => hP.pure _
theorem Graded.map {p : Act σ R α} {a : ℕ} (h : P a α p) (e : α → β) : P a β (e <$> p) := by
  rw [map_eq_pure_bind]; exact hP.back h e
theorem Graded.each {n k : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, P k _ (f i)) : P (n * k) _ (each n f) := by
  induction n with
  | zero => exact hP.mono _ _ _ _ (hP.pure _) (Nat.zero_le _)
  | succ n ih =>
    exact hP.mono _ _ _ _ (hP.bind _ _ _ _ _ _ (h 0) fun _ => hP.back (ih fun i => h i.succ) _) (by rw [Nat.succ_mul]; omega)
omit hP in
theorem Graded.ite (c : Prop) [Decidable c] {p p' : Act σ R α} {a : ℕ} (h : P a α p) (h' : P a α p') :
    P a α (if c then p else p') := by split_ifs <;> assumption
variable {c : Code G σ R} {b : Costs} {m : Mem G} (hc : Parts P c b m)
include hc
theorem Graded.pads (S st sd d) : P (G.N * b.h) _ (c.pads S st sd d) :=
  hP.each fun _ => Graded.ite _ (hP.bind _ _ _ _ _ 0 (hc.h _).1 fun _ => hP.front (hP.need _ _) fun _ => hP.pure _)
    (hP.mono _ _ _ _ (hP.pure _) (Nat.zero_le _))
theorem Graded.inner (rho A) (x : Call G) : P (b.step x) _ (inner c rho A m x) := by
  have n {α} (o : Option α) := hP.need α o
  cases x with
  | g x => rw [inner_h]; exact hP.back (hc.h x).2 _
  | h y => rw [inner_f]; exact hP.back (hc.f y).2 _
  | name i p => exact hP.pure _
  | peek => exact hP.pure _
  | offer grp i => exact hP.front (n _) fun _ => hP.back (hc.offer ..) _
  | «open» o e sum =>
    exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.bind _ _ _ _ _ _ (hc.h _).1 fun _ => hP.back (hc.open ..) _
  | finish κ sp sum =>
    refine hP.front (n _) fun k => ?_
    cases k.done with
    | none => exact hP.mono _ _ _ _ (hP.bind _ _ _ _ _ _ (hP.pads hc ..) fun _ => hP.bind _ _ _ _ _ _
        (hP.map (hc.h _).1 _) fun _ => hP.back (hc.keep ..) _) (by simp [Costs.step]; omega)
    | some d => exact hP.mono _ _ _ _ (hP.pure _) (Nat.zero_le _)
  | agree κ j => exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.back (hc.give ..) _
  | vouch κ => exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.front (n _) fun _ => hP.pure _
  | check κ tag =>
    exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.front (n _) fun _ => hP.bind _ _ _ _ _ 0
      (hP.each fun _ => Graded.ite _ (hc.take ..) (hP.mono _ _ _ _ (hP.pure _) (Nat.zero_le _))) fun _ =>
      hP.front (n _) fun _ => hP.pure _
  | commit κ => exact hP.front (n _) fun _ => hP.back (hc.commit ..) _
  | reveal κ τ salt S L sum msg =>
    refine hP.front (n _) fun _ => hP.front (n _) fun _ => hP.front (n _) fun _ => hP.front (n _) fun _ =>
      hP.bind _ _ _ _ _ _ ?_ fun _ => hP.back (hc.reveal ..) _
    rw [lift_muOf, two_mul]; exact hP.bind _ _ _ _ _ _ (hc.f _).1 fun _ => hP.back (hc.f _).1 _
  | answer τ sd =>
    exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.front (n _) fun _ => hP.mono _ _ _ _
      (hP.bind _ _ _ _ _ _ (hP.pads hc ..) fun _ => hP.bind _ _ _ _ _ _ (hP.map (hc.h _).1 _) fun _ =>
        hP.bind _ _ _ _ _ _ (hc.f _).1 fun _ => hP.bind _ _ _ _ _ _ (hc.f _).1 fun _ =>
        hP.bind _ _ _ _ _ _ (hc.h _).1 fun _ => hP.back (hc.answer ..) _) (by simp [Costs.step]; omega)
  | enter grp i r ds sum v =>
    exact hP.front (n _) fun _ => hP.bind _ _ _ _ _ _ (hP.map (hc.h _).1 _) fun _ => hP.back (hc.enter ..) _
  | give κ j nu γ => exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.back (hc.give ..) _
  | take κ J γ tag =>
    exact hP.front (n _) fun _ => hP.front (n _) fun _ => hP.back
      (hP.each fun _ => Graded.ite _ (hc.take ..) (hP.mono _ _ _ _ (hP.pure _) (Nat.zero_le _))) _
end

/-! ## Counts -/
theorem graded_calls (o : Q → Bool) : Graded (σ := σ) (R := R) fun n _ p => ACalls o p n :=
  ⟨fun _ => .need, fun _ _ _ _ _ _ => .bind, fun _ _ _ _ => .mono⟩
/-- The first two lines of Parts for counts. -/
theorem calls_H {o : Q → Bool} {c : Code G σ R} {n : ℕ} {x} (h : ∀ s, Law.Calls o (c.g x s) n) :
    ACalls o (c.callG x) n ∧ ACalls o (act fun s => (·, s) <$> c.g x s) n :=
  ⟨fun s => Law.calls_map.2 (h s), .act fun s => Law.calls_map.2 (h s)⟩
theorem calls_fips {o : Q → Bool} {c : Code G σ R} {n : ℕ} {y} (h : ∀ s, Law.Calls o (c.h y s) n) :
    ACalls o (liftM (c.callH y) : Act σ R Out) n ∧ ACalls o (act fun s => (·, s) <$> c.h y s) n :=
  ⟨.lift fun s => Law.calls_map.2 (h s), .act fun s => Law.calls_map.2 (h s)⟩
theorem step_calls {o : Q → Bool} {c : Code G σ R} {b : Costs} (rho A) (x : Call G) (s : Mem G × σ)
    (hc : Parts (fun n _ p => ACalls o p n) c b s.1) : Law.Calls o ((step c rho A x).run s) (b.step x) := by
  rw [show s = (s.1, s.2) from rfl, step_run]; exact Law.calls_map.2 ((graded_calls o).inner hc rho A x s.2)
/-- The guards add no call. -/
theorem Parts.guard {P : ℕ → (α : Type) → Act σ R α → Prop} (hP : Graded P) {c : Code G σ R} {b : Costs} {m : Mem G}
    (hc : Parts P c b m) : Parts P (guard c) b m := { hc with
  «open» := fun _ _ => hP.front (hP.need _ _) fun _ => hc.open ..
  enter := fun _ _ _ _ _ _ => hP.front (hP.need _ _) fun _ =>
    hP.bind _ _ _ _ _ 0 (hc.enter ..) fun _ => hP.front (hP.need _ _) fun _ => hP.pure _
  reveal := fun _ _ _ _ => hP.front (hP.need _ _) fun _ => hc.reveal ..
  take := fun _ _ _ _ => hP.back (hc.take ..) _ }
def w1Of (f : Forgery G) (o : Out) : Vec 6 (ZMod 16) := fun i => useHint (f.sig.h i)
  ((f.pk.A.app f.sig.z - scale (sampleInBall o) fun i => ((f.pk.t1 i).val * 2 ^ 13 : Fq)) i)
/-- The last check, call by call. -/
theorem reading_eq (c : Code G σ R) (A) (E : Forgery G → Prop → Read → Mem G → σ → α) (rho f) : reading c A E rho f =
    c.callH f.pk.encode >>= fun o1 => c.callH (take 64 o1 ++ f.msg) >>= fun o2 => c.callH f.sig.ct >>= fun o3 =>
    c.callH (take 64 o2 ++ w1Encode (w1Of f o3)) >>= fun o4 => c.callH f.pk.encode >>= fun o5 =>
    c.callH (take 64 o5 ++ f.msg) >>= fun o6 => c.callH f.sig.ct >>= fun o7 =>
    pure (E f ((size (centred f.sig.z) < 524288 - 196 ∧ f.sig.ct = take 48 o4) ∧ f.r.pk = f.pk.encode ∧
      (f.pk.rho = rho → f.pk.A = A)) (take 64 o6, w1Of f o7, sampleInBall o7)) := by
  simp only [reading, verify, recompute, digest, LawfulMonad.bind_assoc, pure_bind]; rfl
/-- The last check calls f seven times. -/
theorem reading_calls {o : Q → Bool} {c : Code G σ R} {n : ℕ} (h : ∀ y s, Law.Calls o (c.h y s) n) (A)
    (E : Forgery G → Prop → Read → Mem G → σ → α) (rho f s) : Law.Calls o (reading c A E rho f s) (7 * n) := by
  have k (y s) : Law.Calls o (c.callH y s) n := Law.calls_map.2 (h y s)
  exact Law.calls_mono (n := n + (n + (n + (n + (n + (n + (n + 0))))))) (by
    rw [reading_eq]
    exact calls_add (k ..) fun _ => calls_add (k ..) fun _ => calls_add (k ..) fun _ => calls_add (k ..) fun _ =>
      calls_add (k ..) fun _ => calls_add (k ..) fun _ => calls_add (k ..) fun _ => trivial) (by omega)

/-! ## Frames -/
theorem graded_leaves (I : σ → Prop) : Graded (R := R) fun _ _ p => ALeaves I p fun _ => I :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ h h' => h.bind h' fun _ h => h, fun _ _ _ _ h _ => h⟩
theorem graded_reach (g : (z : Z) → V z) (I : σ → Prop) : Graded fun _ _ p => AReach g I p fun _ => I := by
  refine ⟨fun _ o s h r hr => ?_, fun _ _ p f _ _ h h' s hs r hr => ?_, fun _ _ _ _ h _ => h⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  · rw [act_run_bind, fx_bind] at hr
    obtain ⟨⟨_ | a, s'⟩, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h s hs _ ha
    · exact h' a s' (h s hs _ ha) r hr
/-- Each part of the code keeps I on every path. -/
abbrev Framed (I : σ → Prop) (c : Code G σ R) (m : Mem G) : Prop :=
  Parts (fun _ _ p => ALeaves I p fun _ => I) c ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ m
/-- The first two lines of Framed, from note. -/
theorem framed_H {I : σ → Prop} {c : Code G σ R} (h : ∀ y d s, I s → I (c.note y d s)) (x) :
    ALeaves I (c.callG x) (fun _ => I) ∧ ALeaves I (act fun s => (·, s) <$> c.g x s) fun _ => I :=
  ⟨fun s hs => leaves_map' _ fun v => by cases mark x v; exacts [hs, h _ _ s hs],
    fun s hs => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => hs⟩
theorem framed_fips {I : σ → Prop} {c : Code G σ R} (h : ∀ y d s, I s → I (c.note y d s)) (y) :
    ALeaves I (liftM (c.callH y) : Act σ R Out) (fun _ => I) ∧ ALeaves I (act fun s => (·, s) <$> c.h y s) fun _ => I :=
  ⟨fun s hs => by rw [lift_run, Code.callH, Functor.map_map]; exact leaves_map' _ fun _ => h _ _ s hs,
    fun s hs => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => hs⟩
theorem step_frame {I : σ → Prop} {c : Code G σ R} (rho A) (x : Call G) (s : Mem G × σ) (hc : Framed I c s.1) (hs : I s.2) :
    Leaves (fun r => I r.2.2) ((step c rho A x).run s) := by
  rw [show s = (s.1, s.2) from rfl, step_run]
  exact leaves_bind' ((graded_leaves I).inner hc rho A x s.2 hs) fun _ h => h
theorem reading_frame {I : σ → Prop} {c : Code G σ R} (h : ∀ y d s, I s → I (c.note y d s)) (A)
    (E : Forgery G → Prop → Read → Mem G → σ → α) (rho f s) (hs : I s) :
    Leaves (fun r => I r.2 ∧ ∃ ok x, r.1 = E f ok x) (reading c A E rho f s) := by
  have k (y s) (hs : I s) : Leaves (fun r => I r.2) (c.callH y s) := leaves_map' _ fun _ => h _ _ s hs
  rw [reading_eq]
  exact leaves_bind' (k _ _ hs) fun _ hs => leaves_bind' (k _ _ hs) fun _ hs => leaves_bind' (k _ _ hs) fun _ hs =>
    leaves_bind' (k _ _ hs) fun _ hs => leaves_bind' (k _ _ hs) fun _ hs => leaves_bind' (k _ _ hs) fun _ hs =>
    leaves_bind' (k _ _ hs) fun _ hs => leaves_pure' ⟨hs, _, _, rfl⟩
end Flurry
