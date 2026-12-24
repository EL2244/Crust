import KeyMoves.Bytes.Proof.HopsHost
import GyreHelped.Links.Proof.Kem

/-! # The games with the real KEM, as means over keys, coins and link keys -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask)

theorem each_map_unif {n : ℕ} {X Y : Type} (p : PMF X) (f : Fin n → X → Y) :
    each n (fun i => p.map (f i)) = (each n fun _ => p).map fun v i => f i (v i) := by
  induction n with
  | zero => exact (PMF.pure_map ..).symm ▸ congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show (p.map (f 0)).bind _ = PMF.map _ (p.bind _)
    rw [PMF.bind_map, PMF.map_bind]; refine congrArg _ (funext fun a => ?_)
    show PMF.bind _ _ = PMF.map _ (PMF.bind _ _)
    rw [ih, PMF.bind_map, PMF.map_bind]; refine congrArg _ (funext fun v => ?_)
    refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map ..).symm
    funext i; refine Fin.cases rfl (fun _ => rfl) i
/-- Independent images of uniform values are the image of a uniform table. -/
theorem mean_eachOf_unif {ι X Y : Type} [Fintype ι] [Fintype X] [Nonempty X] [Fintype (ι → X)] (f : ι → X → Y) (φ : (ι → Y) → ℝ≥0∞) :
    mean (eachOf fun i => (unif X).map (f i)) φ = mean (unif (ι → X)) fun c => φ fun i => f i (c i) := by
  rw [eachOf, mean_map', each_map_unif, mean_map, ← unif_pi, ← mean_unif_congr (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl X))]
  refine congrArg₂ _ (by congr!) (funext fun v => congrArg φ (funext fun i => ?_))
  simp

variable {T : Sorts} {F : Frame T} {α : Type}
abbrev Keys (F : Frame T) := Fin F.n → ℕ × F.suite.DK
abbrev Links (F : Frame T) := Fin F.n → ℕ × F.suite.SK
variable (keys : Keys F) (coins : F.Slot → F.suite.Coins) (links : Links F) (strict : Bool) (opens : F.Slot → Option F.suite.Coins)
def pub : Public := ⟨spread F fun p => (keys p).1, spread F fun p => (links p).1⟩
def kemOf : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply
  | .link x => F.suite.enc (keys x.host).1 (coins x)
  | .open p c => F.suite.dec (keys p).2 c
def signOf (p d : ℕ) : PMF ℕ := if h : p < F.n then F.suite.sign (links ⟨p, h⟩).2 (F.suite.message d) else .pure 0
/-- The answers with the real KEM and the real signers. -/
def plain : (c : Call F) → Sigs × Tbl F × Unit → PMF (c.Ans × Sigs × Tbl F × Unit) :=
  answers (pub keys links) strict opens (fun a t => .pure (kemOf keys coins a, t)) fun _ p d t => (signOf links p d).map (·, t)
def start (F : Frame T) : Sigs × Tbl F × Unit := (([], []), fun _ => none, ())
def game (code : Public → Prog (Call F) Call.Ans Prop) : ℝ≥0∞ :=
  mean (lawWith (plain keys coins links strict opens) (code (pub keys links)) (start F)) fun r => ind r.1
def averaged (F : Frame T) (φ : Keys F → (F.Slot → F.suite.Coins) → Links F → ℝ≥0∞) : ℝ≥0∞ :=
  mean (eachOf fun _ => F.suite.keygen) fun keys => mean (unif (F.Slot → F.suite.Coins)) fun coins => mean (eachOf fun _ => F.suite.linkgen) (φ keys coins)

def nothing : (x : Empty) → Unit → PMF (Nil x × Unit) := Env.closed.answer
theorem closed_law (p : Prog Empty Nil Prop) : Env.closed.law p True = mean (lawWith nothing p ()) fun r => ind r.1 :=
  (Env.law_true ..).trans (mean_pure () fun s => mean (lawWith nothing p s) fun r => ind r.1)
theorem trueKem_eq {Q : Type} {R : Q → Type} (a) : trueKem (Q := Q) (R := R) keys coins a = pure (kemOf keys coins a) := by cases a <;> rfl
theorem client_law_of (kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply) (code : Public → Prog (Call F) Call.Ans Prop) :
    Env.closed.law ((client code strict opens fun p => (keys p).1).via fun a => pure (kem a)) True = mean (eachOf fun _ => F.suite.linkgen) fun links =>
      mean (lawWith (answers (pub keys links) strict opens (fun a t => .pure (kem a, t)) fun _ p d t => (signOf links p d).map (·, t))
        (code (pub keys links)) (start F)) fun r => ind r.1 := by
  rw [closed_law, lawWith_via]; unfold client; rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun links => ?_)
  have e {β γ : Type} (f : β → γ) (p : Prog (Ask F.suite.capsule (Fin F.n) F.Slot ⊕ @Table T) (Two Ask.Reply (Table.Val F)) β) :
      aside (Table.law F) (f <$> p) = f <$> aside (Table.law F) p := by simp only [aside, serve_map, Functor.map_map]
  rw [e, mean_lawWith_map, mean_aside]
  congr 3
  · funext a t; rw [lawWith_call]; rfl
  · funext _ p d t; unfold signOf; split
    · rfl
    · rw [PMF.pure_map]; rfl
theorem client_law (code : Public → Prog (Call F) Call.Ans Prop) :
    Env.closed.law ((client code strict opens fun p => (keys p).1).via (trueKem keys coins)) True =
      mean (eachOf fun _ => F.suite.linkgen) fun links => game keys coins links strict opens code := by
  rw [show trueKem keys coins = _ from funext (trueKem_eq keys coins), client_law_of]; rfl

theorem real_eq (code : Public → Prog (Call F) Call.Ans Prop) :
    realChance code = (averaged F fun keys coins links => game keys coins links false (some <| coins ·) code).toReal := by
  simp only [realChance, Env.Pr, GyreHelped.Links.Kem.law_sample, client_law, averaged]
theorem mean_seeds_coins (φ : Keys F → (F.Slot → ℕ × GyreHelped.Links.Key) → ℝ≥0∞) :
    mean (GyreHelped.Links.Kem.seeds F.suite.capsule Frame.Slot.host) (fun z => φ z.keys z.links) = mean (eachOf fun _ => F.suite.keygen) fun keys =>
      mean (unif (F.Slot → F.suite.Coins)) fun coins => φ keys fun x => F.suite.enc (keys x.host).1 (coins x) := by
  rw [GyreHelped.Links.Kem.mean_seeds]
  refine congrArg _ (funext fun keys => ?_)
  simp only [mean_const]
  exact mean_eachOf_unif (fun x : F.Slot => F.suite.enc (keys x.host).1) _
theorem closed_eq (code : Public → Prog (Call F) Call.Ans Prop) : GyreHelped.Links.Kem.chance Frame.Slot.host false (client code true fun _ => none) =
    (averaged F fun keys coins links => game keys coins links true (fun _ => none) code).toReal := by
  rw [GyreHelped.Links.Kem.chance, Env.Pr, GyreHelped.Links.Kem.law_sample]
  refine congrArg _ ((mean_seeds_coins fun keys l => Env.closed.law ((client code true (fun _ => none) fun k => (keys k).1).via
    (GyreHelped.Links.Kem.real ⟨keys, l, 0⟩)) True).trans ?_)
  refine congrArg _ (funext fun keys => congrArg _ (funext fun coins => ?_))
  rw [← client_law]; congr 3
  funext a; cases a <;> rfl
/-- Each encapsulation toward an honest place opens to its secret. -/
def Opens : Prop := ∀ x : F.Slot, F.suite.dec (keys x.host).2 (F.suite.enc (keys x.host).1 (coins x)).1 = (F.suite.enc (keys x.host).1 (coins x)).2
theorem fails_le : averaged F (fun keys coins _ => ind (¬ Opens keys coins)) ≤ Fintype.card F.Slot * .ofReal F.suite.capsule.failure := by
  simp only [averaged, mean_const, Opens, not_forall]
  rw [← mean_seeds_coins fun keys l => ind (∃ x, ¬ F.suite.dec (keys x.host).2 (l x).1 = (l x).2)]
  refine (mean_mono _ fun _ _ => ind_mono fun ⟨x, h⟩ => ⟨x, mem_univ x, h⟩).trans ((mean_ind_exists_le ..).trans_eq ?_)
  refine (sum_congr rfl fun x _ => GyreHelped.Links.Kem.fails (κ := F.suite.capsule) Frame.Slot.host x).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end KeyMoves.Bytes
