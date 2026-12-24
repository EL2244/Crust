import Adaptive.Tables.Proof.NamedTop
import Adaptive.Tables.Witness.Examples
/-! # Small boxes for the named form -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Quantum Box
open scoped ENNReal
/-- Two encapsulations. An input holds a ciphertext, and a secret counts beside its own ciphertext or everywhere. -/
abbrev twoTexts (beside : Bool) : Box (Fin 4) :=
  { Sd := Unit, Cn := Fin 4 × Fin 4, EK := Unit, DK := Unit, CT := Fin 4, B := Unit, E := Bool, X := Fin 4, Y := Fin 16, ν := 1
    gen := fun _ => ((), ()), enc := fun _ k => k, dec := fun _ c => c, dest := fun _ => ()
    may := fun pub x _ e => beside → pub.2 e = x }
/-- With the ciphertext beside the secret one encapsulation may stand in a place, and without it two may. -/
def Placed : Prop := (twoTexts true).Few 1 ∧ ¬ (twoTexts false).Few 1 ∧ (twoTexts false).Few 2
/-- One classical call with the string 0. -/
def guess : (toy false).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun _ => .ask (.hash (fun _ => .str 0) ()) fun _ => .ret True⟩
/-- The reduction reads that call and accepts for certain on either key. So the count b ν of places is met, and the
premise on the advantages holds with B = 0 at each pass. -/
def Read : Prop := Fits guess 0 0 1 ∧ (toy false).Few 1 ∧ ∀ pt ∈ [symbols, State.entry], ∀ w, 0 ≤ w → w ≤ 1 →
  (∀ real, naccepts pt .closed guess () false 1 w real = 1) ∧ Reads pt .closed guess 0 1 w 0
theorem placed : Placed := by
  refine ⟨beside_one _ _ (fun x _ => x) fun _ _ _ _ h => h rfl, fun h => ?_, fun _ _ _ _ => ?_⟩
  · have := h (fun _ => (), fun e => if e then 1 else 0) (fun e e' u => by cases e <;> cases e' <;> simp_all) 0 0
    simp [Set.ncard_univ] at this
  · simp [Set.ncard_univ]
theorem read : Read := by
  have m : guess.Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 := ⟨one, fun _ => ⟨by simp [strings], fun _ => trivial⟩⟩
  refine ⟨⟨m, still⟩, fun _ _ _ _ => (Set.ncard_le_one (Set.toFinite _)).2 fun _ _ _ _ => rfl, fun pt hpt w h0 h1 => ?_⟩
  have tg (z k) : ¬ (withKey (M := toy false) (start z) () k).Tangled := by simp [State.Tangled, Distinct]
  have val (b : Bool) (N : ℕ) (hN : N ≤ 1) (real) : ENNReal.ofReal (naccepts pt .closed guess () b N w real) = if b then 0 else 1 := by
    have := naccepts_eq (b := b) m still (regular_of hpt) h0 h1 () N real
    simp only [Nat.cast_one, one_mul, tg, if_false] at this
    rw [this]
    have at' (s : (toy false).State) : Puncture.Term.val Env.closed (fun _ => unif (Fin 16))
        ⟨(picks (plain pt None) guess () b N w s).shadow guess.start, spots ()⟩ = if b then 0 else 1 := by
      have e (E : Env Empty None) (hE : Still (fun _ => true) E.answer) (g x) : Puncture.Term.at E
          ⟨(picks (plain pt None) guess () b N w s).shadow guess.start, spots ()⟩ g x =
          Puncture.Term.at E ⟨.ret (), fun _ => if b then 0 else 1⟩ g x := by
        rw [at_picks m hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1]
        have (i : Fin (N - 1 + 1)) : (i : ℕ) = 0 := by omega
        have M1 : Textbook.M (Wit.first 1) = 1 := by rw [Textbook.M, one, ENNReal.ofReal_one]
        simp only [this, Reset.psum_const]
        rw [show Puncture.Term.at E ⟨.ret (), fun _ => if b then 0 else 1⟩ g x = if b then 0 else 1 from Reset.psum_const _ _]
        cases b
        · simp [guess, pick, strings, Puncture.fm_ret, spots, Puncture.met, Textbook.ind, State.Names, M1]
        · simp only [guess, pick]
          split_ifs <;> simp_all [Puncture.fm_ret, Puncture.fm_after, spots, Puncture.met_none]
      refine (le_antisymm (val_congr still _ fun E hE g x => (e E hE g x).le) (val_congr still _ fun E hE g x => (e E hE g x).ge)).trans ?_
      exact Reset.psum_const _ _
    simp only [at', Reset.psum_const]
  have a (real) : naccepts pt .closed guess () false 1 w real = 1 := by simpa using val false 1 le_rfl real
  have z (real) : naccepts pt .closed guess () true 0 w real = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 (val true 0 zero_le_one real)) ENNReal.toReal_nonneg
  exact ⟨a, by simp [nadvantage_eq, z], by simp [nadvantage_eq, a]⟩
end Adaptive.Tables.Witness
