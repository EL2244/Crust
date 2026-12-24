import Selection.Proof.Ratio.Mass
import Selection.Proof.Ratio.Sym
import Selection.Spec.HiddenToy
/-! The small signers whose advantage and clash probability are computed exactly. -/
namespace Selection.Ratio
open Faest HiddenToy
open Faest.Prog hiding pure bind
variable {α σ : Type} {O : Sig} {κ n : Nat}

namespace Toy

theorem probOthers_eq (S : Scheme) (f : S.Others) (p : Prog S.O Bool) :
    S.probOthers f p = (withFns f p).expect fun b => ind (b = true) := prob_eq _

theorem simulate_coinsOnly {O' : Sig} (h : Handler O O' σ) (p : P0 α) (s : σ) :
    (coinsOnly p : Prog O α).simulate h s = (coinsOnly p).bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem withFns_enc (E : Cipher n n) (k x : BitVec n) :
    withFns ((cipher n).fns E) (enc k x) = .pure (E.enc k x) := rfl

theorem simulate_enc (h : Handler (HiddenToy.O n) O σ) (k x : BitVec n) (s : σ) :
    (enc k x).simulate h s = h (.enc k x) s := simulate_ask ..

theorem avg_eq_right (a : BitVec n) : avg (fun b => ind (a = b)) = 1 / 2 ^ n := by
  simp only [eq_comm (a := a)]; rw [avg_ind_eq]; simp

theorem avg_eq_left (a : BitVec n) : avg (fun b => ind (b = a)) = 1 / 2 ^ n := by
  rw [avg_ind_eq]; simp

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases h : p <;> simp [ind, h] <;> grind

theorem avg_sub {ι : Type} [Enum ι] (f g : ι → Rat) : avg (fun a => f a - g a) = avg f - avg g := by
  have := avg_add (fun a => f a - g a) g
  simp only [Rat.sub_add_cancel] at this; grind

theorem expect_sub (p : P0 α) (f g : α → Rat) : p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  have := expect_add p (fun a => f a - g a) g
  simp only [Rat.sub_add_cancel] at this; grind

theorem icm_const (c : Rat) : icm (fun _ : Cipher κ n => c) = c := expect_const ..

theorem icm_valid {f : Cipher κ n → Rat} {c : Rat} (h : ∀ E, E.Valid → f E = c) : icm f = c :=
  (expect_congr_on (all_valid κ n) h).trans (icm_const c)

/-- Values under two keys agree with probability `2 ^ (-n)`. -/
theorem icm_two_keys {k k' : BitVec κ} (hk : k' ≠ k) (x x' : BitVec n) :
    icm (fun E => ind (E.enc k x = E.enc k' x')) = 1 / 2 ^ n := by
  have h : ∀ t : BitVec n, icm (fun E => ind (E.enc k x + t = E.enc k' x')) =
      icm fun E => ind (E.enc k x = E.enc k' x') := fun t => by
    have := icm_relabel k (σ := (· + t)) (σ' := (· - t)) (fun _ => by grind) (fun _ => by grind) fun F => ind (F k x = F k' x')
    simpa only [ite_true, ite_eq_right hk] using this
  rw [← avg_const (α := BitVec n) (icm _), ← avg_congr h]
  refine (expect_avg_comm ..).symm.trans ?_
  refine icm_valid fun E _ => ?_
  rw [← avg_eq_left (E.enc k' x' - E.enc k x)]
  exact avg_congr fun t => ind_congr (by grind)

theorem icm_avg_key (k : BitVec n) :
    icm (fun E : Cipher n n => avg fun j => ind (E.enc k 0#n = E.enc j 0#n)) = 1 / 2 ^ n + (1 - 1 / 2 ^ n) / 2 ^ n := by
  rw [icm, expect_avg_comm]
  have : ∀ j, (idealCipher n n).expect (fun E => ind (E.enc k 0#n = E.enc j 0#n)) =
      1 / 2 ^ n + ind (j = k) * (1 - 1 / 2 ^ n) := fun j => by
    by_cases h : j = k
    · subst h; simp only [ind_true trivial, expect_const]; grind
    · rw [ind_false h]; have := icm_two_keys h 0#n 0#n; rw [icm] at this; grind
  simp only [this, avg_add, avg_const, avg_mul_right, avg_eq_left]; grind

end Toy
open Toy

macro "toy_adv" : tactic => `(tactic|
  (simp only [adv, Scheme.advZk, probOthers_eq, Scheme.zkGame, Scheme.realTriple, isZero, test, simOf, keyed,
    HiddenToy.blocks, List.length_cons, List.length_nil]
   simp [mapList, vec, withFns_enc, expect_bind, expect_bits, triple]))

macro "toy_clash" : tactic => `(tactic|
  (simp only [clash, Transcripts.clashProb, Transcripts.idealWorld, Transcripts.idealSession, Transcripts.allHidden,
    CipherIn.logged, isZero, test, keyedT, plainT, HiddenToy.blocks, prob_eq, List.length_cons, List.length_nil]
   simp [mapList, vec, simulate_coinsOnly, simulate_enc, expect_bind, expect_bits, triple, clashes, Call.clash,
     CipherQ.call, cipher]))

theorem keyedTight : KeyedTight := by
  intro n hn D
  constructor <;> simp only [D]
  · toy_adv
    refine icm_valid fun E hE => ?_
    have : ∀ k, ¬E.enc k 0#n = E.enc k 1#n := fun k e => by
      have := congrArg (E.dec k) e
      rw [(hE k _).1, (hE k _).1] at this
      simp at this; omega
    simp only [this, not_false_eq_true, ind_true trivial, ind_not, avg_sub, avg_const, avg_eq_right]; grind
  · toy_clash
    simp only [Nat.ne_of_gt hn, false_or, avg_eq_right, avg_const, icm_const]

theorem keyedGuess : KeyedGuess := by
  intro n D
  constructor <;> simp only [D]
  · toy_adv
    simp only [eq_comm (b := Cipher.enc _ 0#n 0#n), avg_eq_right]
    rw [icm, expect_sub, expect_const, ← icm, icm_avg_key]; grind
  · toy_clash
    simp only [avg_eq_left, icm_const]

theorem keyedPairs : KeyedPairs := by
  intro n D D'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [D, D']
  · toy_adv
    simp only [avg_eq_right, avg_const]
    rw [icm, expect_sub, expect_const, expect_avg_comm]
    simp only [← icm.eq_1, icm_avg_key, avg_const]; grind
  · toy_clash
    simp only [avg_eq_right, avg_const, icm_const]
  · toy_adv
    simp only [avg_eq_right, avg_const, icm_const, ind_true trivial]
  · toy_clash
    simp only [icm_const, ind_true trivial]

namespace Toy

theorem all_blocks (n m : Nat) : All (·.length = m) (HiddenToy.blocks n m) :=
  all_bind.2 (all_of_forall (fun v => v.length_toList) _)

theorem mass_blocks {m : Nat} {v : List (BitVec n)} (h : 0 < mass (HiddenToy.blocks n m) v) :
    mass (HiddenToy.blocks n m) v = (1 / 2 ^ n) ^ m := by
  obtain rfl := All.of_mass (all_blocks n m) h
  exact (mass_map (f := Vector.toList) (fun _ _ => Vector.toList_inj.1) _ ⟨v.toArray, rfl⟩).trans
    (mass_vec (mass_bits n) ..)

theorem eq_of_mass_pure {a b : α} (h : 0 < mass (.pure a) b) : b = a :=
  All.of_mass (P := (· = a)) (p := .pure a) rfl h

section
variable {coins seen further : P0 (List (BitVec n))} {out : List (BitVec n) → List (BitVec n)} {E : Cipher n n}

theorem plain_real {pk w ch} : (plainT coins seen further out).RealLaw (cipher n) E pk w ch := by
  intro g; cases ch <;> simp [Scheme.realTriple, plainT, triple, Scheme.phi]

theorem plain_ideal {pk w ch} : (plainT coins seen further out).IdealLaw (cipher n) (simOf seen) E pk w ch := by
  intro g; simp [simOf, plainT]

theorem plain_yields {pk w ch} : (plainT coins seen further id).Yields (cipher n) E pk w ch := fun _ _ _ _ => rfl

theorem plain_unique {pk w ch} : (plainT coins seen (pure []) out).Unique E pk w ch := by
  rintro v β v' β' ⟨-, h, -⟩ ⟨-, h', -⟩ (e : v = v')
  rw [e, eq_of_mass_pure h, eq_of_mass_pure h']

end
end Toy

theorem suppositionsNeeded : SuppositionsNeeded := by
  intro n E pk w ch C one zero nothing
  refine ⟨⟨plain_real, plain_ideal, plain_unique, ?_, ?_, ?_⟩,
    ⟨plain_real, plain_ideal, plain_yields, ?_, ?_, ?_⟩,
    ⟨plain_real, plain_ideal, plain_yields, plain_unique, ?_, ?_⟩⟩
  all_goals simp only [one, zero, nothing]
  · rintro v β ⟨-, h, -⟩
    obtain rfl := eq_of_mass_pure h
    simp [plainT, mass_pure, ind_true]
  · toy_clash
    simp only [icm_const, ind_false not_false]
  · toy_adv
    simp only [icm_const, ind_true trivial, avg_eq_left]
  · rintro v β ⟨h', h, -⟩
    obtain rfl := eq_of_mass_pure h'
    have h0 := mass_map (f := Vector.toList) (fun _ _ => Vector.toList_inj.1) (vec (bits n) 1) #v[0#n]
    rw [mass_vec (mass_bits n)] at h0
    have := (mass_blocks h).trans h0.symm
    simp only [plainT, pure_eq, mass_pure, ind_true trivial, List.length_nil, Nat.mul_zero, Rat.pow_zero, Rat.one_mul,
      Rat.mul_one]
    exact this ▸ Rat.le_refl
  · toy_clash
    simp only [icm_const, ind_false not_false]
  · toy_adv
    simp only [icm_const, ind_true trivial, avg_eq_left]; grind
  · toy_clash
    simp only [icm_const, ind_false not_false]
  · toy_adv
    simp only [icm_const, ind_true trivial, avg_eq_left]

end Selection.Ratio
