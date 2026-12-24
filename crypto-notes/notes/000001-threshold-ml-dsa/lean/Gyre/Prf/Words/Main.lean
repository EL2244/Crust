import Gyre.Prf.Words.Statement
import Gyre.Prf.Words.Proof.Code
import Gyre.Prf.Words.Proof.Read
import Gyre.Prf.Words.Proof.Place
import Gyre.Prf.Bytes.Main
import Fips204.Proof.Keccak
/-! # The quantum bounds on real links at one named PRF: the theorems -/
noncomputable section
namespace Gyre.Prf.Words.Main
open Common Classical Finset Quantum Prog Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted Gyre.Prf.Links.Main
open Gyre.Engine (Setup AtMost stockLayer mlweLayer probes lowLoss gyre)
open Gyre.Party.Bridge (suiteOf prims movesOf)
open Gyre.Prf.Links (serviceCode Free Outside outer)
open scoped BigOperators

theorem coded : Coded := by
  refine ⟨fun p => ⟨Parts.apart.injective, Parts.apart.injective⟩, fun p π _ _ _ a b c => ?_, Parts.apart, Parts.apart.injective, brief⟩
  haveI := Parts.mk a; haveI := Parts.mk b; haveI := Parts.mk c
  exact ⟨Parts.apart.injective, Parts.apart.injective⟩
set_option exponentiation.threshold 600 in
theorem share : Share := ⟨by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num, fun k q n h => by
  have : (2 * k * q + n : ℝ) ≤ 2 ^ 122 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two) zero_le).trans (by norm_num)⟩
theorem singles : Singles := by
  intro K X Y _ _ _ _ _ f D k q d n w enc D'
  have t : Tabled Env.closed (fun _ : Empty => false) := (Lifting.mixtures.1 Empty (fun _ => Unit) (fun _ => false)).1 _
  obtain ⟨a, b⟩ := Lift.inSingles Empty X Y _ _ ⟨K, unif K, f⟩ (fun _ => unif Y) Env.closed D (fun _ => false) enc k q d n t
    (by rintro (x | x) _; exacts [x.elim, Function.injective_id]) w
  rw [Lift.tied, Lift.tied] at b
  exact ⟨a, neg_injective b⟩
theorem byPlace : ByPlace := ⟨fun _ _ _ _ _ g spot D _ _ _ _ hs u => by_place g spot D hs u, placed_injective⟩
section
variable {I Q α J G β : Type} {R : Q → Type} {RG : G → Type}
theorem near_prf {K X : Type} [Fintype K] [Nonempty K] (A : Attacker I Q R α) (L : Layer I R α J RG β) (c : Code J RG β Unit Nil Prop) (f : K → X → Block)
    {e : L.Z → X} {m : (z : L.Z) → Block → L.V z} (fin : ∀ z, Finite (L.V z)) (he : Function.Injective e) (hm : ∀ z, Close (L.ν z) (m z)) {k q d n : ℕ}
    (w : (teller A L c n).Caps (ownCalls _ _) k q d n) : (reader A L c n e m).Caps (ownCalls _ _) k q d n ∧
    |told Env.closed A L ((⟨K, unif K, f⟩ : Family fun _ : X => Block).mapped e m) c n - advantage f (reader A L c n e m)| ≤ Words.share k q n := by
  letI : ∀ z, Fintype (L.V z) := fun z => have := fin z; .ofFinite _
  letI : ∀ y, Fintype (Nil y) := fun y => y.elim
  obtain ⟨a, b, -⟩ := Lift.fromPrf _ _ _ _ _ _ _ K X Block _ _ _ (fun y => y.elim) Env.closed L f e m c (teller A L c n)
    (fun _ => false) k q d n (Lift.close.2 _) (fun y => y.elim) he w
  exact ⟨a, (congrArg abs (sub_neg_eq_add _ _)).trans_le (b _ zero_le hm)⟩
/-- From the game that shows `t` to the chosen game, for a keyed forger. -/
theorem high {H E} {L N q d h k : ℕ} {o : Q → Bool} (A : Attacker I Q R α) {on : Layer I R α Online.Key RG (Bytes × Sig)} (F : Family on.V)
    (caps : A.Caps o 1 q d h) (pw : Law.Pointwise o own k on.host)
    (stock : (Online.Key → Prog _ (Engine.Signer H E) Online.Key) → Layer Online.Key RG (Bytes × Sig) Online.Key (Engine.Signer H E) (Bytes × Sig))
    (T : (Online.Key → Prog G RG (Bytes × Sig)) → Online.Key → Prog _ (Engine.Signer H E) (Bytes × Sig))
    (run : ∀ first B k, (stock first).run B k = first k >>= T B) (z : ∀ first, IsEmpty (stock first).Z)
    (asks : ∀ k, (T ((Quantum.keyed on F).run A.shadow) k).Calls Sum.isRight N) (full pre S r) :
    let W := World.plain H E; let C first := played (β' := Bytes × Sig) A (Quantum.keyed on F) (stock first) 0
    W.euf65 true L (C pure) ≤ W.euf65 full L (C (opening H E full pre S r)) + (if full then 0 else lowLoss H E L pre r) ∧
    Free (β := Bytes × Sig) A (Quantum.keyed on F) (stock (opening H E full pre S r)) q d ∧
    ∀ k, AtMost Sum.isRight (C (opening H E full pre S r) k) (N + if full then 0 else r) := by
  intro W C
  have s (first) := free_of A F caps pw (stock first) (z first)
  have e₁ (k) : Quantum.Same (T ((Quantum.keyed on F).run A.shadow) k) (C pure k) := by have := (s pure).2 k; rwa [run, pure_bind] at this
  cases full
  · have e₂ (k) : Quantum.Same (LowBits.reduce W pre S r (T ((Quantum.keyed on F).run A.shadow)) k) (C (probes H E pre S r) k) := by
      have := (s (probes H E pre S r)).2 k; rwa [run, ← Engine.reduce_eq] at this
    refine ⟨?_, (s _).1, fun k => Engine.atMost_of (LowBits.Main.asks W pre S r _ N asks k) (e₂ k)⟩
    have := (LowBits.Main.forTypicalKeys H E Stock.key L pre S r (T ((Quantum.keyed on F).run A.shadow)) fun s hs => Stock.key_short hs).1
    exact (Engine.euf_same (W.mldsa true Stock.key L 55) _ e₁).symm.trans_le
      (this.trans_eq (congrArg (· + _) (Engine.euf_same (W.mldsa false Stock.key L 55) _ e₂)))
  · exact ⟨(add_zero _).ge, (s _).1, fun k => Engine.atMost_of (asks k) (e₁ k)⟩
end
variable {p : Setup} {π : Primitives}
theorem finite_typed (x : Typed.In p π) : Finite x.Out := by cases x <;> infer_instance
theorem finite_wide (z : Both p π ⊕ Column p) : Finite (Wide.Out z) := by
  rcases z with ((x | x | a) | x) | c
  exacts [finite_typed x, finite_typed x, inferInstanceAs (Finite ((_ → Key) × (_ → Key))), by cases x <;> infer_instance, inferInstanceAs (Finite Long)]
/-- The terms under the root at a free family. -/
def free (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat) (w : Bool) (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig))
    (F : Family (Wide.Out (p := p) (π := π))) (NG N L a h : ℕ) : ℝ := let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h
  match w with
  | false => let on g := onlineLayer (p := p) (π := π) enc mat H E g N
    ∑ g ∈ range NG, (W.euf65 true L (played (β' := Bytes × Sig) A (Quantum.keyed (on g) F) (stockLayer H E L pure) 0) +
      ∑ τ ∈ range N, W.mlwe65 (Function.curry (played A (Quantum.keyed (on g) F) (mlweLayer H E L false τ) 0))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299) + gains H E A on (fun _ => F) (onlineCode H E) NG n
  | true => let on g := Band.Keyed.Lifted.bandLayer (p := p) (π := π) enc mat H E g N
    ∑ g ∈ range NG, W.euf65 true L (played (β' := Bytes × Sig) A (Quantum.keyed (on g) F) (Band.Engine.stockLayer H E L pure) 0) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + gains H E A on (fun _ => F) (bandCode H E) NG n
theorem summed {NG : ℕ} {x x' y t t' : ℕ → ℝ} {c l s : ℝ} (hx : ∀ g, x g ≤ x' g + l) (ht : ∀ g, |t g - t' g| ≤ s) :
    ∑ g ∈ range NG, (x g + y g) + c + ∑ g ∈ range NG, t g ≤ ∑ g ∈ range NG, (x' g + y g) + c + NG * l + ∑ g ∈ range NG, (t' g + s) := by
  have a := sum_le_sum (s := range NG) fun g _ => hx g
  have b := sum_le_sum (s := range NG) fun g _ => show t g ≤ t' g + s by linarith [abs_le.1 (ht g)]
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at a b ⊢
  linarith
attribute [local irreducible] Band.irregular Regularity.fine in
theorem pieces (w full : Bool) [Inhabited π.sig.Sig] [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK] (enc mat H E)
    (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h r : ℕ) (pre R)
    (c₁ : Apart π.kem.EK) (c₂ : Apart π.kem.CT) (c₃ : Apart π.sig.PK) (hp : p.Ok) (hT : 2 ≤ p.T) (hr : p.rows ≤ 2 ^ 24) (he : Function.Injective enc) (hL : 6 ≤ L)
    (caps : A.Caps Sum.isLeft 1 q d h) (ha : ∀ k, Law.Calls Sum.isRight (A.shadow k) a) :
    let m := busy p * (a + 2) + h; let cl := parties (p := p) (π := π) enc mat H E w NG N
    chance p.C False (Typed.client enc mat (suiteOf w) H E NG N A.shadow) ≤ outer A cl (forParties p π) m +
      rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a) (free enc mat H E w A (forForgers p π) NG N L a h) ∧
    (∀ ideal, |told Env.closed A cl (forParties p π) (serviceCode p π ideal) m - advantage counter (served enc mat H E w A NG N a h ideal)| ≤ Words.share 1 q m) ∧
    free enc mat H E w A (forForgers p π) NG N L a h ≤ keyTerms enc mat H E w A NG N L a q h full pre R r ∧
    Counted enc mat H E w A NG N L a q d h full pre R r := by
  intro m cl
  obtain ⟨i₁, i₂⟩ := coded.2.1 p π c₁ c₂ c₃
  cases w
  · obtain ⟨b, tell, o₂, -, o₃⟩ := short p π enc mat H E A (forForgers p π) (forParties p π) NG N L a q d h hp hT hr he hL caps ha
    have s (ideal) := near_prf A cl (serviceCode p π ideal) counter (m := typed) finite_typed i₁ close_typed (o₂ ideal)
    have fr (g) := online_frugal (p := p) (π := π) enc mat H E g N
    have t (g) := near_prf A (onlineLayer enc mat H E g N) (onlineCode H E) counter (m := wide) finite_wide i₂ (by
      rintro (((x | x | a) | x) | c); exacts [close_typed x, close_typed x, any (close_pair hp.1) le_rfl, close_late x, close_column]) (tell g)
    have u (g) := high (L := L) (N := N) A (on := onlineLayer enc mat H E g N) (forForgers p π) caps (fr g).point (stockLayer H E L) (Online.toStock (.plain H E) L)
      (Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty)) (Online.asksOnce' _ L N _ fun pk => by
        refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (onlineLayer enc mat H E g N) (forForgers p π) A.shadow pk)).mpr ?_
        refine fun k => calls_gathered ((simLayer enc mat H E).comp (lateLayer H E (format mat) g N)) _ A.shadow pk ?_
        rw [Hop.run_comp, show (simLayer enc mat H E).run A.shadow = _ from funext fun _ => simLayer_run enc mat H E A.shadow, late_run]
        exact Late.Chain.starts _ H E _ N g pk) full pre R r
    refine ⟨b, fun i => (s i).2, ?_, fun i => (s i).1, o₃, fun g => ⟨(t g).1, (u g).2.1, fun τ => ?_, (u g).2.2⟩⟩
    · unfold free keyTerms gains
      exact summed (fun g => (u g).1) fun g => (t g).2
    · exact (free_of A (L := onlineLayer enc mat H E g N) (forForgers p π) caps (fr g).point (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty))).1
  · obtain ⟨b, tell, o₂, -, o₃⟩ := Links.Main.wide p π enc mat H E A (forForgers p π) (forParties p π) NG N L a q d h hp hT hr he hL caps ha
    have s (ideal) := near_prf A cl (serviceCode p π ideal) counter (m := typed) finite_typed i₁ close_typed (o₂ ideal)
    have fr (g) := Band.Keyed.Lifted.band_frugal (p := p) (π := π) enc mat H E g N
    have t (g) := near_prf A (Band.Keyed.Lifted.bandLayer enc mat H E g N) (bandCode H E) counter (m := Words.wide) finite_wide i₂ (by
      rintro (((x | x | a) | x) | c); exacts [close_typed x, close_typed x, any (close_pair hp.1) le_rfl, close_late x, close_column]) (tell g)
    have u (g) := high (L := L) (N := N) A (on := Band.Keyed.Lifted.bandLayer enc mat H E g N) (forForgers p π) caps (fr g).point (Band.Engine.stockLayer H E L)
      (Band.toStock (.plain H E) L) (Band.Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty)) (Band.asksOnce' _ L N _ fun pk => by
        refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (Band.Keyed.Lifted.bandLayer enc mat H E g N) (forForgers p π) A.shadow pk)).mpr ?_
        refine fun k => calls_gathered ((Band.Keyed.Lifted.simLayer enc mat H E).comp (Band.Keyed.Lifted.lateLayer H E (format mat) g N)) _ A.shadow pk ?_
        rw [Hop.run_comp, show (Band.Keyed.Lifted.simLayer enc mat H E).run A.shadow = _ from
          funext fun _ => Band.Keyed.Lifted.simLayer_run enc mat H E A.shadow, Band.Keyed.Lifted.late_run]
        exact Band.Keyed.Lifted.starts_banded enc mat H E g N A.shadow pk) full pre R r
    refine ⟨b, fun i => (s i).2, ?_, fun i => (s i).1, o₃, fun g => ⟨(t g).1, (u g).2⟩⟩
    have := summed (NG := NG) (y := fun _ => 0) (c := NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299))
      (fun g => (u g).1) fun g => (t g).2
    simp only [add_zero] at this
    unfold free keyTerms gains
    exact this
theorem onTypes : OnTypes := by
  intro w full p π _ _ _ _ enc mat H E A NG N L a q d h r pre R c₁ c₂ c₃ hp hT hr he hL caps ha term
  obtain ⟨b, s, k, c⟩ := pieces w full enc mat H E A NG N L a q d h r pre R c₁ c₂ c₃ hp hT hr he hL caps ha
  refine ⟨b.trans (add_le_add ?_ (rooted_mono p a (by positivity) k)), c⟩
  have two {x y y' z z' s : ℝ} (u : |y - y'| ≤ s) (v : |z - z'| ≤ s) : x + (y - z) ≤ x + (y' - z') + 2 * s := by linarith [abs_le.1 u, abs_le.1 v]
  exact two (s False) (s True)
theorem twin_family (κ) : Bytes.both (fun k x => label x.1 (counter k (write x))) (forParties p (prims κ)) =
    (⟨Dig × Dig, unif _, twin⟩ : Family fun _ : Bytes ⊕ Bytes => Block).mapped (Sum.map write write) joint := by
  have pair {K K' : Type} [Fintype K] [Nonempty K] [Fintype K'] [Nonempty K'] : ((unif K).bind fun k => (unif K').map (k, ·)) = unif (K × K') := by
    ext ⟨a, b⟩
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
    rw [tsum_eq_single a (fun c hc => by simp [Ne.symm hc]), tsum_eq_single b (fun c hc => by simp [Ne.symm hc])]
    simp [ENNReal.mul_inv]
  unfold Bytes.both forParties family Family.mapped
  simp only [pair]
  congr 1
  funext k z
  cases z <;> rfl
theorem onBytes : OnBytes := by
  intro w full p κ H E Ends A NG N L a b G q d h r pre R hp caps hs a' h' n enc mat B D key
  obtain ⟨u, v, x⟩ := Bytes.Main.unforgeable w p κ H E Ends A Dig (fun k x => label x.1 (counter k (write x))) (forForgers p _) (forParties p _)
    NG N L a b G q d h hp caps hs
  obtain ⟨ok, -, hT, hr, -, -, hL⟩ := hp
  have y (k) := pieces w full enc mat H E (B k) NG N L a' q d h' r pre R coded.2.2.1 coded.2.2.1 coded.2.2.1 ok hT hr Party.Bridge.enc_injective hL (x k).1 (x k).2.1
  have j := near_prf A ((Bytes.translating (p := p) κ H E w Ends).comp (parties enc mat H E w NG N)) (serviceCode p _ False) twin (m := joint)
    (by rintro (x | x); exacts [Finite.of_fintype x.1.Out, finite_typed x])
    (coded.2.2.2.1.sumMap (coded.2.1 p (prims κ) coded.2.2.1 coded.2.2.1 coded.2.2.1).1)
    (by rintro (x | x); exacts [close_label x.1 inferInstance inferInstance, close_typed x]) v
  have same (k) : Bytes.keyPart κ H E w (B k) (forForgers p _) NG N L a' h' = free enc mat H E w (B k) (forForgers p _) NG N L a' h' := by cases w <;> rfl
  have up : (𝔼 k, Bytes.keyPart κ H E w (B k) (forForgers p _) NG N L a' h') ≤ key := expect_le_expect fun k _ => (same k).trans_le (y k).2.2.1
  refine ⟨?_, (expect_nonneg fun k _ => Bytes.Main.keyPart_nonneg κ H E w (B k) _ NG N L a' q d h' hL (x k).1 (x k).2.1).trans up, j.1,
    fun k => ⟨(x k).1, (y k).2.2.2⟩⟩
  refine u.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (add_le_add (add_le_add (expect_le_expect fun k _ => ?_) ?_)
    (rooted_mono p a' (by positivity) up)) _)) _)
  · have one {x y z z' s : ℝ} (v : |z - z'| ≤ s) : x + (y - z) - y ≤ x - z' + s := by linarith [abs_le.1 v]
    exact one ((y k).2.1 True)
  · exact (congrArg (fun F => told Env.closed A _ F _ _) (twin_family κ)).trans_le (sub_le_iff_le_add'.1 (le_of_abs_le j.2))
theorem claim : Claim := ⟨coded, share, singles, byPlace, onTypes, onBytes⟩
/-- Both families have the form of `ByPlace`, and the keyed hash is SHA3-512. -/
example : counter = fun k x i => hashed k (placed x i) := rfl
example (k x i) : twin k x i = Sum.elim (hashed k.1) (hashed k.2) (Sum.map (placed · i) (placed · i) x) := by cases x <;> rfl
example : Function.Injective (Function.uncurry fun (x : Bytes ⊕ Bytes) i => Sum.map (placed · i) (placed · i) x) := by
  rintro ⟨x | x, i⟩ ⟨y | y, j⟩ h <;> first | cases @placed_injective (x, i) (y, j) (by simpa using h); rfl | cases h
example (k y) : List.ofFn (hashed k y) = Fips204.Keccak.sha3 64 (List.ofFn k ++ y) := (Fips204.Keccak.sha3_form ..).symm
/-- The bound on bytes meets `Sized`. -/
example (w full p κ H E Ends A NG N L a b G q d h r pre R hp caps hs c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁) :=
  have u := onBytes w full p κ H E Ends A NG N L a b G q d h r pre R hp caps hs
  Bytes.Main.sized p κ _ _ _ a b G q d h c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ u.2.1 u.1
/-- The engine's bounds on ideal links, at SHAKE256 on the written code. -/
example (p H E A A' NG N q d n) := Prf.Main.joined p H E Dig Bytes _ (prefixed fun x i => Fips204.Keccak.shake256 x i) write write A A' NG N q d n
  (coded.1 p).1 (coded.1 p).2
end Gyre.Prf.Words.Main
