import Aggregate.Statement.QuantumLattices
import Aggregate.Proof.QuantumServe
import Aggregate.Proof.Streams
/-! Module-LWE with samples read in superposition. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Digest.Family Lazy Lazy.Proof
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {I I' E E' C κ X Place Q α : Type} {R : Q → Type} {p : Params}

theorem gap_congr {S : Type} [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype I] [Fintype E] [Nonempty E]
    (make : S → C → E) {a b : Prog I (fun _ => E) Prop} (h : ∀ T, wp (onTable a T) ind = wp (onTable b T) ind) :
    Lazy.gap make a = Lazy.gap make b := by
  simp only [Lazy.gap, onDemand_unif, onDemand_eq make, h]

/-! ## Classical reads -/
theorem listed [Fintype I] : Listed p I := fun _ => lwe_eq _
theorem pruned {o : Q → Bool} {a : Prog Q R α} {n} (h : Law.Calls o a n) : ∃ b, Alike a b ∧ b.Calls o n := by
  induction a generalizing n with
  | ret x => exact ⟨_, .ret x, trivial⟩
  | draw μ k ih =>
    obtain ⟨x₀, h₀⟩ := μ.support_nonempty
    choose b hb hc using fun x : μ.support => ih x (h x x.2)
    refine ⟨.draw μ fun x => if hx : x ∈ μ.support then b ⟨x, hx⟩ else b ⟨x₀, h₀⟩, .draw μ fun x hx => ?_, fun x => ?_⟩
    · rw [dif_pos hx]; exact hb ⟨x, hx⟩
    · dsimp only; split_ifs <;> exact hc _
  | ask x k ih =>
    choose b hb hc using fun r => ih r (h.2 r)
    exact ⟨.ask x b, .ask x hb, h.1, hc⟩
theorem calls_shadow {S : Regs} {t : Tree S Q R α} {o ok q n} (c : t.Caps o ok q 0 n) (ψ) : Law.Calls o (t.shadow ψ) n := by
  induction t generalizing n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) ψ
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r) ψ⟩
  | act m op k ih => exact fun i _ => ih i (c.2 i) _
  | layer l f k ih => exact absurd c.2.2.1 (by simp)
theorem classical [Fintype I] : OnFew p I := fun A j m hA => by
  obtain ⟨b, hb, hc⟩ := pruned (calls_shadow (hA.2 ()) A.start)
  have s : Same (A.shadow ()) b := same_of_alike hb
  refine (gap_congr _ fun T => Same.wp' (Same.via' s _) _).trans ((fewSamples b m hc).trans (congrArg _ (funext fun z => ?_)))
  exact congrArg (fun μ : Unit → PMF (Prop × Unit) => (fun b => decide b) <$> (PMF.pure ()).bind fun s => (μ s).map Prod.fst)
    (funext fun u => (Same.bind' (Same.serve' s _ _) (fun _ => Same.refl' _) _ _ u).symm)

/-! ## Relays -/
variable [Fintype I] [Fintype C] [Nonempty C] {first : PMF κ} {ans : κ → I → Prog (I' ⊕ I) (Two (fun _ => E') fun _ => C) E}
  {k : Keyed fun _ : I => C} {A : Test I E} {t e m j w : ℕ}
/-- The test inside the code, with its coins from `k`. -/
def relay (first : PMF κ) (ans : κ → I → Prog (I' ⊕ I) (Two (fun _ => E') fun _ => C) E) (k : Keyed fun _ : I => C)
    (A : Test I E) : Test I' E' := k.serves (A.inside (relaying first ans))
theorem code_run {G : Type} {RG : G → Type} (ans : κ → I → Prog G RG E) (a : Unit → Prog I (fun _ => E) Prop) :
    (relaying first ans).run a () = .draw first fun x => (a ()).via (ans x) := by
  refine congrArg (Prog.draw first) (funext fun x => ?_)
  simp only [pure_eq, ret_bind, bind_eq, map_eq]
  induction a () with
  | ret r => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask i f ih => simp only [serve_ask, Prog.via, bind_assoc', ret_bind, ih]
theorem plain_serve {G : Type} {RG : G → Type} {ans : κ → I → Prog G RG E} {P : ∀ {β : Type}, Prog G RG β → Prop}
    (ret : ∀ {β : Type} (b : β), P (.ret b)) (map : ∀ {β : Type} x i (g : E → β), P ((ans x i).bind fun r => .ret (g r)))
    {β : Type} {f : Prog I (fun _ => E) β} (hf : Law.Plain (fun _ => true) f 1) (x : κ) :
    P (Prod.fst <$> f.serve (relaying first ans).host x) := by
  cases f with
  | ret b => exact ret b
  | draw μ g => exact hf.elim
  | ask i g =>
    have : ∀ r, ∃ b, g r = .ret b := fun r => by
      have := hf.2.2 r
      cases h : g r with
      | ret b => exact ⟨b, rfl⟩
      | draw μ g => rw [h] at this; exact this.elim
      | ask i g => rw [h] at this; exact absurd this.2.1 (by simp)
    choose b hb using this
    simpa only [serve_ask, map_eq, bind_assoc', ret_bind, hb, serve_ret] using map x i b
omit [Fintype C] [Nonempty C] in
theorem relay_caps (hA : A.Caps (fun _ => true) 1 t e m) (hp : ∀ x i, Law.Plain (fun _ => true) (ans x i) j)
    (hc : ∀ x i, (ans x i).Calls Sum.isLeft w) : (relay first ans k A).Caps (fun _ => true) w t e (w * m) :=
  caps_serves (c' := Sum.isLeft) (ok := fun f => Law.Plain (fun _ => true) f j ∧ Law.Calls Sum.isLeft f w) k
    (caps_inside (n := 0) A (relaying first ans) hA (fun _ => ends_true _) (fun _ _ _ => trivial)
      (fun i x => law_calls (calls_mono (calls_bind (b := 0) (hc x i) fun _ => trivial) (by simp))) (fun _ _ _ => trivial)
      fun f x hf => plain_serve (P := fun f => Law.Plain (fun _ => true) f j ∧ Law.Calls Sum.isLeft f w)
        (fun _ => ⟨trivial, trivial⟩) (fun x i g => ⟨(plain_map g).2 (hp x i),
          law_calls (calls_bind (b := 0) (hc x i) fun _ => trivial)⟩) hf x)
    (fun _ => rfl) fun g _ hf => plain_side (fun _ _ => rfl) g hf.1 hf.2
omit [Fintype C] [Nonempty C] in
theorem relay_open (hA : A.Caps (fun _ => true) 1 t e m) (hp : ∀ x i, Law.Plain (fun _ => true) (ans x i) j) :
    (A.inside (relaying first ans)).Caps (fun _ => true) j t e (j * m) :=
  have pw : Law.Pointwise (fun _ => true) (fun _ => true) j (relaying first ans).host := fun i x _ => ⟨_, hp x i, rfl⟩
  caps_inside (n := 0) A _ hA (fun _ => ends_true _) (fun _ _ _ => trivial)
    (fun i x => by simpa using ((plain_map _).2 (hp x i)).calls) (fun _ _ _ => trivial)
    fun f x hf => (_root_.Quantum.plain_served pw hf x).mono (by omega)
/-- The lower table answered from `z`. -/
def lower (z : I' → E') : (x : I' ⊕ I) → Prog (Empty ⊕ I) (Two (fun _ => Unit) fun _ => C) (Two (fun _ => E') (fun _ => C) x)
  | .inl i => .ret (z i) | .inr i => call (Sum.inr i)
theorem relay_mean (hA : A.Caps (fun _ => true) 1 t e m) (hp : ∀ x i, Law.Plain (fun _ => true) (ans x i) j)
    (h1 : ∀ z x i, Law.Plain Sum.isRight ((ans x i).via (lower z)) 1) (hk : k.Wise (2 * t + m)) (z : I' → E') (f) :
    wp (onTable ((relay first ans k A).shadow ()) z) f =
      wp (onTable (.draw first fun x => aside (fun _ => unif C) ((A.shadow ()).via (ans x))) z) f := by
  let c := relaying first fun x i => (ans x i).via (lower z)
  have pw : Law.Pointwise (fun _ => true) Sum.isRight 1 c.host := fun i x _ => ⟨_, h1 z x i, rfl⟩
  have caps : (A.inside c).Caps Sum.isRight 1 t e (1 * m + 0) :=
    caps_inside A c hA (fun _ => ends_true _) (fun _ _ _ => trivial) (fun i x => ((plain_map _).2 (h1 z x i)).calls)
      (fun _ _ _ => trivial) fun f x hf => _root_.Quantum.plain_served pw hf x
  have key := keyed_mean (a := fun _ => false) (j := 1) k (right_eq ▸ caps :) (fun _ => rfl) (by simpa using hk)
    (fun x (_ : Unit) => x.elim) (fun _ _ h => by cases h) () () fun r => f r.1
  have low (g : I → C) : wp (((A.inside c).shadow ()).via (side g)) f =
      ∑' x, first x * wp ((A.shadow ()).via fun i => (ans x i).via fun | .inl i => .ret (z i) | .inr i => .ret (g i)) f := by
    rw [Same.wp' (Same.via' (inside_same A c hA pw ()) _), code_run, via_draw, wp_draw]
    simp only [Lazy.Proof.via_via]
    refine tsum_congr fun x => congrArg (fun h => _ * wp (Prog.via h _) f) (funext fun i => congrArg (Prog.via · _) ?_)
    funext y; cases y <;> rfl
  simp only [shadow_serves, closed_serve, wp_bind, wp_ret, wp_draw, low] at key
  rw [relay, shadow_serves, onTable, via_draw, wp_draw, tsum_congr fun κ => congrArg _ (Same.wp' (Same.via' (Same.via'
    (inside_same A (relaying first ans) (a := fun _ => true) hA (fun i x _ => ⟨_, hp x i, rfl⟩) ()) _) _) f)]
  simp only [code_run, onTable, via_draw, wp_draw, Lazy.Proof.via_via, aside_via, aside_closed]
  refine Eq.trans (tsum_congr fun κ => congrArg _ (tsum_congr fun x => ?_)) (key.trans ?_)
  · refine congrArg (fun h => _ * wp (Prog.via h _) f) (funext fun i => congrArg (Prog.via · _) ?_)
    funext y; cases y <;> rfl
  · simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => tsum_congr fun g => (mul_left_comm _ _ _).trans ?_
    refine congrArg (fun h => _ * (_ * wp (Prog.via h _) f)) (funext fun i => congrArg (Prog.via · _) ?_)
    funext y; cases y <;> rfl

/-! ## The lattice digests -/
variable [Fintype Place]
theorem plain_bind {o : Q → Bool} {β : Type} {a : Prog Q R α} {g : α → Prog Q R β} {i j : ℕ} (ha : Law.Plain o a i)
    (hg : ∀ y, Law.Plain o (g y) j) : Law.Plain o (a.bind g) (j + i) := by
  induction a generalizing i with
  | ret y => exact (hg y).mono (Nat.le_add_right _ _)
  | draw μ f ih => exact ha.elim
  | ask x f ih => exact ⟨ha.1, by have := ha.2.1; omega, fun r => (ih r (ha.2.2 r)).mono (by have := ha.2.1; omega)⟩
theorem plain_each {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Law.Plain o (f i) 1) :
    Law.Plain o (each n f) n := by
  induction n with
  | zero => trivial
  | succ n ih => exact (plain_bind (hf 0) fun _ => plain_bind (j := 0) (ih fun i => hf _) fun _ => by trivial).mono (by omega)
theorem mixing_caps {A : Test Place (KeyMatrix p)} (hA : A.Caps (fun _ => true) 1 t e m) (r) :
    (A.inside (mixing p r)).Caps (fun _ => true) (1 + p.width) t e ((1 + p.width) * m) := by
  refine relay_open hA fun x β => ?_
  refine plain_bind (plain_each fun _ => ?_) fun _ => ?_ <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem writing_caps (write : X → E → X) {A : Test Place X} (hA : A.Caps (fun _ => true) 1 t e m) :
    (A.inside (writing write)).Caps (fun _ => true) 2 t e (2 * m) := by
  refine relay_open hA fun x β => ?_
  exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
theorem mixer_caps {A : Test Place (KeyMatrix p)} (hA : A.Caps (fun _ => true) 1 t e m) (r k) :
    (mixer p r k A).Caps (fun _ => true) p.width t e (p.width * m) := by
  refine relay_caps (j := 1 + p.width) hA (fun x β => ?_) fun x β => ?_
  · refine plain_bind (plain_each fun _ => ?_) fun _ => ?_ <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · exact calls_bind (b := 0) (calls_each fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem writer_caps (write : X → E → X) {A : Test Place X} (hA : A.Caps (fun _ => true) 1 t e m) (k) :
    (writer write k A).Caps (fun _ => true) 1 t e m := by
  have : (writer write k A).Caps (fun _ => true) 1 t e (1 * m) := by
    refine relay_caps (j := 2) hA (fun _ _ => ?_) fun _ _ => ?_
    exacts [⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  rwa [one_mul] at this
theorem mixer_eq {A : Test Place (KeyMatrix p)} {k} (hA : A.Caps (fun _ => true) 1 t e m) (hk : k.Wise (2 * t + m)) (r) :
    qlwe p (mixer p r k A) = Lazy.lwe p (mix p r (A.shadow ())) ∧
      (mixer p r k A).Caps (fun _ => true) p.width t e (p.width * m) := by
  refine ⟨gap_congr _ fun z => relay_mean (j := 1 + p.width) hA (fun x β => ?_) (fun z x β => ?_) hk z ind,
    relay_caps (j := 1 + p.width) hA (fun x β => ?_) fun x β => ?_⟩
  · refine plain_bind (plain_each fun _ => ?_) fun _ => ?_ <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · simp only [bind_eq, via_bind]
    rw [via_each _ _ (fun c => z (β, c)) fun c => by rw [Lazy.Proof.via_call]; rfl]
    exact ⟨rfl, one_pos, fun _ => trivial⟩
  · refine plain_bind (plain_each fun _ => ?_) fun _ => ?_ <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · exact calls_bind (b := 0) (calls_each fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem familyHides : FamilyHides Place p t e m := fun _ _ hA hk =>
  ⟨(family_hides (Digest.Main.familyHides p) _).trans_eq (Finset.sum_congr rfl fun r _ => (mixer_eq hA hk r).1.symm),
    fun r => (mixer_eq hA hk r).2⟩
theorem writer_eq [Fintype X] [Nonempty X] (write : X → E → X) {A : Test Place X} {k} (hA : A.Caps (fun _ => true) 1 t e m)
    (hk : k.Wise (2 * t + m)) : (∀ G, wp (onTable ((writer write k A).shadow ()) G) ind = wp (onTable
      (aside (fun _ : Place => unif X) ((A.shadow ()).via fun β => do
        let G ← call (R := Two _ _) (.inl β); pure (write (← call (R := Two _ _) (.inr β)) G))) G) ind) ∧
      (writer write k A).Caps (fun _ => true) 1 t e m := by
  refine ⟨fun G => (relay_mean (j := 2) hA (fun _ _ => ?_) (fun _ _ _ => ?_) hk G ind).trans ?_,
    one_mul m ▸ relay_caps (j := 2) hA (fun _ _ => ?_) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
  · exact ⟨rfl, one_pos, fun _ => trivial⟩
  · simp only [onTable, via_draw, wp_draw, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
attribute [local irreducible] Digest.plant in
theorem streamsHide : StreamsHide Place p t e m :=
  ⟨fun S _ k _ hA hk hk' => have w := writer_eq S.write hA hk'
    ⟨((Streams.Proof.gap_written S _).trans (gap_congr _ fun G => (w.1 G).symm)).trans_le (familyHides _ k w.2 hk).1, w.2⟩,
  fun _ k _ hA hk hk' => have w := writer_eq (E := KeyMatrix module) Digest.plant hA hk'
    ⟨((streams_gap _).trans (gap_congr _ fun G => (w.1 G).symm)).trans_le (familyHides _ k w.2 hk).1, w.2⟩⟩
end Aggregate.Quantum.Tables
