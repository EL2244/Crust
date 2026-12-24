import Refine.MoulinMajorityFull.KeyOnly.Stock.Proof.Formats
import Refine.MoulinMajorityFull.KeyOnly.Proof.Values
import Refine.MoulinMajorityFull.Stock.Witness.Idle
/-! # The circuits around an attacker that makes no call

The forger then names a signature with an empty commitment hash, which no verifier accepts. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly.Idle
open Classical Common KeyOnly Stock Shared.Games Moulin.Proof Shared.Gauss.Tidy Formats
variable {G : Setup} (k : Kit G) (N : ℕ) (o : Stock.Forgery G)

theorem front_eq : trimmedFront k N false (reading (Stock.idle o)) = front k 0 (adversary k N (reading (Stock.idle o))) := by
  have c : o.read.Counts false := Stock.decoded_hints _
  have e : (fun i => Named.trim false <$> reading (Stock.idle o) i) = reading (Stock.idle o) := funext fun i => by
    show Common.Prog.ret (Named.trim false o.read) = Common.Prog.ret o.read
    rw [Named.trim, if_pos c]
  rw [trimmedFront, adversaryBy, ← run_map, e]; rfl
theorem forger_quiet (C : Box.Caps) (D3 : IdealSigner.Caller) (h3 : ∀ i, Stock.Only none' (fun x => x.forgery = none) (D3 i)) (i) :
    Stock.Only (fun _ => True) (fun x => x.2.ct = []) (MoulinMajority.KeyOnly.forger C D3 i) := by
  have h4 (ω i) : Stock.Only none' (fun x => x.1 = none) ((MoulinMajority.KeyOnly.toCoreAt C ω).run D3 i) :=
    Stock.Only.run _ (fun _ => True) h3 i trivial (fun _ _ h => h.elim) fun a _ h _ => by
      show a.forgery.bind _ = none
      rw [h]; rfl
  intro ω
  exact Stock.Only.run _ (fun _ => True) (h4 ω) _ trivial (fun _ _ h => h.elim) fun a _ h _ => by
      show (a.1.getD _).2.ct = []
      rw [h]; rfl
theorem inner_quiet (κ : ℕ) (D : Adversary G Win) (h1 : ∀ i, Stock.Only none' (fun w => ∃ no m σ, w = .forged no m σ) (D i)) (i) :
    Stock.Only none' (fun x => x.forgery = none) (MoulinMajority.KeyOnly.inner G false κ D i) := by
  unfold MoulinMajority.KeyOnly.inner
  have h1' (i) : Stock.Only none' (fun w => (∃ no m σ, w = .forged no m σ) ∨ ∃ no x, w = .key no x) (MoulinMajority.KeyOnly.trim false <$> D i) :=
    Stock.Only.bind (fun w h => by
      show (∃ no m σ, MoulinMajority.KeyOnly.trim false w = _) ∨ ∃ no x, MoulinMajority.KeyOnly.trim false w = _
      unfold MoulinMajority.KeyOnly.trim; split_ifs
      · exact .inl h
      · exact .inr ⟨_, _, rfl⟩) (h1 i)
  have h2 (i) : Stock.Only none' (fun x => x.forgery = none) ((simulator G).run (fun i => MoulinMajority.KeyOnly.trim false <$> D i) i) :=
    Stock.Only.run (simulator G) (fun z : GameState G => z.2.stored = []) h1' i rfl (fun _ _ h => h.elim) (by
      rintro _ s (⟨no, m, σ, rfl⟩ | ⟨no, x, rfl⟩) hs
      · show (s.2.stored[no]?.map _) = none
        rw [hs]; rfl
      · exact rfl)
  exact Stock.Only.run (Reduction.oneKey G.caps κ) (fun _ => True) h2 i trivial (fun _ _ h => h.elim) fun a _ h _ => by
      show a.forgery.bind _ = none
      rw [h]; rfl
theorem tidy_of {Q α : Type} {R : Q → Type} {E : α → Prop} : ∀ {p : Common.Prog Q R α}, Only (fun _ => True) E p → Tidy' (fun _ => True) E p
  | .ret _, h => h
  | .draw _ _, h => fun b => tidy_of (h b)
  | .ask _ _, h => ⟨trivial, fun r => tidy_of (h.2 r)⟩
structure Blank {Q : Type} {R : Q → Type} (F : Shows → Common.Prog Q R (Bytes × Sig)) : Prop where
  out : ∀ i, Tidy' (fun _ => True) (fun x => x.2.ct = []) (F i)
theorem blank_of {F : Ladder.KeyOnly .rom} (h : ∀ i, Only (fun _ => True) (fun x => x.2.ct = []) (F i)) : Blank F := ⟨fun i => tidy_of (h i)⟩
theorem over_blank (κ : ℕ) (B : ByteAdversary G (Approvals.LayerOutput G (End G)))
    (hB : ∀ i, Only none' (fun t => ∃ no m σ, t.2.1.2 = .forged no m σ) (B i)) :
    Blank (MoulinMajority.KeyOnly.forger G.caps (MoulinMajority.KeyOnly.inner G false κ (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i))) := by
  have h := @reduced_quiet G k B hB
  generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) = D at h ⊢
  exact blank_of (forger_quiet G.caps _ (inner_quiet κ D h))
theorem named_blank (κ : ℕ) : Blank (Formats.named k N κ (Stock.idle o)) := by
  have hB := front_idle k N o
  rw [← front_eq] at hB
  unfold Formats.named trimmedIdeal
  generalize trimmedFront k N false (reading (Stock.idle o)) = B at hB ⊢
  exact over_blank k κ B hB
theorem kem_zero : ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N false (reading (Stock.idle o))))) = 0 := by
  have hB := front_idle k N o
  rw [← front_eq] at hB
  exact kem_idle k hB
theorem pr_zero {Q : Type} {R : Q → Type} (E : Env Q R) {p : Common.Prog Q R Prop} (hp : Tidy' (fun _ => True) (¬ ·) p) : E.Pr p = 0 := by
  unfold Env.Pr Env.law
  rw [(PMF.apply_eq_zero_iff _ _).2, ENNReal.toReal_zero]
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image]
  rintro ⟨s, -, y, hy, e⟩
  exact lawWith_leaves (leaves_of hp) s y hy (e ▸ trivial)
theorem refuses (W : Common.World) (ω k m s) (h : s.ct = []) : Tidy' (fun _ => True) (¬ ·) (Common.accepts W.hash ω k m s) := by
  have v : Tidy' (fun _ => True) (¬ ·) (Common.verify W.hash k m s) := by
    refine tidy_bind' (E' := (¬ ·)) (tidy_any' _) fun x _ => tidy_bind' (E' := (¬ ·)) (tidy_any' _) fun y _ e => ?_
    have := congrArg List.length (h.symm.trans e.2)
    rw [Common.take, List.length_take, List.length_ofFn] at this
    exact absurd this (by decide)
  exact tidy_map' (E' := (¬ ·)) (f := fun a : Prop => a ∧ Common.weight s.h ≤ ω) v fun a ha h => ha h.1
theorem Blank.probed {F : Ladder.KeyOnly .rom} (b : Blank F) (pre S) : Blank ((probing pre S).run F) := ⟨tidy_probing b.out pre S⟩
theorem nma_zero {F : Ladder.KeyOnly .rom} (h : Blank F) : World.rom.nma65 true F = 0 :=
  pr_zero _ (tidy_bind' (E' := (¬ ·)) (tidy_any' _) fun _ _ => tidy_bind' (E' := (¬ ·)) (h.out _) fun _ hf => refuses _ _ _ _ _ hf)
theorem euf_zero {F : LowBits.Forger .rom (Bytes × Sig)} (h : Blank F) (L) : World.rom.euf65 false L F = 0 := by
  refine pr_zero _ (tidy_bind' (E' := (¬ ·)) (tidy_any' _) fun k _ => tidy_bind' (E' := (¬ ·))
    (tidy_serve' (Inv := fun _ => True) (fun _ _ _ _ => tidy_any' _) (h.out k.1) _ trivial) fun f hf => ?_)
  exact tidy_map' (E := (¬ ·)) (E' := (¬ ·)) (f := fun a : Prop => a ∧ f.1.1 ∉ f.2.map Prod.fst) (refuses _ _ _ _ _ hf.1) fun a ha h => ha h.1
set_option exponentiation.threshold 600 in
theorem idle_at_circuits : IdleAtCircuits := by
  refine ⟨fun G k N M o ok => ?_, fun G q d h Z adv hq hh hR hZ b => below_of (i := 128) (a := 0) (r := 1.0001 / 2 ^ 41) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) G q d h Z adv hq hh hR hZ fun κ => ⟨(b κ).1, (b κ).2.trans (by positivity)⟩⟩
  intro A
  obtain ⟨e, caps⟩ := Solvers.lifted_caps G _ (Stock.idle o) 0 fun _ => trivial
  obtain ⟨s₀, s₁⟩ := serves (N := N) (M := M) ok caps (e.symm ▸ fun _ => trivial)
  simp only [mul_zero, add_zero] at s₀ s₁
  have adv := Quantum.Lifting.advantages.2.2.2 .rom (fun _ => true) (Quantum.Lifting.advantages.1 _)
  refine ⟨fun z => ?_, fun κ => ⟨fun x => ?_, fun L pre S x => ?_⟩⟩
  · obtain ⟨-, -, kem, -⟩ := Solvers.solvers_named.2 G k N _ stockLast ok fun o s => finCombined_calls _ s
    have u (own) := Algorithms.same_advantage.2.2.2.2 _ _ _ _ (ManyKeys.game k.K (ManyKeys.Hosts k) k.m own) _ _ (s₀ z).2
    have w := kem_zero k N o
    rw [← e, ManyKeys.advantage, front_reading, kem.1, ManyKeys.cca, u, u] at w
    exact w
  · refine (adv.2.2.2.1 _ _ _ _ _ fun i σ g s u => ?_).symm.trans (nma_zero (named_blank k N o κ))
    exact (same_named ok κ _ i σ g s).trans (e ▸ ((s₁ κ).1 x).2 i σ g s u)
  · refine (adv.2.2.2.2.1 _ _ _ fun i σ g s u => ?_).1.symm.trans (euf_zero ((named_blank k N o κ).probed pre S) L)
    exact (same_probing ok κ _ pre S i σ g s).trans
      (e ▸ ((s₁ κ).2 pre S x).2 i σ g s fun x s hx => u x s (by cases x; exacts [rfl, nomatch hx]))
end Refine.MoulinMajorityFull.KeyOnly.Idle
