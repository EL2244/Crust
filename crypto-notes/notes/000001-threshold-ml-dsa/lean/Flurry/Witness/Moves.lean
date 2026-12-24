import Flurry.Proof.Base
import Flurry.Statement.Setup
/-! # The game takes the requests that it names

The honest runs of this folder follow one key and one request. A bound survives each further test that such a run passes. The claims here
hold on each history, over code for the secret parts that never refuses. -/
noncomputable section
namespace Flurry.Wit.Moves
open Common Classical Finset Function
variable {G : Setting}

/-- Secret parts that call nothing and refuse nothing. Answer gives `z`. -/
def willing (z : Share) : Code G Unit (fun _ : Empty => Unit) where
  g x _ := pure x.law.support_nonempty.some
  h _ _ := pure 0
  note _ _ s := s
  offer _ _ _ := pure 0
  «open» _ _ _ := pure 0
  keep _ _ _ _ _ _ := pure 0
  enter _ _ _ _ _ _ _ := pure 0
  commit _ _ := pure 0
  reveal _ _ _ _ _ := pure 0
  answer _ _ _ _ _ _ _ _ := pure z
  give _ _ _ _ := pure 0
  take _ _ _ _ _ := pure True
/-- The request gets a reply. -/
def Taken (m : Mem G) (x : Call G) : Prop := ∀ z rho A, Leaves (·.1.isSome) ((step (willing z) rho A x).run (m, ()))
/-- An honest party offers as often as asked. An offer opens with each set of `T` or more makers, corrupt ones too, while fewer than `U` have opened.
A key gives tokens as often as asked. -/
def Makes : Prop := ∀ (G : Setting) (m : Mem G), (∀ grp, ∀ i ∉ G.C, Taken m (.offer grp i)) ∧
  (∀ o e sum, ∀ a ∈ m.offers o, a.grp = e.grp → a.i ∈ e.D → G.T ≤ #e.D → a.sent.1 = e.ds a.i → m.opened.length < G.U → Taken m (.open o e sum)) ∧
  ∀ κ, (m.keys κ).isSome → Taken m (.commit κ)
/-- A free token binds each message, also one that was bound before, for each set of `T` or more makers, corrupt ones too, if the budget covers the reserve. -/
def Binds : Prop := ∀ (G : Setting) (m : Mem G) κ τ salt S L sum msg, ∀ k ∈ m.keys κ, ∀ a ∈ m.tokens τ, k.done.isSome → k.checked → G.T ≤ #S →
  S ⊆ k.D → k.i ∈ S → a.key = κ → a.bound = none → a.cm = L k.i → (∀ j, charge (G.P * 2 ^ 32) (#S - G.T + 1) ≤ k.budget j) →
  Taken m (.reveal κ τ salt S L sum msg)
/-- An honest maker enters again after a restart, and a checked key gives each amount up to its budget. -/
def Restarts : Prop := ∀ (G : Setting) (m : Mem G), (∀ grp r ds sum v, ∀ i ∉ G.C, i ∈ r.D → G.T ≤ #r.D → Taken m (.enter grp i r ds sum v)) ∧
  ∀ κ j nu γ, ∀ k ∈ m.keys κ, k.checked → (∀ l, γ ≤ k.budget l) → Taken m (.give κ j nu γ)
/-- With one honest party before one corrupt party, the list encapsulates to the key that the adversary names and takes its identity key. At the
threshold 1 the vouch of one of the two makers is a certificate. -/
def Names : Prop := ∀ (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) T U P π1 π2 piece row,
  let G : Setting := ⟨2, T, U, P, {1}, π1, π2, piece, row⟩
  ∀ (S : Setup.Strings G K) h (d : Setup.Desk G I K), (∀ strict ek own vk' ek', d.h = none → d.signed = [] →
    let p := (Setup.host S strict ek own (.list h vk' ek')).run d
    (∃ k, p = .ask (.inr (.encaps h (0 : Fin 2) (1 : Fin 2) (ek' (1 : Fin 2)))) k) ∧ Leaves (·.2.vk (1 : Fin 2) = vk' (1 : Fin 2)) p) ∧
  ∀ w (o : Setup.Output G I w), d.h = some h → T = 1 → o.V = {(0 : Fin 2)} → o.f.r.D = univ → (∀ k m s, I.verify k m s = pure True) →
    Leaves (·.1.isSome) ((Setup.certified S o).run d)

theorem leaves_pure {Z α : Type} {V : Z → Type} (P : α → Prop) (a : α) : Leaves (V := V) P (pure a) ↔ P a := Iff.rfl
theorem makes : Makes := fun G m => by
  refine ⟨fun grp i hi z rho A => ?_, fun o e sum a ha b c d f g z rho A => ?_, fun κ h z rho A => ?_⟩
  · simp [step, act_run_bind, hi, willing, leaves_pure]
  · simp [step, act_run_bind, Option.mem_def.1 ha, b, c, d, f, g, willing, leaves_pure, Code.callG]
  · obtain ⟨k, h⟩ := Option.isSome_iff_exists.1 h
    simp [step, act_run_bind, h, willing, leaves_pure]
theorem binds : Binds := fun G m κ τ salt S L sum msg k hk a ha d c t s i e b l w z rho A => by
  obtain ⟨v, d⟩ := Option.isSome_iff_exists.1 d
  have mu (pk) : muOf (willing (G := G) z).callH pk msg () = pure (take 64 0, ()) := rfl
  have sd (m τ k a ct) : (willing (G := G) z).reveal m τ k a ct = pure 0 := rfl
  norm_num at w
  simp [step, act_run_bind, Option.mem_def.1 hk, Option.mem_def.1 ha, d, c, t, s, i, e, b, l, w, mu, sd, leaves_pure]
theorem restarts : Restarts := fun G m => by
  refine ⟨fun grp r ds sum v i hi a b z rho A => ?_, fun κ j nu γ k hk c l z rho A => ?_⟩
  · simp [step, act_run_bind, hi, a, b, willing, leaves_pure, Code.turns, Code.callG]
  · simp [step, act_run_bind, Option.mem_def.1 hk, c, l, willing, leaves_pure]
theorem names : Names := by
  intro I K T U P π1 π2 piece row G S h d
  refine ⟨fun strict ek own vk' ek' a b => ?_, fun w o a t v e ok => ?_⟩
  · simp [Setup.host, act_run_bind, a, b, G, each, Setup.ext, Setup.signs, call]
    exact ⟨⟨_, rfl⟩, fun _ _ => by simp [Prog.bind, Leaves]⟩
  · simp [Setup.certified, Setup.passes, act_run_bind, a, t, v, e, ok, G, each]
    simp [pure, Prog.via, bind, Prog.bind, Leaves]
end Flurry.Wit.Moves
