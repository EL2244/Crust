import Refine.Nilas.Proof.Seeded.Short
import Common.Hops.Reduction
import Common.Hops.Growing
import Nilas.Proof.QuantumCore
/-! # The reduction to the game on fresh bytes keeps a quantum adversary quantum -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code

variable {Y : Setting} (weak : Bool)
theorem back_reads : (back (Y := Y) weak).Reads Move.isOracle Code.Move.isOracle (fun B : Book => (B.shown, B.set))
    (oracleAnswer weak) (max · 1) where
  host s x hx := by
    cases x with
    | stream z => rfl
    | code x => cases x <;> first | rfl | cases hx
    | offer => cases hx
    | commit => cases hx
  weigh t x k hx := by
    cases x with
    | stream z =>
      unfold oracleAnswer fromBook
      dsimp only
      split
      · rcases List.find? _ t.2 with _ | y
        · exact ⟨le_max_right _ _, fun _ => trivial⟩
        · trivial
      · exact ⟨le_max_right _ _, fun _ => trivial⟩
    | code x =>
      cases x <;> try cases hx
      exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | offer => cases hx
    | commit => cases hx
theorem back_steps' : (back (Y := Y) weak).Steps Move.isOracle (Sum.elim Code.Move.isOracle fun _ => true) (fun _ => True) 1 where
  first _ := Law.spends_of_calls (Prog.Calls.pure _ 1).law le_rfl fun _ _ _ => trivial
  host x s hx _ := by
    refine Law.spends_of_calls ((relay_calls weak (fun _ => true) _ 1 1 (fun _ => Bool.toNat_le _) (fun _ => le_rfl) x s).mono
      ?_).law le_rfl fun _ _ _ => trivial
    cases x with
    | stream => simp [Move.isOracle] at hx
    | code x => cases x <;> simp [cost, Code.Move.isOracle]
    | offer => simp [cost, Code.Move.isOracle]
    | commit => simp [cost, Code.Move.isOracle]
  last _ _ _ := (Prog.Calls.pure _ 1).law
theorem back_forwards : Forwards (back (Y := Y) weak) Move.isOracle Code.Move.isOracle := fun x s hx => by
  cases x with
  | stream z =>
    have one : ∀ f : Back Y Fresh, ((∃ c, f = own c) ∨ ∃ y, f = pure y) → (∃ r, (·, s) <$> f = .ret (r, s)) ∨
        ∃ (y : Code.Move Y ⊕ Own) (e : Two Code.Move.Reply (fun _ => Fresh) y = Fresh),
          Sum.elim Code.Move.isOracle (fun _ => true) y = true ∧ (·, s) <$> f = .ask y fun r => .ret (cast e r, s) := by
      rintro _ (⟨c, rfl⟩ | ⟨y, rfl⟩)
      exacts [.inr ⟨.inr c, rfl, rfl, rfl⟩, .inl ⟨y, rfl⟩]
    refine one (oracleAnswer weak (s.shown, s.set) (.stream z)) ?_
    unfold oracleAnswer fromBook
    dsimp only
    split
    · rcases List.find? _ s.set with _ | y
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
    · exact .inl ⟨_, rfl⟩
  | code x =>
    cases x <;> try cases hx
    next z => exact .inr ⟨.inl (.point z), rfl, rfl, rfl⟩
  | offer => cases hx
  | commit => cases hx
theorem small_seeded : Hop.Small (Move.isOracle (Y := Y)) Move.Reply :=
  small_of_kinds (Fresh :: Nilas.kinds Y.P) (by simp only [Nilas.kinds, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      cases x with
      | stream => exact List.mem_cons_self
      | code x =>
        cases x <;> try cases hx
        next z => exact List.mem_cons_of_mem _ (Nilas.Layers.kinds_point (P := Y.P) (I := Y.I) z)
      | offer => cases hx
      | commit => cases hx
theorem small_code : Hop.Small (Code.Move.isOracle (Y := Y)) Code.Move.Reply :=
  small_of_kinds (Nilas.kinds Y.P) (by simp only [Nilas.kinds, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      cases x <;> try cases hx
      next z => exact Nilas.Layers.kinds_point (P := Y.P) (I := Y.I) z
theorem relay_calls' (x : Move Y) (B : Book) :
    (relay weak x B).Calls (onBelow (!Code.Move.isOracle ·)) (cost (fun z => !z.isOracle) 0 0 x) :=
  relay_calls weak (fun _ => false) _ 0 0 (fun _ => le_rfl) (fun _ => le_rfl) x B
theorem uniform_cells : Uniform (fun _ : Own => unif Fresh) [Fresh] :=
  ⟨fun _ => ⟨(inferInstance : Fintype Fresh), (inferInstance : Nonempty Fresh), rfl⟩, fun _ => List.mem_singleton.2 rfl⟩
theorem backReduces : BackReduces := fun Y weak =>
  Hop.grows _ _ _ _ _ _ _ _ _ (back (Y := Y) weak) Move.isOracle Code.Move.isOracle (fun B : Book => (B.shown, B.set))
    Slim (oracleAnswer weak) [Fresh] (max · 1) (· + 2) 1 (back_reads weak) (fun A N i h => by
      simpa using counted_grow (L := back weak) (data := fun B : Book => (B.shown, B.set)) (ans := oracleAnswer weak) (fits := Slim)
        (fun (B : Book) k => Tidy weak B k) (back_steps' weak) (fun _ => tidy_start)
        (fun x _ _ hx h => tidy_relay x hx h) (fun _ _ _ l _ h => h.short l) A N i h)
    uniform_cells small_seeded small_code (.inr (.inr ⟨back_forwards weak, le_rfl⟩))

/-! ## The composed bounds -/
theorem seededAtRows_of (hc : Carried) (hs : Code.SecureAtRows) : SeededAtRows := by
  intro Y C weak n q qS U w qI A ok hI hS hM hq hcalls hU B
  obtain ⟨h1, h2⟩ := hc Y C weak n q qS U w A ok hS hM hq
  have h3 := (hs Y C n qS U w qI ok hI).1 _ _ h2 hcalls hU
  refine h1.trans ?_
  rw [two_mul (n : ENNReal), ENNReal.add_div (a := (n : ENNReal)), ← add_assoc]
  gcongr
theorem seededRules_of (hc : CarriedRules) (hs : Code.SecureRules) : SeededRules := by
  intro Y C weak n qS U w qI A v ok hI hS hM hv μ hX hE
  obtain ⟨h1, h2, h3⟩ := hc Y C weak n qS U w A v ok hS hM hv hX hE
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, by finiteness⟩)
    (hs Y C n qS U w qI _ _ ok hI h2 h3)
  exact le_trans h1 (add_le_add (Real.sqrt_le_sqrt (add_le_add h4 le_rfl)) le_rfl)
end Refine.Nilas.Seeded
