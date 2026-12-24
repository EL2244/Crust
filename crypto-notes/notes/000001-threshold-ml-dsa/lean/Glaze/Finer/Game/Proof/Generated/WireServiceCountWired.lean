import Glaze.Finer.Game.Proof.Generated.WireServiceCountRun
-- A copy of `Glaze.Game.Proof.Generated.WireServiceCountWired` for cells of 11 bits and more signers.
/-! # One step of a party on signatures and a KEM: its uses of the primitives -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Views (Starts)
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop}

theorem serve₀ {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' 0) (p : Prog Q R α) (s : σ) {n} : (p.serve h s).Calls o' n :=
  (Prog.Calls.serve (k := 0) (fun x s => (hh x s).mono (Nat.zero_le _)) (Prog.Calls.none p 0) s).mono (by omega)
/-- Marks the uses of the primitives that `κ` marks. -/
def uses (κ : Crypt π → Bool) : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π → Bool | .inr y => κ y | _ => false
def signing : Crypt π → Bool | .sign _ => true | _ => false
def opening : Crypt π → Bool | .decaps _ => true | _ => false
def sealing (k : ℕ) (l : Party Γ.ρ) : Crypt π → Bool | .encaps k' l' _ => k' = k ∧ l' = l | _ => false
/-- The command starts key generation. -/
def Begins : Command (types₅ Γ) ⊕ In₆ π → Prop | .inl (.keygen ..) => True | _ => False
/-- The decapsulations that a run may still make. -/
def waits (r : Option (Run Γ.ρ)) : ℕ := if Fresh r then Γ.ρ.N else 0

variable {κ : Crypt π → Bool}
theorem hash₀ (z : Hash₆ Γ) {n} : (ora₆ z : Code₆ π _).Calls (uses κ) n := Prog.Calls.call_zero rfl n
theorem desk₀ (x : Ask₆ π) {n} : (ask₆ x).Calls (uses κ) n := Prog.Calls.call_zero rfl n
theorem crypt₀ {x : Crypt π} (h : κ x = false) {n} : (crypt x).Calls (uses κ) n := Prog.Calls.call_zero (o := uses κ) (x := .inr x) h n
theorem answering_calls {a : _ → Bool} (hv : ∀ l vk m s, κ (.verify l vk m s) = false) (hs : ∀ x m, κ (.sign m) → a (.inr (.sign x)))
    (i keys es sigs y) (w : Wire π) : (answering i keys es sigs y w).Calls (uses κ) (a y).toNat := by
  have key (v l) (w : Wire π) : (if i < l then ora₆ (.inr (.link v i l (w.sent l) (w.got l))) else ora₆ (.inr (.link v l i (w.got l) (w.sent l))) :
      Code₆ π B32).Calls (uses κ) 0 := .ite (hash₀ _) (hash₀ _)
  rcases y with z | (x | ⟨l, x⟩ | ⟨v, U, l, s⟩ | ⟨v, U⟩ | ⟨v, l⟩ | ⟨x, y⟩)
  · exact (hash₀ _).map
  · refine ((Prog.Calls.call _).mono ?_).map
    have := hs x (π.text (i, x))
    show (κ _).toNat ≤ _
    revert this; cases κ _ <;> cases a _ <;> simp
  · refine .map ?_
    exact elim₀ (.pure _ _) fun _ => crypt₀ (hv ..)
  · exact .ite (.pure _ _) (bind₀ (key ..) fun _ => bind₀ (hash₀ _) fun _ => .pure _ _)
  · exact elim₀ (.pure _ _) fun _ => .ite (.pure _ _) (bind₀ (key ..) fun _ => bind₀ (hash₀ _) fun _ => .pure _ _)
  · exact bind₀ (key ..) fun _ => (hash₀ _).map
  · exact (desk₀ _).map

variable (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (s : Inner₆ π test)
theorem wired_signs : Owes (uses signing) (wired test i run x s) (left (s.1.1 run).1 + if Begins x then 8 else 0)
    fun r m => left (r.2.1.1 run).1 ≤ m ∧ ∀ n ≠ run, r.2.1.1 n = s.1.1 n := by
  have inner (keys es sigs y z) (w : Wire π) := (step_owes (test := test) (binds := True) i run y z).serve
    (answering_calls (κ := signing) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) i keys es sigs) w
  refine .free (desk₀ _) fun keys => ?_
  rcases x with (_ | _ | _ | _ | _) | (⟨es, sigs⟩ | sigs | _)
  · refine .branch (fun _ => .free (each₀ fun _ => ?_) fun _ => (inner ..).map fun _ _ h => h) fun _ => .ret ⟨le_rfl, fun _ _ => rfl⟩ (Nat.le_add_right _ _)
    exact .ite (.pure _ _) (crypt₀ rfl).map
  · exact (inner ..).map fun _ _ h => h
  · exact (inner ..).map fun _ _ h => h
  · exact (inner ..).map fun _ _ h => h
  · exact (inner ..).map fun _ _ h => h
  · refine .branch (fun _ => .free (each₀ fun _ => ?_) fun got => ?_) fun _ => .free (.pure _ _) fun got => ?_
    · exact .ite (.pure _ _) (crypt₀ rfl)
    all_goals
      refine (inner ..).seq fun r m h => Owes.map (P := fun r m => left (r.1.2.1 run).1 ≤ m ∧ ∀ n ≠ run, r.1.2.1 n = s.1.1 n)
        (.branch (fun _ => ?_) fun _ => .ret h le_rfl) fun _ _ h => h
      exact ((inner ..).mono (by simpa [Starts] using h.1)).within fun _ _ k => ⟨k.1, fun n e => (k.2 n e).trans (h.2 n e)⟩
  · refine (inner ..).seq fun r m h => ?_
    dsimp only
    split
    · exact .free (desk₀ _) fun _ => .ret h le_rfl
    · exact .ret h le_rfl
  · exact (inner ..).map fun _ _ h => h
/-- With no mark on signatures and checks, the code of `scheme₅` makes no marked call. -/
theorem inner₀ (hv : ∀ l vk m s, κ (.verify l vk m s) = false) (hs : ∀ m, κ (.sign m) = false) (keys es sigs y z) (w : Wire π) {n} :
    (((scheme₅ Γ test).step i run y () z).serve (answering i keys es sigs) w).Calls (uses κ) n :=
  serve₀ (answering_calls (a := fun _ => false) hv (fun _ m h => by simp [hs m] at h) i keys es sigs) _ _
theorem wired_opens : Owes (uses opening) (wired test i run x s) (waits (s.1.1 run).1 + if Begins x then Γ.ρ.N else 0)
    fun r m => waits (r.2.1.1 run).1 ≤ m ∧ ∀ n ≠ run, r.2.1.1 n = s.1.1 n := by
  have free (keys es sigs y z) (w : Wire π) := inner₀ (test := test) (κ := opening) i run (fun _ _ _ _ => rfl) (fun _ => rfl) keys es sigs y z w (n := 0)
  have ends (keys es sigs y z) (w : Wire π) := Views.served (step_leaves (test := test) (binds := True) i run y z) (answering i keys es sigs) w
  have inner (keys es sigs y z) (w : Wire π) (k) := Owes.of_leaves (free keys es sigs y z w) (ends keys es sigs y z w) (n := k) (Nat.zero_add k).le
  have top (r : Option (Run Γ.ρ)) : waits r ≤ Γ.ρ.N := by unfold waits; split <;> omega
  have down {r r' : Option (Run Γ.ρ)} (h : Fresh r → Fresh r') (k) : waits r ≤ waits r' + k := by
    unfold waits; by_cases f : Fresh r <;> simp [f, h]
  have none' {r : Option (Run Γ.ρ)} (h : ¬ Fresh r) (k) : waits r ≤ k := by simp [waits, h]
  refine .free (desk₀ _) fun keys => ?_
  rcases x with (_ | _ | _ | _ | _) | (⟨es, sigs⟩ | sigs | _)
  · refine .branch (fun _ => .free (each₀ fun _ => ?_) fun _ => (inner ..).map fun _ _ h => ⟨h.2 ▸ (top _).trans (by simp [Begins]), h.1.2⟩)
      fun _ => .ret ⟨le_rfl, fun _ _ => rfl⟩ (Nat.le_add_right _ _)
    exact .ite (.pure _ _) (crypt₀ rfl).map
  iterate 4 exact (inner ..).map fun _ _ h => ⟨h.2 ▸ down (fun f => ((h.1.1 f).resolve_left id).1) _, h.1.2⟩
  · refine .branch (fun f => .after (Γ.ρ.N * 1) 0 (by simp [waits, show Fresh (s.1.1 run).1 from f]) (.each fun _ => ?_) fun got => ?_)
      fun _ => Owes.mono (n := 0) (.free (.pure _ _) fun got => ?_) (Nat.zero_le _)
    · exact .ite (.pure _ _) (Prog.Calls.call_one _)
    all_goals
      refine (inner ..).seq fun r m h => Owes.map (P := fun r m => waits (r.1.2.1 run).1 ≤ m ∧ ∀ n ≠ run, r.1.2.1 n = s.1.1 n)
        (.branch (fun _ => ?_) fun _ => .ret ⟨none' (fun f => ((h.1.1 f).resolve_left id).2 trivial) _, h.1.2⟩ le_rfl) fun _ _ h => h
      exact (inner ..).within fun _ _ k => ⟨none' (fun f => ((h.1.1 ((k.1.1 f).resolve_left id).1).resolve_left id).2 trivial) _,
        fun n e => (k.1.2 n e).trans (h.1.2 n e)⟩
  · refine (inner ..).seq fun r m h => ?_
    have h' : waits (r.1.2.1 run).1 ≤ m ∧ ∀ n ≠ run, r.1.2.1 n = s.1.1 n := ⟨h.2 ▸ down (fun f => ((h.1.1 f).resolve_left id).1) _, h.1.2⟩
    dsimp only
    split
    · exact .free (desk₀ _) fun _ => .ret h' le_rfl
    · exact .ret h' le_rfl
  · exact (inner ..).map fun _ _ h => ⟨h.2 ▸ down (fun f => ((h.1.1 f).resolve_left id).1) _, h.1.2⟩
theorem wired_seals (k : ℕ) (l : Party Γ.ρ) : Owes (uses (sealing k l)) (wired test i run x s) (if s.2.2 ≤ k then 1 else 0)
    fun r m => (if r.2.2.2 ≤ k then 1 else 0) ≤ m := by
  have free (keys es sigs y z) (w : Wire π) := inner₀ (test := test) (κ := sealing k l) i run (fun _ _ _ _ => rfl) (fun _ => rfl) keys es sigs y z w (n := 0)
  refine .free (desk₀ _) fun keys => ?_
  rcases x with (_ | _ | _ | _ | _) | (⟨es, sigs⟩ | sigs | _)
  · refine .branch (fun _ => ?_) fun _ => .ret le_rfl le_rfl
    by_cases e : s.2.2 = k
    · refine .after 1 0 (by simp [e]) (each₁ l ?_ fun l' ne => ?_) fun _ => .mapped (free ..) le_rfl fun _ => by simp [e]
      · exact .ite (.pure _ _) (Prog.Calls.call_one _).map
      · exact .ite (.pure _ _) (crypt₀ (by simp [sealing, ne])).map
    · refine .free (each₀ fun _ => ?_) fun _ => .mapped (free ..) le_rfl fun _ => by dsimp only; split_ifs <;> omega
      exact .ite (.pure _ _) (crypt₀ (by simp [sealing, e])).map
  iterate 4 exact .mapped (free ..) le_rfl fun _ => le_rfl
  · refine .branch (fun _ => .free (each₀ fun _ => ?_) fun got => ?_) fun _ => .free (.pure _ _) fun got => ?_
    · exact .ite (.pure _ _) (crypt₀ rfl)
    all_goals exact .free (free ..) fun r => .mapped (.ite (free ..) (.pure _ _)) le_rfl fun _ => le_rfl
  · refine .free (free ..) fun r => ?_
    dsimp only
    split
    · exact .free (desk₀ _) fun _ => .ret le_rfl le_rfl
    · exact .ret le_rfl le_rfl
  · exact .mapped (free ..) le_rfl fun _ => le_rfl

end Glaze.Game.Generated.WireService
