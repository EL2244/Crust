import MoulinCores.Proof.Engine.Specified.Stack

/-! # The counts of a game, read on the calls of the specified engine -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open SeedEngine.Specified (Top Counted Streaming)
open Frame.Supply
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') {B α : Type} {RB : B → Type}
/-- A class of calls of set-up and engine, on the ports. -/
def onPort (o : (B ⊕ K.setup.Look) ⊕ Top K.streams K.setup → Bool) : K.Port B → Bool
  | .top c => o c | .draw j => o (.inr (.draw j (K.beside j))) | .beside _ => false
theorem calls_joint {o : (B ⊕ K.setup.Look) ⊕ Top K.streams K.setup → Bool} (ho : ∀ j z z', o (.inr (.draw j z)) = o (.inr (.draw j z')))
    {G : Prog (K.Port B) (Port.Ans RB) α} {n} (h : G.Calls (onPort K o) n) : (K.joint G).Calls o n := by
  refine Calls.map (serve_one (fun c z => ?_) h _)
  cases c
  exacts [(Calls.call _).map, ((Calls.call _).mono (by rw [ho]; rfl)).map, trivial]
/-- The input of a start that the party takes. -/
def taken : (c : K.Port B) → c.Ans RB → Option (F.setting C C').Name | .top c, a => Top.taken c a | _, _ => none
theorem few_joint {G : Prog (K.Port B) (Port.Ans RB) α} {b} (h : Few (taken K) b G ∅) : Few Top.taken b (K.joint G) ∅ := by
  rw [Frame.Supply.joint, map_eq_pure_bind]
  refine Swap.few_serve (fun c z S k hk => ?_) (fun _ _ e => e) h _
  cases c
  exacts [fun r => hk (r, z), fun r => hk (r, z), Swap.few_less (hk _)]
/-- The classes that the counts read. -/
inductive Class | hashes | steps | salts | tests | raw | reads | brings | sends (o : B ⊕ K.setup.Look → Bool)
variable {K} in
def Class.mark : Class (B := B) K → (B ⊕ K.setup.Look) ⊕ Top K.streams K.setup → Bool
  | hashes => Top.mark (Streaming.Act.mark fun | .hash _ => true | _ => false)
  | steps => Top.mark (Streaming.Act.mark fun | .start .. | .join .. | .reply .. => true | _ => false)
  | salts => Top.mark (Streaming.Act.mark fun | .draw _ => true | _ => false)
  | tests => Top.mark (Streaming.Act.mark fun | .join .. | .verdict .. => true | _ => false)
  | raw => Top.mark Streaming.Act.hashes | reads => Top.mark Streaming.Act.reads | brings => Top.mark Streaming.Act.brings
  | sends o => fun | .inl c => o c | _ => false
variable {K} in
/-- The same class, on draws, starts and the calls of the adversary. -/
def Class.draws : Class (B := B) K → Bool | salts => true | _ => false
variable {K} in
@[inherit_doc Class.draws] def Class.starts : Class (B := B) K → Bool | steps | reads | brings => true | _ => false
variable {K} in
@[inherit_doc Class.draws] def Class.posts : Class (B := B) K → K.Post B → Bool
  | hashes | salts => fun _ => false | steps | tests | reads => Post.steps | raw => Post.hashes | brings => Post.reads | sends o => Post.sends o
variable (c : Class (B := B) K)
theorem class_store (k l v y) : (K.run (RB := RB) (.store k l v y)).Calls (onPort K c.mark) 0 := Calls.call_zero (by cases c <;> rfl) 0
theorem class_result (j n) : (K.run (RB := RB) (.result j n)).Calls (onPort K c.mark) 0 := Calls.call_zero (by cases c <;> rfl) 0
theorem class_draw (j) : ((K.ports B RB).draw j).Calls (onPort K c.mark) c.draws.toNat := (Calls.call _).mono (by cases c <;> rfl)
theorem class_start (j x w) : ((K.ports B RB).start j x w).Calls (onPort K c.mark) c.starts.toNat := (Calls.call _).mono (by cases c <;> rfl)
theorem class_pass (z) : ((K.ports B RB).pass z).Calls (onPort K c.mark) (c.posts z).toNat :=
  (Calls.call _).mono (by cases c <;> cases z <;> first | rfl | exact Nat.zero_le _)
/-- The counts follow from one bound for each class. -/
theorem counted {G : Prog (K.Port B) (Port.Ans RB) α} {u m n b} (bound : Class (B := B) K → ℕ) (h : ∀ c : Class K, (∀ o, c ≠ .sends o) → G.Calls (onPort K c.mark) (bound c))
    (e : bound .hashes = 0 ∧ bound .steps = m ∧ bound .salts = m ∧ bound .tests = m ∧ bound .raw = u ∧ bound .reads = m ∧ bound .brings = n)
    (few : Few (taken K) b G ∅) : Counted (K.joint G) { hashes := 0, steps := m, salts := m, tests := m, names := b } u m ∧
      (K.joint G).Calls (Top.mark Streaming.Act.brings) n := by
  have j (c : Class (B := B) K) (hc : ∀ o, c ≠ .sends o := by nofun) : (K.joint G).Calls c.mark (bound c) :=
    calls_joint K (fun _ _ _ => by cases c <;> rfl) (h c hc)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := e
  refine ⟨⟨⟨((j .hashes).mono a₁.le).of_le ?_, ((j .steps).mono a₂.le).of_le ?_, ((j .salts).mono a₃.le).of_le ?_, ((j .tests).mono a₄.le).of_le ?_,
    few_joint K few⟩, a₅ ▸ j .raw, a₆ ▸ j .reads⟩, a₇ ▸ j .brings⟩
  all_goals rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) h <;> exact h

end MoulinCores.Run.Stack
