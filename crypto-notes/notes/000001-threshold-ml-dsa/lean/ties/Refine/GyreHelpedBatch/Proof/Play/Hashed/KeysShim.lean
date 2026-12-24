import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysStep
/-! # The spots that the reduction reads -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α : Type} {X : Option Inp} {ρ : Option (Run c.p)} (key : Keys c) (n : ℕ) (e : Entry c) (k : Notes c)
theorem free_handOff (b) : Free' X (some e.r) (handOff key n e k b) := by
  unfold handOff
  dsimp only
  split
  · exact True.intro
  · refine .ite True.intro ?_
    · refine (free_hashed _ (.inl (plain_label (by decide)))).bind fun _ => (free_fetch (both_open ?_ ?_)).bind fun _ =>
        (free_play _).bind fun _ => True.intro
      · intro x hx _ s
        obtain ⟨g, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact (shaped_hand (.inl rfl) s).2 (of_decide_eq_true (List.mem_filter.1 hj).2)
      · intro x hx f s
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact (shaped_hand (.inr rfl) s).2 (by simpa using f)
  · exact True.intro
variable (i : Fin c.N) (r : Run c.p) (z : Holder c)
theorem free_take (b) : Free' X (some r) (take key i r z k b) := by
  unfold take
  dsimp only
  split
  · exact True.intro
  refine .ite True.intro ?_
  split
  · exact True.intro
  refine .ite True.intro ?_
  refine (free_hashed _ (.inl (plain_label (by decide)))).bind fun _ => ?_
  split
  · exact (free_play _).bind fun _ => True.intro
  refine (free_fetch (both_open ?_ ?_)).bind fun _ => ?_
  · intro x hx _ s
    obtain ⟨g, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (shaped_hand (.inl rfl) s).1 (of_decide_eq_true (List.mem_filter.1 ha).2)
  · intro x hx f s
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact (shaped_hand (.inr rfl) s).1 (by simpa using f)
  · exact .ite ((free_play _).bind fun _ => True.intro) ((free_play _).bind fun _ => True.intro)
theorem free_linked (nm msg l) : Free' X ρ (linked k nm msg l) := by
  induction l with
  | nil => exact (free_hashed _ (.inl (plain_label (by decide)))).bind fun _ => True.intro
  | cons x l ih => exact ih.bind fun _ => (free_hashed _ (.inl (plain_label (by decide)))).bind fun _ => True.intro
theorem free_forward (nm S msg replies mv held out goes) : Free' X (some r) (forward key i r z k nm S msg replies mv held out goes) := by
  refine (free_play _).bind fun _ => .ite ((free_linked ..).bind fun _ => (free_fetch fun x hx _ s => ?_).bind fun _ => True.intro) True.intro
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact (shaped_pad s).2 (of_decide_eq_true (List.mem_filter.1 ha).2)
theorem cut_coin {g : Geometry} (y : Helper g) (t) : cut (coinInput y t) = 16 := by cases t <;> simp [cut, coinInput]
attribute [local irreducible] trail some? in
theorem coinAt_cases {P : Steps c (Option (Ext Fq) × Notes c) → Prop} (x : Inp) (h0 : ∀ k', P (pure (none, k')))
    (h1 : ∀ y k', cut x = 16 → P ((fun v => (some v, k')) <$> play (.coin y)))
    (h2 : ∀ y y' k' (C : Ext Fq → Prop) (d : ∀ v, Decidable (C v)), cut x = 16 →
      P (play (.coin y) >>= fun v => @ite _ (C v) (d v) ((fun v => (some v, k')) <$> play (.coin y')) (pure (none, k')))) : P (coinAt k x) := by
  have ite' {C : Prop} [Decidable C] {p q} (h : C → P p) (h' : ¬ C → P q) : P (if C then p else q) := by
    by_cases t : C
    · rw [if_pos t]; exact h t
    · rw [if_neg t]; exact h' t
  unfold coinAt
  extract_lets d
  generalize unwind k.seen _ d = u
  rcases u with _ | ⟨_ | ⟨kid, _ | ⟨task, _ | ⟨b, _ | _⟩⟩⟩, bs⟩
  any_goals exact h0 _
  conv => arg 1; whnf
  generalize some? _ = w
  rcases w with _ | r
  · exact h0 _
  refine ite' (fun _ => h0 _) fun _ => ?_
  extract_lets k' rid K coin
  generalize trail (g := c.g) K false _ _ _ = t₁
  generalize trail (g := c.g) K true _ _ _ = t₂
  rcases t₁ with _ | y
  · exact h0 _
  refine ite' (fun e => h1 _ _ (e ▸ cut_coin ..)) fun _ => ?_
  rcases t₂ with _ | y'
  · exact h0 _
  exact ite' (fun _ => h0 _) fun g => h2 _ _ _ _ _ (by simp [cut, not_not.1 g])
theorem free_coinAt (x) : Free' X ρ (coinAt k x) := coinAt_cases k x (fun _ => True.intro) (fun _ _ _ => (free_play _).map)
  fun _ _ _ _ _ _ => (free_play _).bind fun _ => .ite (free_play _).map True.intro
theorem coinAt_cut (x) : Leaves (fun y => y.1.isSome → cut x = 16) (coinAt k x) := coinAt_cases k x (fun _ => nofun)
  (fun _ _ h => leaves_all _ fun _ _ => h) fun _ _ _ _ _ h => leaves_all _ fun _ _ => h
/-- The run of a request, and the input that it names. -/
def runOf (k : Notes c) : Query c → Option (Run c.p)
  | .inl ⟨.start _ r _, _⟩ | .inl ⟨.nonce _ r, _⟩ | .inl ⟨.take _ r _, _⟩ | .inl ⟨.round1 _ r .., _⟩ | .inl ⟨.round2 _ r _, _⟩
  | .inl ⟨.round3 _ r _, _⟩ => some r
  | .inl ⟨.round n _, _⟩ | .inl ⟨.handOff n _, _⟩ => (k.procs n).map (·.r)
  | _ => none
def inputOf : Query c → Option Inp | .inr z => some z.inp | _ => none
theorem free_party {δ : Type} {x : Option δ} {fits room} {f : δ → Steps c _} (h : ∀ y ∈ x, Free' X ρ (f y)) : Free' X ρ (toParty k x fits room f) := by
  unfold toParty
  split
  · exact .ite True.intro (.ite (h _ rfl) True.intro)
  · exact True.intro
theorem free_shim (q : Query c) (h : ∀ x, q ≠ .inr (.val x)) : Free' (inputOf q) (runOf k q) (shim key q k) := by
  rcases q with ⟨a, ha⟩ | (x | x | x)
  · cases a with
    | model mv => exact (free_moves _).map
    | start j r t =>
      refine .ite True.intro ((free_play _).bind fun v => ?_)
      split
      · exact (free_keep _).bind fun _ => True.intro
      · exact True.intro
    | enrol i r => exact .ite True.intro (free_moves _).map
    | round n b => exact free_party k fun e he => by simp only [runOf, show k.procs n = some e from he]; exact free_round ..
    | handOff n b => exact free_party k fun e he => by simp only [runOf, show k.procs n = some e from he]; exact free_handOff ..
    | nonce i r => exact free_party k fun z _ => (free_play _).bind fun _ => (free_keep _).bind fun _ => True.intro
    | take i r b => exact free_party k fun z _ => free_take ..
    | round1 i r msg b =>
      refine free_party k fun z _ => ?_
      unfold round1
      split <;> (try split) <;> (try split) <;> first | exact True.intro | exact free_forward ..
    | round2 i r b =>
      refine free_party k fun z _ => ?_
      unfold round2
      split <;> (try split) <;> (try split) <;> first | exact True.intro | exact free_forward ..
    | round3 i r b =>
      refine free_party k fun z _ => ?_
      unfold round3
      split <;> (try split) <;> (try split) <;> first | exact True.intro | exact free_forward ..
  · exact free_hashed k (.inr rfl)
  · exact (free_look (.inr rfl)).map
  · exact absurd rfl (h x)
end Refine.GyreHelpedBatch.Play.Hashed.Guess
