import Refine.GyreHelpedBatch.Proof.Play.Hashed.RareFew
/-! # The spots that the reduction reads for each request -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {u : (s : Spot c) → s.V} {A : List (Spot c)} {X : Option Inp} (key : Keys c)

/-- A point that no count reads. -/
def Idle : Point → Prop | .dig _ => False | .mac _ => True | .val z => (z.2.headD []).length = 32 ∧ z.1 ≠ label "lock"
theorem asks_fetch (r) {l : List (Point × Bool)} (h : ∀ x ∈ l, Idle x.1) : Asks u (Among A X) Any (fetch r l) :=
  .fetch r fun ⟨z, o⟩ m => by
    have := h _ m
    rcases z with z | z | z
    · exact this.elim
    · exact ⟨False.elim, False.elim⟩
    · exact ⟨⟨fun e => absurd (this.1.symm.trans e) (by decide), fun e => absurd e this.2⟩, False.elim⟩
theorem asks_ite {α : Type} {Φ : α → Prop} {P : Spot c → Prop} {Q : Prop} [Decidable Q] {p p' : Steps c α} (h : Asks u P Φ p) (h' : Asks u P Φ p') :
    Asks u P Φ (if Q then p else p') := by split_ifs <;> assumption
/-- The list of named strings grows by at most `m`. -/
abbrev Long {α : Type} (k : Notes c) (m : ℕ) : α × Notes c → Prop := fun y => y.2.strange.length ≤ k.strange.length + m
variable (n : ℕ) (e : Entry c) (k : Notes c) (b : Bytes)
theorem idle_bought : ∀ x ∈ bought key e, Idle x.1 := fun x m => by
  simp only [bought, List.mem_flatMap, List.mem_map] at m
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m
  exact ⟨List.length_ofFn, by dsimp only; decide⟩
theorem idle_echo {s o} {l : List (Fin c.M)} : ∀ x ∈ l.map (echoAt key e s o), Idle x.1 := fun x m => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial
theorem asks_hear (h : Spot.dig (label "common", [e.y.dg, b]) ∈ A) :
    Asks u (Among A X) (fun y => y.2.strange = k.strange) (hear key n e k b) := by
  have rest (d) (k' : Notes c) (s : k'.strange = k.strange) (l) (hl : ∀ x ∈ l, Idle x.1) : Asks u (Among A X) (fun y => y.2.strange = k.strange)
      (fetch e.r (bought key e ++ l) >>= fun T => (·, k') <$> moves (Play.hear (oraclesOf (update T (.dig (label "common", [e.y.dg, b])) d))
        key n e k.toBook b)) :=
    (asks_fetch _ fun x m => (List.mem_append.1 m).elim (idle_bought key e x) (hl x)).bind fun _ _ => .map _ ((Asks.moves _).imp fun _ _ => s)
  unfold hear
  dsimp only
  split_ifs
  · exact (Asks.hashed k fun _ => h).bind fun y s => rest _ _ s.2 _ (idle_echo key e)
  · exact (Asks.hashed k fun _ => h).bind fun y s => rest _ _ s.2 _ fun _ m => by cases m
  · exact rest _ _ rfl _ (idle_echo key e)
  · exact rest _ _ rfl _ fun _ m => by cases m
theorem asks_speak : Asks u (Among A X) Any (speak key n e) := by
  refine (asks_fetch _ fun x m => (List.mem_append.1 m).elim (idle_bought key e x) fun m => ?_).bind fun _ _ => .moves _
  split at m
  · split_ifs at m
    · cases m
    · exact idle_echo key e x m
  · exact idle_echo key e x m
  · cases m
theorem listing_length {t b : Bytes} : (listing c.M t b).length ≤ 1024 := by
  have := c.valid.2.2.1
  simp only [listing, List.length_append, List.length_ofFn]; omega
theorem asks_round (ν) (h : Spot.dig (label "common", [e.y.dg, b]) ∈ A) (h' : Spot.dig (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]) ∈ A) :
    Asks u (Among A X) (Long k 1024) (round key n e k ν b) := by
  unfold round
  dsimp only
  split
  · show (ite _ _ _ : _ × Notes c).2.strange.length ≤ _
    split_ifs <;> exact (Nat.le_add_right _ _)
  · split_ifs
    · exact (Nat.le_add_right _ _)
    · exact (Nat.le_add_right _ _)
    refine (Asks.hashed _ fun _ => h').bind fun y s => (Asks.play _).bind fun _ _ => (asks_speak key n _).bind fun r _ => ?_
    have : y.2.strange.length ≤ k.strange.length + 1024 := by
      rw [s.2, Notes.list, List.length_append]; exact add_le_add le_rfl listing_length
    split <;> exact this
  · refine (asks_hear key n e k b h).bind fun y s => ?_
    split
    · refine (Asks.moves _).bind fun _ _ => (asks_speak key n _).bind fun r _ => ?_
      split <;> exact (congrArg List.length s).le.trans (Nat.le_add_right _ _)
    · exact (congrArg List.length s).le.trans (Nat.le_add_right _ _)
  · exact (Nat.le_add_right _ _)
  · exact (Nat.le_add_right _ _)
theorem idle_masks {ι κ : Type} {G : List Fq} {S : List ι} {S' : List κ} {f : ι → Fin 32 → Fin 256} {a j : ι → ℕ} {l} {m : κ → Inp} {o : κ → Bool} :
    ∀ x ∈ (G.flatMap fun g => S.map fun i => (maskAt (ofFn (f i)) (a i) (j i) l g, false)) ++ S'.map fun i => (Point.mac (m i), o i), Idle x.1 := fun x h => by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
    exact ⟨List.length_ofFn, by dsimp only; decide⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; trivial
theorem asks_handOff (h : ∀ q ∈ readRequest b, Spot.dig (label "label", handInput key e q) ∈ A) :
    Asks u (Among A X) (Long k 1024) (handOff key n e k b) := by
  unfold handOff
  dsimp only
  split
  · exact (Nat.le_add_right _ _)
  · rename_i o q _ h1 h2
    split_ifs with t
    swap
    · exact (Nat.le_add_right _ _)
    have := h q h2
    rw [handInput, h1] at this
    refine (Asks.hashed _ fun _ => this).bind fun y s => (asks_fetch _ idle_masks).bind fun _ _ => (Asks.play _).bind fun _ _ => ?_
    show y.2.strange.length ≤ _
    obtain ⟨-, -, r1, -, -, r2, -⟩ := t.1
    have : c.T ≤ 1024 := c.valid.1.2.1.trans c.valid.1.2.2
    rw [s.2, Notes.list, List.length_append, r2, r1]
    exact add_le_add le_rfl this
  · exact (Nat.le_add_right _ _)
variable (i : Fin c.N) (r : Run c.p) (z : Holder c)
theorem asks_take (h : ∀ x ∈ read (takeBytes c.k) b, Spot.dig (label "label", [ofFn (dig r), x.1.2.1, x.1.1.bytes, x.1.2.2.1]) ∈ A) :
    Asks u (Among A X) (Long k 1024) (take key i r z k b) := by
  unfold take
  dsimp only
  split
  · exact (Nat.le_add_right _ _)
  rename_i rd
  refine asks_ite (Nat.le_add_right _ _) ?_
  split
  · exact Nat.le_add_right _ _
  refine asks_ite (Nat.le_add_right _ _) ((Asks.hashed _ fun _ => h _ rd).bind fun y s => ?_)
  have long : y.2.strange.length ≤ k.strange.length + 1024 := (congrArg List.length s.2).le.trans (Nat.le_add_right _ _)
  split
  · exact (Asks.play _).bind fun _ _ => long
  exact (asks_fetch _ idle_masks).bind fun _ _ => asks_ite ((Asks.play _).bind fun _ _ => long) ((Asks.play _).bind fun _ _ => long)
theorem asks_linked {m msg l} (h : ∀ s ∈ linkSpots u m msg l, s ∈ A) :
    Asks u (Among A X) (fun y => y.1 = linkVal u m msg l ∧ y.2.strange = k.strange) (linked k m msg l) := by
  induction l with
  | nil => exact (Asks.hashed _ fun _ => h _ List.mem_cons_self).bind fun y s => ⟨s.1 ▸ rfl, s.2⟩
  | cons x l ih =>
    refine (ih fun s m => h s (List.mem_cons_of_mem _ m)).bind fun ⟨d, k'⟩ s => ?_
    obtain ⟨rfl, s⟩ := s
    exact (Asks.hashed _ fun _ => h _ List.mem_cons_self).bind fun y s' => ⟨s'.1 ▸ rfl, s'.2.trans s⟩
theorem asks_forward {m S msg l mv held out goes} (h : ∀ s ∈ linkSpots u m msg l, s ∈ A) :
    Asks u (Among A X) (Long k 1024) (forward key i r z k m S msg l mv held out goes) := by
  refine (Asks.play _).bind fun v _ => ?_
  split_ifs
  · refine (asks_linked k h).bind fun y s => (asks_fetch _ fun x m => ?_).bind fun _ _ => (congrArg List.length s.2).le.trans (Nat.le_add_right _ _)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact ⟨List.length_ofFn, by dsimp only [padInp]; decide⟩
  · exact (Nat.le_add_right _ _)
theorem asks_coinAt (x) : Asks u (Among A X) (Long k 1024) (coinAt k x) := by
  have long {t b} : (k.list (listing c.M t b)).strange.length ≤ k.strange.length + 1024 := by
    rw [Notes.list, List.length_append]; exact add_le_add le_rfl listing_length
  unfold coinAt
  extract_lets d
  generalize unwind _ _ _ = w
  split
  · rename_i kid task b bs
    generalize some? _ = r
    cases r with
    | none => exact Nat.le_add_right _ _
    | some r =>
      refine asks_ite (Nat.le_add_right _ _) ?_
      extract_lets k' rid K coin
      generalize trail _ false _ _ _ = y
      generalize trail _ true _ _ _ = y'
      have l : k'.strange.length ≤ _ := @long task b
      cases y with
      | none => exact Nat.le_add_right _ _
      | some y =>
        refine asks_ite (.map _ ((Asks.play _).imp fun _ _ => l)) ?_
        cases y' with
        | none => exact Nat.le_add_right _ _
        | some y' => exact asks_ite (Nat.le_add_right _ _) ((Asks.play _).bind fun _ _ => asks_ite (.map _ ((Asks.play _).imp fun _ _ => l)) l)
  · exact Nat.le_add_right _ _
theorem asks_party {γ : Type} {x : Option γ} {fits room} {f : γ → Steps c (Except Abort Bytes × Notes c)}
    (h : ∀ y ∈ x, Asks u (Among A X) (Long k 1024) (f y)) : Asks u (Among A X) (Long k 1024) (toParty k x fits room f) := by
  unfold toParty
  split
  · exact asks_ite (Nat.le_add_right _ _) (asks_ite (h _ rfl) (Nat.le_add_right _ _))
  · exact (Nat.le_add_right _ _)
theorem among_link {m msg l} : ∀ s ∈ linkSpots u m msg l, Among (linkSpots u m msg l) X s := fun s h => by
  have : isDig s := by
    induction l with
    | nil => cases List.mem_singleton.1 h; trivial
    | cons x l ih => rcases List.mem_cons.1 h with rfl | h; exacts [trivial, ih h]
  rcases s with _ | _ | _ | _ | _ <;> first | exact fun _ => h | exact this.elim
end Refine.GyreHelpedBatch.Play.Hashed
