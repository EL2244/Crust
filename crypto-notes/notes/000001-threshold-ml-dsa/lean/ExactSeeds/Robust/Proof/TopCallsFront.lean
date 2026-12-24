import ExactSeeds.Robust.Statement.Simulation
import ExactSeeds.SlotRuns.Proof.TopCalls
/-! The calls of the oracle that the order of acts makes. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Committing Checks Accounting)
open SlotRuns.Proof (quiet_then quiet_fold quiet_each)

/-! ## Tallies and accounts -/

section Tools
variable {H : Type} [Fintype H] {S : Committing H} {o : S.Hash → Bool}
theorem commitTo_calls (s : S.State) (κ j a m) : (s.commitTo κ j a m).Calls o 1 :=
  .sample_bind fun _ => Prog.Calls.bind (a := 1) (b := 0) (.call_one _) fun _ => trivial
theorem draw_calls (s : S.State) (κ j a y) : (s.draw κ j a y).Calls o 1 := .sample_bind fun _ => commitTo_calls _ _ _ _ _
theorem leafList_calls (κ : S.Key) (E) (l : List H) : (Committing.leaves κ E l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact Prog.Calls.bind_le (.call_one _) (fun _ => ih.bind (b := 0) fun _ => trivial) (by rw [List.length_cons]; omega)
theorem fits_calls (κ : S.Key) (a ρ E) : (Committing.fits κ a ρ E).Calls o (Fintype.card H + 1) :=
  Prog.Calls.bind ((leafList_calls κ E _).mono (by rw [length_toList]; exact card_le_univ _)) fun _ =>
    Prog.Calls.bind (a := 1) (b := 0) (.call_one _) fun _ => trivial
theorem test_calls (s : S.State) (κ strict j E) : (s.test κ strict j E).Calls o (Fintype.card H + 1) := by
  unfold Committing.State.test
  split
  · split
    · exact .ite (fits_calls ..).map trivial
    · trivial
  · trivial
variable {Q α : Type} {R : Q → Type} {o' : Q → Bool} {k n : ℕ}
/-- Code on tallies costs `k` marked calls for each of its calls. -/
theorem code_calls {p : S.Code α} {f : S.Hash → Prog Q R S.Dg} (hf : ∀ z, (f z).Calls o' k) (hp : p.Calls (fun _ => true) n) :
    (p.via f).Calls o' (k * n) := Prog.Calls.via (fun z => (hf z).mono (Nat.mul_one k).ge) hp
/-- A program whose calls are all answered with no marked call makes none. -/
theorem via_quiet {Q₁ : Type} {R₁ : Q₁ → Type} {f : (x : Q₁) → Prog Q R (R₁ x)} (hf : ∀ z, (f z).Calls o' 0) (p : Prog Q₁ R₁ α) :
    (p.via f).Calls o' 0 := Prog.Calls.via (k := 0) (m := 0) (fun z => (hf z).mono (Nat.zero_le _)) (.none p 0)
theorem talk_calls {C : Checks} {Dg : Type} (T : C.Statement) {hash : ℕ → Dg → C.Part → Prog Q R (Dg × C.Coins)}
    (hh : ∀ r g e, (hash r g e).Calls o' k) {next : C.Talk → Prog Q R C.Part} (hn : ∀ t, (next t).Calls o' 0) (n : ℕ) (g t) :
    (Checks.talk T hash next n g t).Calls o' (k * n) := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih =>
    exact quiet_then (hn t) fun _ => (hh ..).bind_le (fun _ => .ite trivial (ih _ _)) (by rw [Nat.mul_succ]; omega)
end Tools

/-! ## The order of acts -/

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}
theorem free_challenges {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o 0) (pk : Online.Key) (r : Request Γ)
    (v : List Reply) : (challenges hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_then (.digest hh _ _) fun _ => (quiet_each fun _ => .challengeOf hh _ _).map
  · trivial

variable (o) in
/-- A commit makes at most `c` marked calls, the test of a list `p`, and the message of an account within the caps `v`. The other parts make
none. -/
structure Priced (c p v : ℕ) (side : G.Side ρ Q R τ) : Prop where
  rules : ∀ y x, (side.rules y x).Calls o 0
  sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0
  commits : ∀ m i u y x, (side.commits m i u y x).Calls o c
  reveals : ∀ i g root x, (side.reveals i g root x).Calls o 0
  passes : ∀ i g E x, (side.passes i g E x).Calls o p
  proves : ∀ m i st S x, Capped S → (side.proves m i st S x).Calls o v
  answers : ∀ m l y sm x, (side.answers m l y sm x).Calls o 0
variable (o) in
/-- The side makes no marked call. -/
abbrev Quiet (side : G.Side ρ Q R τ) : Prop := Priced o 0 0 0 side
/-- The calls on names and chains. -/
def chaining : G.Hash → Bool | .name _ | .audit _ | .chain .. => true | _ => false
/-- The calls on statements and summaries. -/
def claiming : G.Hash → Bool | .claim .. | .summary _ => true | _ => false
/-- The marked calls of one act, where a call `z` of the oracle costs `k z`, at most `b` on names and chains and at most `d` on statements and
summaries. -/
def price (k : G.Hash → ℕ) (b d c p v : ℕ) : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → ℕ
  | .inl (.inr z) => k z
  | .inr (.start ..) | .inr (.audit ..) => b + c
  | .inr (.reply ..) => p + (b + c)
  | .inr (.account ..) => d + (v + d)
  | .inr (.answer ..) => d
  | _ => 0

section Front
variable {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
  {pk : Online.Key} {side : G.Side ρ Q R τ} {k : G.Hash → ℕ} {b d c p v : ℕ}
theorem Priced.closes (hs : Priced o c p v side) (m i au n x) : (closes side m i au n x).Calls o 0 :=
  Prog.Calls.map (.ite trivial (hs.rules _ _).map)
theorem Priced.speaks (hs : Priced o c p v side) (m i n u l root x) : (speaks pk side m i n u l root x).Calls o c := by
  refine quiet_then (hs.sends ..) fun y => .ite (quiet_then (hs.reveals ..) fun z => ?_) ?_
  · split
    · trivial
    · exact (hs.closes ..).mono (Nat.zero_le _)
  · refine Prog.Calls.bind (b := 0) ?_ fun _ => trivial
    cases u.check pk.2
    exacts [trivial, hs.commits ..]
theorem Priced.takes (hs : Priced o c p v side) (ho : ∀ r g e, (oracle (.chain r g e)).Calls o b) (hh : ∀ x, (hash x).Calls o 0)
    (m i n u e root x) : (takes oracle hash pk side m i n u e root x).Calls o (b + c) := by
  refine (ho ..).bind fun y => .ite ((hs.closes ..).mono (Nat.zero_le _)) ?_
  split
  · exact .ite ((hs.closes ..).mono (Nat.zero_le _)) (hs.speaks ..)
  · refine quiet_then (free_challenges hh ..) fun _ => .ite ((hs.closes ..).mono (Nat.zero_le _)) ?_
    exact quiet_then (quiet_fold (fun _ _ => hs.rules _ _) _ _) fun _ => .ite trivial (hs.speaks ..)
theorem front_price (hu : ∀ y, (up y).Calls o 0) (ho : ∀ z, (oracle z).Calls o (k z)) (hb : ∀ z, chaining z → k z ≤ b)
    (hd : ∀ z, claiming z → k z ≤ d) (hh : ∀ x, (hash x).Calls o 0) (hs : Priced o c p v side) (x) (s : G.Mem ρ × τ) :
    (front up oracle hash pk side x s).Calls o (price k b d c p v x) := by
  have chains (z) (e : chaining z) : (oracle z).Calls o b := (ho z).mono (hb z e)
  have claims (z) (e : claiming z) : (oracle z).Calls o d := (ho z).mono (hd z e)
  have takes' (m i n u e root x) := hs.takes (pk := pk) (fun _ _ _ => chains _ rfl) hh m i n u e root x
  obtain ⟨m, s⟩ := s
  rcases x with (y | z) | x
  · exact (hu y).map
  · exact (ho z).map
  cases x
  case fix => exact .ite trivial trivial
  case plain x => cases x <;> first | exact (hs.rules _ _).map | trivial
  case offer => exact .ite trivial fun _ => trivial
  case go =>
    unfold front; dsimp only
    split
    · exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
    · trivial
  case verdict => exact quiet_then (hs.rules _ _) fun _ => by split <;> trivial
  case start =>
    refine .ite (quiet_then (hs.rules _ _) fun _ => ?_) trivial
    split
    · exact (chains _ rfl).bind fun _ => hs.speaks ..
    · trivial
  case audit =>
    unfold front; dsimp only
    split
    · refine quiet_then (hs.rules _ _) fun _ => ?_
      split
      · exact (chains _ rfl).bind fun _ => hs.speaks ..
      · trivial
    · trivial
  case reply i au n e root list =>
    unfold front; dsimp only
    split
    · refine .ite (Prog.Calls.bind ?_ fun _ => .ite ((hs.closes ..).mono (Nat.zero_le _)) (.ite trivial (takes' ..)))
        ((takes' ..).mono (Nat.le_add_left _ _))
      cases list
      exacts [trivial, hs.passes ..]
    · trivial
  case account j l =>
    unfold front; dsimp only
    split
    · rename_i h
      refine (claims _ rfl).bind fun st => ?_
      split
      · trivial
      · refine (hs.proves _ _ _ _ _ h.2.2).bind fun _ => ?_
        split
        · exact (claims _ rfl).bind (b := 0) fun _ => trivial
        · trivial
    · trivial
  case answer l y => exact .ite ((claims _ rfl).bind (b := 0) fun _ => .ite (hs.answers ..).map trivial) trivial

/-- The acts after which the order of acts may call the oracle on a name or a chain. -/
def hashing : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → Bool
  | .inl (.inr z) => chaining z
  | .inr (.start ..) | .inr (.audit ..) | .inr (.reply ..) => true
  | _ => false
/-- Where only calls on names and chains are marked, an act makes one such call at most. -/
theorem front_calls (hu : ∀ y, (up y).Calls o 0) (ho : ∀ z, (oracle z).Calls o (chaining z).toNat) (hh : ∀ x, (hash x).Calls o 0)
    (hs : Quiet o side) (x) (s : G.Mem ρ × τ) : (front up oracle hash pk side x s).Calls o (1 * (hashing x).toNat) := by
  refine (front_price (b := 1) (d := 0) hu ho (fun _ _ => Bool.toNat_le _) (fun z e => ?_) hh hs x s).mono ?_
  · cases z <;> first | rfl | cases e
  · rcases x with (_ | _) | x <;> [skip; skip; cases x] <;> simp [price, hashing]
end Front
theorem bound_hashing {W : World} {α : Type} {B : G.Caller ρ W α} {n : Counts} (h : n.Bound B) : B.Calls hashing n.calls :=
  (h.chains.or h.steps).of_le fun x => by
    rcases x with (_ | x) | x <;> [skip; cases x; cases x] <;> simp [hashing, chaining]

/-- The simulator, where asks to the ideal engine are not marked and a call on a tally or a fold costs `k`. -/
theorem priced_simulator {A : Mat} {t : Vec 6 Fq} {ask : Robust.Ask Γ ρ → Prog Q R (Robust.Answer ρ)}
    {oracle : (z : G.Hash) → Prog Q R z.Ans} {k : ℕ} (h : ∀ y, (ask y).Calls o 0) (ht : ∀ z, (oracle (.tally z)).Calls o k)
    (hf : ∀ r g e, (oracle (.fold r g e)).Calls o k) :
    Priced o (k * 1) (k * (Γ.N + 1)) (k * (G.depth + 2)) (simulator A t ask oracle) where
  rules y _ := (h y).map
  sends m j u l x := by
    refine quiet_then (quiet_each fun a => ?_) fun _ _ _ => trivial
    unfold Log.shows
    split
    exacts [.ite (h _) trivial, .ite (h _) trivial, .ite (h _) trivial, trivial]
  commits _ _ _ _ _ := .ite (code_calls ht (draw_calls _ _ _ _ _)).map trivial
  reveals _ _ _ _ := trivial
  passes _ _ _ _ := ((code_calls ht (test_calls ..)).mono (by rw [Fintype.card_fin])).map
  proves _ _ _ S _ c := ((talk_calls S hf (fun _ => .sample _ 0) _ _ _).mono
    (Nat.mul_le_mul_left k (Nat.add_le_add_right c.2.1 2))).map
  answers _ _ _ _ _ _ := trivial
end ExactSeeds.Robust.Proof
