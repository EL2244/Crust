import Graupel.Keygen.Joins.Statement.OneKeyCounts
import Graupel.Keygen.Joins.Proof.OneKey.Back
import Graupel.Keygen.Joins.Proof.OneKey.Top
import Graupel.Keygen.Joins.Proof.Solvers.Own
/-! # One ML-KEM key: the calls of the solvers of key generation -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey.Tally
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_calls)
open Paths
open Links.Counts (Rates paid Fit paths_calls paths_add paths_le)
open Apart (leaves_all leaves_map)

section
variable {O Y D α τ β : Type} {RO : O → Type} {RY : Y → Type} {h : (y : Y) → τ → Prog O RO (RY y × τ)} {o : O → Bool} {k : ℕ}
/-- A host that makes no call hides the calls that it answers. -/
theorem hidden (hh : ∀ y t, (h y t).Calls o 0) {p : Prog (O ⊕ Y) (Two RO RY) β} (c : p.Calls (Sum.elim o fun _ => false) k)
    {g : (y : O ⊕ Y) → τ → Prog O RO (Two RO RY y × τ)} (a : ∀ z t, g (.inl z) t = (·, t) <$> call z) (b : ∀ y t, g (.inr y) t = h y t) (t) :
    (p.serve g t).Calls o k := by
  refine (Prog.Calls.serve (k := 1) (fun y t => ?_) c t).mono (one_mul k).le
  rcases y with z | y
  · rw [a]; exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · rw [b]; exact hh y t
variable {F : Later (O ⊕ Y) (Two RO RY) D α} {t₀ : τ}
theorem under_moves (hh : ∀ y t, (h y t).Calls o 0) {x s} (c : (F.answer x s.1).Calls (Sum.elim o fun _ => false) k) :
    ((F.under h t₀).answer x s).Calls o k := Prog.Calls.map (hidden hh c (fun _ _ => rfl) (fun _ _ => rfl) _)
theorem under_ends (hh : ∀ y t, (h y t).Calls o 0) {a s} (c : (F.last a s.1).Calls (Sum.elim o fun _ => false) k) :
    ((F.under h t₀).last a s).Calls o k := Prog.Calls.map (hidden hh c (fun _ _ => rfl) (fun _ _ => rfl) _)
theorem left_mark {p : Prog (O ⊕ Y) (Two RO RY) β} (c : p.Calls Sum.isLeft k) : p.Calls (Sum.elim (fun _ => true) fun _ => false) k :=
  c.of_le (by rintro (_ | _) <;> exact id)
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α K₀ P : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} {L : Limits} {n : ℕ} {H : K₀ → P × Fin σ.U × κ.CT → Key} {A : Adversary loads F Q H}
  {k e l : ℕ}
theorem real_moves (h : Spends F k e) : (real F H).Moves k := fun x s => under_moves (fun _ _ => by exact trivial) (left_mark (h x s.1).1)
theorem real_ends (h : Closes F l e) : (real F H).Ends l := fun a s => under_ends (fun _ _ => by exact trivial) (left_mark (h a s.1).1)

section
variable {o : (Own.Later J loads (real F H) Q).Z ⊕ Crossed.Asks J.plan κ σ (Sender J κ ⊕ P) ⊕ EngineWire.Read (Program.setup T N C R) → Bool}
  {a p m z z' c : ℕ} {u : Crossed.Asks J.plan κ σ (Sender J κ) → ℕ} {u' : Crossed.Asks J.plan κ σ (Sender J κ ⊕ P) → ℕ}
attribute [local irreducible] Own.host constants in
theorem calls_served (h : Own.Paying J loads (real F H) Q κ σ (Sender J κ ⊕ P) o a p m z' u')
    (moves : ∀ x g, ((F.answer x g).via (out loads F Q H)).Calls o (if F.isOracle x then a else p))
    (ends : ∀ y g, ((F.last y g).via (out loads F Q H)).Calls o z) (more : ∀ s y t, (served L n s (.inr y) t).Calls o (u y))
    (hA : ∀ y, EngineWire.Costs (charge a p m u) (A y) c) : (started L (real F H).init (served L n) lastTwo A).Calls o (c + z) := by
  have start (s) : Fit (Program.Fixed.start (Γ := J.engine) L s).2.2.1.runs := nofun
  refine (Apart.constants_free _).bind_le (fun s => (paths_calls (I := fun t : Own.State J loads (real F H) Q => Fit t.1.1.2.2.1.runs)
    (fun x t i => ?_) (hA _) (start s)).bind fun _ => (ends ..).map) (Nat.zero_add _).le
  have own (x) := And.intro (h.own (RX := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key) (L := L) (n := n) s (.inl x) t i)
    (leaves_own (RX := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key) (L := L) (n := n) s (.inl x) t i)
  obtain ⟨⟨w, ⟨⟨b, d, g, f⟩, j⟩, q⟩, r⟩ := t
  rcases x with ((((x | x | ⟨x, y⟩ | x) | x) | _ | _ | _ | _ | _ | _) | x) | x
  case inl.inl.base.inl.later => exact ⟨(moves x g).map, leaves_map (leaves_all _ fun _ => i)⟩
  case inr => exact ⟨more s x _, by rcases x with x | x <;> exact leaves_map (leaves_all _ fun _ => i)⟩
  all_goals exact own _
attribute [local irreducible] started reading in
theorem calls_reading {o'} (h : (started L (real F H).init (served L n) lastTwo A).Calls o c)
    (ho : ∀ y, (Own.outward (RX := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key) y).Calls o' (1 * (o y).toNat)) :
    (reading L n A).Calls o' c := by
  have e (q : Opened loads F Q H (Sender J κ ⊕ P) Prop) : named q = q.via Own.outward :=
    congrArg q.via (funext fun | .inl (.inl _) | .inl (.inr (.inl _)) | .inl (.inr (.inr _)) | .inr (.inl _) | .inr (.inr _) => rfl)
  rw [reading_eq, e]
  exact (Prog.Calls.via ho h).mono (one_mul _).le
/-- The later game's calls, under a mark that b covers. -/
theorem calls_out {β : Type} {q : Prog (Oracle ⊕ Channels.Public κ σ P) (Two Oracle.Ans (Exchanged κ σ P)) β} {b : Oracle ⊕ Channels.Public κ σ P → Bool}
    (l : ∀ z, o (.inl (.inl (.inl (.inl z)))) → b (.inl z)) (r : ∀ y y', o (.inr (.inl (.inl y'))) → b (.inr y)) (h : q.Calls b c) :
    (q.via (out loads F Q H)).Calls o c := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) h).mono (one_mul _).le
  rcases y with z | _ | _ | _ <;> refine ⟨(toNat_le ?_).trans (one_mul _).ge, fun _ => trivial⟩
  exacts [l z, r _ _, r _ _, r _ _]
end

attribute [local irreducible] started reading in
theorem asking {qH q₂ M m d} (big : 132 ≤ k) (hk : Spends F k e) (hz : Closes F l e)
    (h : ∀ y a p l, EngineWire.Costs (charge a p l fun _ => 0) (A y) (a * qH + a * q₂ + p * M + l * m))
    (h' : ∀ y j, (A y).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) :
    Crossed.Asking (π := J.plan) (reading L n A) (qH + q₂ + k * M + l + M) (384 * M + 1280 * m) (d + e * (M + 1)) := by
  have oracles : Own.Paying J loads (real F H) Q κ σ (Sender J κ ⊕ P) (· matches .inl (.inl _)) 1 k 0 l fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_order (b := 0) (d := 0) (e := 0) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]; omega), fun _ _ => Own.marked (real_moves hk ..), fun _ _ => Own.marked (real_ends hz ..),
      fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  have coins : Own.Paying J loads (real F H) Q κ σ (Sender J κ ⊕ P) (· matches .inl (.inr (.inr _))) 0 1 0 0 fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_order (b := 0) (d := 1) (e := 1) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]), fun _ _ => Own.unmarked (fun _ => rfl) .., fun _ _ => Own.unmarked (fun _ => rfl) ..,
      fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  have streams : Own.Paying J loads (real F H) Q κ σ (Sender J κ ⊕ P) (· matches .inl (.inr (.inl _)) | .inr (.inr _)) 0 384 1280 0 fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_order (b := 1) (d := 0) (e := 0) (k := 256) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]), fun _ _ => Own.unmarked (fun _ => rfl) .., fun _ _ => Own.unmarked (fun _ => rfl) ..,
      fun ρ L s y w => (reads_lines _ ρ L s y w).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inr (by simp)⟩
  have opens (j) : Own.Paying J loads (real F H) Q κ σ (Sender J κ ⊕ P) (Sum.elim (fun _ => false) (Sum.elim (Crossed.Asks.opens j) fun _ => false))
      0 e 0 0 fun z => (z.opens j).toNat := ⟨fun _ => le_rfl, fun _ _ _ => .none _ _, fun _ _ => .none _ _, fun _ _ => .none _ _,
        fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  have quiet {o} (a : ∀ y, o (.inr (.inl y)) = false) (s y t) : (served (loads := loads) (F := F) (Q := Q) (H := H) L n s (.inr y) t).Calls o 0 := by
    rcases y with (_ | _ | _) | _ <;> exact ⟨by simp [a], fun _ => trivial⟩
  refine (fun u v w z => ⟨(u.or v).of_le (by rintro (((_ | _) | _) | _) <;> exact id), w, z⟩)
    (calls_reading (o' := Sum.elim (Sum.elim Sum.isLeft fun _ => false) fun _ => false) ((calls_served oracles
      (fun x g => calls_out (fun _ _ => rfl) nofun (hk x g).1) (fun y g => calls_out (fun _ _ => rfl) nofun (hz y g).1) (quiet fun _ => rfl)
      (h · _ _ _)).mono (by omega)) fun y => ?_)
    (calls_reading (o' := Sum.elim (Sum.elim Sum.isRight fun _ => false) fun _ => false) ((calls_served (z := 0) coins
      (fun x g => calls_out nofun nofun (.none _ _)) (fun y g => calls_out nofun nofun (.none _ _)) (quiet fun _ => rfl)
      (h · _ _ _)).mono (by omega)) fun y => ?_)
    (calls_reading ((calls_served (z := 0) streams (fun x g => calls_out nofun nofun (.none _ _)) (fun y g => calls_out nofun nofun (.none _ _))
      (quiet fun _ => rfl) (h · _ _ _)).mono (by omega)) fun y => ?_)
    fun j => calls_reading ((calls_served (u := fun z => (z.opens j).toNat) (c := e * M + d) (opens j)
      (fun x g => calls_out nofun (fun _ _ _ => rfl) (hk x g).2) (fun y g => calls_out nofun (fun _ _ _ => rfl) (hz y g).2) (fun s y t => ?_)
      fun y => (paths_le (paths_add (h y 0 e 0) (charged_further (h' y j))) fun x => ?_).mono (by omega)).mono (by rw [mul_add]; omega)) fun y => ?_
  · rcases y with (_ | _ | _) | _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · rcases y with (_ | _ | _) | _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · rcases y with (_ | _ | _) | _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · rcases y with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  · unfold charge; split <;> simp
  · rcases y with (_ | _ | _) | _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩

variable [AddCommGroup Key] (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
theorem oracles_floor (w y t) : Law.Calls Sum.isLeft (floor loads F Q party G H w (one party G) y t) (y matches .inl (.inl _) : Bool).toNat := by
  have use (b x) (t : Gate J κ σ) {γ : Type} (f : Broad × Gate J κ σ → γ) (k) : Law.Calls Sum.isLeft
      (((Crossed.gate (O := Outer J) (RO := Outer.Ans) (Z := Sender J κ) (K := Key) party (.inr (b, x)) t).bind fun r => .ret (f r)).via
        (answers party G w (one party G))) k := by
    simp only [Crossed.gate]; split <;> exact trivial
  rcases y with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact use _ _ t _ _
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact trivial
  · by_cases f : Crossed.Free party t.1 s a u <;> simp only [floor, Own.outward, Prog.serve, Crossed.gate, f, if_true, if_false] <;> exact trivial
  · exact use _ _ t _ _
omit [AddCommGroup Key] in
attribute [local irreducible] Own.host constants in
theorem oracles_started {qH q₂ M m} (big : 132 ≤ k) (hk : Spends F k e) (hz : Closes F l e)
    (h : ∀ y, EngineWire.Costs (charge 1 k 0 fun _ => 0) (A y) (1 * qH + 1 * q₂ + k * M + 0 * m)) (g) :
    (started L g (Own.host J loads (real F H) Q L n) lastOne A).Calls (· matches .inl (.inl _)) (qH + q₂ + k * M + l) := by
  have oracles : Own.Paying J loads (real F H) Q κ σ (Sender J κ) (· matches .inl (.inl _)) 1 k 0 l fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_order (b := 0) (d := 0) (e := 0) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]; omega), fun _ _ => Own.marked (real_moves hk ..), fun _ _ => Own.marked (real_ends hz ..),
      fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  have start (s) : Fit (Program.Fixed.start (Γ := J.engine) L s).2.2.1.runs := nofun
  exact (Apart.constants_free _).bind_le (fun s => (paths_calls (fun x t i => ⟨oracles.own s x t i, leaves_own s x t i⟩) (h _) (start s)).bind
    fun _ => ((Prog.Calls.via (k := 1) (o := (· matches .inl _)) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      ((oracles.last ..).of_le (by rintro (_ | _) <;> exact id)).map.map).mono (one_mul l).le).map) (by omega)
omit [AddCommGroup Key] in
attribute [local irreducible] started floor named answers Crossed.gated reading in
theorem solvers : Solvers := by
  intro T N C R J α K₀ P κ σ F _ _ _ party G H loads Q L n A qH q₂ M m d k e l big hk hl _ h₁ h₂ h₃ h₄ h'
  have h (y) := charged (h₁ y) (h₂ y) (h₃ y) ((h₄ y).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id))
  refine ⟨crossed_solvers _ _ _ _ _ _ _ J.plan κ σ party _ J.prf J.flat _ _ _ _ _ (asking big hk hl h h'), ?_, ?_⟩
  all_goals
    rw [played_eq]
    refine Hop.calls_le (n := 0) (fun _ _ => trivial) (fun w => ?_) (Nat.zero_add _).le
    rw [gated_named]
  · exact Law.calls_map.2 (serve_calls (oracles_floor party G w) (oracles_started big hk hl (h · 1 k 0) _).law _)
  · exact Law.calls_map.2 (serve_calls (coins_floor party G w) (coins_started L n A (fun y => (h₃ y).law) _) _)
omit [AddCommGroup Key] in
theorem named_counts : Named := fun T N C R J α K₀ P κ σ F _ _ _ party G H loads Q L n _ _ _ _ _ d A b c g =>
  have u := Join.Lower.ideal L n (A := Own.passed (absorbed party G A)) (fun _ _ _ => ⟨id, id⟩) Cut.sameMoves Joins.guessCosts Joins.costs
    Whole.Joins.Top.costs (Own.bounded_passed (absorbs T N C R J loads α K₀ P κ σ F Q L n party G H A _ _ _ _ _ d b c)) g
  ⟨u, retold_calls (X := ideal F party G H) (Y := holding F party G H) (fun _ => rfl) u⟩
omit [AddCommGroup Key] in
theorem priced : Priced := fun T N C R J α K₀ P κ σ F _ _ _ party G H ε ε' => by
  refine ⟨fun loads Q L n A => crossed_priced _ _ _ _ _ _ _ J.plan κ σ party _ J.prf J.flat _ _ ε ε', fun B a b => ?_⟩
  have c := (Finset.sum_le_card_nsmul Finset.univ _ _ fun m _ => a m).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have d := (Finset.sum_le_card_nsmul (Finset.range σ.n) _ _ fun m _ => b m).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  unfold back
  dsimp only
  rw [Channels.many_keys _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin]
  linarith
end Graupel.Keygen.Links.Joins.OneKey.Tally
