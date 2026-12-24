import Graupel.Keygen.Quantum.Proof.Late.HopTools
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Links.Proof.Switches
/-! # The program with its log: fresh calls, few tests, and the counts of calls in superposition -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links Links.Counts
open Common.Hop (leaves_true)
open MoulinUnaided (Bits)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_serve costs_of_calls)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

instance (z : Oracle) : Nonempty z.Ans := z.dist.support_nonempty.nonempty
instance (z : Stream) : Nonempty z.Ans := z.dist.support_nonempty.nonempty
instance : (x : Prim Λ) → Nonempty x.Ans := fun x => by cases x <;> infer_instance
instance : (x : Links.Call Λ T N F ⊕ Names) → Nonempty (Tamper.Named (Links.Call.Ans Λ T N F) Names x)
  | .inl (.inl x) => ⟨Tamper.refusal F T N x⟩
  | .inl (.inr (.inl z)) => inferInstanceAs (Nonempty z.Ans)
  | .inl (.inr (.inr (.inl _))) => ⟨0⟩
  | .inl (.inr (.inr (.inr _))) => ⟨none⟩
  | .inr _ => ⟨()⟩

/-! ## Weights -/
theorem weighs_upper (W : Rates) {k n : ℕ} (f : W.Fits k n) (l : 8960 * W.ora ≤ n) (x) (u : Bool × Floor Λ T N F) :
    Weighs W.weight (upper Λ T N C loads F x u) (rate W.ora W.G n x) := by
  obtain ⟨b, s, g, e⟩ := u
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine costs_map (costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move W.ora x g)) ?_) trivial)
    cases x <;> first | exact le_rfl | exact l
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step f o)))
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial
theorem weighs_watch {c : (Oracle ⊕ Stream) ⊕ Prim Λ → ℕ} {a : ℕ} (h : ∀ x, c (.inr (.G x)) ≤ a) (s p) :
    Weighs c (watch N C s p) (128 * a) := by
  cases p <;> first | trivial | exact costs_map (weighs_among fun _ _ => ⟨h _, fun _ => trivial⟩)
theorem weighs_logging (W : Rates) {k n : ℕ} (f : W.Fits k n) (l : 8960 * W.ora ≤ n) (x) (u : (Bool × Floor Λ T N F) × Log) :
    Weighs W.weight (logging T N C loads F x u) (rate W.ora W.G (128 * W.G + n) x) := by
  unfold logging; split
  · exact costs_add (weighs_watch (fun _ => le_rfl) ..) fun _ => costs_map (weighs_upper W f l ..)
  · refine costs_then (weighs_upper W f l ..) ?_
    unfold rate; split_ifs <;> omega
variable {A : Links.Adversary Λ T N C loads F} {q d h M : ℕ}
theorem few_tests (s : Sends mark A M) : Law.Calls (isTest Λ) (watched A) (128 * M) := by
  let W : Rates := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  have := costs_add (costs_serve (weighs_logging (C := C) (loads := loads) W (k := 0) (n := 128) (by simp [W, Rates.Fits]) (by simp [W]))
    (costs_of_calls (d := 128) (s ()) fun x => by
      simp only [rate, mark, W]; cases Links.isOracle x <;> cases isHash x <;> simp) ((false, Seat.blank, firstConfig T N C F, []), []))
    (f := fun r => (· ∧ ¬ Clash r.2.2) <$> closing Λ T N F r.1 r.2.1.2) (m := 0)
    fun _ => costs_map (costs_map (weighs_oracles (fun _ => le_rfl) (weighs_goal 0 ..)))
  refine this.calls ?_
  rintro (x | x); · exact le_rfl
  cases x <;> exact le_rfl

/-! ## Fresh calls -/
theorem fresh_watched (l : T ≤ N) : Fresh Λ N C (watched A) ∅ := by
  have all {β : Type} (p : Prog (Links.Call Λ T N F ⊕ Names) (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types)) {u S}
      (h : Passed u.1 S) {f : _ → Steps Λ β} (hf : ∀ r S', Fresh Λ N C (f r) S') :
      Fresh Λ N C (p.serve (logging T N C loads F) u >>= f) S := by
    induction p generalizing u S with
    | ret a => exact hf ..
    | draw q k ih => exact fun b _ => ih b h
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]
      unfold logging; split
      · rw [LawfulMonad.bind_assoc]
        refine fresh_bind (z := default) (n := 128 * 0) (weighs_watch (fun _ => by simp [rough, Prim.Fair]) ..) (leaves_true _)
          (Nat.zero_le _) (by simp) subset_rfl fun y _ S' m => ?_
        rw [bind_map_left]
        exact fresh_upper l _ ⟨h.1, h.2.1, fun z c => h.2.2 z (m c)⟩ fun r _ v => ih r.1 v
      · rw [bind_map_left]; exact fresh_upper l _ h fun r _ v => ih r.1 v
  refine all _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => False.elim⟩ fun r S => ?_
  rw [closing, Functor.map_map]
  exact fresh_bind (z := default) (weighs_oracles (fun _ => le_rfl) (weighs_goal 0 ..)) (leaves_true _) (Nat.zero_le _) (by simp)
    subset_rfl fun _ _ _ _ => trivial

/-! ## Calls in superposition -/
/-- The calls of oracles and of G, among the calls to the store and among those to its parts. -/
def onSteps : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool := Sum.elim (fun _ => true) (· matches .G _)
def onVows {X Id Rnd W : Type} : Vows.Call X Id Rnd W → Bool | .G _ => true | _ => false
def onPrints {X Id Rnd Fp : Type} : Prints.Call X Id Rnd Fp → Bool | .G _ => true | _ => false
def onPieces : Piece Λ → Bool := Sum.elim (fun _ => true) <| Sum.elim (fun _ => false) <| Sum.elim (fun _ => false) <|
  Sum.elim onVows <| Sum.elim onPrints fun _ => false
theorem acts_watched (u : Acts mark q d h A) (s : Sends mark A M) : Acts onSteps q d (h + 9216 * M + 4) fun _ : Unit => watched A := by
  let W : Rates := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  have w (x : (Oracle ⊕ Stream) ⊕ Prim Λ) : (onSteps x).toNat ≤ W.weight x := by
    rcases x with x | x; · exact le_rfl
    cases x <;> exact le_rfl
  refine Acts.code (R := Tamper.Named (Links.Call.Ans Λ T N F) Names) u (c := (!mark ·)) (o' := onSteps) ⟨_, fun _ : Unit => pure ((), (false, Seat.blank, firstConfig T N C F, []), []),
    logging T N C loads F, fun a s => (· ∧ ¬ Clash s.2) <$> closing Λ T N F a s.1.2⟩ (w₁ := 0) (w := 9216) (w₃ := 4) (B := fun _ => True)
    ?_ s (fun _ => trivial) (fun x t hx _ => Law.calls_iff.1 ?_) fun a t _ => ?_
  · rintro ((x | z | x | ⟨i, o⟩) | σ) ⟨⟨b, s, g, e⟩, l⟩ hx
    · cases x <;> try cases hx
      exact ⟨.ask (.inl (.inl _)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [logging, upper, front, if_true]; rfl⟩
    · exact ⟨.ask (.inl (.inr z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr (.G x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · cases hx
    · cases hx
  · refine Law.calls_mono ((weighs_logging W (k := 0) (n := 9088) (by simp [W, Rates.Fits]) (by simp [W]) x t).calls w) ?_
    simp only [mark, Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
    simp [rate, mark, hx, W]
  · exact (costs_map (costs_map (weighs_oracles (d := 1) (fun _ => le_rfl) (weighs_goal 1 ..)))).calls w
/-- The marked calls, or else the question for the flag. -/
def quiet : Bool → Piece Λ → Bool | true => onPieces | false => (· matches .inr (.inr (.inr (.inr (.inl .lost)))))
theorem quiet_answer (b late : Bool) (x : (Oracle ⊕ Stream) ⊕ Prim Λ) (w : Lay Λ) (hx : b → ¬ onSteps x) :
    (Lay.answer N C late x w).Calls (quiet b) 0 := by
  have z {y : Piece Λ} (h : quiet true y = false := by rfl) (h' : quiet false y = false := by rfl) :
      (Prog.ask y .ret : Pieces Λ _).Calls (quiet b) 0 := ⟨by cases b <;> simp [h, h'], fun _ => trivial⟩
  have st (i j y o) : (w.stream C i j y o).Calls (quiet b) 0 := .ite trivial z
  have pd (y) : (padding (Λ := Λ) y).Calls (quiet b) 0 := z
  rcases x with z | x
  · cases b
    exacts [⟨le_rfl, fun _ => trivial⟩, absurd rfl (hx rfl)]
  cases x with
  | link => trivial
  | pad => exact (pd _).bind_le (fun _ => (pd _).map) le_rfl
  | tag => exact .map (.ite trivial z)
  | test i j e h t =>
    refine .map (.ite (.map ?_) z)
    cases e
    exacts [trivial, z, trivial, trivial]
  | point => exact .map (.ite (st ..) (st ..))
  | encrypt | decrypt | stored => exact .map (st ..)
  | masks | errors | coinKey => exact .map z
  | vow i h x =>
    refine .ite (.map z) ((pd _).bind_le (b := 0) (fun _ => ?_) le_rfl)
    cases late
    exacts [(pd _).map.bind_le (b := 0) (fun _ => .map z) le_rfl, .map z]
  | reveal i =>
    rw [Lay.answer]; split
    exacts [trivial, (pd _).bind_le (b := 0) (fun _ => .map z) le_rfl]
  | G x =>
    cases b
    exacts [.map (.ite ⟨le_rfl, fun _ => trivial⟩ ⟨le_rfl, fun _ => trivial⟩), absurd rfl (hx rfl)]
instance (c : Read Λ) : Nonempty (Tools.Secret.Ans Λ c.x) := inferInstance
instance : (x : MoulinUnaided.EngineWire.Tags.Call (Λ.Paired Λ.Name Λ.Hist) Key) → Nonempty x.Ans := fun x => by cases x <;> infer_instance
instance : (x : Vows.Call Digest Party Digest Bits) → Nonempty (x.Ans Digest) := fun x => by cases x <;> infer_instance
instance : (x : Prints.Call Digest Party Digest Digest) → Nonempty (x.Ans Bits) := fun x => by cases x <;> infer_instance
instance : ∀ x : MoulinUnaided.EngineWire.Tags.Call (Λ.Paired Λ.Name Λ.Hist) Key ⊕ Links.Named.Call Party (Λ.KeyName × Λ.Hist) Padded ⊕
    Vows.Call Digest Party Digest Bits ⊕ Prints.Call Digest Party Digest Digest ⊕ Read Λ, Nonempty (Two MoulinUnaided.EngineWire.Tags.Call.Ans
      (Two (fun _ => Padded) (Two (Vows.Call.Ans Digest) (Two (Prints.Call.Ans Bits) fun c : Read Λ => Tools.Secret.Ans Λ c.x))) x) :=
  twoNonempty
theorem acts_laid (late : Bool) {Z : Steps Λ Prop} {n : ℕ} (u : Acts onSteps q d n fun _ : Unit => Z) :
    Acts onPieces q d n fun _ : Unit => laid N C late Z := by
  refine u.code (c := fun _ => false) (M := 0) (o' := onPieces) ⟨_, fun _ : Unit => pure ((), ⟨default, 0, fun _ => none⟩),
    Lay.answer N C late, fun a _ => printing .lost >>= fun lost : Prop => pure (a ∧ ¬ lost)⟩ (w₁ := 0) (w := 0) (w₃ := 0)
    (B := fun _ => True) ?_ (fun _ => calls_none _) (fun _ => trivial)
    (fun x t hx _ => Law.calls_iff.1 (quiet_answer true late x t fun _ => hx).law) fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  rintro (z | x) w hx
  · exact ⟨.ask (.inl z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases x <;> try cases hx
    refine ⟨_, ?_, rfl⟩
    split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
end Graupel.Keygen.Quantum.Late
