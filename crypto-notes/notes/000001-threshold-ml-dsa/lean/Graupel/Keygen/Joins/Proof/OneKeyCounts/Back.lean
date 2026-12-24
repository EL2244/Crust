import Graupel.Keygen.Joins.Proof.OneKeyCounts.Rounds
/-! # One ML-KEM key: the calls of the solvers of the step back -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey.Tally
open Classical Function Common Common.Channels MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_calls via_calls)

theorem serve_two {Q Q' τ β : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Q → Bool} {o : Q' → Bool} {h : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {a k n m : ℕ} (u : ∀ x s, Law.Calls o (h x s) (a * (c x).toNat + k * (c' x).toNat)) {p : Prog Q R β} (v : Law.Calls c p n)
    (w : Law.Calls c' p m) (s : τ) : Law.Calls o (p.serve h s) (a * n + k * m) := by
  induction p generalizing n m s with
  | ret _ => trivial
  | draw p f ih => exact fun b hb => ih b (v b hb) (w b hb) s
  | ask x f ih =>
    refine Hop.calls_le (p := h x s) (u x s) (fun y => ih y.1 (v.2 y.1) (w.2 y.1) y.2) ?_
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' v.1, Nat.add_sub_cancel' w.1]
section
variable {O D α : Type} {RO : O → Type} {F : Later O RO D α} {up : (z : Oracle) → Prog O RO z.Ans} {o : O → Bool} {a k z qH M : ℕ}
  {T N : ℕ} {C : Finset Party} {B : Ideal.Adversary F}
/-- A run of the ideal key generation, where a call of an oracle costs a and a message costs k. -/
theorem play_calls (u : ∀ y, Law.Calls o (up y) a) (h : ∀ x s, Law.Calls o (F.answer x s) (if F.isOracle x then a else k))
    (b : Ideal.Counted B qH M) : Law.Calls o (Ideal.play T N C F up Joins.seeds B) (a * 3 + (a * qH + k * M)) := by
  refine Hop.calls_le (n := a * 3) ?_ (fun κ K _ => serve_two ?_ (b _).1 (b _).2 _) le_rfl
  · refine fun _ _ _ _ => Hop.calls_le (u _) (fun _ => Hop.calls_le (u _) (fun _ => Hop.calls_le (m := 0) (u _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) le_rfl) le_rfl) (by omega)
  rintro (x | y | ch | d | i) ⟨s, g⟩
  · refine Law.calls_map.2 (Law.calls_mono (h x g) ?_)
    simp only [Ideal.isOracle, Ideal.isMessage]
    cases F.isOracle x <;> simp
  · exact Law.calls_map.2 (Law.calls_mono (u y) (by simp [Ideal.isOracle]))
  · cases s
    exacts [fun _ _ => trivial, trivial, trivial]
  · cases s <;> trivial
  · cases s <;> trivial
theorem game_calls (u : ∀ y, Law.Calls o (up y) a) (h : ∀ x s, Law.Calls o (F.answer x s) (if F.isOracle x then a else k))
    (l : ∀ y s, Law.Calls o (F.last y s) z) (b : Ideal.Counted B qH M) :
    Law.Calls o (Ideal.game T N C F up Joins.seeds B) (a * 3 + (a * qH + k * M) + z) :=
  Hop.calls_le (play_calls u h b) (fun _ => Law.calls_map.2 (l ..)) le_rfl
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {α K₀ P : Type} {κ : Capsule K₀} {σ : Slots}
  {F : Opener κ σ P J.late.Hist α} {k e l : ℕ}
theorem offering_spends (one : 1 ≤ e) (h : Spends F k e) : Spends (offering F) k e := by
  rintro (x | y) s
  · refine ⟨(Prog.Calls.via (k := 1) ?_ (h x s).1).mono (one_mul _).le, (Prog.Calls.via (k := 1) ?_ (h x s).2).mono (one_mul _).le⟩
    all_goals rintro (_ | _ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rcases y with _ | _ | _ <;> exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, one, fun _ => trivial⟩
theorem offering_closes (h : Closes F l e) : Closes (offering F) l e := fun a s => by
  refine ⟨(Prog.Calls.via (k := 1) ?_ (h a s).1).mono (one_mul _).le, (Prog.Calls.via (k := 1) ?_ (h a s).2).mono (one_mul _).le⟩
  all_goals rintro (_ | _ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
/-- Over answers that make no call, a message costs k calls of oracles. -/
theorem keeping_moves {g} (hg : ∀ y t, (g y t).Calls (fun _ => true) 0) (one : 1 ≤ e) (h : Spends F k e) : (keeping F g).Moves k :=
  fun x _ b => (under_moves hg (left_mark (offering_spends one h x b.1).1)).bind_le (b := 0) (fun _ => trivial) le_rfl

variable [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin N} {G : K₀ → Written.Input (OnKem.format J) κ → Key}
  {H : K₀ → P × Fin σ.U × κ.CT → Key}
omit [Fintype K₀] [Inhabited K₀] in
theorem holding_moves (one : 1 ≤ e) (h : Spends F k e) : (holding F party G H).Moves k := by
  refine keeping_moves (fun y t => ?_) one h
  rcases y with _ | _ | ⟨j, c, z | p⟩
  any_goals exact trivial
  refine Prog.Calls.map ?_
  simp only [KeyChain.publicSide, byOrigin]
  cases Channels.slotOf (fun s => (t.1.2 s).1) j c none
  exacts [trivial, Crossed.lookup_calls ..]
def derives {X : Type} : Oracle ⊕ Channels.Exchange κ σ X → Bool | .inr (.derive ..) => true | _ => false
def halves {X : Type} : Oracle ⊕ Channels.Exchange κ σ X → Bool | .inr (.send _) => false | y => y.isRight
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] core in
theorem network_calls {B : Ideal.Adversary (ideal F party G H)} {c r} (a : Law.Calls Sum.isLeft (core B) c) (b : Law.Calls Sum.isRight (core B) r) (ek) :
    Law.Calls Sum.isLeft (network party G B ek) c ∧ Law.Calls halves (network party G B ek) r := by
  rw [network_eq]
  have sends {o : Oracle ⊕ Channels.Exchange κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) → Bool} (u : ∀ s, o (.inr (.send s)) = false) :
      Law.Calls o (each σ.n fun s => (call (Sum.inr (Channels.Exchange.send s)) : Net J κ σ P κ.CT)) 0 :=
    Law.calls_mono (Hop.calls_each (n := 0) fun s => ⟨by simp [u], fun _ => trivial⟩) (by simp)
  refine ⟨Hop.calls_le (sends fun _ => rfl) (fun ct => Law.calls_map.2 (serve_calls ?_ a _)) (Nat.zero_add _).le,
    Hop.calls_le (sends fun _ => rfl) (fun ct => Law.calls_map.2 (serve_calls ?_ b _)) (Nat.zero_add _).le⟩
  all_goals
    rintro (z | _ | s | ⟨j, x, z | p⟩) t
    case inr.half.inl =>
      dsimp only [sorting]
      cases Channels.slotOf ct j x none
      exacts [⟨le_rfl, fun _ => trivial⟩, (Crossed.lookup_calls ..).law]
    all_goals first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩
omit [Fintype K₀] [Inhabited K₀] in
theorem exchange_calls {X Y : Type} {V : Y → Type} {F₀ : K₀ → Half κ σ X → Key} {p : Prog (Oracle ⊕ Channels.Exchange κ σ X) (Two Oracle.Ans (Channels.Exchange.Ans κ σ Key)) Prop}
    {mine : Fin σ.n → Half κ σ X → Prog (Oracle ⊕ Y) (Two Oracle.Ans V) Key} {dec : Fin σ.U → κ.CT → Prog (Oracle ⊕ Y) (Two Oracle.Ans V) K₀} {c r} (ct)
    (hm : ∀ s x, (mine s x).Calls Sum.isLeft 0 ∧ (mine s x).Calls Sum.isRight 1) (hd : ∀ j c, (dec j c).Calls Sum.isLeft 0 ∧ (dec j c).Calls Sum.isRight 1)
    (a : Law.Calls Sum.isLeft p c) (b : Law.Calls halves p r) (none : Law.Calls derives p 0) :
    let q := p.via (exchange ct (fun y => .ask (.inl y) .ret) mine (spared F₀ ct mine dec))
    Law.Calls Sum.isLeft q c ∧ Law.Calls Sum.isRight q r := by
  have both {o k} (hm : ∀ s x, (mine s x).Calls o k) (hd : ∀ j c, (dec j c).Calls o k) (j c t x) : (spared F₀ ct mine dec j c t x).Calls o k := by
    unfold spared; cases Channels.slotOf ct j c t; exacts [(hd j c).map, hm ..]
  have l := both (fun s x => (hm s x).1) fun j c => (hd j c).1
  have l' := both (fun s x => (hm s x).2) fun j c => (hd j c).2
  refine ⟨via_calls (fun y => ?_) a, ?_⟩
  · rcases y with y | _ | _ | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ((hm ..).1.bind (b := 0) fun _ => (l ..).bind (b := 0) fun _ => by exact trivial).law, (l ..).law]
  clear a
  induction p generalizing r with
  | ret _ => trivial
  | draw q f ih => exact fun v m => ih v (b v m) (none v m)
  | ask y f ih =>
    refine Hop.calls_le (n := (halves y).toNat) ?_ (fun v => ih v (b.2 v) (Law.calls_mono (none.2 v) (Nat.sub_le ..))) (Nat.add_sub_cancel' b.1).le
    rcases y with y | _ | _ | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, absurd none.1 (by simp [derives]), (l' ..).law]
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] core in
theorem no_derive {B : Ideal.Adversary (ideal F party G H)} (ek) : Law.Calls derives (network party G B ek) 0 := by
  rw [network_eq]
  refine Hop.calls_le (Law.calls_mono (Hop.calls_each (n := 0) fun s => ⟨le_rfl, fun _ => trivial⟩) (by simp))
    (fun ct => Law.calls_map.2 (serve_calls (c := fun _ => false) ?_ (Prog.Calls.none _ 0).law _)) (Nat.zero_add 0).le
  rintro (z | _ | s | ⟨j, x, z | p⟩) t
  case inr.half.inl =>
    dsimp only [sorting]
    cases Channels.slotOf ct j x none
    exacts [⟨le_rfl, fun _ => trivial⟩, (Crossed.lookup_calls ..).law]
  all_goals first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩
omit [AddCommGroup Key] in
attribute [local irreducible] network in
theorem returns : Returns := by
  intro T N C R J α K₀ P κ σ F _ _ _ party G H B qH M k e l one hk hl b
  have b' := retold_calls (X := ideal F party G H) (Y := offering F) (ι := id) (m := fun _ => id) (fun _ => rfl) b
  have u := offering_spends one hk; have v := offering_closes hl
  have net (ek) := network_calls (B := B) (c := qH + k * M + l + 3) (r := e * (M + 1))
    (Law.calls_mono (game_calls (a := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun x s => (u x s).1.law) (fun y s => (v y s).1.law) b') (by omega))
    (Law.calls_mono (game_calls (a := 0) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun x s => (u x s).2.law) (fun y s => (v y s).2.law) b')
      (by rw [mul_add]; omega)) ek
  have slots : Law.Calls Sum.isLeft (toPrfOfSlots (joint party G H) (network party G B)) (qH + k * M + l + 3) ∧
      Law.Calls Sum.isRight (toPrfOfSlots (joint party G H) (network party G B)) (e * (M + 1)) := by
    constructor <;> intro w _
    · exact (exchange_calls _ (fun _ _ => by exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩) (fun _ _ => by exact ⟨trivial, trivial⟩)
        (net _).1 (net _).2 (no_derive (B := B) _)).1
    · exact (exchange_calls _ (fun _ _ => by exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩) (fun _ _ => by exact ⟨trivial, trivial⟩)
        (net _).1 (net _).2 (no_derive (B := B) _)).2
  refine ⟨fun a w => ?_, slots, fun i => ⟨Law.calls_map.2 (serve_calls (fun y s => ?_) slots.1 _), Law.calls_map.2 (serve_calls (fun y s => ?_) slots.2 _)⟩⟩
  · constructor <;> intro keys _ cap _ u _
    · exact (exchange_calls _ (fun _ _ => by exact ⟨trivial, trivial⟩)
        (fun _ _ => by exact ⟨.ite ⟨le_rfl, fun _ => trivial⟩ trivial, .ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩)
        (net _).1 (net _).2 (no_derive (B := B) _)).1
    · exact (exchange_calls _ (fun _ _ => by exact ⟨trivial, trivial⟩)
        (fun _ _ => by exact ⟨.ite ⟨le_rfl, fun _ => trivial⟩ trivial, .ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩)
        (net _).1 (net _).2 (no_derive (B := B) _)).2
  all_goals
    rcases y with y | y
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact Prog.Calls.law (.ite (Crossed.lookup_calls ..).map (.ite ⟨le_rfl, fun _ => trivial⟩ (Crossed.lookup_calls ..).map))
end Graupel.Keygen.Links.Joins.OneKey.Tally
