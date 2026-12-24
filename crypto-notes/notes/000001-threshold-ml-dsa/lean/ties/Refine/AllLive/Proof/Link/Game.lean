import Refine.AllLive.Proof.Link.GameMoves
import Refine.AllLive.Proof.Game.Asked
import Refine.AllLive.Proof.Game.Quantum
/-! # Heads add no term: the whole game, the counts and the bounds -/
noncomputable section
namespace AllLive.Tie.Heads
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Ora rows game)
variable {Y : Setup} {α β : Type}

theorem law_bind {Q σ : Type} {V : Q → Type} (h : (x : Q) → σ → PMF (V x × σ)) (p : Prog Q V α) (f : α → Prog Q V β) :
    ∀ s, lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p with
  | ret a => exact fun s => (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw l k ih => exact fun s => (congrArg l.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact fun s => (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem run_same (K : Calls Y) (g : Y.Tables) (d : Y.Dealings) (seeds coins) {O R} (hf : ∀ y, @Tracks Y O R (K.X g d) g seeds coins y)
    (F : α → Play Y → β) (p : Prog (Sent Y) (Heard Y) α) : ∀ s t, Inv O R s t →
      (lawWith (hostHeads K g d seeds coins) p s).map (fun z => F z.1 z.2.1) =
        (lawWith (@hostAt Y (K.X g d) g seeds coins) (p.serve strip t) s.1).map fun z => F z.1.1 z.2 := by
  induction p with
  | ret a => exact fun s t _ => (PMF.pure_map _ _).trans (PMF.pure_map (fun z : (α × Seen Y.r) × Play Y => F z.1.1 z.2) ((a, t), s.1)).symm
  | draw l k ih =>
    exact fun s t h => (PMF.map_bind _ _ _).trans ((congrArg l.bind (funext fun b => ih b s t h)).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    intro s t h
    rw [lawWith, Prog.serve, law_bind, PMF.map_bind, PMF.map_bind]
    cases x with
    | inl z =>
      rw [show lawWith (@hostAt Y (K.X g d) g seeds coins) (strip (.inl z) t) s.1 = PMF.pure ((g z, t), s.1) from PMF.pure_bind _ _,
        PMF.pure_bind]
      exact (PMF.pure_bind _ _).trans (ih (g z) s t h)
    | inr y =>
      obtain ⟨b, e, hb⟩ := hf y s t h
      rw [e, hostHeads, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun f => ?_)
      simp only [comp_def, (hb f).1, returned_ok, Option.getD_some]
      exact ih _ _ _ (hb f).2
theorem played_same (h : Wraps) (K : Calls Y) (hr : Y.r ∈ rows) (B : Y.Dealings → Headed Y) (g) :
    playedHeads K B g = played K (fun d => (B d).plain) g := by
  refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seeds => congrArg (unif _).bind (funext fun coins =>
    congrArg (unif _).bind (funext fun d => congrArg (Option.elim _ _) (funext fun own => ?_)))))
  obtain ⟨R, _, ⟨M, -⟩, P, -⟩ := @h Y.φ (K.O g d) (K.X g d) (K.runs g d)
  refine (run_same K g d seeds coins (@tracks Y (K.X g d) _ R M P hr g (K.tables g d) seeds coins) (fun o s => decide (Wins g o s)) _ _ _
    (.start _ _)).trans ?_
  rw [show host K g d seeds coins = @hostAt Y (K.X g d) g seeds coins from funext fun y => by cases y <;> rfl]
  symm
  show PMF.map _ (lawWith _ (Prog.bind _ _) _) = _
  rw [law_bind, PMF.map_bind]
  exact congrArg _ (funext fun _ => PMF.pure_map _ _)

/-! ## Counts -/
theorem strip_moves (y : Sent Y) (t) : Law.Calls (!·.isLeft) (strip y t) (!y.isLeft).toNat := by
  rcases y with z | ⟨_ | _ | _ | _ | _ | _, u⟩ <;> simp only [strip] <;> (repeat' split) <;>
    first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | skip
  · refine ⟨le_rfl, fun r => ?_⟩
    simp only [Prog.bind]
    (repeat' split) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · refine ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem strip_oracles (y : Sent Y) (t) : Law.Calls Sum.isLeft (strip y t) (if y.isLeft then 1 else 3) := by
  rcases y with z | ⟨_ | _ | _ | _ | _ | _, u⟩ <;> simp only [strip, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, if_true, if_false] <;>
    (repeat' split) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | skip
  · refine ⟨Nat.zero_le _, fun r => ?_⟩
    simp only [Prog.bind]
    (repeat' split) <;> first | trivial | exact ⟨show 1 ≤ 3 by decide, fun _ => trivial⟩
  · refine ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨show 1 ≤ 1 by decide, fun _ => ?_⟩⟩⟩
    show Law.Calls _ (ite _ _ _) _
    split <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem counted {A : Headed Y} {q M : ℕ} (h : A.Counted q M) : Counted A.plain (q + 3 * M) M :=
  ⟨fun i => Hop.calls_add (m := 0) (calls_both strip_oracles _ _ _ _ (h.1 i) (h.2 i)) fun _ => trivial,
    fun i => Hop.calls_add (m := 0) (calls_serve strip_moves _ _ _ (h.2 i)) fun _ => trivial⟩
theorem unheaded_of (h : Wraps) : Unheaded := fun _ K hr =>
  ⟨played_same h K hr, fun A => ⟨congrArg above (funext (played_same h K hr fun _ => A)), fun _ _ => counted⟩⟩
theorem secureHeads_of (h : Unheaded) (s : Secure) : SecureHeads := fun Y K A S α F q M Qh hr hC hS hh hα hπ hq hA hc hQ => by
  obtain ⟨e, c⟩ := (h Y K hr).2 A
  exact e ▸ s Y K A.plain S α F _ M Qh hr hC hS hh hα hπ hq (c q M hA) hc (by rw [add_mul] at hQ; omega)

/-! ## Calls of the hash of a dealing -/
section
variable {Q Q' Q'' σ : Type} {V : Q → Type} {V' : Q' → Type} {V'' : Q'' → Type}
theorem via_bind (h : (x : Q) → Prog Q' V' (V x)) (p : Prog Q V α) (f : α → Prog Q V β) :
    (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact (congrArg (h x).bind (funext ih)).trans (Prog.bind_assoc ..).symm
theorem via_back (h : (x : Q) → Prog Q' V' (V x)) (h' : (x : Q') → Prog Q V (V' x)) (e : ∀ x, (h x).via h' = call x) (p : Prog Q V α) :
    (p.via h).via h' = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact (via_bind h' _ _).trans (by rw [e]; exact congrArg (Prog.ask x) (funext ih))
theorem silent {o : Q' → Bool} {k : (x : Q) → Prog Q' V' (V x)} (hk : ∀ x, Law.Calls o (k x) 0)
    (p : Prog Q V α) : Law.Calls o (p.via k) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact Hop.calls_add (m := 0) (hk x) ih
end
theorem plain_on (B : HeadedAsker Y) (d : Y.Dealings) : B.plain.on d = (B.on d).plain := funext fun i => by
  unfold HeadedAsker.plain Asker.on Headed.plain HeadedAsker.on
  refine (via_bind _ _ _).trans (congrArg (Prog.bind · _) ?_)
  generalize B i = p, Seen.start = t
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with z | y
    · exact ih _ t
    · refine (via_bind _ _ _).trans ?_
      rw [via_back _ _ fun _ => rfl]
      exact congrArg (strip y t).bind (funext fun r => ih r.1 r.2)
theorem numbersHeads_of (h : Unheaded) (a : AskedNumbers) : NumbersHeads :=
  fun φ C qc qs K B S n q M hn n96 h1 h2 h3 h4 h5 h6 h7 h8 h9 a1 a2 a3 a4 => by
  have e : playedHeads K B.on = played K B.plain.on := funext fun g =>
    ((h _ K (by simp [rows])).1 B.on g).trans (congrArg (played K · g) (funext fun d => (plain_on B d).symm))
  rw [e]
  refine a φ C qc qs K B.plain S n (q + 3 * M) M (fun i => Hop.calls_add (m := 0) (calls_serve (fun x t => ?_) _ _ _ (hn i)) fun _ => trivial)
    n96 h1 h2 h3 h4 h5 h6 (fun d => plain_on B d ▸ counted (h7 d)) h8 (by rw [add_assoc q, ← add_mul]; exact h9) a1 a2 a3 a4
  rcases x with z | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine silent (fun _ => ?_) _
    exact ⟨le_rfl, fun _ => trivial⟩

/-! ## Calls in superposition -/
theorem strip_pointwise : Law.Pointwise Sum.isLeft Sum.isLeft 1 (strip (Y := Y)) := fun x t hx => by
  cases x with
  | inl z => exact ⟨call (R := Replies Y) (.inl z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  | inr _ => cases hx
theorem caps_strip {S : Quantum.Regs} {t : Quantum.Tree S (Sent Y) (Heard Y) α} {q d h M : ℕ}
    (ht : t.Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d h) (hm : t.Caps (!·.isLeft) (fun _ => True) q d M) (s : Seen Y.r) :
    (t.serve strip (fun a _ => pure a) s).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (h + 3 * M) ∧
    (t.serve strip (fun a _ => pure a) s).Caps (!·.isLeft) (fun _ => True) q d M := by
  induction t generalizing s q d h M with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact ⟨fun b hb => (ih b (ht b hb) (hm b hb) s).1, fun b hb => (ih b (ht b hb) (hm b hb) s).2⟩
  | ask x k ih =>
    have a1 := ht.1; have b1 := hm.1
    have sum : (if x.isLeft then 1 else 3) + (h - x.isLeft.toNat + 3 * (M - (!x.isLeft).toNat)) ≤ h + 3 * M := by
      cases e : x.isLeft <;> simp only [e] at a1 b1 ⊢ <;> simp at a1 b1 ⊢ <;> omega
    exact ⟨Quantum.caps_after.2 (Law.spends_of_calls (strip_oracles x s) (le_trans (Nat.le_add_right _ _) sum) fun r m l =>
        (ih r.1 (ht.2 r.1) (hm.2 r.1) r.2).1.mono (fun _ e => e) le_rfl le_rfl ((Nat.le_sub_of_add_le' sum).trans l)),
      Quantum.caps_after.2 (Law.spends_of_calls (strip_moves x s) b1 fun r m l =>
        (ih r.1 (ht.2 r.1) (hm.2 r.1) r.2).2.mono (fun _ e => e) le_rfl le_rfl l)⟩
  | act m op k ih => exact ⟨⟨ht.1, fun o => (ih o (ht.2 o) (hm.2 o) s).1⟩, ht.1, fun o => (ih o (ht.2 o) (hm.2 o) s).2⟩
  | layer l f k ih =>
    exact ⟨⟨fun x => Quantum.plain_served strip_pointwise (ht.1 x) s, ht.2.1, ht.2.2.1, (ih ht.2.2.2 hm.2.2.2 s).1⟩,
      fun _ => trivial, ht.2.1, ht.2.2.1, (ih ht.2.2.2 hm.2.2.2 s).2⟩
theorem quantumHeads_of (h : Unheaded) (hc : Carried) (s : SecureQuantum) : QuantumHeads :=
  fun Y K A S α F q d n M hr hC hS hh hα hπ hq hA hM => by
  have caps (i) := caps_strip (hA.2 i) (hM.2 i) Seen.start
  have all := s Y K A.plain S α F q d _ M hr hC hS hh hα hπ hq ⟨hA.1, fun i => (caps i).1⟩ ⟨hA.1, fun i => (caps i).2⟩
  refine ⟨all.1, all.2.1, le_of_eq_of_le ?_ all.2.2⟩
  rw [((h Y K hr).2 A.shadow).1, (hc Y K _ hr).2.1, (hc Y K _ hr).2.1]
  exact chance_alike fun ek => ((Quantum.shadow_serve (fun (o : Bytes × Bytes × Bytes) _ => pure o) (hA.2 _)
    (fun _ u => Quantum.stays_plain strip_pointwise u) A.start Seen.start).serve_left _ _).bind_left _

/-! ## A wrong head binds nothing -/
theorem headBinds_of (h : Wraps) : HeadBinds := fun Y O X hX hr seeds coins s reach f n request ctx msg u => by
  obtain ⟨R, _, ⟨M, -⟩, P, -⟩ := h Y.φ O hX
  have inv : ∃ t, Inv O (R Y.r) s t := by
    induction reach with
    | start => exact ⟨_, .start _ _⟩
    | @step s f y z _ e ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨b, -, hb⟩ := tracks M P hr (g := oracle O) (fun _ _ => rfl) seeds coins y s t ht
      cases same_result e (hb f).1
      exact ⟨_, (hb f).2⟩
  obtain ⟨t, ht⟩ := inv
  obtain ⟨said, s', -, -, e, -, k⟩ := fixes_reveal M P hr (g := oracle O) (fun _ _ => rfl) seeds coins u n request ctx msg s.1 s.2 t ht
  exact ⟨_, e f, k⟩
end AllLive.Tie.Heads
