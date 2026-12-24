import MoulinCores.Statement.Engine.Early
import MoulinCores.Proof.Engine.Heard

/-! # Early calls for weights: the counts -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type} (u v w : ℕ)

/-- The price of an early call. -/
def onEarly : Early → ℕ | .weights .. => v + w | .ready _ => 0
theorem costs_move (c s) : Costs (onRun u v w) (throughMove X c s) (onMail u v w c) := by
  have sim {β : Type} {x : (F.setting C C').Acts β} {k} (hx : x.Calls Enters.isEnter k) : Costs (onRun (F := F) (C := C) (C' := C') u v w)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z)))
      ((4 * u + F.perMove * w) * k) := Costs.via (fun z => Costs.call le_rfl) ((Costs.of_calls hx).times _)
  have o := Enters.only_enter (G := F.setting C C')
  rcases c with z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | z | k | _ | _ | _
  all_goals simp only [throughMove]
  any_goals exact Costs.map (Costs.call le_rfl)
  · refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact (sim (Enters.started_calls ..)).map
  · exact (sim (Enters.fix_calls o ..)).le (Nat.zero_le _)
  · exact (sim (Enters.join_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.reply_calls o (k := 1) (fun _ _ => le_rfl) ..)).le (Nat.mul_one _).le
  · exact (sim (Enters.verdict_calls o ..)).le (Nat.zero_le _)
theorem costs {P : F.MailEager C C' α} {n} (h : Costs (Sum.elim (Sum.elim (onMail u v w) fun _ => 0) (onEarly v ((p.N + 1) * w))) P n) :
    Costs (onWire u v w) (redeeming (translateEarly N X (throughEarly X P))) n := by
  let cR : F.RunCall C C' → ℕ := Sum.elim (Sum.elim (Sum.elim (onRun u v w) fun _ => 0) (onEarly v ((p.N + 1) * w))) fun _ => 0
  have move (c s) : Costs cR ((throughMove X c s).via fun z => call (R := RunCall.Reply) (.inl (.inl (.inl z)))) (onMail u v w c) :=
    Costs.via (fun z => Costs.call le_rfl) (costs_move X u v w c s)
  have a : Costs cR (throughEarly X P) n := by
    refine Costs.map (Costs.serve ?_ h _)
    rintro (((z | x) | y) | e) s
    · exact move ..
    · cases x
      case engine z =>
        refine (move (.inr (.engine z)) s).bind (b := 0) (fun r => ?_) le_rfl
        cases Mail.sent z r.1
        exacts [trivial, Costs.map (Costs.call le_rfl)]
      all_goals exact move ..
    all_goals exact Costs.map (Costs.call le_rfl)
  have b : Costs (Sum.elim (onWire u v w) fun _ => (p.N + 1) * w) (translateEarly N X (throughEarly X P)) n := by
    refine Costs.map (costs_aside _ (Costs.serve ?_ a _))
    rintro ((((z | x) | y) | a | ⟨a, z⟩) | y) s
    · exact Costs.map (Costs.call le_rfl)
    · refine Costs.map (Costs.via ?_ (Swap.costs_move N X u v w x s.1))
      rintro (z | z) <;> exact Costs.call le_rfl
    · trivial
    · trivial
    · exact Costs.ite (Costs.bind (a := (p.N + 1) * w) (b := v) (Costs.call le_rfl) (fun _ => Costs.map (Costs.call le_rfl)) (Nat.add_comm ..).le) trivial
    · trivial
  refine Costs.map (Costs.serve ?_ b _)
  rintro ((z | z | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩) | y) s
  case inl.inr.call.act =>
    cases x
    case enter =>
      simp only [redeem]
      split
      exacts [trivial, Costs.map (Costs.call le_rfl)]
    case round => exact Costs.ite (Costs.map (Costs.call le_rfl)) (Costs.ite trivial trivial)
    case pass => exact Costs.ite trivial (Costs.map (Costs.call le_rfl))
    all_goals exact Costs.map (Costs.call le_rfl)
  case inr =>
    exact (costs_each (k := w) fun _ => Costs.map (Costs.call le_rfl)).bind
      (fun _ => Costs.bind (a := w) (b := 0) (Costs.map (Costs.call le_rfl)) (fun _ => trivial) le_rfl) (Nat.succ_mul ..).ge
  all_goals exact Costs.map (Costs.call le_rfl)
theorem calls {P : F.MailEager C C' α} {h h' h'' m b e} (hP : CallsBeside (fun | .weights .. => true | _ => false) P h h' h'' m b e) :
    (redeeming (translateEarly N X (throughEarly X P))).Calls (h + 4 * m) (h' + e) (F.perMove * m + (p.N + 1) * e) := by
  have k (u v w) : Costs (onWire u v w) (redeeming (translateEarly N X (throughEarly X P)))
      (u * h + v * h' + (4 * u + F.perMove * w) * m + (v + (p.N + 1) * w) * e) :=
    costs N X u v w (((((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _))).add
      ((Costs.of_calls hP.early).times _)).mono
      (by rintro (((z | z | _ | _ | _ | _ | _ | _ | z | _ | _ | _ | _) | _) | _ | _) <;> simp [onMail, onEarly]) le_rfl)
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals rintro (z | z | _) <;> simp [onWire]

/-! ## Calls under digests -/
variable {Z β : Type} {B : Z → Type}
theorem marked {P : F.Caller' Z β B α} {o : F.Heard Z ⊕ F.Labelled → Bool} {o' : F.Heard Z ⊕ Early → Bool} {n} (h : P.Calls o n)
    (h₁ : ∀ c, o' (.inl c) = o (.inl c)) (h₂ : ∀ a, o' (.inr (.ready a)) = false) (h₃ : ∀ g a v, o' (.inr (.weights a v)) = o (.inr (.weights g a v))) :
    (labelled P).Calls o' n := by
  refine calls_aside _ ((Calls.via (k := 1) ?_ h).mono (by omega))
  rintro (c | a | ⟨g, a, v⟩)
  · rw [one_mul, ← h₁]; exact Calls.call _
  · exact Calls.bind_le (a := 0) (b := 0) (Calls.call_zero (by exact h₂ a) 0) (fun _ => Calls.ite (Calls.call_zero rfl 0).map trivial) (Nat.zero_le _)
  · rw [one_mul, ← h₃]
    refine Calls.bind_le (a := 0) (Calls.call_zero rfl 0) (fun _ => Calls.ite (Calls.bind_le (b := 0) (Calls.call _) (fun r => ?_) le_rfl)
      (Calls.call_zero rfl _)) (Nat.zero_add _).le
    cases r
    exacts [Calls.call_zero rfl 0, trivial]
theorem few_via {Q Q' δ : Type} {A : Q → Type} {A' : Q' → Type} {g : (c : Q) → A c → Option δ} {f : (c : Q') → A' c → Option δ}
    {h : (c : Q) → Prog Q' A' (A c)} {m : ℕ}
    (hh : ∀ c S (k : A c → Prog Q' A' α), (∀ r, Few f m (k r) (S ∪ (g c r).toFinset)) → Few f m (h c >>= k) S)
    {P : Prog Q A α} {S} (hP : Few g m P S) : Few f m (P.via h) S := by
  induction P generalizing S with
  | ret a => exact hP
  | draw l K ih => exact fun b => ih b (hP b)
  | ask c K ih => exact hh c S _ fun r => ih r (hP r)
theorem calls_labelled {P : F.MailCaller C C' α} {h h' h'' m b e} (hP : CallsBeside (fun | .weights .. => true | _ => false) P h h' h'' m b e) :
    CallsBeside (fun | .weights .. => true | _ => false) (labelled P) h h' h'' m b e := by
  refine ⟨marked hP.hash ?_ ?_ ?_, marked hP.late ?_ ?_ ?_, marked hP.engine ?_ ?_ ?_, marked hP.moves ?_ ?_ ?_, ?_, marked hP.early ?_ ?_ ?_⟩
  any_goals first | exact fun _ _ _ => rfl | exact fun _ => rfl | (rintro ((z | z | _ | _ | _ | _ | _ | _ | z | _ | _ | _ | _) | _) <;> rfl)
  refine few_aside _ (few_via ?_ hP.names)
  rintro ((c | y) | a | ⟨g, a, v⟩) S k hk
  · exact hk
  · exact hk
  all_goals
    have hk' (r) (T) (e : T = S) := (few_less (hk r)).mono e.le le_rfl
    intro t
    show Few _ _ (ite _ _ _ >>= k) _
    split_ifs
  · exact fun _ => hk' _ _ (by simp [onLeft])
  · exact hk' _ _ (by simp [onLeft])
  · rintro (_ | y)
    · exact fun _ => hk' _ _ (by simp [onLeft])
    · exact hk' _ _ (by simp [onLeft])
  · exact fun _ => hk' _ _ (by simp [onLeft])

end MoulinCores.Run.Soon
