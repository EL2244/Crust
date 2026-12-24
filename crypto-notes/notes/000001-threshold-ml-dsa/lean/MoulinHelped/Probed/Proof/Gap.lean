import MoulinHelped.Probed.Proof.Plan
import MoulinHelped.Probed.Proof.GapFactor
import MoulinHelped.Probed.Proof.GapMoves
import MoulinHelped.Probed.Proof.GapRules
/-! # The game with tests as a caller of the box of lies -/
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinHelped.Brief
noncomputable section
namespace MoulinHelped.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Brief (Caller CallerP Trail RuledP Fits probing boxE boxL boxR boxI)
open scoped ENNReal
variable {G : Setup} {α β : Type} (g : Oracles) (z : Bool) (aim : Aim G)

def lift (p : Caller G β) : CallerP G β := p.via fun x => .ask (.inl x) .ret
/-- A test goes to the box if the reply would lead to a message. -/
def test : Flying G ⊕ State G → CallerP G Step
  | .inl F => .ask (.inr (F.call z)) fun o => .ret (if o.isSome then F.f.step else .commit)
  | .inr _ => .ret .other
def moveP : (x : Move G) → St G → CallerP G (x.Reply × St G)
  | .online (.peek c r), y => if y.2.2 then .ret (Step.other, y) else (·, y) <$> test z (onwardOf g y.2.1 c r 0)
  | x, y => lift (move g z aim x y)
def callerP (A : Prog (Move G) Move.Reply α) : CallerP G (α × St G) := A.serve (moveP g z aim) start
def kernelP (h : Brief.Host G) (x : Move G) (y : St G × Brief.Box G) : PMF (x.Reply × St G × Brief.Box G) :=
  (lawWith (probing h) (moveP g z aim x y.1) y.2).map fun r => (r.1.1, r.1.2, r.2)
theorem worth_callerP (h : Brief.Host G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) :
    Brief.worthP h (payAt pay) (callerP g z aim A) = Hop.val (kernelP g z aim h) (fun a y => pay a y.1.2) A (start, {}) := by
  unfold Brief.worthP Hop.val callerP
  rw [lawWith_serve, avg_map]; rfl
theorem lawWith_lift (h : Brief.Host G) (p : Caller G β) : ∀ b, lawWith (probing h) (lift p) b = lawWith h p b := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun b => congrArg q.bind (funext fun y => ih y b)
  | ask x k ih => exact fun b => congrArg (h x b).bind (funext fun r => ih r.1 r.2)
theorem peek_or (x : Move G) : (∃ c r, x = .online (.peek c r)) ∨ ∀ c r, x ≠ .online (.peek c r) := by
  by_cases h : ∃ c r, x = .online (.peek c r)
  exacts [.inl h, .inr fun c r e => h ⟨c, r, e⟩]
theorem moveP_other {x : Move G} (h : ∀ c r, x ≠ .online (.peek c r)) (y) : moveP g z aim x y = lift (move g z aim x y) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (h _ _)
theorem kernelP_other (h : Brief.Host G) {x : Move G} (e : ∀ c r, x ≠ .online (.peek c r)) (y) : kernelP g z aim h x y = kernel g z aim h x y := by
  rw [kernelP, moveP_other g z aim e, lawWith_lift]; rfl
/-- The answer to a test. -/
def tested (b : Brief.Box G) : Flying G ⊕ State G → Step
  | .inl F => if F.f.holds ((b.marks F.a.party (back F.a.transcript 1)).getD 0) then F.f.step else .commit
  | .inr _ => .other
theorem kernelP_peek (h : Brief.Host G) (c r) (y : St G × Brief.Box G) : kernelP g z aim h (.online (.peek c r)) y =
    .pure (if y.1.2.2 then Step.other else tested y.2 (onwardOf g y.1.2.1 c r 0), y) := by
  simp only [kernelP, moveP]
  split_ifs
  · exact PMF.pure_map ..
  rcases onwardOf g y.1.2.1 c r 0 with F | s
  · refine (congrArg (PMF.map _) (PMF.pure_bind ..)).trans ((PMF.pure_map ..).trans (congrArg (fun o => PMF.pure (o, y)) ?_))
    show (if (if F.f.holds ((y.2.marks F.a.party (back F.a.transcript 1)).getD 0) then some (0 : Vals) else none).isSome then F.f.step else Step.commit) = _
    simp only [tested]; split_ifs <;> simp_all
  · exact PMF.pure_map ..
theorem tested_eq (s : State G) (u c r) : tested (boxOf s u) (onwardOf g (blank s) c r 0) = s.probed g c r := by
  rw [onwardOf, State.probed, show (blank s).runs = s.runs from rfl, show (blank s).fast.waits = s.fast.waits from rfl]
  rcases s.runs[c]? with _ | a
  · rfl
  rcases s.fast.waits.lookup c with _ | k
  · rfl
  simp only [flying]
  cases (k r 0).head g <;> rfl

/-! ## Factor -/
variable {g z aim}
theorem kernelP_keeps {h : Brief.Host G} (P : St G × Brief.Box G → Prop) (old : ∀ x y, P y → ∀ r ∈ (kernel g z aim h x y).support, P r.2) (x y) (d : P y) :
    ∀ r ∈ (kernelP g z aim h x y).support, P r.2 := by
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  · rw [kernelP_peek]; intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  · rw [kernelP_other g z aim h e]; exact old x y d
theorem factorP (parts : Parts) {pad : Pad G} {h : Brief.Host G} (pay : α → State G × Bool → ℝ≥0∞) (A) (acts : Acts g z pad h) (opens : Opens h)
    (fair : Fair pay) : playP g (hooksOf (fun _ => drawWideMask) false pad) aim pay A = Brief.worthP h (payAt pay) (callerP g z aim A) := by
  rw [worth_callerP, hooksOf_plain]
  let η : Hooks G X := plainHooks (fun _ => drawWideMask) pad
  refine val_eq_live (h := fun x (y : St G) => (stepP (modeOn g η aim) (tests g) x y : PMF (x.Reply × St G)))
    (fun (y : St G) (y' : St G × Brief.Box G) => y.2.2 = false ∧ ∃ u, y' = ((y.1, blank y.2.1, false), boxOf y.2.1 u))
    (·.2.2 = true) (·.1.2.2 = true) (val_dead _ (fun a y d => fair.void a _ (.inl d)) fun x y d => ?_)
    (val_dead _ (fun a y d => fair.void a _ (.inl d)) (kernelP_keeps _ (kernel_stays parts aim))) ?_ ?_ A start _ ⟨rfl, 0, rfl⟩
  · rcases peek_or x with ⟨c, r, rfl⟩ | e
    · intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    · exact stepP_other (modeOn g η aim) (tests g) e y ▸ stepAt_lost parts η aim x y d
  · rintro a ⟨w, s, _⟩ _ ⟨rfl, u, rfl⟩
    exact (fair.seen a _ _ _ (seen_blank s)).symm
  rintro x ⟨w, s, _⟩ _ F F' ⟨rfl, u, rfl⟩ dead dead' rel
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  · rw [kernelP_peek]
    refine (Up.mean_pure ..).trans (Eq.symm ((Up.mean_pure ..).trans ?_))
    simp only [Bool.false_eq_true, if_false, tested_eq]
    exact (rel _ (w, s, false) _ ⟨rfl, u, rfl⟩).symm
  · rw [kernelP_other g z aim h e]
    exact (congrArg (avg · F) (stepP_other (modeOn g η aim) (tests g) e _)).trans (factor_step parts aim acts opens x w s u F F' dead dead' rel)

/-! ## Rules -/
variable {P : Trail G → Brief.Ask G → Prop}
variable (P) in
def ObeysP : CallerP G β → Trail G → (β → Trail G → Prop) → Prop
  | .ret a, l, Q => Q a l
  | .draw p k, l, Q => ∀ y ∈ p.support, ObeysP (k y) l Q
  | .ask (.inl x) k, l, Q => P l x ∧ ∀ r, Fits x r → ObeysP (k r) ((x, r.isSome) :: l) Q
  | .ask (.inr c) k, l, Q => Brief.Ok l (.inr c) ∧ ∀ r, ObeysP (k r) l Q
theorem ruledP_bind {k : β → CallerP G α} {Q} (h : ∀ a l, Q a l → RuledP P (k a) l) (p : CallerP G β) :
    ∀ l, ObeysP P p l Q → RuledP P (p.bind k) l := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih =>
    cases x with
    | inl x => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
    | inr c => exact fun l o => ⟨o.1, fun r => ih r _ (o.2 r)⟩
theorem obeysP_lift {Q} (p : Caller G β) : ∀ l, Obeys P p l Q → ObeysP P (lift p) l Q := by
  induction p with
  | ret a => exact fun _ => id
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
theorem ruledP_serve {Q σ : Type} {R : Q → Type} (H : (x : Q) → σ → CallerP G (R x × σ)) (Inv : σ → Trail G → Prop)
    (step : ∀ x y l, Inv y l → ObeysP P (H x y) l fun r => Inv r.2) (A : Prog Q R α) : ∀ y l, Inv y l → RuledP P (A.serve H y) l := by
  induction A with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun y l i b _ => ih b y l i
  | ask x k ih => exact fun y l i => ruledP_bind (fun r l i => ih r.1 r.2 l i) _ l (step x y l i)
theorem ruledP_mono {P P' : Trail G → Brief.Ask G → Prop} (h : ∀ l x, P l x → P' l x) (A : CallerP G α) :
    ∀ l, RuledP P A l → RuledP P' A l := by
  induction A with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun l r y hy => ih y l (r y hy)
  | ask x k ih =>
    cases x with
    | inl x => exact fun l r => ⟨h _ _ r.1, fun y hy => ih y _ (r.2 y hy)⟩
    | inr c => exact fun l r => ⟨r.1, fun y => ih y _ (r.2 y)⟩
theorem rulesP (fronts : Fronts) (firsts : Firsts) (kept : Kept') (hG : G.Ok) (bare : z → Bare aim) (A : Prog (Move G) Move.Reply α) :
    RuledP (Both G) (callerP g z aim A) [] := by
  refine ruledP_serve _ (Inv g z) (fun x y l inv => ?_) A _ _
    (.inr ⟨[], (kept G g hG).1, fun _ => by simp, nofun, nofun, rfl, fun _ => nofun⟩)
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  swap; · rw [moveP_other g z aim e]; exact obeysP_lift _ _ (rules_step fronts firsts kept hG bare x y l inv)
  simp only [moveP]
  split_ifs with lost
  · exact inv
  obtain ⟨ds, W, R⟩ := inv.resolve_left lost
  rcases fl : onwardOf g y.2.1 c r 0 with F | s
  · obtain ⟨C, hC, key, L⟩ := flights G g y.1 y.2.1 ds (.fastNext c r 0) F hG W (congrArg Sum.getLeft? fl)
    have hC' := W.tidy.at_no hC
    exact ⟨(L.ok hG W.tidy hC' R (Up.crowds_length y.1 ds ▸ (List.getElem?_eq_some_iff.1 hC').1)).1, fun _ => inv⟩
  · exact inv

/-! ## Moves -/
theorem movesP (parts : Parts) (fronts : Fronts) (firsts : Firsts) (kept : Kept') (calm : Calm) (entering : Entering)
    (sending : Sending) (firstly : Firstly) (hG : G.Ok) (pay : α → State G × Bool → ℝ≥0∞) (A) (fair : Fair pay) :
    Brief.worthP boxL (payAt pay) (callerP g false World.ideal A) ≤ Brief.worthP boxR (payAt pay) (callerP g true (Aim.unguarded World.ideal) A) := by
  rw [worth_callerP, worth_callerP]
  refine val_le_alive (Linked g) Dead (val_dead _ (fun a y d => fair.void a _ d) (kernelP_keeps _ (dead_stays parts _))) ?_ ?_ A _ _
    ⟨[], [], 0, rfl, (kept G g hG).1, ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl⟩
  · rintro a ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ ⟨ds, p, γ, rfl, W, J, rfl⟩
    exact (fair.seen a _ _ _ (seen_less W J)).ge
  intro x y y' F F' lk live dead rel
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  swap
  · rw [kernelP_other _ _ _ _ e, kernelP_other _ _ _ _ e]
    exact moves_step parts fronts firsts kept calm entering sending firstly hG x y y' F F' lk live dead rel
  rw [kernelP_peek, kernelP_peek, Up.mean_pure, Up.mean_pure]
  refine le_of_eq_of_le (congrArg (fun o => F (o, y)) ?_) (rel _ _ _ lk)
  obtain ⟨⟨w, s, _⟩, b⟩ := y; obtain ⟨_, b'⟩ := y'
  obtain ⟨ds, p, γ, rfl, W, J, rfl⟩ := lk
  simp only [Bool.false_eq_true, if_false]
  rcases fl : onwardOf g s c r 0 with F | s₁
  · have e := (sending G g w s ds p γ b b' (.fastNext c r 0) F hG W J (congrArg Sum.getLeft? fl)).1
    rcases fl' : onwardOf g (less s γ) c r 0 with F' | s₂
    · obtain rfl := Option.some.inj ((congrArg Sum.getLeft? fl').symm.trans e)
      have hm : b'.marks = b.marks := J.tables.2
      simp only [tested, hm]; rfl
    · cases (congrArg Sum.getLeft? fl').symm.trans e
  · have e := (calm G g w s ds p γ b b' (.fastNext c r 0) hG W J (congrArg Sum.getLeft? fl)).1
    rcases fl' : onwardOf g (less s γ) c r 0 with F' | s₂
    · cases (congrArg Sum.getLeft? fl').symm.trans e
    · rfl

/-! ## The count of tests -/
theorem calls_more {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R β} : ∀ {m n}, Law.Calls o p m → m ≤ n → Law.Calls o p n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h l b hb => ih b (h b hb) l
  | ask x k ih => exact fun h l => ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem calls_lift {k : β → CallerP G α} {n} (h : ∀ a, Law.Calls Sum.isRight (k a) n) (p : Caller G β) : Law.Calls Sum.isRight ((lift p).bind k) n := by
  induction p with
  | ret a => exact h a
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨Nat.zero_le _, fun r => ih r⟩
theorem tests_le (A : Prog (Move G) Move.Reply α) : ∀ y M, Law.Calls Move.isPeek A M → Law.Calls Sum.isRight (A.serve (moveP g z aim) y) M := by
  induction A with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun y M h b hb => ih b y M (h b hb)
  | ask x k ih =>
    intro y M h
    have less (r y) := calls_more (ih r y _ (h.2 r)) (Nat.sub_le ..)
    show Law.Calls _ ((moveP g z aim x y).bind _) M
    rcases peek_or x with ⟨c, r, rfl⟩ | e
    swap; · rw [moveP_other g z aim e]; exact calls_lift (fun r : x.Reply × St G => less r.1 r.2) _
    simp only [moveP]
    split_ifs
    · exact less _ _
    rcases onwardOf g y.2.1 c r 0 with F | s
    · exact ⟨h.1, fun o => ih _ y _ (h.2 _)⟩
    · exact less _ _

theorem briefsP_of (pads : Brief.PadsP) (veils : Brief.VeilsP) : BriefsP := by
  intro G α g pay A M hG fair hM
  have rules (z) (aim : Aim G) := rulesP (g := g) (z := z) (aim := aim) (α := α) fronts_holds firsts_holds kept_holds hG
  rw [factorP (z := false) parts pay A (acts_padded g) opens_eager fair, factorP (z := true) parts pay A (acts_ideal g) (opens_lazy _) fair,
    pads G _ _ _ (rules false _ nofun A)]
  exact (movesP parts fronts_holds firsts_holds kept_holds (calm_of truth) (entering_of enters_holds) sending firstly hG pay A fair).trans
    (veils G _ _ _ M (fun r => fair.most _ _) (ruledP_mono (fun _ _ => And.left) _ _ (rules true _ (fun _ => bare_unguarded _) A)) (tests_le A _ M hM))
end MoulinHelped.Gap
