import OutsideTables.Proof.Wire.Rows.Tie

/-! # The two boards with their reads in one order -/
noncomputable section
namespace OutsideTables.Wire.RowStep
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

section Blur
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem blur_map {q q' : Prog Z V α} (f : α → β) (h : Blur ν q q') : Blur ν (f <$> q) (f <$> q') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.left _
theorem blur_ite {c : Prop} [Decidable c] {q q' r r' : Prog Z V α} (a : Blur ν q q') (b : Blur ν r r') :
    Blur ν (if c then q else r) (if c then q' else r') := by split_ifs <;> assumption
theorem blur_each {n : ℕ} {f f' : Fin n → Prog Z V α} (h : ∀ i, Blur ν (f i) (f' i)) : Blur ν (each n f) (each n f') := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).left _
end Blur
theorem blur_board {F F' : Form R} (a : ∀ a S B, Blur (Cell.law R) (F.enrol a S B) (F'.enrol a S B))
    (b : ∀ a b J B, Blur (Cell.law R) (F.hand a b J B) (F'.hand a b J B)) (c : ∀ j l B, Blur (Cell.law R) (F.send j l B) (F'.send j l B))
    (d : F.gated = F'.gated) (E : Caller R Prop) : odds (board C Cs cap F) E ≤ odds (board C Cs cap F') E := by
  refine odds_le (Blur.run (fun x B => ?_) _ _) E
  unfold board
  refine blur_ite ?_ (.refl _)
  cases x
  case enrol => exact blur_map _ (a _ _ _)
  case hand => exact blur_map _ (b _ _ _ _)
  case send => exact c _ _ _
  all_goals (try rw [d]); exact .refl _
theorem blur_send {t t' : (l : Label R) → l.Msg → Board R → Work R l.Msg} (h : ∀ l u B, Blur (Cell.law R) (t l u B) (t' l u B)) (j l B) :
    Blur (Cell.law R) (sendBy Cs t j l B) (sendBy Cs t' j l B) := by
  unfold sendBy
  refine blur_ite (.refl _) (.right _ fun u => ?_)
  dsimp only
  split_ifs
  exacts [(blur_map _ (h _ _ _)).left _, .refl _]
theorem blur_hand {g g' : Name → Work R (Gift R × (Bool → Word))} (h : ∀ n, Blur (Cell.law R) (g n) (g' n)) (k c a b x B) :
    Blur (Cell.law R) (handBy C Cs g k c a b x B) (handBy C Cs g' k c a b x B) :=
  (blur_each fun _ => blur_ite ((h _).left _) (.refl _)).left _

/-- The sum of the honest messages of List. -/
def listTotal (l : Listing p) : Work R (Seeds p) := (fun e => honest C (.coin l.coin) fun a => ∑ j ∈ l.signers \ Cs, e a j) <$> tab (.seeds l.coin)
/-- The sum under a label, from streams and from rows. -/
def fromStreams (l : Label R) : Work R l.Msg := do
  let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
  let r ← each 3 fun g => tab (.rows (z g)); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
  pure (∑ j ∈ S \ Cs, term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (r k.group k · j)) (honest C (.attempt x.attempt) (π · j))
    (honest C (.coin l.listing.coin) (e · j)) l)
def fromRows (l : Label R) (B : Board R) : Work R l.Msg := do
  let S := l.listing.signers; let x := l.position
  let lock ← tab .locks; let g ← tab (.guards x.kit); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
  pure (term (B.held l lock g) (honest C (.attempt x.attempt) fun a => ∑ j ∈ S \ Cs, π a j)
    (honest C (.coin l.listing.coin) fun a => ∑ j ∈ S \ Cs, e a j) l - (← rest C B.desk l))
def leftTotal : (l : Label R) → Work R l.Msg
  | .list l => listTotal C Cs l
  | l => fromStreams C Cs l
def rightTotal (B : Board R) : (l : Label R) → Work R l.Msg
  | .list l => listTotal C Cs l
  | l => do let _ ← each 3 fun g => mine (.rows (homes (R := R) l.listing.signers l.position g)); fromRows C Cs l B
/-- The gift of `rowForm`. -/
def rowGift (ν : Named R) (A : Mat) (a : p.Helper) (S : Finset p.Holder) (n : Name) (y : Pair) : Work R (Gift R × (Bool → Word)) := do
  let y ← lift (gift C Cs {} ν A a S n y); pure ((← rowsOf (.attempt n) a, y.1.2), y.2)
def leftForm : Form R := { padForm C C' Cs with send := sendBy Cs fun l _ _ => leftTotal C Cs l }
def rightForm : Form R where
  enrol a S B := do let _ ← B.points C' 0 a; rowsOf (.enrol S) a
  hand a b J B := do
    let _ ← B.points C' b a; let ν := B.desk.naming b; let S := J.order.signers
    handBy C Cs (fun n => do let _ ← mine (.rows (.attempt n)); rowGift C Cs ν B.matrix a S n (J.noise n a))
      (fun t => rowsOf (.kits b t) a) (fun n => lift (sealing Cs ν a S n)) a b J.order B
  send := sendBy Cs fun l _ B => rightTotal C Cs B l

theorem honest_sum {β : Type} [AddCommMonoid β] (y : Item) (S : Finset p.Holder) (g : p.Helper → p.Holder → β) :
    ∑ j ∈ S, honest C y (g · j) = honest C y fun a => ∑ j ∈ S, g a j := by
  funext t; simp only [honest, Finset.sum_apply]; split_ifs <;> simp
theorem to_left (E : Caller R Prop) : odds (board C Cs cap (padForm C C' Cs)) E ≤ odds (board C Cs cap (leftForm C C' Cs)) E := by
  refine blur_board C Cs cap (F := padForm C C' Cs) (F' := leftForm C C' Cs) (fun _ _ _ => .refl _) (fun _ _ _ _ => .refl _)
    (blur_send Cs fun l u B => ?_) rfl E
  show Blur _ (fromStreams C Cs l) _
  cases l
  case list l =>
    refine (Blur.right _ fun r => Blur.right _ fun π => ?_).trans ((Blur.drop _ _).trans (Blur.drop _ _))
    rw [leftTotal, listTotal, ← bind_pure_comp]
    refine .right _ fun e => ?_
    rw [← honest_sum]; exact .refl _
  all_goals exact .refl _
theorem from_right (E : Caller R Prop) : odds (board C Cs cap (rightForm C C' Cs)) E ≤ odds (board C Cs cap (rowForm C Cs)) E := by
  refine blur_board C Cs cap (F := rightForm C C' Cs) (F' := rowForm C Cs) (fun _ _ _ => .drop _ _)
    (fun _ _ _ _ => (Blur.drop _ _).trans (blur_hand C Cs (fun _ => .drop _ _) _ _ _ _ _ _)) (blur_send Cs fun l u B => ?_) rfl E
  show Blur _ _ (fromRows C Cs l B)
  cases l
  case list l =>
    refine Blur.symm ((Blur.right _ fun lock => Blur.right _ fun g => Blur.right _ fun π => ?_).trans
      ((Blur.drop _ _).trans ((Blur.drop _ _).trans (Blur.drop _ _))))
    rw [rightTotal, listTotal, ← bind_pure_comp]
    refine .right _ fun e => ?_
    simp only [rest, bind_assoc, pure_bind]
    refine (Blur.right _ fun r => ?_).trans (Blur.drop _ _)
    simp only [term, sub_zero]; exact .refl _
  all_goals exact .drop _ _

/-- All of a gift but its rows. -/
def tail (ν : Named R) (A : Mat) (a : p.Helper) (S : Finset p.Holder) (n : Name) (y : Pair) : Work R ((Vec 6 Fq × Vec 5 Fq × Wrap R) × (Bool → Word)) := do
  let pad ← tab (.makers n); let π ← tab (.parts n)
  let pads (O : Finset p.Helper) := ∑ l ∈ (O \ C).erase a, signed a l (pad s(a, l))
  let d := if a ∈ p.narrow n then image A y + (pads (p.narrow n)).2 else 0
  let u := if a ∈ p.wide n then modq y.1 + (pads (p.wide n)).1 else 0
  if ∃ t, p.keeper (.attempt n) t = a then do
    let t : Parts R := ∑ j ∈ S \ Cs, π a j; let κ := t.2.2 + ν.token n a
    let cover : Vec 5 Fq ← mine (.oracle (.cover n a κ.1 (κ.2 true))); let wrap : Wrap R ← mine (.oracle (.wrap n a κ.1))
    let c₀ : Word ← mine (.oracle (.show n a false (κ.2 false))); let c₁ : Word ← mine (.oracle (.show n a true (κ.2 true)))
    pure ((d, u - t.1 - cover, wrap - t.2.1), fun b => if b then c₁ else c₀)
  else pure ((d, u, 0), 0)
theorem lift_gift (m : Mine R) (ν A a S n y) : lift (gift C Cs m ν A a S n y) =
    tab (.rows (.attempt n)) >>= fun r => (fun t => ((m.rows 0 (.attempt n) a (S \ Cs) r, t.1), t.2)) <$> tail C Cs ν A a S n y := by
  simp only [lift, gift, tail, look, via_bind, via_call, via_ite, via_pure, map_bind, apply_ite (Functor.map _), map_pure]
theorem only_tail (ν : Named R) (A a S n y) : Only Common' (tail C Cs ν A a S n y) :=
  only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => only_ite (only_bind (only_call trivial) fun _ =>
    only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial) trivial
theorem only_sealing (ν : Named R) (a S n) : Only Common' (lift (sealing Cs ν a S n)) := by
  simp only [lift, sealing, look, via_bind, via_call, via_ite, via_pure]
  exact only_ite (only_bind (only_call trivial) fun _ => only_call trivial) trivial

end OutsideTables.Wire.RowStep
