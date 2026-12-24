import OutsideTables.Statement.Wire.Honest
import Common.LowBits.Proof.Prog
import Common.LowBits.Proof.Chance
import Common.Tools.Law
import Common.Tools.Prog

/-! # Messages under fixed oracles, and the copy that notes the noise -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Common.LowBits (fixed_bind fixed_pure fixed_sample fixed_map fixed_each)
open MoulinTables (Name Item Fp)
variable {p : Profile} {R : Rings p} {α β : Type}

variable (R) in
abbrev Tables := (z : Table R) → z.Val
theorem fixed_ite {Q : Type} {A : Q → Type} (g : (x : Q) → A x) (c : Prop) [Decidable c] (q q' : Prog Q A α) :
    fixed g (if c then q else q') = if c then fixed g q else fixed g q' := apply_ite _ _ _ _
theorem each_pure' {n : ℕ} (v : Fin n → α) : each n (fun i => PMF.pure (v i)) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, ih]
    exact (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans (congrArg PMF.pure (Fin.cons_self_tail v)))
theorem each_map' {n : ℕ} (μ : Fin n → PMF α) (f : Fin n → α → β) : each n (fun i => (μ i).map (f i)) = (each n μ).map fun v i => f i (v i) := by
  induction n with
  | zero => exact ((PMF.pure_map _ _).trans (congrArg PMF.pure (Subsingleton.elim _ _))).symm
  | succ n ih =>
    rw [each_succ, each_succ, ih]
    show (PMF.map _ _).bind _ = PMF.map _ (PMF.bind _ _)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    show (PMF.map _ _).bind _ = PMF.map _ (PMF.bind _ _)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)
theorem pure_eq' (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem ite_pure (c : Prop) [Decidable c] (a b : α) : (if c then PMF.pure a else PMF.pure b) = PMF.pure (if c then a else b) := (apply_ite _ _ _ _).symm
theorem fixed_serve {Q Z σ : Type} {A : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (A x × σ)) (c : Prog Q A α) (s : σ) :
    fixed g (c.serve k s) = lawWith (fun x s => fixed g (k x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind g (k x s) _).trans (congrArg (PMF.bind _) (funext fun r => ih r.1 r.2))

variable (H : Bytes → Out) (g : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder)
theorem fixed_look (z : Table R) : @fixed _ (no_index z.Val) _ (oracles H g) (look z) = .pure (g z) := rfl
/-- The value at the place of an honest keeper. -/
def honest {β : Type} [Zero β] (y : Item) (f : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ C then 0 else f (p.keeper y t)
def sharesAt (j : p.Holder) (l : Label R) : Held R := fun k => let z := homes (R := R) l.listing.signers l.position k.group
  (k.grid R).weigh (R.senders z k) C ((g (.rows z) : Streams R) k · j)
def sendAt (j : p.Holder) (l : Label R) : l.Msg :=
  term (sharesAt g C j l) (honest C (.attempt l.position.attempt) (g (.parts l.position.attempt) · j))
    (honest C (.coin l.listing.coin) (g (.seeds l.listing.coin) · j)) l + ∑ i ∈ (l.listing.signers \ Cs).erase j, signed j i (g (.pads l) s(j, i))
theorem fixed_send (j : p.Holder) (l : Label R) : fixed (oracles H g) (send C Cs j l) = .pure (sendAt g C Cs j l) := by
  simp only [send, fixed_bind, fixed_each, fixed_look, each_pure', PMF.pure_bind, fixed_pure]; rfl
section Helper
variable (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper)
/-- The streams of a keeper with the honest signers, and its tokens. -/
def streamsAt (S : Finset p.Holder) (n : Name) : Parts R := ∑ j ∈ S \ Cs, g (.parts n) a j
def tokenAt (S : Finset p.Holder) (n : Name) : R.Tok × (Bool → R.K) := (streamsAt g Cs a S n).2.2 + ν.token n a
def giftAt (S : Finset p.Holder) (n : Name) (y : Pair) : Gift R × (Bool → Word) :=
  let pads (O : Finset p.Helper) := ∑ l ∈ (O \ C).erase a, signed a l (g (.makers n) s(a, l))
  let d := if a ∈ p.narrow n then image M y + (pads (p.narrow n)).2 else 0
  let u := if a ∈ p.wide n then modq y.1 + (pads (p.wide n)).1 else 0
  let rows := m.rows 0 (.attempt n) a (S \ Cs) (g (.rows (.attempt n)))
  let t := streamsAt g Cs a S n; let κ := tokenAt g Cs ν a S n
  if ∃ t, p.keeper (.attempt n) t = a then
    ((rows, d, u - t.1 - g (.oracle (.cover n a κ.1 (κ.2 true))), g (.oracle (.wrap n a κ.1)) - t.2.1), fun b => g (.oracle (.show n a b (κ.2 b))))
  else ((rows, d, u, 0), 0)
theorem fixed_gift (S : Finset p.Holder) (n : Name) (y : Pair) : fixed (oracles H g) (gift C Cs m ν M a S n y) = .pure (giftAt g C Cs m ν M a S n y) := by
  simp only [gift, giftAt, fixed_bind, fixed_look, PMF.pure_bind, fixed_ite, fixed_pure, ite_pure]
  refine congrArg PMF.pure (if_congr Iff.rfl (Prod.ext rfl (funext fun b => ?_)) rfl)
  cases b <;> rfl
def seedAt (S : Finset p.Holder) (n : Name) : Word := ∑ j ∈ S \ Cs, g (.seeds n) a j + ν.seed n a
def sealAt (S : Finset p.Holder) (n : Name) : Long := if ∃ t, p.keeper (.coin n) t = a then g (.oracle (.commit n a (seedAt g Cs ν a S n))) else 0
theorem fixed_sealing (S : Finset p.Holder) (n : Name) : fixed (oracles H g) (sealing Cs ν a S n) = .pure (sealAt g Cs ν a S n) := by
  simp only [sealing, sealAt, seedAt, fixed_bind, fixed_look, PMF.pure_bind, fixed_ite, fixed_pure, ite_pure]
def gifts (u : Fin p.most → Pair) (b : Name) (x : Order p) (i : Fin p.most) : Gift R × (Bool → Word) :=
  if i < x.attempts then giftAt g C Cs m ν M a x.signers (nameOf b i) (u i) else 0
def handAt (u : Fin p.most → Pair) (b : Name) (x : Order p) : Handed R :=
  let G := gifts g C Cs m ν M a u b x
  let s := own (fun i _ => beyond (G · |>.2) i, fun i _ => beyond (fun i : Fin p.most => if i < x.coins then sealAt g Cs ν a x.signers (nameOf b i) else 0) i) b x a
  ⟨(G · |>.1), fun t => if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (x.signers \ Cs) (g (.rows (.kits b t))) else 0, s,
    fun j => if j ∈ x.signers \ Cs then g (.mac b a j s) else 0⟩
theorem fixed_hand (noise : Name → PMF Pair) (b : Name) (x : Order p) : fixed (oracles H g) (hand C Cs m ν M a noise b x) =
    (each p.most fun i => if i < x.attempts then noise (nameOf b i) else pure 0).map fun u => handAt g C Cs m ν M a u b x := by
  have e (i : Fin p.most) : (if (i : ℕ) < x.attempts then (noise (nameOf b i)).bind fun y => PMF.pure (giftAt g C Cs m ν M a x.signers (nameOf b i) y)
      else PMF.pure 0) = (if (i : ℕ) < x.attempts then noise (nameOf b i) else pure 0).map fun y =>
        if (i : ℕ) < x.attempts then giftAt g C Cs m ν M a x.signers (nameOf b i) y else 0 := by
    split_ifs
    exacts [rfl, (PMF.pure_map (fun _ : Pair => (0 : Gift R × (Bool → Word))) 0).symm]
  simp only [hand, fixed_bind, fixed_each, fixed_ite, fixed_sample, fixed_gift, fixed_sealing, fixed_map, fixed_look, fixed_pure, PMF.pure_map,
    PMF.pure_bind, ite_pure, each_pure', e, each_map', PMF.bind_map]
  rfl
theorem beyond_coe {β : Type} [Zero β] (u : Fin p.most → β) (i : Fin p.most) : beyond u i = u i := dif_pos i.2
theorem fixed_hand_pure (u : Fin p.most → Pair) (b : Name) (x : Order p) :
    fixed (oracles H g) (hand C Cs m ν M a (fun n => pure (beyond u n.unpair.2)) b x) = .pure (handAt g C Cs m ν M a u b x) := by
  rw [fixed_hand]
  simp only [Nat.unpair_pair, beyond_coe, pure_eq', ite_pure, each_pure', PMF.pure_map]
  refine congrArg PMF.pure ?_
  have : gifts g C Cs m ν M a (fun i => if (i : ℕ) < x.attempts then u i else 0) b x = gifts g C Cs m ν M a u b x := funext fun i => by
    unfold gifts; split_ifs with h <;> simp only [h, if_true]
  unfold handAt; rw [this]
def enrolAt (S : Finset p.Holder) : Rows R := m.rows 0 (.enrol S) a (S \ Cs) (g (.rows (.enrol S)))
theorem fixed_enrol (S : Finset p.Holder) : fixed (oracles H g) (enrol Cs m a S) = .pure (enrolAt g Cs m a S) := by
  simp only [enrol, fixed_map, fixed_look, PMF.pure_map]; rfl
end Helper
/-- The true values of the batch `b`, and the points of a helper. -/
def truthAt (key : Key) (I : MoulinTables.Vault p.helpers) (b : Name) : Mine R :=
  truth key { items := I } (g .locks) fun n => beyond (fun i : Fin p.most => g (.guards (nameOf b i))) n.unpair.2
theorem fixed_points (key : Key) (V : Vault p) (ν : Named R) (b : Name) (a : p.Helper) :
    fixed (oracles H g) (points C' key V ν b a) = .pure ((truthAt g key V.items b).fill C' ν.slot ν.points a) := by
  simp only [points, fixed_bind, fixed_each, fixed_look, fixed_pure, PMF.pure_bind, each_pure']; rfl

/-! ## The two hosts -/
variable (cap : ℕ) (key : Key)
variable (R) in
abbrev State := (Desk R × Vault p) × (Name → Pair)
/-- The copy that notes the noise, as a host. -/
def host : (x : Bytes ⊕ Move R) → State R → PMF (Two (fun _ => Out) Move.Reply x × State R)
  | .inl z, s => .pure (H z, s)
  | .inr x, s => fixed (oracles H g) (noting C C' Cs cap key x s)
theorem noted_eq (P' : Player R α) : noted C C' Cs cap H g key P' = lawWith (host H g C C' Cs cap key) P' (({}, {}), 0) := by
  rw [noted, fixed_serve]
  refine congrArg (lawWith · P' _) (funext fun x => funext fun s => ?_)
  cases x
  exacts [(fixed_map ..).trans (PMF.pure_map _ _), rfl]
theorem noting_move (x : Move R) (s : State R) : (fixed (oracles H g) (noting C C' Cs cap key x s)).map (fun r => (r.1, r.2.1)) =
    fixed (oracles H g) (move C C' Cs cap key x s.1) := by
  obtain ⟨⟨W, V⟩, y⟩ := s
  cases x
  case hand a b ν =>
    simp only [noting, move]
    cases W.book.orders b with
    | none => exact PMF.pure_map _ _
    | some x =>
      simp only [Option.elim_some]
      split_ifs
      swap; · exact PMF.pure_map _ _
      simp only [fixed_bind, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      split_ifs
      swap; · exact PMF.pure_map _ _
      simp only [fixed_bind, fixed_points, PMF.pure_bind, fixed_sample, fixed_map, fixed_hand_pure, PMF.pure_map, PMF.map_bind]
      simp only [fixed_hand, PMF.map_comp]
      rfl
  all_goals
    simp only [noting, fixed_map, PMF.map_comp]
    exact PMF.map_id _
end OutsideTables.Wire.Calm
namespace OutsideTables.Wire
open Common Calm
theorem notesOnly : NotesOnly := fun p R C C' Cs cap α P' H g key => by
  rw [noted_eq, played, fixed_serve]
  refine lawWith_abs (fun s : State R => s.1) (fun x s => ?_) P' _
  cases x with
  | inl z => exact (PMF.pure_map _ _).trans ((LowBits.fixed_map ..).trans (PMF.pure_map _ _)).symm
  | inr x => exact noting_move H g C C' Cs cap key x s

end OutsideTables.Wire
