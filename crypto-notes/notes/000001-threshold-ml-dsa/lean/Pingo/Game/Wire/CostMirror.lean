import Pingo.Game.Wire.CostDesks
import Pingo.Game.Wire.CostLedger
import Pingo.Game.Wire.Events

/-! # Pingo: what the mirror spends on a call of an oracle, of the inner game or of the vault -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The weights of a call of an oracle, of a draw of bytes and of a noted digest. -/
structure Dues where (o bytes note : ℕ)
def Dues.of (v : Dues) : Cal Γ → ℕ | .fips _ | .mint _ => v.o | .bytes => v.bytes | .note d => v.note * d.length
def Dues.rates (v : Dues) (L : Layout Γ) : Rates where
  o := v.o
  fresh := v.bytes
  start := 17 * (L.blocks * L.size) * (130 * v.o)
  named := 0
  kappa := 0
  leaf := v.o
  point := v.o + L.blocks * L.size * (25 * v.o)
  note := v.note
  commit := v.o
  cells := v.o
  gate := v.o + L.size * (17 * v.o)
  reply := 17 * v.o + (17 * v.o + L.size * (17 * v.o))
  score := 0
  answer := v.o
  prove := 10 * v.o
  respond := 0
/-- A potential that reads the desks and the ledger. -/
def reads (F : (Party Γ → Desk Γ) → Ledger Γ → ℝ≥0∞) (s : Mir Γ) : ℝ≥0∞ := F s.book.desk s.ledger
/-- The values that a call of the inner game mints. -/
def minted : Inner Γ → ℕ | .toss .. => 25 | .cells .. | .gate .. | .respond .. => 1 | .reply .. => 17 | _ => 0

variable {v : Dues} {c : ℕ}
section Truth
variable {F : (Party Γ → Desk Γ) → Ledger Γ → ℝ≥0∞}
theorem m_cal (x : Cal Γ) : Pays v.of (reads F) (M.cal x) (v.of x) := .lift (.call _ le_rfl)
theorem m_draw {β : Type} (p : PMF β) : Pays v.of (reads F) (M.draw p) c := .lift (.sample _)
theorem m_mint (z : Ora Γ) : Pays v.of (reads F) (M.mint z) v.o :=
  .free .get fun _ => .ite (fun _ => m_draw _) fun _ => m_cal (.mint z)
theorem m_book : Pays v.of (reads F) (M.book (Γ := Γ)) c := .map .get
theorem m_alter (f : Truth Γ → Truth Γ) : Pays v.of (reads F) (M.alter f) c := .modify fun _ => le_rfl
theorem m_change (f : Book Γ → Book Γ) (h : ∀ s, (f s).desk = s.desk := by exact fun _ => rfl) : Pays v.of (reads F) (M.change f) c :=
  .modify fun s => le_of_eq (congrArg (F · s.ledger) (h _))
theorem m_program (z : Other Γ) (a : z.Ans) : Pays v.of (reads F) (M.program z a) c := m_change _
theorem m_covering (L ct j i) : Pays v.of (reads F) (M.covering (Γ := Γ) L ct j i) v.o :=
  .free .get fun _ => .elim (.bind (m_mint (.other (.cover ..))) (b := 0) fun _ => .free (m_alter _) fun _ => .pure) fun _ => .pure
theorem m_lifted {p : Truth Γ → P (α × Truth Γ)} (h : ∀ t, Costs (fun _ => v.o) (p t) c) : Pays v.of (reads F)
    (fun s => (fun r : α × Truth Γ => (r.1, { s with truth := r.2 })) <$> (p s.truth).via fun y => call (R := Cal.Ans) (Cal.fips (Γ := Γ) y)) c := .intro fun s => by
  rw [worst_map]
  refine (worst_le (c := reads F s) (ψ := fun _ => (0 : ℕ)) _ fun _ => le_self_add).trans ((add_le_add le_rfl ?_).trans (add_comm ..).le)
  exact (Ends.via (R' := Cal.Ans) (fun y => .call (Cal.fips y) le_rfl) (h _)).out
theorem m_truth (s : Small Γ) (C key part) (l : Ledger Γ) (x : Inner Γ) :
    Pays v.of (reads F) (M.truth C key part l x) (opens l x * (130 * v.o) + minted x * v.o) := by
  cases x <;> unfold M.truth <;> dsimp only [opens, minted]
  case toss =>
    exact .free m_book fun _ => .mono (.bind (.mapRange s.N fun _ => .ite (fun _ => m_mint (.other (.twist ..))) fun _ => m_draw _)
      (b := 0) fun _ => .pure) (by omega)
  case cells =>
    exact .free .get fun _ => .elim .pure fun _ => .free (m_draw _) fun _ => .mono (.bind (m_mint (.other (.pad ..))) (b := 0) fun _ =>
      .free (m_alter _) fun _ => .pure) (by omega)
  case gate => exact .elim .pure fun _ => .free .get fun _ => .map (.mono (m_covering ..) (by omega))
  case reply =>
    refine .elim .pure fun _ => .free .get fun _ => .mono (.foldlM (a := v.o) (fun _ _ => .ite (fun _ => .map (m_covering ..)) fun _ => .pure) _ _) ?_
    simpa using Nat.mul_le_mul_right _ s.T
  case respond =>
    exact .elim .pure fun _ => .free .get fun _ => .ite (fun _ => .mono (.bind (m_mint (.other (.lock ..))) (b := 0) fun _ => .free (m_alter _) fun _ => .pure) (by omega))
      fun _ => .free .pure fun _ => .free (m_alter _) fun _ => .pure
  all_goals refine m_lifted fun t => ?_; unfold Game.truth
  case opens ct j last =>
    dsimp only
    rcases l.place ct with _ | ⟨pid, b, L⟩
    · exact .zero
    show Costs _ (last.elim _ _) _
    refine .elim .zero fun _ => .mono (.bind (.below (a := 130 * v.o) fun k => .all ?_ fun _ => le_rfl) (b := 0) fun _ => .zero) (by simp)
    exact .bind (a := 2 * 1) (.digest (fun _ => .call_one _) _ _) (b := 128 + 0) fun _ => .bind (steer_calls ..) fun _ => .pure _ _
  case leaf => exact .seq (a := 0) (.sample _) (Nat.zero_le _) fun _ => .seq (a := 0) (.sample _) (Nat.zero_le _) fun _ => .zero
  case commit => exact .cmap (.sample _)
  case score => exact .elim .zero fun _ => .seq (a := 0) (.sample _) (Nat.zero_le _) fun _ => .zero
  case prove => exact .elim .zero fun _ => .seq (a := 0) (.sample _) (Nat.zero_le _) fun _ => .zero
  all_goals exact .zero
end Truth

/-- The potential, where `E` reads the desks. -/
abbrev owing (v : Dues) (E : (Party Γ → Desk Γ) → ℝ≥0∞) : Mir Γ → ℝ≥0∞ := reads fun d l => E d + (130 * v.o : ℕ) * owed l
variable {E : (Party Γ → Desk Γ) → ℝ≥0∞} (s : Small Γ) (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part)
include s
theorem m_inner (x : Inner Γ) (h : 17 * pooled x * (130 * v.o) + minted x * v.o ≤ c := by simp only [pooled, minted]; omega) :
    Pays v.of (owing v E) (M.inner C key part x) c := .mono (.intro fun b => by
  unfold M.inner
  show worst v.of ((if b.ledger.Allows C b.truth.tapes b.truth.pick x then _ else _ : M Γ _) b) _ ≤ _
  split
  swap; · exact le_add_self
  obtain ⟨e, e1, e2⟩ := owed_split s ‹_›
  refine (worst_bind ..).le.trans (le_trans (worst_mono _ fun r => ?_) (((m_truth (v := v)
    (F := fun d l => if l = b.ledger then E d + (130 * v.o : ℕ) * e else ⊤) s C key part b.ledger x).out b).trans ?_))
  · show E r.2.book.desk + _ * owed (⟨x, r.1⟩ :: r.2.ledger) ≤ if r.2.ledger = b.ledger then _ else _
    split
    · rw [‹r.2.ledger = _›]; exact add_le_add le_rfl (mul_le_mul_right (e1 _) _)
    · exact le_top
  · have := add_le_add (mul_le_mul_right e2 ((130 * v.o : ℕ) : ℝ≥0∞)) (le_refl (E b.book.desk + (minted x * v.o : ℕ)))
    simp only [reads, if_true]
    exact (le_of_eq (by push_cast; ring)).trans (this.trans (le_of_eq (by push_cast; ring)))) h
theorem m_guess (z : Other Γ) : Pays v.of (owing v E) (M.guess C key part z) 0 := by
  unfold M.guess; split
  · exact .free (m_inner s C key part (.tryLeaf ..)) fun _ => .pure
  · exact .free (m_inner s C key part (.trySd ..)) fun _ => .pure
  · exact .free (m_inner s C key part (.trySd ..)) fun _ => .pure
  · exact .free (m_inner s C key part (.tryTurn ..)) fun _ => .pure
  · exact .free (m_inner s C key part (.tryGate ..)) fun _ => .pure
  · exact m_inner s C key part (.tryKey ..)
  · exact .pure
theorem m_again (P : Other Γ → Prop) : Pays v.of (owing v E) (M.again C key part P) 0 :=
  .free m_book fun _ => .free (m_change _) fun _ => .forFree (fun _ => .free (m_guess s ..) fun _ => .pure) _
theorem m_fresh (z : Ora Γ) : Pays v.of (owing v E) (M.fresh C key part z) v.o := by
  cases z
  case other y => exact .free (m_change _) fun _ => .free (m_guess s ..) fun _ => .elim (m_mint (.other y)) fun _ => .pure
  all_goals exact m_mint _
theorem m_oracle (z : Ora Γ) : Pays v.of (owing v E) (M.oracle C key part z) v.o := by
  have k (z : Ora Γ) : Pays v.of (owing v E) (do ((← M.book).table z).elim (do
      let a ← M.fresh C key part z; M.change fun s => { s with table := update s.table z (some a) }; pure a) pure) v.o :=
    .free m_book fun _ => .elim (.seq (m_fresh s ..) le_rfl fun _ => .free (m_change _) fun _ => .pure) fun _ => .pure
  cases z
  case other y =>
    cases y
    case fips => exact m_cal (.fips _)
    all_goals exact k (.other _)
  all_goals exact k _
theorem m_other (z : Other Γ) : Pays v.of (owing v E) (M.other C key part z) v.o := m_oracle s C key part (.other z)
variable (L : Layout Γ) (j : Place Γ)
theorem m_opening (x m lst a) : Pays v.of (owing v E) (M.opening C key part L x m lst a) (v.o + L.blocks * L.size * (25 * v.o)) := by
  unfold M.opening
  exact .free m_book fun _ => .bind (.elim (m_mint (.other _)) fun _ => .pure) fun _ => .free (m_program _ _) fun _ =>
    .free (m_change _) fun _ => .forPool fun _ _ => .free m_book fun _ => .bind (a := 25 * v.o) (m_inner s C key part (.toss ..)) (b := 0) fun _ =>
      .forFree (fun _ => .ite (fun _ => m_program _ _) fun _ => .pure) _
theorem m_enter (pid ct b) : Pays v.of (owing v E) (M.enter C key part j pid ct b) 0 := by
  unfold M.enter
  refine .free m_book fun s => ?_
  dsimp only
  refine .ite (fun _ => .free (m_inner ‹_› C key part (.content ..)) fun _ => .free (m_again ‹_› ..) fun _ => ?_) fun _ => ?_ <;>
  exact .ite (fun _ => .free (m_inner ‹_› C key part (.bind ..)) fun _ => m_change _) fun _ => m_change _
theorem m_folding (ct) (n l h u) : Pays v.of (owing v E) (M.folding C key part j ct n l h u) (n * v.o) := by
  induction n generalizing l h u with
  | zero => exact .pure
  | succ n ih =>
    unfold M.folding
    refine .mono (.bind (m_oracle s C key part (.level ..)) (b := n * v.o) fun _ => .free (m_inner s C key part (.coin ..)) fun _ => ?_)
      (by rw [Nat.succ_mul, add_comm])
    split
    exacts [.map (ih ..), .pure]
theorem m_expose (pid ct b msg p) : Pays v.of (owing v E) (M.expose C key part L pid ct b msg p) (L.size * (17 * v.o)) := by
  unfold M.expose
  refine .free m_book fun _ => .ite (fun _ => .bind ?_ (b := 0) fun _ => .free (m_inner s C key part (.opens ..)) fun _ =>
    .free (m_program _ _) fun _ => .free (.forFree (fun _ => .ite (fun _ => m_program _ _) fun _ => .pure) _) fun _ => m_change _) fun _ => .pure
  unfold M.closing
  refine .free m_book fun _ => ?_
  split
  · split
    · exact .ite (fun _ => .map (.mapRange le_rfl fun _ => .bind (.mapRange s.active fun _ => .ite (fun _ => .pure)
        fun _ => m_other s C key part (.pad ..)) (b := 0) fun _ => .pure)) fun _ => .pure
    · exact .pure
  · exact .pure
/-- **A call of the vault.** -/
theorem m_vault (y z msg) (x : Act Γ) : Pays v.of (owing v E) (M.vault C key part L j y z msg x) ((v.rates L).w y (.inr x)) := by
  cases x <;> unfold M.vault <;> dsimp only [Rates.w, Dues.rates]
  case fresh => exact m_cal .bytes
  case start =>
    exact .free m_book fun _ => .ite (fun _ => .bind (m_inner s C key part (.pool ..)) fun _ => m_change _) fun _ => m_change _
  case result => exact .free m_book fun _ => .elim .pure fun _ => .map (m_inner s C key part (.coins ..))
  case kappa => exact m_inner s C key part (.kappa ..)
  case leaf =>
    exact .free (m_inner s C key part (.leaf ..)) fun _ => .free (m_again s ..) fun _ => .free .get fun _ =>
      .bind (a := v.o) (.elim (m_draw _) fun _ => m_mint (.other (.digest _))) (b := 0) fun _ => .free (m_change _) fun _ => .pure
  case point =>
    split
    · refine .mono (.bind (m_cal (.note _)) (b := v.o + L.blocks * L.size * (25 * v.o)) fun _ => .free m_book fun _ => .ite
        (fun _ => .free (m_inner s C key part (.list ..)) fun _ => .free (m_again s ..) fun _ => ?_) fun _ => ?_) (add_comm ..).le <;>
      · refine .free (m_change _) fun _ => .free (m_inner s C key part (.point ..)) fun _ => ?_
        split
        · exact .free m_book fun _ => .ite (fun _ => .bind (m_opening s ..) (b := 0) fun _ => .free (m_change _) fun _ => .pure)
            fun _ => .free (m_change _) fun _ => .pure
        · exact .pure
    · exact .pure
  case commit =>
    exact .free (m_inner s C key part (.commit ..)) fun _ => .free (m_again s ..) fun _ => .free .get fun _ =>
      .bind (m_mint (.other (.digest _))) (b := 0) fun _ => .free (m_change _) fun _ => .pure
  case cells => exact .bind (a := v.o) (m_inner s C key part (.cells ..)) (b := 0) fun _ => .free (m_change _) fun _ => .pure
  case gate =>
    split
    · exact .free (m_enter s ..) fun _ => .dite (fun _ => .bind (m_inner s C key part (.gate ..)) fun _ => .free (m_program _ _) fun _ =>
        .free (m_change _) fun _ => .bind (m_expose s ..) (b := 0) fun _ => .pure) fun _ => m_inner s C key part (.read ..)
    · exact .pure
  case reply =>
    split
    · exact .free (m_enter s ..) fun _ => .bind (.mapRange s.T fun _ => .ite (fun _ => .free (m_inner s C key part (.read ..)) fun _ =>
        m_other s C key part (.cover ..)) fun _ => .pure) fun _ => .bind (m_inner s C key part (.reply ..)) fun _ =>
          .free (m_change _) fun _ => .bind (m_expose s ..) (b := 0) fun _ => .pure
    · exact .pure
  case score => exact m_inner s C key part (.score ..)
  case prove =>
    exact .free (m_inner s C key part (.prove ..)) fun _ => .elim .pure fun _ => .free m_book fun _ => .free (m_program _ _) fun _ =>
      .mono (.bind (m_oracle s C key part (.first _)) fun _ => .free (m_inner s C key part (.weights ..)) fun _ =>
        .bind (m_folding s ..) (b := 0) fun _ => .pure) (by omega)
  case answer =>
    refine .free m_book fun _ => .ite (fun _ => .free (m_inner s C key part (.view ..)) fun _ => .free (m_again s ..) fun _ => ?_)
      fun _ => ?_ <;>
    · refine .free (m_change _) fun _ => .ite (fun _ => .bind (.map (m_inner s C key part (.respond ..))) fun _ => ?_)
        fun _ => .free .pure fun _ => .mono (a := 0) ?_ (Nat.zero_le _) <;>
      exact .bind (.mapRange (a := 0) le_rfl fun _ => .ite (fun _ => .map (m_inner s C key part (.part ..))) fun _ => .pure)
        (b := 0) fun _ => .pure
end Pingo.Game.Cost
