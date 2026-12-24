import MoulinTables.Witness.Wire.Run.Opens
import MoulinTables.Proof.Honest.Serve
import MoulinTables.Proof.Use.Once
import MoulinCores.Witness.Wire.Run.Joint

/-! # The hosts of the two runs under fixed oracles -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open Honest (beside parties)
variable {p : Profile} {R : Rings p} {α : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (C C' : Finset p.Party) (Q : ℕ)

/-- The vault as the book sees it on messages. -/
def faint : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (H z, V)
  | .inr z, V => if Stays z then Vault.answer key z V else .pure (blank z, V)
/-- The vault as the copy of the book sees it. -/
def heard (ans : (y : Ask p) → y.Reply) : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (H z, V)
  | .inr (.plus κ l i), V => Vault.answer key (.plus κ l i) V
  | .inr y, V => .pure (ans y, V)
/-- The game on messages. -/
def wire : (x : Bytes ⊕ Move R) → Desk R × Vault p → PMF (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => .pure (H z, s)
  | .inr x, s => fixed (oracles H g) (move C C' Q key x s)
/-- The ideal steps, and the clerk on messages. -/
def idealHost := under (beside (p := p) H key) (parties C C' Q)
def clerkHost (e : Name → Vec 5 Fq) := under (wire H g key C C' Q) (clerk C C' Q e)

theorem fixed_serve' {Z X σ : Type} {V : Z → Type} {Y : X → Type} (h : (z : Z) → V z) (k : (x : X) → σ → Prog Z V (Y x × σ)) (A : Prog X Y α) (s : σ) :
    fixed h (A.serve k s) = lawWith (fun x s => fixed h (k x s)) A s := by
  induction A generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind ..).trans (congrArg (fixed h (k x s)).bind (funext fun r => ih r.1 r.2))
theorem fixed_played (A : Player R α) : fixed (oracles H g) (played C C' Q key A) = lawWith (wire H g key C C' Q) A ({}, {}) := by
  rw [played, fixed_serve']; congr 1; funext x s; cases x <;> rfl
theorem fixed_booked (F : Finset p.Party) (x : Call p) (W : Desk R) (V : Vault p) :
    fixed (oracles H g) (booked C Q key F x (W, V)) = lawWith (faint H key) (Book.step C F Q x W.book) V := by
  rw [booked, fixed_serve']; congr 1; funext z V
  rcases z with z | z
  · rfl
  · simp only [faint]; split_ifs
    exacts [fixed_sample _ _, rfl]
/-- The job of a message after a batch. -/
def jobAt (W : Desk R) (V : Vault p) (n : Name) (chals : List Chal) : Job R := ⟨W.setting chals, values key V, V.coins n, 0⟩
/-- The message that a call sends. -/
def mailed (W : Desk R) (V : Vault p) (m : p.Party × Label p × List Chal) : Message R := ⟨m.2.1, sentAt g C C' (jobAt key W V 0 m.2.2) m.1 m.2.1⟩
theorem wire_call (x : Call p) (W : Desk R) (V : Vault p) (h : W.Admits x) : lawWith (wire H g key C C' Q) (relay' x) (W, V) =
    (lawWith (faint H key) (Book.step C C' Q x W.book) V).map fun o => let n := W.note (fun _ => {}) o.1.2 x o.1.1
      ((o.1.1, n.2.map (mailed g key C C' n.1 o.2)), n.1, o.2) := by
  rw [relay', play, lawWith_call, wire, move, if_pos h, fixed_bind, fixed_booked, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun o => ?_)
  rcases e : W.note (fun _ => {}) o.1.2 x o.1.1 with ⟨W', _ | ⟨j, l, chals⟩⟩ <;> simp only [e, comp_apply]
  · rfl
  · rw [fixed_map]; exact (congrArg (PMF.map _) (fixed_send g C C' (jobAt key W' o.2 0 chals) H j l)).trans (PMF.pure_map ..)
theorem wire_refused (x : Call p) (W : Desk R) (V : Vault p) (h : ¬ W.Admits x) :
    lawWith (wire H g key C C' Q) (relay' x) (W, V) = .pure ((x.refuse, none), W, V) := by
  rw [relay', play, lawWith_call, wire, move, if_neg h]; rfl
theorem wire_hash (z : Hash R) (s) : lawWith (wire H g key C C' Q) (play (.inr (.hash z))) s = .pure (g (.hash z), s) := lawWith_call ..
theorem wire_show (j n i k) (W : Desk R) (V : Vault p) : lawWith (wire H g key C C' Q) (play (.inr (.show j n i k))) (W, V) =
    (W.kitAt j n i).elim (.pure (False, W, V)) fun κ => if k = (W.at' (some (.kit κ))).accept C' (g (.kitKeys κ)) j then
      (lawWith (faint H key) (Book.step C univ Q (.reclaim j n i) W.book) V).map fun r => (True, { W with book := r.1.2 }, V) else .pure (False, W, V) := by
  rw [play, lawWith_call, wire, move]
  cases W.kitAt j n i with
  | none => rfl
  | some κ =>
    simp only [Option.elim_some]
    rw [fixed_bind, fixed_look, PMF.pure_bind]
    split_ifs
    · rw [fixed_map, fixed_booked]
    · rfl
/-- The copy of the book runs beside the answers that the clerk reads. -/
theorem law_mirror (T : Tally R) (v z) (x : Call p) (r : x.Reply) (W : Desk R) (V : Vault p) (h : W.book.key = T.book.key) :
    lawWith (wire H g key C C' Q) (mirror C C' Q T v z x r) (W, V) =
      (lawWith (heard H key (told C T v z x r)) (Book.step C C' Q x T.book) V).map fun o => ((o.1.1, { T with book := o.1.2 }), W, o.2) := by
  rw [mirror, lawWith_map, lawWith_via]
  cases hk : T.book.key with
  | none =>
    simp only [Book.step, hk]
    split
    · split_ifs
      · simp only [lawWith_pure, PMF.pure_map]
      · simp only [lawWith_map, vault, lawWith_call, heard, hears, lawWith_pure, PMF.pure_map]
    · simp only [lawWith_pure, PMF.pure_map]
  | some k =>
    have one (y) (V) : lawWith (wire H g key C C' Q) (hears (told C T v z x r) y) (W, V) =
        (heard H key (told C T v z x r) y V).map fun o => (o.1, W, o.2) := by
      rcases y with y | y
      · simp only [hears, play, lawWith_call, wire, heard, PMF.pure_map]
      · cases y
        case plus κ l i =>
          rw [hears, lawWith_map, wire_call H g key C C' Q (.plus κ l i) W V trivial]
          simp only [Book.step, h, hk, Book.act, lawWith_map, vault, lawWith_call, faint, Stays, if_true, PMF.map_comp, heard]
          rfl
        all_goals simp only [hears, heard, lawWith_pure, PMF.pure_map]
    generalize Book.step C C' Q x T.book = c
    suffices s : ∀ V, lawWith _ c (W, V) = (lawWith (heard H key (told C T v z x r)) c V).map fun o => (o.1, W, o.2) by
      rw [s, PMF.map_comp]; rfl
    induction c with
    | ret a => exact fun V => (PMF.pure_map (fun o : _ × Vault p => (o.1, W, o.2)) (a, V)).symm
    | draw l f ih => exact fun V => (congrArg l.bind (funext fun b => ih b V)).trans (PMF.map_bind _ _ _).symm
    | ask y f ih =>
      intro V
      show (lawWith _ _ (W, V)).bind _ = ((heard H key _ y V).bind _).map _
      rw [one, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun o => ih _ _)

/-- The desk follows the book: all but the values in the records agree, all named points are zero, and all honest preparers have sent the Commits. -/
structure Twin (key : Key) (C : Finset p.Party) (B : Book p) (W : Desk R) : Prop where
  book : W.book = { B with records := W.book.records }
  records : ∀ n, W.book.records n = none ↔ B.records n = none
  named : ∀ y, W.at' y = {}
  committed : ∀ j ∈ p.preparers \ C, ∀ a, (j, a) ∈ W.committed ↔ a ∈ B.committed
  keyed : ∀ k ∈ B.key, k = key.pub
/-- Before the first list. -/
structure Fresh (key : Key) (C C' : Finset p.Party) (s : Book p × Vault p) (t : Tally R × Desk R × Vault p) : Prop where
  vault : t.2.2 = s.2
  twin : Twin key C s.1 t.2.1
  tally : t.1 = { book := s.1 }
  sound : s.1.Sound C C'
  none : (∀ j n, s.1.lists j n = none) ∧ (∀ j, s.1.called j = ∅) ∧ ∀ n, s.1.records n = none
open MoulinCores.Wire.Witness.Run (Joint) in
/-- Key generation and the stock run alike. -/
def Early : Prop := ∀ (p : Profile) (R : Rings p) (ε : ℝ) (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (C C' : Finset p.Party) (Q : ℕ)
  (v : Choices p), p.Ok → Wired (R := R) C C' ε v key →
  Joint (fun r r' => r.1 = r'.1 ∧ Fresh key C C' r.2 r'.2 ∧ r.2.1.key = r.1 ∧ r.2.1.made = ∅) (lawWith (idealHost H key C C' Q) (ask .key) ({}, {}))
    (lawWith (clerkHost H g key C C' Q 0) (ask .key) ({}, {}, {})) ∧
  ∀ k s t, Fresh key C C' s t → s.1.key = some k → s.1.made = ∅ → Joint (fun r r' => r.1 = r'.1 ∧ Fresh key C C' r.2 r'.2 ∧ r.2.1.key = some k)
    (lawWith (idealHost H key C C' Q) (stock C v k) s) (lawWith (clerkHost H g key C C' Q 0) (stock C v k) t)

end MoulinTables.Wire.Witness
