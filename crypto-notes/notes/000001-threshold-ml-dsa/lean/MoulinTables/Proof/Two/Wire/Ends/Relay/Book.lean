import MoulinTables.Proof.Two.Wire.Ends.Relay.Sem
import MoulinTables.Proof.Wire.Ends.Relay.Book

/-! # Steps of the book in closed form -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables.Wire.Ends.Relay (ite_map)
variable {p : Profile} {α : Type} (g : Bytes → Out) (C F F' : Finset p.Party) (Q : ℕ) (key : Key)

/-! ## Other records -/
def swap (B : Book p) (ρ : Name → Option (Record p)) : Book p := { B with records := ρ, passed := ∅ }
/-- The calls that read and write no record. -/
def Blind : Call p → Prop | .list .. | .step .. | .ask _ | .reclaim .. => False | _ => True
theorem step_swap {x : Call p} (hx : Blind x) (B : Book p) (ρ) :
    Book.step C F Q x (swap B ρ) = (fun r => (r.1, swap r.2 ρ)) <$> Book.step C F' Q x B := by
  unfold Book.step
  show (match B.key with | some k => _ | none => _) = _
  cases B.key with
  | none => cases x <;> first | rfl | exact ite_map _ (fun _ => rfl) fun _ => rfl
  | some k =>
    cases x with
    | list | step | ask | reclaim => exact hx.elim
    | spend j y => simp only [act, swap, map_pure]; cases B.mark j y with | none => rfl | some m => cases m <;> rfl
    | hold | take => exact congrArg (fun b => pure ((), b)) (ite_map (swap · ρ) (fun _ => rfl) fun _ => rfl)
    | _ => first | rfl | exact ite_map _ (fun _ => rfl) fun _ => rfl

/-- The tests of List, as the book writes them. -/
def Guard (B : Book p) (j : p.Party) (l : Listing p) : Prop := l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧
  l.positions.map (·.attempt) ≠ [] ∧ (l.positions.map (·.attempt)).length ≤ 16 ∧ (l.positions.map (·.attempt)).Nodup ∧
  B.mark j (.coin l.coin) = some .free ∧
  ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit
theorem step_list {B : Book p} {k} (hk : B.key = some k) (j l) : Book.step C F Q (.list j l) B = if Guard B j l then
    if (B.listing j l).Agreed C { list := l } then (fun κ => (some (some κ),
      { (B.listing j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed })) <$> vault (.complete l)
    else pure (some none, B.listing j l) else pure (none, B) := by
  simp only [Book.step, hk, act]
  generalize hB : Book.send _ j l.coin _ = B'
  obtain rfl : B' = B.listing j l := by rw [← hB]; unfold Book.listing; congr!
  by_cases u : Guard B j l
  · rw [if_pos u]; exact if_pos u
  · rw [if_neg u]; exact if_neg u

/-! ## Picks -/
theorem plus_again {κ l i y} {V : Vault p} (h : V.shifts (κ, l, i) = some y) : Vault.answer key (.plus κ l i) V = .pure (y, V) := by
  simp only [Vault.answer, lookUp, h, Option.elim]; exact PMF.pure_map ..
theorem law_hash (h : Answers p) (z V) : lawWith (beside g h) (Two.hash z) V = .pure (g z, V) := lawWith_call ..
theorem law_vault (h : Answers p) (x V) : lawWith (beside g h) (vault x) V = h x V := lawWith_call ..
variable {h : Answers p} (hp : ∀ κ l i V, h (.plus κ l i) V = Vault.answer key (.plus κ l i) V)
include hp
theorem law_pick' {l : Listing p} {κ i x} (hx : l.positions[i]? = some x) (V : Vault p) :
    lawWith (beside g h) (pick key.pub l κ i) V = (Vault.answer key (.plus κ l i) V).map fun r => (pickOn g key l x.commit r.1, r.2) := by
  simp only [pick, hx]
  rw [vault, lawWith_call_seq, beside, hp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  simp only [digest, lawWith_seq, law_hash, PMF.pure_bind, lawWith_pure]
  rw [lawWith_map, law_each (v := fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.candidate key.1.2 x.commit r.1 j)))))) fun j => by
      simp only [challengeOf, lawWith_map, lawWith_seq, law_hash, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl, PMF.pure_map]
  simp only [comp_apply, pickOn]
theorem picks_again (l : Listing p) (κ) (m a : ℕ) {V picks} (hm : a + m ≤ l.positions.length) (hl : picks.length = m)
    (f : ∀ i c, picks[i]? = some c → PickAt g key V l κ (a + i) c) :
    lawWith (beside g h) ((List.range' a m).mapM (pick key.pub l κ)) V = .pure (picks, V) := by
  induction m generalizing a picks with
  | zero => rw [List.length_eq_zero_iff.1 hl]; rfl
  | succ m ih =>
    obtain ⟨c, picks, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hx := List.getElem?_eq_getElem (show a < l.positions.length by omega)
    obtain ⟨y, e, e'⟩ := f 0 c rfl _ hx
    rw [List.range'_succ, List.mapM_cons, lawWith_seq, law_pick' g key hp hx, plus_again key (i := a) e, PMF.pure_map, PMF.pure_bind, e', lawWith_seq,
      ih (a + 1) (by omega) (by simpa using hl) fun i c e => by rw [show a + 1 + i = a + (i + 1) by omega]; exact f (i + 1) c e, PMF.pure_bind]
    rfl
theorem picks_same (l : Listing p) (κ) (is : List ℕ) (V) : lawWith (beside g h) (is.mapM (pick key.pub l κ)) V =
    lawWith (beside g (Vault.answer key)) (is.mapM (pick key.pub l κ)) V := by
  induction is generalizing V with
  | nil => rfl
  | cons i is ih =>
    have : lawWith (beside g h) (pick key.pub l κ i) V = lawWith (beside g (Vault.answer key)) (pick key.pub l κ i) V := by
      cases hx : l.positions[i]? with
      | none => simp only [pick, hx, lawWith_pure]
      | some x => rw [law_pick' g key hp hx, law_pick' g key (fun _ _ _ _ => rfl) hx]
    simp only [List.mapM_cons, lawWith_seq, this, ih, lawWith_pure]
omit hp

/-! ## A later request -/
/-- The reply and the book after the picks. -/
def finish (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (more : ℕ) (picks : List (Option Chal)) : Option Unit × Book p :=
  if none ∈ picks then (none, B.leave j n fun _ => False) else
    let B' := B.send j n ⟨next o toss more, o.sent + more⟩
    (some (), (B.records n).elim B' fun r => if B'.Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss then
      B'.note n { r with ready := r.ready ++ picks.filterMap id } else B')
include hp in
theorem law_step {B : Book p} (hk : B.key = some key.pub) {j n o} (ho : B.lists j n = some o) (toss more V)
    (hd : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more) :
    lawWith (beside g h) (Book.step C F Q (.step j n toss more) B) V =
      (lawWith (beside g (Vault.answer key)) ((List.range' o.sent more).mapM (pick key.pub o.view.list (next o toss more).toss)) V).map
        fun r => (finish C B j n o toss more r.1, r.2) := by
  simp only [Book.step, hk, act, ho, Option.elim_some]
  erw [if_pos hd]
  rw [lawWith_seq, picks_same g key hp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  simp only [finish, comp_apply]
  by_cases a : none ∈ r.1
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]; rfl
theorem step_refused {B : Book p} {j n toss more} (hd : ∀ o, B.lists j n = some o → ¬ (o.sent + more ≤ o.view.list.positions.length ∧ 0 < more)) :
    Book.step C F Q (.step j n toss more) B = pure (none, B) := by
  unfold Book.step
  cases B.key with
  | none => rfl
  | some k =>
    simp only [act]
    cases e : B.lists j n with
    | none => rfl
    | some o => exact if_neg (hd o e)

end MoulinTables.Two.Wire.Ends.Relay
