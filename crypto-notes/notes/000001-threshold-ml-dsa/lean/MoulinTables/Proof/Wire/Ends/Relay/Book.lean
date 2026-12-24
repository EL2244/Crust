import MoulinTables.Proof.Wire.Ends.Relay.Sem

/-! # Steps of the book in closed form -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {α : Type} (g : Bytes → Out) (C F F' : Finset p.Party) (Q : ℕ) (key : Key)

/-! ## Other records -/
def swap (B : Book p) (ρ : Name → Option (Record p)) : Book p := { B with records := ρ }
/-- The calls that read and write no record. -/
def Blind : Call p → Prop | .list .. | .step .. | .ask _ | .reclaim .. => False | _ => True
theorem ite_map {β γ : Type _} {P : Prop} {i i' : Decidable P} (f : β → γ) {a b : γ} {a' b' : β} (h : P → a = f a') (h' : ¬ P → b = f b') :
    @ite γ P i a b = f (@ite β P i' a' b') := by
  by_cases e : P
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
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

/-! ## Picks -/
theorem plus_again {κ l i y} {V : Vault p} (h : V.shifts (κ, l, i) = some y) : Vault.answer key (.plus κ l i) V = .pure (y, V) := by
  simp only [Vault.answer, lookUp, h, Option.elim]; exact PMF.pure_map ..
theorem law_hash (h : Answers p) (z V) : lawWith (beside g h) (MoulinTables.hash z) V = .pure (g z, V) := lawWith_call ..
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
/-- The reply and the book after the picks, where Mask answers by `ans`. -/
def finish (ans : Name → Name → Chal → Fp) (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ)
    (picks : List (Option Chal)) : Option (Option (List Fp)) × Book p :=
  if none ∈ picks then (none, B.leave j n fun _ => False) else
    let chals := picks.filterMap id; let B' := B.stepped j n o toss reply more chals
    (B.records n).elim (some none, B') fun r => if B'.Agreed C (next o toss reply more) then
      let D := ((new o more).zip chals).map fun x => ans x.1.attempt x.1.kit x.2
      let ok := r.true ∧ (next o toss reply more).toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)
      (some (some D), B'.note n { r with masks := r.masks ++ chals.zip D, true := ok, ready := if ok then o.chals.length else r.ready })
    else (some none, B')
theorem law_masks {ans : Name → Name → Chal → Fp} {V} (hm : ∀ a κ c, h (.mask a κ c) V = .pure (ans a κ c, V)) (l : List (Position × Chal)) :
    lawWith (beside g h) (l.mapM (β := Fp) fun x => vault (.mask x.1.attempt x.1.kit x.2)) V =
      .pure (l.map fun x => ans x.1.attempt x.1.kit x.2, V) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, lawWith_seq, law_vault, hm, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
include hp in
theorem law_step {ans : Vault p → Name → Name → Chal → Fp} (hm : ∀ a κ c V, h (.mask a κ c) V = .pure (ans V a κ c, V)) {B : Book p}
    (hk : B.key = some key.pub) {j n o} (ho : B.lists j n = some o) (toss reply more V) (hd : Steps o reply more) :
    lawWith (beside g h) (Book.step C F Q (.step j n toss reply more) B) V =
      (lawWith (beside g (Vault.answer key)) ((List.range' o.chals.length more).mapM (pick key.pub o.view.list (next o toss reply more).toss)) V).map
        fun r => (finish C (ans r.2) B j n o toss reply more r.1, r.2) := by
  simp only [Book.step, hk, act, ho, Option.elim]
  erw [if_pos hd]
  rw [lawWith_seq, picks_same g key hp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  simp only [finish, comp_apply]
  by_cases a : none ∈ r.1
  · rw [if_pos a, if_pos a]; rfl
  rw [if_neg a, if_neg a]
  have rc (f m) : ((B.setMarks j f).send j n m).records n = B.records n := rfl
  rw [rc]
  cases B.records n with
  | none => rfl
  | some r' =>
    dsimp only [Option.elim]
    by_cases b : (B.stepped j n o toss reply more (r.1.filterMap id)).Agreed C (next o toss reply more)
    · erw [if_pos b, if_pos b]
      rw [lawWith_seq, law_masks g (hm · · · r.2), PMF.pure_bind]; rfl
    · erw [if_neg b, if_neg b]; rfl
theorem step_refused {B : Book p} {j n toss reply more} (hd : ∀ o, B.lists j n = some o → ¬ Steps o reply more) :
    Book.step C F Q (.step j n toss reply more) B = pure (none, B) := by
  unfold Book.step
  cases B.key with
  | none => rfl
  | some k =>
    simp only [act]
    cases e : B.lists j n with
    | none => rfl
    | some o => exact if_neg (hd o e)

end MoulinTables.Wire.Ends.Relay
