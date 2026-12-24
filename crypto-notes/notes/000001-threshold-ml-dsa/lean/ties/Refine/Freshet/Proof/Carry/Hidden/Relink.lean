import Refine.Freshet.Proof.Carry.Show
/-! # The reduction reads salts only where it deals and shows -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

abbrev Links (Y : Setting) := Fin Y.U → Party Y → Party Y → Option (Link Y)
/-- Other links and seeds in the notes. -/
def relink (L : Links Y) (D : Fin Y.U → Party Y → Option Dig) (t : Kept Y) : Kept Y :=
  { t with notes := fun κ i => { t.notes κ i with links := L κ i, seed := D κ i } }
def onKept (f : Kept Y → Kept Y) (v : Served Y) : Served Y := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, f v.2.2.2.2)
variable {L : Links Y} {D : Fin Y.U → Party Y → Option Dig} {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y}

omit [Lock] in
theorem comm_bind {Q α β γ : Type} {V : Q → Type} {p : Prog Q V α} {f : α → Prog Q V β} {f' : α → Prog Q V γ} {F : β → γ}
    (h : ∀ x, f' x = F <$> f x) : p >>= f' = F <$> (p >>= f) := by rw [_root_.map_bind]; exact congrArg _ (funext h)
omit [Lock] in
theorem comm_ite {Q β γ : Type} {V : Q → Type} {c : Prop} [Decidable c] {p q : Prog Q V β} {p' q' : Prog Q V γ} {F : β → γ}
    (h : c → p' = F <$> p) (h' : ¬ c → q' = F <$> q) : (if c then p' else q') = F <$> (if c then p else q) := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem deals_relink (x : Joined) (req) (d γ) (h : ∀ m ∉ Y.C, ∀ z,
    leaves (marked Y.O (Link.leaves ⟨x.session.sid, [], [], z, γ m, R.leaf m⟩ l m)) g x.session.shape
        (sieve Y.O x.session.sid x.session.me (m.val + 1) z) [] =
      leaves (marked Y.O (Link.leaves ⟨x.session.sid, [], [], z, R.grain m, R.leaf m⟩ l m)) g x.session.shape
        (sieve Y.O x.session.sid x.session.me (m.val + 1) z) []) :
    deals g κ l { R with seed := d, grain := γ } (relink L D t) x req = onKept (relink L D) <$> deals g κ l R t x req := by
  have h' (m : Party Y) (z) (A : Bytes) : (if m ∈ Y.C then A else leaves (marked Y.O (Link.leaves ⟨x.session.sid, [], [], z, γ m, R.leaf m⟩ l m)) g
      x.session.shape (sieve Y.O x.session.sid x.session.me (m.val + 1) z) []) = if m ∈ Y.C then A else
        leaves (marked Y.O (Link.leaves ⟨x.session.sid, [], [], z, R.grain m, R.leaf m⟩ l m)) g x.session.shape
          (sieve Y.O x.session.sid x.session.me (m.val + 1) z) [] := ite_congr rfl (fun _ => rfl) fun c => h m c z
  unfold deals
  dsimp only
  split
  · rfl
  refine comm_bind fun o => ?_
  split
  swap; · rfl
  refine comm_bind fun _ => ?_
  simp only [h']
  generalize Y.O.sign 87 _ _ _ = w
  cases w <;> rfl
/-- The test of joins reads no link. -/
theorem joins_relink {x : Joined} {req} {p p' : Below Y (Served Y)} (h : p' = onKept (relink L D) <$> p) :
    (forgedJoin g (relink L D t) x req).elim p' (fun e => pure (plainly (.gone, none) { relink L D t with forged := some e })) =
      onKept (relink L D) <$> (forgedJoin g t x req).elim p fun e => pure (plainly (.gone, none) { t with forged := some e }) := by
  rw [show forgedJoin g (relink L D t) x req = forgedJoin g t x req from rfl]
  cases forgedJoin g t x req
  exacts [h, rfl]
theorem takes_relink (x c i front pc) : takes g κ l R (relink L D t) x c i front pc = onKept (relink L D) <$> takes g κ l R t x c i front pc := by
  unfold takes
  dsimp only
  split
  · rfl
  exact comm_ite (fun _ => comm_bind fun _ => comm_bind fun _ => comm_ite (fun _ => comm_bind fun _ => comm_bind fun _ => rfl) fun _ => rfl)
    fun _ => comm_ite (fun _ => comm_bind fun _ => rfl) fun _ => rfl
theorem shows_relink (x c tags) : shows g κ l R (relink L D t) x c tags = onKept (relink L D) <$> shows g κ l R t x c tags := by
  unfold shows
  split
  · rfl
  · exact comm_bind fun _ => comm_bind fun _ => rfl
theorem vouches_relink (x c req columns) :
    vouches g κ l R (relink L D t) x c req columns = onKept (relink L D) <$> vouches g κ l R t x c req columns := by
  unfold vouches
  dsimp only [relink, honestPart]
  split
  swap; · rfl
  refine comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => ?_
  split
  swap; · rfl
  exact comm_ite (fun _ => rfl) fun _ => comm_bind fun _ => comm_bind fun _ =>
    comm_ite (fun _ => comm_bind fun _ => comm_bind fun _ => rfl) fun _ => comm_bind fun _ => rfl
theorem cast_relink (τ h final p M v first) :
    Whole.cast g κ l (relink L D t) τ h final p M v first = onKept (relink L D) <$> Whole.cast g κ l t τ h final p M v first := by
  unfold Whole.cast
  split
  · rfl
  dsimp only [relink]
  split
  · split <;> rfl
  · rw [Functor.map_map]; rfl
theorem notarizes_relink (τ h M) : notarizes g κ l (relink L D t) τ h M = onKept (relink L D) <$> notarizes g κ l t τ h M := by
  unfold notarizes
  split
  · rfl
  · exact comm_bind fun _ => comm_bind fun _ => cast_relink ..
theorem finalizes_relink (τ h M b) : finalizes g κ l (relink L D t) τ h M b = onKept (relink L D) <$> finalizes g κ l t τ h M b := by
  unfold finalizes
  dsimp only
  refine comm_bind fun _ => comm_bind fun _ => ?_
  split
  · rfl
  rw [show forgedIn g (relink L D t) = forgedIn g t from rfl]
  split
  · rfl
  refine comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => ?_
  split
  · rfl
  · exact cast_relink ..
/-- The oracles of a showing. -/
def shower (E : Party Y → Option (Link Y)) (l : Party Y) : Oracles :=
  marked Y.O (.any ((List.finRange Y.s.n).filterMap fun j => (E j).map (·.leaves j l)))
/-- The state that shows, with the points that the reduction filled in. -/
def filledIn (t : Kept Y) (κ : Fin Y.U) (l : Party Y) (x : Spared) : Spared :=
  { x with earlier := { x.earlier with held := { x.earlier.held with high := t.filled κ l } } }
theorem serves_relink (x c) (h : ∀ z d, x = .spared z → c = .show d → (filledIn t κ l z).show (shower (L κ · l) l) g (bytes d.val) =
      (filledIn t κ l z).show (shower (fun j => (t.notes κ j).links l) l) g (bytes d.val)) :
    serves g κ l R (relink L D t) x c = onKept (relink L D) <$> serves g κ l R t x c := by
  unfold serves
  dsimp only
  split
  · exact joins_relink (deals_relink _ _ R.seed R.grain fun _ _ _ => rfl)
  · exact takes_relink ..
  · rw [Functor.map_map]; rfl
  · exact shows_relink ..
  · rename_i z d
    have := h z d rfl rfl
    rw [Show.under_show, Show.under_show]
    exact congrArg (fun w : Except Spec.Abort Bytes => (pure (plainly (.spared z, some (w.map fun y => ([y], none))) (relink L D t)) : Below Y _)) this
  · rw [Functor.map_map]; rfl
  · exact comm_bind fun _ => comm_bind fun _ => rfl
  · exact vouches_relink ..
  · exact notarizes_relink ..
  · exact finalizes_relink ..
  · refine congrArg pure ?_
    unfold passes
    dsimp only [relink]
    split
    · rw [apply_ite (onKept (relink L D))]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rfl
  · rfl

end Refine.Freshet.Whole.Hid
