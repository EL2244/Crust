import RimeCapped.Keygen.Join.Seat
import RimeCapped.Statement.Keygen.Layer
/-! # The layer over the game with an ideal key answers as the game after key generation does -/
noncomputable section
namespace RimeCapped.Keygen.Ideal
open Classical Function Common Common.Hop Finset
open scoped ENNReal
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T} {α : Type}

abbrev Both (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) : Dealt.Ora (signer S W D) ⊕ Bytes ⊕ Cell ρ ⊕ Dig → Type :=
  Two Dealt.Ora.Ans (Seat.Ans D)
variable (g : (z : _) → Both S W D z)
/-- The oracles as the layer reads them for the other parties, and as the game after key generation reads them. -/
def outer : (z : Dealt.Ora (signer S W D)) → z.Ans | .s c => g (.inr (.inr (.inl c))) | .f y => g (.inr (.inl y)) | z => g (.inl z)
def inner (i : Fin ρ.T) : (z : Dealt.Ora (signer S W D)) → z.Ans
  | .own j (.token x) => if j = i then g (.inr (.inr (.inr x))) else g (.inl (.own j (.token x))) | z => outer g z
abbrev beneath (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) (i : Fin ρ.T) := Hop.under (Dealt.Ora.Ans (T := signer S W D)) (Seat.host D i)
/-- The law of the layer's code over the game below. -/
def ran (i : Fin ρ.T) (p : Code S W D α) (s : Seat.Seat ρ) : PMF (α × Seat.Seat ρ) := fixed g (p.serve (beneath S W D i) s)
theorem ran_pure (a : α) (s) : ran g i (pure a) s = .pure (a, s) := rfl
theorem ran_map {β : Type} (f : α → β) (p : Code S W D α) (s) : ran g i (f <$> p) s = (ran g i p s).map fun r => (f r.1, r.2) := by
  unfold ran; rw [serve_map, fixed_map]
theorem ran_bind {β : Type} (p : Code S W D α) (f : α → Code S W D β) (s) :
    ran g i (p >>= f) s = (ran g i p s).bind fun r => ran g i (f r.1) r.2 := by
  unfold ran; rw [serve_seq, fixed_bind]
theorem ran_down (m s) : ran g i (down S W D m) s = fixed (fun z => g (.inr z)) (Seat.host D i m s) := by
  unfold ran down; rw [serve_call]; exact Mix.fixed_via g (r := fun z => call (Sum.inr z)) (fun _ _ => trivial) _
theorem ran_route (p : Prog _ Dealt.Ora.Ans α) (s) : ran g i (p.via (route S W D)) s = (fixed (outer g) p).map (·, s) :=
  Mix.fixed_serve_via g (fun z => by cases z <;> rfl) p
theorem ran_inside (x u s) : ran g i (inside S W D i x u) s =
    (fixed (outer g) (Dealt.answer (rest S W i) x u.1)).map fun r => ((r.1, r.2, u.2), s) := by
  rw [inside, ran_map, ran_route, PMF.map_comp]; rfl

/-- The game after key generation has lost. -/
def Bad (d : Dealt.State (signer S W D)) : Prop := d.lost ∨ d.star = some none ∧ d.img = none ∧ d.group = none
abbrev Part (S : Samplers ρ) (W : World ρ.T) := Option ((PieceSet (setting S W) → Pair) × (Fin ρ.T → Key))
/-- The layer's copy of the state d, and the state below. -/
def copy (i : Fin ρ.T) (d : Dealt.State (signer S W D)) (tr : Tried (setting S W)) (sh : Part S W) (rc : RimeCapped.State ρ) :
    State S W D :=
  ({ d with star := some (some (tr, 0)), shares := update d.shares i sh, records := update d.records i rc }, tr)
def seat (i : Fin ρ.T) (d : Dealt.State (signer S W D)) (x : Pair) : Seat.Seat ρ :=
  ((d.rho, d.A), some x, { d.records i with key := d.img.map (∑ C, · C), gid := d.group.map (·.gid) })
structure Fine (i : Fin ρ.T) (d : Dealt.State (signer S W D)) (tr : Tried (setting S W)) (x : Pair) : Prop where
  star : d.star = some (some (tr, x))
  share : ∀ y ∈ d.shares i, y.1 (rest S W i) = x
  img : ∀ y ∈ d.img, y (rest S W i) = image d.A (whole x)
  group : ∀ y ∈ d.group, y.rho = d.rho ∧ y.A = d.A ∧ d.img = some y.img ∧ (d.shares i).isSome
def Rel (i : Fin ρ.T) (d : Dealt.State (signer S W D)) (t : State S W D × Seat.Seat ρ) : Prop :=
  ∃ tr x sh rc, t = (copy i d tr sh rc, seat i d x) ∧ (sh = none ↔ d.shares i = none) ∧ Fine i d tr x
theorem serves_noDraw (j k) (z : Ask (setting S W) (Cell ρ)) : NoDraw (Dealt.serves (T := signer S W D) j k z) := by
  cases z with
  | pair l u => simp only [Dealt.serves]; split_ifs; exacts [fun _ => trivial, trivial]
  | _ => exact fun _ => trivial
theorem step_mine (k) (p : RimeCapped.Code D α) :
    fixed (inner g i) ((p.via (reach S W D)).via (Dealt.serves i k)) = fixed (fun z => g (.inr z)) p := by
  rw [Mix.fixed_via _ (serves_noDraw i k), Mix.fixed_via _ (by rintro (_ | _ | _) <;> exact fun _ => trivial)]
  congr 1; funext z
  rcases z with _ | _ | x
  exacts [rfl, rfl, if_pos rfl]
theorem step_other {j} (h : j ≠ i) (k) (p : Prog _ (Ask.Reply (Cell.Ans D)) α) :
    fixed (inner g i) (p.via (Dealt.serves (T := signer S W D) j k)) = fixed (outer g) (p.via (Dealt.serves j k)) := by
  rw [Mix.fixed_via _ (serves_noDraw j k), Mix.fixed_via _ (serves_noDraw j k)]
  congr 1; funext z
  rcases z with _ | _ | u | ⟨l, u⟩
  · rfl
  · rfl
  · cases u; exacts [rfl, rfl, if_neg h, rfl]
  · simp only [Dealt.serves]; split_ifs <;> rfl
theorem mem_rest {j} : j ∈ (rest S W i).1 ↔ j ≠ i := by simp [rest]
theorem held_mine {C : PieceSet (setting S W)} (h : C ∈ held i) : C = rest S W i := by
  have n : i ∉ C.1 := by simpa using (List.mem_filter.1 h).2
  exact Subtype.ext (eq_of_subset_of_card_le (fun j a => mem_rest.2 fun e => n (e ▸ a)) (by rw [C.2, (rest S W i).2]))
theorem bad_stays (g₁ x) (d : Dealt.State (signer S W D)) (b : Bad d) :
    ∀ r ∈ (fixed g₁ (Dealt.answer (rest S W i) x d)).support, Bad r.2 := by
  refine Mix.leaves_fixed g₁ (P := fun r : x.Reply × Dealt.State (signer S W D) => Bad r.2) ?_
  rcases b with b | ⟨b, b', b''⟩
  · cases x <;> simp only [Dealt.answer] <;> (repeat' split) <;>
      first | exact .inl b | exact .inl rfl | exact Hop.leaves_map _ fun _ => .inl b
  · cases x <;> simp only [Dealt.answer, b, b', b'', reduceCtorEq, if_false] <;>
      first | exact .inr ⟨b, b', b''⟩ | exact Hop.leaves_map _ fun _ => .inr ⟨b, b', b''⟩
end RimeCapped.Keygen.Ideal
