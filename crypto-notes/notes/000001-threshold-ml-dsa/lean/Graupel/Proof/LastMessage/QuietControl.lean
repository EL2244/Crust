import Graupel.Proof.LastMessage.QuietTracks
open Graupel.Proof Graupel.Proof.Two.Whole.Wide Graupel.Reductions
/-! # Graupel: below the layer watch and the members' public work, no output has the μ of a finished attempt -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Output Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters)
section
variable {Q α σ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {note : (x : Q) → R x → σ → σ}
theorem stays_true (p : Prog Q R α) (s : σ) : Stays ok note (fun _ _ => True) p s := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact fun r _ => ih r _
/-- Calls that leave no record. -/
theorem Does.still {c : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Does ok c P p) (s : σ)
    (u : ∀ x r, c x → note x r s = s) : Stays ok note (fun a s' => P a ∧ s' = s) p s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r v => (u x r h.1).symm ▸ ih r (h.2 r v)
end
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) {C : Caps} (g : Bytes → Out) (pk : PK)

/-! ## The layer watch -/
def begun : Watched := ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none, fun _ _ _ _ => none, [], []⟩
def watching (x : Call C S) (r : x.Reply) (s : Watched) : Watched := s.next (muOf g pk) x r
def Unfinished (o : Output) (s : Watched) : Prop := ∀ f ∈ o, ¬ s.Finished R (muOf g pk f.1)
variable {g pk}
theorem stays_mu {pk' : PK} (e : pk'.encode = pk.encode) (m : Bytes) (s : Watched) :
    Stays (sideOk (exactCall g pk)) (sideNote (watching g pk)) (fun mu s' => mu = muOf g pk m ∧ s' = s)
      (muBelow (C := C) (S := S) pk' m) s :=
  (Does.digest (c := fun y => ∃ z, y = Sum.inl (Call.ora z)) e (fun y => .call (c := fun y => ∃ z, y = Sum.inl (Call.ora z))
    (x := Sum.inl (Call.ora (.inl (.inl (.inl (.inl (.h y))))))) ⟨_, rfl⟩) m).still s (by rintro _ _ ⟨z, rfl⟩; rfl)
theorem quiet_watch (X : Given S → Prog (Call C S) Call.Reply Output) (i : Given S)
    (e : (key i.1.rho i.1.T).encode = pk.encode) :
    Stays (exactCall g pk) (watching g pk) (Unfinished R g pk) ((watch R C).run X i) begun := by
  refine Stays.run (ok := fun _ _ => True) (note := fun _ _ (u : Unit) => u) (P := fun _ _ => True) (m₀ := ()) (watch R C)
    (fun _ s n => s.1.encode = pk.encode ∧ s.2 = n) ⟨stays_true .., e, rfl⟩ (fun x _ s n j => ?_) fun o _ s n _ j => ?_
  · obtain ⟨e, rfl⟩ := j
    intro r _
    show Stays _ _ _ (_ <$> s.2.after s.1 x r) (s.2.next (muOf g pk) x r)
    obtain u | ⟨m, u, v⟩ := s.2.after_eq (muOf g pk) s.1 x r <;> rw [u]
    · exact ⟨trivial, e, rfl⟩
    · exact .bind (.bind ((stays_mu e m _).mono fun mu n w => ⟨trivial, e, by rw [w.1, w.2, v]⟩))
  · obtain ⟨e, rfl⟩ := j
    rcases o with _ | f
    · exact nofun
    refine .bind ((stays_mu e f.1 _).mono ?_)
    rintro _ _ ⟨rfl, rfl⟩ f' hf
    dsimp only at hf; split_ifs at hf with u
    · cases hf
    · cases hf; exact u

/-! ## The members' public work -/
/-- Party k sent its last message on attempt i of the signing run W, with the openers r and the values ls. -/
def Sent (l : List (Two.Whole.Wide.Op C S)) (W : Content S) (r : Seeds) (ls : Ls) (i : Fin 56) (k : Party) : Prop :=
  ∃ a o l', Op.close a W r o ls l' ∈ l ∧ a.party = k ∧ a.i = i
variable (g pk) in
def SparedOp (o : Output × List (Party × Content S)) (l : List (Two.Whole.Wide.Op C S)) : Prop :=
  ∀ f ∈ o.1, ∀ a W m, Op.opens a W m ∈ l → ∀ W' r ls, W'.rid N = W.rid N → (∃ k, Sent l W' r ls a.i k) →
    (∀ k ∈ W'.task.hon R, Sent l W' r ls a.i k) → muOf g pk f.1 ≠ muOf g pk m
theorem next_grows (μ) (s : Watched) (x : Call C S) (r : x.Reply) :
    s.opened ⊆ (s.next μ x r).opened ∧ s.closed ⊆ (s.next μ x r).closed := by
  refine ⟨?_, (s.next_closed μ x r).elim (fun e => e ▸ List.Subset.refl _) fun ⟨_, _, _, _, e⟩ =>
    e ▸ List.subset_append_right ..⟩
  cases x
  case w1 n I m =>
    rcases r with _ | rid
    · exact List.Subset.refl _
    · simp only [Watched.next]; cases s.run n
      exacts [List.Subset.refl _, List.subset_cons_self ..]
  case steer => rcases r with _ | _ | _ <;> exact List.Subset.refl _
  case b1 => cases r <;> exact List.Subset.refl _
  case ready => cases r <;> exact List.Subset.refl _
  case close => cases r <;> exact List.Subset.refl _
  all_goals exact List.Subset.refl _
/-- The record holds each opening and each last message. -/
def Noted (μ : Bytes → Bytes) (s : Watched) : Two.Whole.Wide.Op C S → Prop
  | .opens a W m => (a.party, waveOf N W) ∈ s.opened ∧ a.i ∈ W.tries ∧ W.mu = μ m
  | .close a W r _ ls _ => (a.party, waveOf N W, r, ls, a.i) ∈ s.closed
  | _ => True
theorem quiet_control {B : Given S → Prog (Call C S) Call.Reply Output} (i : Up.Table E × (Party → S.Share))
    (h : Stays (exactCall g pk) (watching g pk) (Unfinished R g pk) (B (i.1.toPublic, i.2)) begun)
    (e : i.1.pk.encode = pk.encode) :
    Stays (exactOp g pk) (listed _) (SparedOp R N g pk) ((Reductions.control R N C Output).run B i) [] := by
  refine Stays.lift (Reductions.control R N C Output) (fun w s => s.1.pk.encode = pk.encode ∧ Tracks R N (muOf g pk) w s.2)
    (fun w _ => Noted N (muOf g pk) w) (c₀ := fun _ => False) ⟨h, ⟨e, tracks_start ..⟩, nofun⟩
    (fun x w s j => ⟨Made x s.2, .map (answer_step R N g pk (T := Up.Held.added s.1 (s.2.e.getD 0)) j.1 x s.2) fun r u =>
      ⟨u.1, ⟨j.1, tracks_next j.2 u.2⟩, fun z hz => ?_⟩⟩) fun o w s u j => ⟨_, rfl, fun l hl f hf a W m op W' r ls rid one all => ?_⟩
  · have up := next_grows (muOf g pk) w x r.1
    cases z
    case opens a W m =>
      obtain v | ⟨n, i, -, v⟩ := hz
      · exact ⟨up.1 v.1, v.2⟩
      obtain ⟨-, ai, t, z⟩ := j.2.wave n i a W (by rw [v]; rfl)
      exact ⟨up.1 (j.2.opened ▸ List.mem_map_of_mem (f := fun e => (e.1, waveOf N e.2)) t), ai ▸ z, j.2.marked n i a W m v⟩
    case close a W y o ls l' =>
      obtain v | ⟨n, i, rfl, v, z⟩ := hz
      · exact up.2 v
      obtain ⟨r, m'⟩ := r
      obtain ⟨-, -, no⟩ | ⟨-, -, -, -, -, -, -, some, -⟩ := u.2
      · exact (no _ _ _ _ _ v z).elim
      obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 some
      refine List.mem_append_left _ ?_
      rw [j.2.closes v, (j.2.wave n i a W (by rw [v]; rfl)).2.1]
      exact List.mem_singleton_self _
    all_goals trivial
  · have sent {k} (v : Sent l W' r ls a.i k) : (k, waveOf N W', r, ls, a.i) ∈ w.closed := by
      obtain ⟨a', o', l', mem, rfl, ai⟩ := v
      exact ai ▸ hl _ mem
    obtain ⟨k, one⟩ := one
    obtain ⟨p, q, t⟩ := hl _ op
    exact fun same => u f hf ⟨_, p, t.trans same.symm, _, sent one, rid, q, fun k hk => sent (all k hk)⟩
end Graupel.LastMessage
