import RangeKeys.Statement.HashedMessage
import RangeKeys.Proof.HashedCollide
import RangeKeys.Proof.FewNames
/-! # With digests for names, two messages under one digest need a collision of `H` -/
noncomputable section
namespace RangeKeys.Hashed.Message
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open Clash (Kept first steps)
open scoped ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α β : Type}

def Doubt (a : Rho × Mat) (s : State B) : Prop := Lists.Message.Doubt a s.inner ∨ s.Stray
def last (_ : Forgery B) (u : Kept B) : Code B X Bool := pure (decide (Doubt u.1.1 u.2))
def game (B : Book G) (X : Full.Dealing G) : Game ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (X := X)) (Forgery B) :=
  Game.on Point.law first steps last
def watch : Point B X → Bool | .inl z => Lists.Message.watch z | .inr _ => false
def mark : (z : Point B X) → z.Ans → Bytes | .inl z, o => Lists.Message.mark z o | .inr _, _ => []
theorem mixed_eq (𝒜 : Adversary B X) : mixed 𝒜 = (game B X).chance 𝒜 := by
  have e : Hop.play first steps last 𝒜 = (fun p : Prop => decide p) <$> (do
      let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
      let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
      pure (Doubt a y.2) : Code B X Prop) := by
    simp only [Hop.play, first, last, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
    rw [show steps = fun x (u : Kept B) => (fun r => (r.1, u.1, r.2)) <$> Clash.step (X := X) u.1 x u.2 from rfl,
      Reshare.serve_const Clash.step,
      bind_map_left, Common.via_serve]
    rfl
  rw [mixed, game, chance_on, e, lazy_map, ← Full.map_decide, show (fun p : Prop => p) = id from rfl, PMF.map_id]
  rfl
/-- The entries of the log at the points of the steps. -/
def left (l : Clash.Log B X) : Lists.Message.Seen' (bare G) (bareDealing X) :=
  l.filterMap fun | ⟨.inl z, y⟩ => some ⟨z, y⟩ | ⟨.inr _, _⟩ => none
theorem mem_left {l : Clash.Log B X} {b} : b ∈ left l ↔ ⟨.inl b.1, b.2⟩ ∈ l := by
  refine ⟨fun h => ?_, fun h => List.mem_filterMap.2 ⟨_, h, rfl⟩⟩
  obtain ⟨⟨z | z, y⟩, m, e⟩ := List.mem_filterMap.1 h
  · cases e; exact m
  · cases e
theorem leaves_left {P : α × Lists.Message.Seen' (bare G) (bareDealing X) → Prop} {p : Full.Code (bare G) (bareDealing X) α}
    {l : Clash.Log B X} (h : Leaves P (p.serve (logger Lists.Message.watch) (left l))) :
    Leaves (fun r => P (r.1, left r.2)) ((p.via fun z => call (Sum.inl z) : Code B X α).serve (logger watch) l) := by
  induction p generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    refine fun y => ih y (l := if watch (B := B) (.inl z) then ⟨.inl z, y⟩ :: l else l) ?_
    have := h y
    change Leaves P ((k y).serve _ (if Lists.Message.watch z = true then ⟨z, y⟩ :: left l else left l)) at this
    by_cases c : Lists.Message.watch z = true
    · rw [if_pos c] at this; rw [if_pos (show watch (B := B) (.inl z) = true from c)]; exact this
    · rw [if_neg c] at this; rw [if_neg (show ¬ watch (B := B) (.inl z) = true from c)]; exact this
def low (u : Kept B) (o : Fin G.U → Option (Inner B)) : Lists.Message.Kept (G := bare G) (pool B fun _ => ∅) :=
  ((u.1.1, fun _ => ((), ())), ⟨o, u.2.steps, u.2.passed⟩)
def Backed (u : Kept B) (l : Clash.Log B X) : Prop := Lists.Message.Backed (low u fun _ => none) (left l)
theorem backed_steps {u u' : Lists.Message.Kept (G := bare G) (pool B fun _ => ∅)} {m : Lists.Message.Seen' (bare G) (bareDealing X)}
    (h : Lists.Message.Backed u m) (a : u.1 = u'.1) (b : u.2.steps = u'.2.steps) : Lists.Message.Backed u' m := by
  obtain ⟨c, o, st, p⟩ := u; obtain ⟨c', o', st', p'⟩ := u'; cases a; cases b; exact h
theorem grows (p : Code B X α) (l : Clash.Log B X) : Leaves (fun r => l ⊆ r.2) (p.serve (logger watch) l) :=
  leaves_serve_inv (I := (l ⊆ ·)) (fun z l h y => by
    show _ ⊆ ite ..; split; exacts [List.Subset.trans h (List.subset_cons_self ..), h]) p (List.Subset.refl _)
/-- Code that keeps the states of the steps keeps the invariant. -/
theorem keep {c s} {l : Clash.Log B X} (h : Backed (c, s) l) {p : Code B X (β × State B)} (v : Leaves (fun r => r.2.steps = s.steps) p) :
    Leaves (fun r => Backed (c, r.1.2) r.2) (p.serve (logger watch) l) := by
  refine RangeKeys.leaves_mono (leaves_and (grows p l) (leaves_serve v _ _)) fun r ⟨sub, e⟩ => ⟨fun L => ?_, fun L κ i v q t e1 e2 => ?_⟩
  · show Inv (G := L.on) c.1 (r.1.2.steps L).1
    rw [e]; exact h.1 L
  · change ((r.1.2.steps L).1.proc κ i).req v = _ at e1
    change ((r.1.2.steps L).1.proc κ i).t = _ at e2
    rw [e] at e1 e2
    obtain ⟨o, o', b1, b2, b3⟩ := h.2 L κ i v q t e1 e2
    exact ⟨o, o', mem_left.2 (sub (mem_left.1 b1)), mem_left.2 (sub (mem_left.1 b2)), b3⟩
theorem lots_left (sk : Fin B.n → G.Γ.SK) (p : Full.Code (bare G) (bareDealing X) α) :
    (lots (B := B) p).via (below sk) = p.via fun z => call (Sum.inl z) := by rw [lots, Common.via_via]; rfl
theorem steps_backed (x : Move B X) (u : Kept B) (l : Clash.Log B X) (_ : ¬ Move.isHash x = true) (h : Backed u l) :
    Leaves (fun r => Backed r.1.2 r.2) ((steps x u).serve (logger watch) l) := by
  obtain ⟨c, s⟩ := u
  rw [steps, serve_map]
  refine leaves_fmap' (?_ : Leaves (fun r : (_ × State B) × _ => Backed (c, r.1.2) r.2) _)
  cases x with
  | turn κ S t =>
    simp only [Clash.step, host]; split
    · have z := Lists.Message.backed_step (Y := pool B fun _ => ∅) (X := bareDealing X) (.turn (B.inner κ S) κ t)
        (low (c, s) fun _ => some (B.inner κ S)) (left l) h
      simp only [Lists.Message.steps, Lists.Message.step, Lists.served, Lists.host, low, if_true, Common.via_map, serve_map] at z
      rw [Common.via_map, lots_left, serve_map]
      have z' := leaves_left (leaves_of_fmap (leaves_of_fmap z))
      erw [up_below] at z'
      refine leaves_fmap' (RangeKeys.leaves_mono z' fun r hr => ?_)
      refine backed_steps hr rfl ?_
      simp only [Lists.State.after, low]
    · exact keep h rfl
  | «open» y => exact keep h fun _ _ => rfl
  | vouch κ i pk =>
    refine keep h (leaves_via ?_ _)
    simp only [host]; split
    · split; exacts [RangeKeys.leaves_map _ fun _ => rfl, rfl]
    · rfl
  | other | sign => exact keep h (leaves_via (by simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => rfl, rfl]) _)
  | hash | commit | draw | name => exact keep h fun _ => rfl
theorem steps_home (x : Move B X) (u : Kept B) (h : ¬ u.2.Stray) : Leaves (fun r => ¬ r.2.2.Stray) (steps x u) := by
  obtain ⟨c, s⟩ := u
  refine leaves_fmap' (leaves_via (?_ : Leaves (fun r : _ × State B => ¬ r.2.Stray) _) _)
  cases x with
  | turn κ S t =>
    simp only [host]; split
    · refine leaves_fmap' (leaves_via (leaves_via (RangeKeys.leaves_mono (turn_off _ _ t _) fun y o => ?_) _) _)
      rintro ⟨k, S', k', l, v, ne, r⟩
      refine h ⟨k, S', k', l, v, ne, ?_⟩
      by_cases q : B.inner k S' = B.inner κ S
      · obtain ⟨rfl, rfl⟩ := mark_inj q
        simp only [update_self] at r
        rwa [(o k' ne).1] at r
      · simpa only [update_of_ne q] using r
    · exact h
  | «open» y => exact fun _ _ => h
  | vouch κ i pk =>
    simp only [host]; split
    · split; exacts [RangeKeys.leaves_map _ fun _ => h, h]
    · exact h
  | other | sign => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => h, h]
  | hash | commit | draw | name => exact fun _ => h
theorem first_backed : Leaves (fun r => Backed r.1.2 r.2) ((first : Code B X _).serve (logger watch) []) := by
  refine RangeKeys.leaves_mono (leaves_serve (P := fun y => y.2.2 = State.empty) ?_ _ _) fun r hr => ?_
  · exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
  · unfold Backed Lists.Message.Backed low; rw [hr]; exact ⟨fun _ => inv_empty, fun _ _ _ _ _ _ e => by cases e⟩
theorem ora_backed (x : Move B X) (u : Kept B) (l : Clash.Log B X) (o : Move.isHash x) (h : Backed u l) :
    Leaves (fun r => Backed r.2 l) (steps x u) := by
  have : Leaves (fun r => r.2 = u) (steps x u) := by
    cases x with
    | hash | commit | draw | name =>
      simp only [steps, Clash.step, host, Common.via_map, Functor.map_map]; exact RangeKeys.leaves_map _ fun _ => rfl
    | _ => cases o
  exact RangeKeys.leaves_mono this fun r e => e ▸ h
theorem last_backed (f : Forgery B) (u : Kept B) (l : Clash.Log B X) (h : Backed u l ∧ ¬ u.2.Stray) :
    Leaves (fun r => r.1 = true → ¬ Hop.Apart mark r.2) ((last f u).serve (logger watch) l) := fun b ap =>
  Lists.Message.clash h.1 (((@of_decide_eq_true _ (propDecidable _) b).resolve_right h.2).elim id (Lists.Message.mixed_of_few h.1.1))
    fun x hx y hy e => Sum.inl.inj (ap _ (mem_left.1 hx) _ (mem_left.1 hy) e)
theorem first_home : Leaves (fun r => ¬ r.2.2.Stray) (first : Code B X _) :=
  leaves_any _ fun _ => leaves_any _ fun _ ⟨_, _, _, _, _, _, r⟩ => r rfl
theorem profile : (game B X).Profile Move.isHash (fun _ => false) fun _ => 1 := Clash.profile
theorem spread : Spread (game B X) watch mark (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, Guard.ofReal_half]
  match z, w with
  | .inl (.h x), _ =>
    show mean (unif Out) (fun o => ind (take 64 o = mark z' y')) ≤ _
    simpa using mean_take_set 64 (by norm_num) {mark z' y'} 1 (by simp)
theorem own (h : B.Fit E w) (𝒜 : Adversary B X) {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (game B X).Own Move.isHash (onSide watch) 𝒜 ((2 + (B.n + 1) * w) * (n + 2)) := by
  have fin {β : Type} {p : Code B X β} (h : p.Calls watch (2 + (B.n + 1) * w)) :
      Law.Spends (onSide watch) (lower p) (2 + (B.n + 1) * w) fun _ _ => True := by
    refine spends_of (Prog.Calls.law ?_) (Hop.leaves_true _)
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Two Nothing Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have oh {β : Type} {p : P β} (h : p.Calls (fun _ => true) w) : (onH (B := B) (X := X) p).Calls watch w :=
    (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul _).le
  have le : w ≤ 2 + (B.n + 1) * w := by nlinarith
  have sg (sk : Fin B.n → G.Γ.SK) (u j x pk terms o) : ((signs (fun y => named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m)))
      u j x pk terms o).via (below sk)).Calls watch (2 + (B.n + 1) * w) := by
    simp only [signs, named, Common.via_bind, Common.via_map, via_call]
    exact .bind_le (.call_zero rfl 0) (fun _ => .map (oh (h.base.calls.2.1 ..))) (by omega)
  refine (owns _ _ _ _ _ _ _ _ (game B X) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun _ => fin ?_, fun x s o _ => fin ?_, fun f s _ => trivial⟩
  · exact .sample_bind fun _ => .bind_le (.each fun _ => oh h.base.calls.1) (fun _ => .pure _ 0) (by nlinarith)
  · refine .map ?_
    cases x with
    | hash | commit | draw | name => simp [Move.isHash] at o
    | «open» => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    | turn κ S t =>
      simp only [Clash.step, host, via_ite, Common.via_map, lots_left, Common.via_via (common _)]
      refine .ite (.map ((Prog.Calls.via (k := 1) (o := Lists.Message.watch) (fun z => ?_) (Lists.Message.turn_calls ..)).mono
        (by omega))) trivial
      cases z <;> exact (Prog.Calls.call _).mono (one_mul _).ge
    | vouch κ i pk =>
      simp only [Clash.step, host]; split
      · simp only [via_ite, Common.via_map]; exact .ite (.map (sg ..)) trivial
      · trivial
    | other => simp only [Clash.step, host, via_ite, Common.via_map]; exact .ite (.map (sg ..)) trivial
    | sign i m =>
      simp only [Clash.step, host, via_ite, Common.via_map, via_call]
      exact .ite (.map ((oh (h.base.calls.2.1 ..)).mono le)) trivial
theorem oneMessage : OneMessage := fun G B X E w h => ⟨fun 𝒜 n v hA hv => by
    rw [mixed_eq]
    have := collide_le Point.law first steps 𝒜 watch Move.isHash last mark (fun u l => Backed u l ∧ ¬ u.2.Stray)
      (leaves_and first_backed (leaves_serve first_home _ _)) (fun x u l o z => leaves_and (ora_backed x u l o z.1) (steps_home x u z.2))
      (fun x u l o z => leaves_and (steps_backed x u l o z.1) (leaves_serve (steps_home x u z.2) _ _)) last_backed
      v 1 _ (1 / 2 ^ 512) (by positivity) profile hv spread (own h 𝒜 hA)
    simpa [game] using this,
  fun s a f hL no many home x hx => by
    obtain ⟨-, p, κ, more, o, held⟩ := mem_filter.1 hx
    have sd := mark_sound (B := B) κ hL.1
    obtain rfl : κ = x.1 := by
      obtain ⟨-, l, π, r, t, h1, -⟩ := mem_filter.1 held
      exact not_not.1 fun ne => home ⟨κ, f.L.bad, x.1, l, x.2, Ne.symm ne, by simp [h1.2.1]⟩
    refine ⟨more, o, ?_, (Lists.Message.oneMessage (bare G) _ (bareDealing X) E 0 (pool_fit h fun _ => ∅)).2 s.inner a
      ⟨B.inner x.1 f.L.bad, f.pk, f.who, fun _ => (), f.msg, f.sigs⟩ sd no x (mem_filter.2 ⟨held, p⟩)⟩
    obtain ⟨-, l, π, r, t, h1, h2, h3, h4⟩ := mem_filter.1 held
    obtain ⟨t', e, c⟩ := not_not.1 fun z => many ⟨B.inner x.1 f.L.bad, x.1, l, x.2, π, r, sd, h1, z⟩
    obtain rfl : t' = t := Option.some.inj ((Option.mem_def.1 e).symm.trans h3)
    rw [bad_mark, h2, h4] at c
    exact c⟩
end RangeKeys.Hashed.Message
