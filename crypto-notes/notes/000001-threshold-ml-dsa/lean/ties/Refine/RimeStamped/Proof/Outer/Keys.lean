import Refine.RimeStamped.Proof.Outer.Rel
import Rime.Mldsa87.Proof.Game.KeyMove
/-! # Key generation keeps the relation -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Live Rime.Mldsa87.Live.Control
open MaskedForm.Model.Key (bind_eq late_test bind_late map_ite avg_fixed_bind avg_fixed_map avg_fixed_pure)
open Common.Hop (avg_map avg_le_avg avg_const fixed_map)
open Rime.Live (ite_bind mapM_ite fixed_of_noDraw fixed_bind)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β O : Type} {Rep : O → Type} (g : Table ρ W) (p : Description (setting ρ W)) (seed : Key)
  (i : Party (setting ρ W))

abbrev up {β : Type} (x : Message ρ W × β) : Option (Message ρ W) × β := (some x.1, x.2)
abbrev dn {β : Type} (x : Mldsa87.Message (setting ρ W) × β) : Option (Message ρ W) × β := (seen x.1, x.2)

def Agree (u : Y (signer ρ W) (Message ρ W × β)) (l : Y (signer ρ W) (Mldsa87.Message (setting ρ W) × β)) : Prop :=
  (fixed g u.run).map (Option.map fun y => (some y.1, y.2)) = (fixed g l.run).map (Option.map fun y => (seen y.1, y.2))
theorem val_sign (c m r) : Live.val g (identitySign seed c m r) = W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r := by
  simp only [identitySign, val_bind, val_H, Option.bind_some, val_need]
theorem val_hostSign (h : Sound W) (c m r) : Live.val g (Mldsa87.identitySign seed c m r) = Live.val g (identitySign seed c m r) := by
  simp only [val_sign, Mldsa87.identitySign, val_bind, val_H, Option.bind_some, val_need]
  cases e : W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r with
  | none => rfl
  | some s => simp only [Option.bind_some, val_test, val_pure]; rw [if_pos (h _ _ _ _ _ e)]; rfl
theorem sure_sign (c m r) : Sure (identitySign (W := W) seed c m r) := (Sure.H _).bind fun _ => Sure.need _
attribute [local irreducible] Sure in
theorem sure_round (x a r) : Sure (round x p seed i a r) := by
  cases a <;> cases r <;> unfold round <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_sign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem round1_eq : up <$> round1 p seed i = dn <$> start (T := signer ρ W) p seed i := by
  simp only [round1, start, _root_.map_bind, LawfulApplicative.map_pure]; rfl
theorem step_one (h : Sound W) (run rs mine e) : (Live.val g (round ⟨true, true⟩ p seed i (.one run rs mine) (.one e))).map up =
    (Live.val g (Run.step p seed i (.one run rs mine) (.one e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_hostSign g seed h, if_true, Option.map_bind, val_pure,
    comp_def, Option.map_some]
  rfl
theorem step_four (h : Sound W) (run rs V₂ V₃ rho sid e₃ ps got mine e) :
    (Live.val g (round ⟨true, true⟩ p seed i (.four run rs V₂ V₃ rho sid e₃ ps got mine) (.four e))).map up =
    (Live.val g (Run.step p seed i (.four run rs V₂ V₃ rho sid e₃ ps got mine) (.four e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_hostSign g seed h, if_true, Option.map_bind, val_pure,
    comp_def, Option.map_some,
    forall_const]
  iterate 5 refine bind_eq rfl fun _ => ?_
  refine bind_eq ?_ fun _ => rfl
  congr 2; funext C; cases dealer C <;> rfl
theorem test_bind {β : Type} (q : Prop) (f : Unit → Option β) :
    (Live.val g (test q)).bind f = if q then f () else none := by rw [val_test, ite_bind]
theorem all_bind {ι β : Type} (l : List ι) (t : ι → Y (signer ρ W) Unit) (f : Unit → Option β) :
    (Live.val g (all l t)).bind f = if ∀ a ∈ l, Live.val g (t a) = some () then f () else none := by rw [val_all, ite_bind]
theorem step_three (run rs V₁ V₂ e₁ rho sid ps mine e l) :
    (Live.val g (round ⟨true, true⟩ p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map up =
    (Live.val g (Run.step p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_pure, test_bind, val_mapM', all_bind, val_test_some]
  refine late_test ?_ (fun _ => Iff.rfl) fun x => ?_
  · simp only [forall_and]; tauto
  · simp only [Option.map_bind, comp_def]
    refine bind_eq rfl fun _ => ?_
    split <;> simp only [val_bind, val_pure, val_map, val_H, Option.bind_some, Option.map_some] <;> rfl
theorem forall_parties {P : Party (setting ρ W) → Prop} (h : P i) : (∀ j ∈ parties (setting ρ W), P j) ↔ ∀ j ∈ others i, P j := by
  refine ⟨fun f j hj => f j (List.mem_filter.1 hj).1, fun f j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ h
  · exact f j (List.mem_filter.2 ⟨hj, by simpa using e⟩)
theorem step_two (run rs V₁ e₁ mine e) (hk : p.keys i = hostKey g seed) (h : Signed g seed i (.two run rs V₁ e₁ mine)) :
    (Live.val g (round ⟨true, true⟩ p seed i (.two run rs V₁ e₁ mine) (.two e))).map up =
    (Live.val g (Run.step p seed i (.two run rs V₁ e₁ mine) (.two e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, test_bind, all_bind, val_test_some, if_true,
    forall_const, val_expand]
  refine map_ite .rfl fun e₀ => map_ite (forall_parties i (by rw [e₀, hk]; exact h)) fun _ => map_ite .rfl fun _ => map_ite .rfl fun _ => ?_
  simp only [Option.map_bind, comp_def]
  refine bind_eq rfl fun _ => (bind_late ..).trans ?_
  iterate 3 refine bind_eq rfl fun _ => ?_
  split <;> simp only [val_bind, val_pure, val_H, Option.bind_some, Option.map_some, Option.map_bind, comp_def] <;> rfl
theorem step_val (h : Sound W) (hk : p.keys i = hostKey g seed) (a r) (ha : Signed g seed i a) :
    (Live.val g (round strict p seed i a r)).map up = (Live.val g (Run.step p seed i a r)).map dn := by
  cases a <;> cases r <;> first
    | exact step_one g p seed i h .. | exact step_two g p seed i _ _ _ _ _ _ hk ha | exact step_three g p seed i ..
    | exact step_four g p seed i h .. | rfl
theorem agree_of_val {u : Y (signer ρ W) (Message ρ W × β)} {l : Y (signer ρ W) (Mldsa87.Message (setting ρ W) × β)} (hu : Sure u) (hl : Sure l)
    (h : (Live.val g u).map up = (Live.val g l).map dn) : Agree g u l := by
  unfold Agree
  rw [fixed_of_noDraw g hu, fixed_of_noDraw g hl, PMF.pure_map, PMF.pure_map]; exact congrArg _ h
theorem agree_of_eq {u : Y (signer ρ W) (Message ρ W × β)} {l : Y (signer ρ W) (Mldsa87.Message (setting ρ W) × β)} (h : up <$> u = dn <$> l) :
    Agree g u l := by
  unfold Agree
  rw [← fixed_map, ← fixed_map, ← OptionT.run_map, ← OptionT.run_map]; exact congrArg (fun y => fixed g (OptionT.run y)) h

def Post (u : Y (signer ρ W) α) (P : α → Prop) : Prop := ∀ o ∈ (fixed g u.run).support, ∀ y ∈ o, P y
section
variable {g} {P : β → Prop}
theorem Post.pure {b : β} (h : P b) : Post g (Pure.pure b) P := fun o ho y hy => by
  cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy; exact h
theorem Post.failure : Post g Alternative.failure P := fun o ho y hy => by cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy
theorem Post.after {u : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} {Q : α → Prop} (hu : Post g u Q) (h : ∀ a, Q a → Post g (f a) P) :
    Post g (u >>= f) P := fun o ho => by
  rw [OptionT.run_bind, Option.elimM, fixed_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨_ | a, ha, ho⟩ := ho
  · exact Post.failure o ho
  · exact h a (hu _ ha a rfl) o ho
theorem Post.bind {u : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} (h : ∀ a, Post g (f a) P) : Post g (u >>= f) P :=
  Post.after (Q := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => h a
theorem Post.H {x} {f : x.Ans → Y (signer ρ W) β} (h : Post g (f (g (.h x))) P) : Post g (Mldsa87.H x >>= f) P := h
theorem Post.ite {c : Prop} [Decidable c] {u u' : Y (signer ρ W) β} (h : Post g u P) (h' : Post g u' P) :
    Post g (if c then u else u') P := by split <;> assumption
theorem Post.sign (h : Sound W) (c m r) :
    Post g (identitySign seed c m r) fun s => W.identity.verify (hostKey g seed) (context c) m.bytes s := fun o ho y hy => by
  rw [fixed_of_noDraw g (sure_sign seed c m r), PMF.mem_support_pure_iff] at ho
  exact h _ _ _ _ _ ((val_sign g seed c m r).symm.trans (ho.symm.trans hy))
end
attribute [local irreducible] Post
theorem signed_round1 : Post g (round1 p seed i) fun y => Signed g seed i y.2 := by
  unfold round1
  repeat' first | exact .pure trivial | apply Post.bind | intro _
theorem signed_round (h : Sound W) (x a r) : Post g (round x p seed i a r) fun y => ∀ a' ∈ y.2, Signed g seed i a' := by
  cases a <;> cases r <;> unfold round <;>
  repeat' first
    | exact .failure | exact .pure fun _ e => by cases e <;> trivial
    | exact (Post.sign seed h ..).after fun _ v => .pure fun _ e => by cases e; exact v
    | (with_reducible_and_instances apply Post.H) | apply Post.bind | apply Post.ite | intro _

variable {g}
theorem avg_agree {u : Y (signer ρ W) (Message ρ W × β)} {l : Y (signer ρ W) (Mldsa87.Message (setting ρ W) × β)} (h : Agree g u l)
    {F : Option (Message ρ W × β) → ℝ≥0∞} (Φ : Option (Option (Message ρ W) × β) → ℝ≥0∞)
    (le : ∀ o ∈ (fixed g u.run).support, F o ≤ Φ (o.map up)) :
    avg (fixed g u.run) F ≤ avg (fixed g l.run) fun o => Φ (o.map dn) :=
  (avg_le_avg le).trans_eq ((avg_map _ _ Φ).symm.trans ((congrArg (avg · Φ) h).trans (avg_map _ _ Φ)))
theorem avg_send (γ : (o : O) → Rep o) (y : Send ρ W) (f : y.Reply → α) (b) (F : α × Low ρ W → ℝ≥0∞) :
    avg (lawWith (low g γ) (f <$> send y) b) F = avg (fixed g (Mldsa87.answer y.call b)) fun r => F (f r.1, r.2) :=
  (avg_bind ..).trans (congrArg (avg (fixed g (Mldsa87.answer y.call b))) (funext fun r => avg_pure (f r.1, r.2) F))
theorem rel_runs {s L b} (h : Rel g s L b) (l : List (Fin ρ.n × Option (Run (setting ρ W))))
    (hl : ∀ y ∈ l, y ∈ s.runs ∨ y.1 ∉ W.C ∧ ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a) :
    Rel g { s with runs := l } L { b with runs := l } :=
  { h with
    runs := rfl
    seats := fun y hy => (hl y hy).elim (h.seats y) (·.1)
    signed := fun y hy => (hl y hy).elim (h.signed y) (·.2) }
theorem pure_le {α α' : Type} {a : α} {a' : α'} {F F'} (h : F a ≤ F' a') :
    avg (fixed g (pure a : X (signer ρ W) α)) F ≤ avg (fixed g (pure a' : X (signer ρ W) α')) F' :=
  (avg_pure ..).trans_le (h.trans_eq (avg_pure a' F').symm)
theorem moves_start {k} (hu : Covers W k) (j) : Moves g k (.start j) := fun O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.start j) (fun r : Option (Mldsa87.Message (setting ρ W)) => (r.bind seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  cases pa' with
  | none => exact pure_le (le _ _ _ _ h)
  | some p =>
    simp only [answer, Mldsa87.answer]
    by_cases hj : j ∈ W.C
    · rw [if_neg (not_not.2 hj), if_neg fun c => c.1 hj]; exact pure_le (le _ _ _ _ h)
    rw [if_pos hj, avg_fixed_bind]
    split
    · rw [avg_fixed_map]
      have ag := agree_of_eq g (round1_eq p (sd' j) j)
      have sg := signed_round1 g p (sd' j) j; rw [Post] at sg
      refine (avg_agree ag (fun o => F' ((o.bind (·.1), L), ⟨sd', vk', some p, aw, ru' ++ [(j, o.map (·.2))], pr', lk, lg'⟩))
        fun o ho => ?_).trans_eq (congrArg _ (funext fun o => by cases o <;> rfl))
      refine (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq (by cases o <;> rfl))
      refine (List.mem_append.1 hy).imp_right fun e => ?_
      cases List.mem_singleton.1 e
      refine ⟨hj, fun a ha => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact sg o ho y hy
    · rename_i c
      refine ((avg_le_avg fun o _ => (avg_pure ..).trans_le (out _ _ ?_).le).trans_eq (avg_const _ 0)).trans zero_le
      by_contra n
      exact c ⟨hj, has_run hu (s := ⟨sd', vk, some p, ru', pr, ke, lg⟩) n⟩
theorem moves_deliver {k} (hs : Sound W) (m r) : Moves g k (.deliver m r) := fun O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.step m r) (fun r : Option (Mldsa87.Message (setting ρ W)) => (r.bind seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  simp only [answer, Mldsa87.answer]
  cases pa' with
  | none => exact pure_le (le _ _ _ _ h)
  | some p =>
    rcases e : ru'[m]? with _ | ⟨j, _ | a⟩
    · exact pure_le (le _ _ _ _ h)
    · exact pure_le (le _ _ _ _ h)
    have mem := List.mem_of_getElem? e
    have hj := h.seats _ mem
    have hk : p.keys j = hostKey g (sd' j) := Option.some.inj ((h.named p rfl j hj).symm.trans (h.hosts j hj))
    have ag := agree_of_val g (sure_round ..) (sure_step ..) (step_val g p _ j hs hk a r (h.signed _ mem a rfl))
    have sg := signed_round g p (sd' j) j hs strict a r; rw [Post] at sg
    dsimp only
    rw [avg_fixed_bind, avg_fixed_bind]
    refine (avg_agree ag (fun o => F' ((o.bind (·.1), L), ⟨sd', vk', some p, aw, ru'.set m (j, o.bind (·.2)), pr', lk, lg'⟩))
      fun o ho => ?_).trans_eq (congrArg _ (funext fun o => ?_))
    · refine (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq (by cases o <;> rfl))
      refine (List.mem_or_eq_of_mem_set hy).imp_right fun e => ?_
      subst e
      refine ⟨hj, fun a ha => ?_⟩
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.1 ha
      exact sg o ho y hy a ha
    · rw [avg_fixed_map]
      cases o with
      | some y => rw [Option.elim_some, avg_fixed_pure]; rfl
      | none =>
        obtain ⟨ks, x, ps, v⟩ := val_spill (T := signer ρ W) g j a r
        rw [Option.elim_none, fixed_of_noDraw g (sure_spill (T := signer ρ W) j a r), avg_pure]
        exact congrArg (fun z : Option (Mldsa87.Message (setting ρ W)) => F' ((z.bind seen, L), _)) v ▸ rfl
theorem fixed_hostSign (h : Sound W) (seed c m r) :
    fixed g (Mldsa87.identitySign (T := signer ρ W) seed c m r).run = fixed g (identitySign (W := W) seed c m r).run :=
  (fixed_of_noDraw g (sure_hostSign seed c m r)).trans ((congrArg PMF.pure (val_hostSign g seed h c m r)).trans
    (fixed_of_noDraw g (sure_sign seed c m r)).symm)
end Rime.Mldsa87.StampedTie.Model
