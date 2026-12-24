import RangeKeys.Proof.HashedPlan
import RangeKeys.Proof.ListsMessage
import Common.Hops.Proof.Logged
/-! # Two names or two lists with one digest need a collision -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α β : Type}

namespace Clash
abbrev Kept (B : Book G) := ((Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) × State B
def first : Code B X (((Rho × Mat) × (Fin B.n → G.Γ.PK)) × Kept B) := do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  pure ((a, fun i => (k i).1), (a, k), .empty)
def step (c : (Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) (x : Move B X) (s : State B) : Code B X (x.Reply × State B) :=
  (host c.1 x s).via (below fun j => (c.2 j).2)
def steps (x : Move B X) (u : Kept B) : Code B X (x.Reply × Kept B) := (fun r => (r.1, u.1, r.2)) <$> step u.1 x u.2
def last (f : Forgery B) (u : Kept B) : Code B X Bool := do
  let d : Dig ← call (Sum.inr (Name.list (.inl f.L)))
  let ok ← onH (passes u.1.1 (fun j => (u.1.2 j).1) f d)
  pure (decide (Ending.Clash ⟨u.1.1, f, d, ok, u.2⟩))
def game (B : Book G) (X : Full.Dealing G) : Game ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (X := X)) (Forgery B) :=
  Game.on Point.law first steps last
def watch : Point B X → Bool | .inr _ => true | .inl _ => false
def mark : (z : Point B X) → z.Ans → Option (Bool × Dig)
  | .inr (.session _), d => some (true, d) | .inr (.list _), d => some (false, d) | .inl _, _ => none
abbrev Log (B : Book G) (X : Full.Dealing G) := Seen (Point.Ans (B := B) (X := X))
/-- The log holds the calls behind each opened session and each record, and a flag for two sessions with one name shows a
collision in it. -/
def Backed (u : Kept B) (log : Log B X) : Prop :=
  (∀ κ x, u.2.opened κ = some x → ∃ d : Dig, ⟨.inr (.list (.inl x.1)), d⟩ ∈ log ∧ ⟨.inr (.session (d, x.2)), B.index.symm κ⟩ ∈ log) ∧
  (∀ e ∈ u.2.signed, ⟨.inr (.list e.x), e.lid⟩ ∈ log) ∧ (u.2.clash → ¬ Hop.Apart mark log)

theorem odds_eq (𝒜 : Adversary B X) : odds 𝒜 Ending.Clash = (game B X).chance 𝒜 := by
  have e : Hop.play first steps last 𝒜 = (fun p : Prop => decide p) <$> (Ending.Clash <$> run 𝒜) := by
    simp only [Hop.play, first, run, last, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
    rw [show steps = fun x (u : Kept B) => (fun r => (r.1, u.1, r.2)) <$> step (X := X) u.1 x u.2 from rfl, Reshare.serve_const step,
      bind_map_left, Common.via_serve]
    rfl
  rw [odds, game, chance_on, e, lazy_map]
  congr 1
  rw [lazy_map, lazy_map, PMF.map_comp]
  exact Full.map_decide _ _

/-! ## The log -/
theorem apart_mono {l l' : Log B X} (h : l ⊆ l') (a : Hop.Apart mark l') : Hop.Apart mark l := fun x hx y hy e => a x (h hx) y (h hy) e
theorem grows (p : Code B X α) (log : Log B X) : Leaves (fun r => log ⊆ r.2) (p.serve (logger watch) log) :=
  leaves_serve_inv (I := (log ⊆ ·)) (fun z l h y => by
    show log ⊆ ite ..; split; exacts [List.Subset.trans h (List.subset_cons_self ..), h]) p (List.Subset.refl _)
theorem quiet {p : Code B X α} (h : p.Calls watch 0) (log : Log B X) : Leaves (fun r => r.2 = log) (p.serve (logger watch) log) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    intro y
    have w : watch z = false := by have := h.1; cases e : watch z <;> simp_all
    have := ih y (by simpa [w] using h.2 y)
    show Leaves _ ((k y).serve _ (if watch z = true then _ else log))
    simpa only [w, Bool.false_eq_true, if_false] using this
theorem lots_quiet (p : Full.Code (bare G) (bareDealing X) α) (sk : Fin B.n → G.Γ.SK) :
    ((lots p : Upper B X α).via (below sk)).Calls watch 0 := by
  rw [lots, Common.via_via]
  exact (Prog.Calls.via (o := fun _ => false) (o' := watch) (k := 0) (fun z => by rw [via_call]; exact Prog.Calls.call_zero rfl _)
    (Prog.Calls.none p 0)).mono (by simp)
theorem onH_quiet (p : P α) : (onH p : Code B X α).Calls watch 0 :=
  (Prog.Calls.via (o := fun _ => false) (o' := watch) (k := 0) (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none p 0)).mono (by simp)
theorem sign_quiet (sk : Fin B.n → G.Γ.SK) (j : Fin B.n) (m : Bytes) :
    ((call (Sum.inr (j, m)) : Upper B X (Option G.Γ.Sig)).via (below sk)).Calls watch 0 := by
  rw [via_call]; exact onH_quiet _
theorem serve_named (x : Name B) (k : Dig → Code B X β) (log : Log B X) :
    (((call (Sum.inr x) : Code B X Dig) >>= k).serve (logger watch) log) = .ask (Sum.inr x) fun d => (k d).serve (logger watch)
      (⟨.inr x, d⟩ :: log) := rfl

/-! ## Each step keeps the invariant -/
theorem begin_opened (u : Front B) (κ : Fin G.U) (x : Start B) (k : Fin G.U) (y : Start B) (h : (u.begin κ x).opened k = some y) :
    u.opened k = some y ∨ (k = κ ∧ y = x) := by
  unfold Front.begin at h; split at h
  · by_cases e : k = κ
    · subst e; simp at h; exact .inr ⟨rfl, h.symm⟩
    · exact .inl (by simpa [e] using h)
  · exact .inl h
theorem begin_signed (u : Front B) (κ : Fin G.U) (x : Start B) : (u.begin κ x).signed = u.signed := by
  unfold Front.begin; split <;> rfl
theorem backed_mono {u : Kept B} {l l' : Log B X} (h : Backed u l) (sub : l ⊆ l') : Backed u l' :=
  ⟨fun κ y hy => (h.1 κ y hy).imp fun _ z => ⟨sub z.1, sub z.2⟩, fun e he => sub (h.2.1 e he), fun c a => h.2.2 c (apart_mono sub a)⟩
/-- A step that keeps the opened sessions, the records and the flag keeps the invariant. -/
theorem keep {a : (Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)} {s : State B} {log : Log B X} (h : Backed (a, s) log)
    {p : Code B X (β × State B)} (v : Leaves (fun r => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) p) :
    Leaves (fun r => Backed (a, r.1.2) r.2) (p.serve (logger watch) log) := by
  refine RangeKeys.leaves_mono (leaves_and (grows p log) (leaves_serve v _ _)) fun r ⟨sub, o, g, c⟩ => ?_
  refine backed_mono ⟨fun κ y hy => h.1 κ y ?_, fun e he => h.2.1 e ?_, fun hc => h.2.2 ?_⟩ sub
  · exact o ▸ hy
  · exact g ▸ he
  · exact c ▸ hc
/-- A call at a watched point, then code that calls no watched point. -/
theorem watched_then {log} (z : Point B X) (hz : watch z) {k : z.Ans → Code B X β} (hk : ∀ y, (k y).Calls watch 0) {P : β → Log B X → Prop}
    (hP : ∀ y, Leaves (fun b => P b (⟨z, y⟩ :: log)) (k y)) : Leaves (fun r => P r.1 r.2) ((call z >>= k).serve (logger watch) log) := by
  intro y
  show Leaves _ ((k y).serve _ (if watch z = true then _ else log))
  rw [if_pos hz]
  exact RangeKeys.leaves_mono (leaves_and (quiet (hk y) _) (leaves_serve (hP y) _ _)) fun r ⟨e, p⟩ => e ▸ p
theorem onH_calls (p : P α) : (onH p : Code B X α).Calls watch 0 := onH_quiet p
variable (a : (Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) (s : State B) (log : Log B X)
theorem signs_backed (h : Backed (a, s) log) (j : Fin B.n) (y : Members B ⊕ Bytes) (pk : PK) (terms : Bytes)
    (o : Option (Fin G.U × Party G)) :
    Leaves (fun r => Backed (a, r.1.2) r.2) ((((fun z => (z.1, { s with toFront := z.2 })) <$>
      signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront j y pk terms o).via
        (below fun j => (a.2 j).2) : Code B X (Option G.Γ.Sig × State B)).serve (logger watch) log) := by
  show Leaves _ ((((call (Sum.inr (Name.list y)) : Code B X Dig) >>= fun d =>
    (fun σ => (σ, ({ s with toFront := { s.toFront with signed := ⟨j, y, d, pk, terms, o⟩ :: s.signed } } : State B))) <$>
      (onH (G.Γ.sign (a.2 j).2 (B.str d pk terms)) : Code B X _))).serve (logger watch) log)
  refine watched_then (P := fun (b : Option G.Γ.Sig × State B) l => Backed (a, b.2) l) (Sum.inr (Name.list y)) rfl (fun d => Prog.Calls.map (onH_calls _))
    fun d => RangeKeys.leaves_map _ fun σ => ?_
  refine ⟨(backed_mono h (List.subset_cons_self _ _)).1, fun e he => ?_, fun c => h.2.2 c ∘ apart_mono (List.subset_cons_self _ _)⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (h.2.1 e he)
theorem step_backed (x : Move B X) (h : Backed (a, s) log) :
    Leaves (fun r => Backed (a, r.1.2) r.2) ((step a x s).serve (logger watch) log) := by
  have same {β β' : Type} (p : Code B X β) (f : β → β') : Leaves (fun r => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash)
      ((fun y => (f y, s)) <$> p) := RangeKeys.leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
  cases x with
  | hash y => exact keep h (same _ _)
  | commit e op => exact keep h (same _ _)
  | draw e σ => exact keep h (same _ _)
  | name y => exact keep h (same _ _)
  | sign j m =>
    simp only [step, host, via_ite, Common.via_map, Common.via_pure]
    split
    · exact keep h (same _ _)
    · exact keep h (⟨rfl, rfl, rfl⟩ : (fun r : Option _ × State B => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) (none, s))
  | turn κ S t =>
    simp only [step, host, via_ite, Common.via_map, Common.via_pure]
    split
    · exact keep h (RangeKeys.leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩)
    · exact keep h (⟨rfl, rfl, rfl⟩ : (fun r : Option _ × State B => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) (none, s))
  | other j y pk terms =>
    simp only [step, host, via_ite, Common.via_pure]
    split
    · exact signs_backed a s log h j y pk terms none
    · exact keep h (⟨rfl, rfl, rfl⟩ : (fun r : Option _ × State B => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) (none, s))
  | vouch κ i pk =>
    simp only [step, host]
    split
    · rename_i x j _
      simp only [via_ite, Common.via_pure]
      split
      · exact signs_backed a s log h j (.inl x.1) pk x.2.1 (some (κ, i))
      · exact keep h (⟨rfl, rfl, rfl⟩ : (fun r : Option _ × State B => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) (none, s))
    · exact keep h (⟨rfl, rfl, rfl⟩ : (fun r : Option _ × State B => r.2.opened = s.opened ∧ r.2.signed = s.signed ∧ r.2.clash = s.clash) (none, s))
  | «open» y =>
    intro d e
    have sub : log ⊆ ⟨.inr (.session (d, y.2)), e⟩ :: ⟨.inr (.list (.inl y.1)), d⟩ :: log :=
      List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)
    have m1 : (⟨.inr (.list (.inl y.1)), d⟩ : (z : Point B X) × z.Ans) ∈
        ⟨.inr (.session (d, y.2)), e⟩ :: ⟨.inr (.list (.inl y.1)), d⟩ :: log := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    show Backed (a, { s with toFront := s.begin (B.index e) y, clash := s.clash ∨ ∃ x' ∈ s.opened (B.index e), x' ≠ y })
      (⟨.inr (.session (d, y.2)), e⟩ :: ⟨.inr (.list (.inl y.1)), d⟩ :: log)
    refine ⟨fun κ x hx => ?_, fun r hr => sub (h.2.1 r (by simpa [begin_signed] using hr)), fun c => ?_⟩
    · rcases begin_opened _ _ _ _ _ hx with hx | ⟨rfl, rfl⟩
      · exact (backed_mono h sub).1 κ x hx
      · rw [Equiv.symm_apply_apply]; exact ⟨d, m1, List.mem_cons_self ..⟩
    · rcases c with c | ⟨x', hx', ne⟩
      · exact h.2.2 c ∘ apart_mono sub
      · intro ap
        obtain ⟨d', n1, n2⟩ := h.1 _ x' hx'
        rw [Equiv.symm_apply_apply] at n2
        have e1 := Name.session.inj (Sum.inr.inj (ap _ (sub n2) _ (List.mem_cons_self ..) rfl))
        obtain rfl : d' = d := congrArg Prod.fst e1
        have e2 := Name.list.inj (Sum.inr.inj (ap _ (sub n1) _ m1 rfl))
        exact ne (Prod.ext (Sum.inl.inj e2) (Prod.mk.inj e1).2)

/-! ## The parts of the tool -/
theorem first_backed : Leaves (fun r => Backed r.1.2 r.2) ((first : Code B X _).serve (logger watch) []) := by
  refine RangeKeys.leaves_mono (leaves_serve (P := fun y => y.2.2 = State.empty) ?_ _ _) fun r hr => ?_
  · exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
  · refine ⟨fun κ x e => ?_, fun e he => ?_, fun c => ?_⟩ <;> simp [hr, State.empty] at *
theorem ora_backed (x : Move B X) (u : Kept B) (L : Log B X) (o : Move.isHash x) (h : Backed u L) :
    Leaves (fun r => Backed r.2 L) (steps x u) := by
  have : Leaves (fun r => r.2 = u) (steps x u) := by
    cases x with
    | hash | commit | draw | name =>
      simp only [steps, step, host, Common.via_map, Functor.map_map]; exact RangeKeys.leaves_map _ fun _ => rfl
    | _ => cases o
  exact RangeKeys.leaves_mono this fun r e => e ▸ h
theorem steps_backed (x : Move B X) (u : Kept B) (L : Log B X) (_ : ¬ Move.isHash x = true) (h : Backed u L) :
    Leaves (fun r => Backed r.1.2 r.2) ((steps x u).serve (logger watch) L) := by
  rw [steps, serve_map]
  exact RangeKeys.leaves_bind (step_backed u.1 u.2 L x h) fun r hr => hr
theorem last_backed (f : Forgery B) (u : Kept B) (L : Log B X) (h : Backed u L) :
    Leaves (fun r => r.1 = true → ¬ Hop.Apart mark r.2) ((last f u).serve (logger watch) L) := by
  refine watched_then (P := fun (b : Bool) l => b = true → ¬ Hop.Apart mark l) (Sum.inr (Name.list (.inl f.L))) rfl
    (fun d => Prog.Calls.bind (onH_calls _) fun _ => Prog.Calls.pure _ 0) fun d => leaves_any _ fun ok b => ?_
  have c := @of_decide_eq_true _ (propDecidable _) b
  rcases c with c | ⟨e, he, e1, e2⟩
  · exact h.2.2 c ∘ apart_mono (List.subset_cons_self _ _)
  · intro ap
    have := ap _ (List.mem_cons_of_mem _ (h.2.1 e he)) _ (List.mem_cons_self ..) (by simp [mark, e1])
    exact e2 (Name.list.inj (Sum.inr.inj this))
theorem profile : (game B X).Profile Move.isHash (fun _ => false) fun _ => 1 := by
  intro x s h
  cases x with
  | hash y => exact ⟨lower (call (Sum.inl (Full.Point.h y))), rfl, fun _ => weigh_side _ le_rfl⟩
  | commit e op => exact ⟨lower (call (Sum.inl (Full.Point.g e op))), rfl, fun _ => weigh_side _ le_rfl⟩
  | draw e σ => exact ⟨lower (call (Sum.inl (Full.Point.draw e σ))), rfl, fun _ => weigh_side _ le_rfl⟩
  | name y => exact ⟨lower (call (Sum.inr y)), rfl, fun _ => weigh_side _ le_rfl⟩
  | _ => cases h
theorem dig_le (y' : Dig) : mean (unif Dig) (fun d => ind (d ∈ ({y'} : Set Dig))) ≤ 1 / 2 ^ 512 := by
  have := mean_ind_mem_le (unif Dig) (ε := 1 / 2 ^ 512) (fun d => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul,
      Nat.cast_pow, Nat.cast_ofNat, one_div]) {y'} 1 (by simp)
  simpa using this
theorem spread : Spread (game B X) watch mark (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, Guard.ofReal_half]
  rcases z with z | n
  · cases w
  rcases z' with z' | n'
  · refine (mean_le _ fun y _ => (ind_neg ?_).le).trans zero_le
    cases n <;> simp [mark]
  · refine le_trans (mean_mono _ fun y _ => ind_mono fun h => ?_) (dig_le (y' : Dig))
    show y ∈ ({(y' : Dig)} : Set Dig)
    cases n <;> cases n' <;> simp only [mark, Option.some.injEq] at h <;>
      exact Set.mem_singleton_iff.2 (congrArg Prod.snd h)
theorem calls_step (x : Move B X) (u : Kept B) (o : ¬ Move.isHash x) : (steps x u).Calls watch 2 := by
  refine Prog.Calls.map ?_
  cases x with
  | hash | commit | draw | name => simp [Move.isHash] at o
  | sign j m =>
    simp only [step, host, via_ite, Common.via_map, Common.via_pure]
    exact .ite (.map ((sign_quiet _ j m).mono (Nat.zero_le _))) (.pure _ _)
  | turn κ S t =>
    simp only [step, host, via_ite, Common.via_map, Common.via_pure]
    exact .ite (.map ((lots_quiet _ _).mono (Nat.zero_le _))) (.pure _ _)
  | other j y pk terms =>
    simp only [step, host, via_ite, Common.via_pure]
    refine .ite ?_ (.pure _ _)
    refine (Prog.Calls.bind (a := 1) (b := 0) (Prog.Calls.call_one _) fun d => ?_).mono one_le_two
    exact Prog.Calls.map (onH_calls _)
  | vouch κ i pk =>
    simp only [step, host]
    split
    · simp only [via_ite, Common.via_pure]
      refine .ite ?_ (.pure _ _)
      refine (Prog.Calls.bind (a := 1) (b := 0) (Prog.Calls.call_one _) fun d => ?_).mono one_le_two
      exact Prog.Calls.map (onH_calls _)
    · exact .pure _ _
  | «open» y =>
    exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem owns_at (𝒜 : Adversary B X) {n : ℕ} (hA : Sends Move.isHash 𝒜 n) : (game B X).Own Move.isHash (onSide watch) 𝒜 (2 * (n + 2)) := by
  have fin {β : Type} {p : Code B X β} (h : p.Calls watch 2) : Law.Spends (onSide watch) (lower p) 2 fun _ _ => True := by
    refine spends_of (Prog.Calls.law ?_) (Hop.leaves_true _)
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Two Nothing Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  refine (owns _ _ _ _ _ _ _ _ (game B X) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun _ => fin ?_, fun x s o _ => fin (calls_step x s (by simpa using o)),
    fun f s _ => ?_⟩
  · exact .sample_bind fun _ => .bind_le (.each (a := 0) fun _ => onH_calls _) (fun _ => .pure _ 0) (by simp)
  · refine Prog.Calls.law ?_
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Two Nothing Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) (Prog.Calls.bind (a := 1) (b := 0) (Prog.Calls.call_one _) fun d =>
        Prog.Calls.bind (a := 0) (b := 0) (onH_calls _) fun _ => Prog.Calls.pure _ 0)).mono (by simp)
theorem proof : Collides := by
  intro G B X 𝒜 n v hA hv
  rw [odds_eq]
  have := collide_le Point.law first steps 𝒜 watch Move.isHash last mark Backed first_backed ora_backed steps_backed last_backed
    v.toGains 1 (2 * (n + 2)) (1 / 2 ^ 512) (by positivity) profile hv.1 spread (owns_at 𝒜 hA)
  simpa [game] using this
end Clash
theorem collides : Collides := Hashed.Clash.proof
end RangeKeys.Hashed
