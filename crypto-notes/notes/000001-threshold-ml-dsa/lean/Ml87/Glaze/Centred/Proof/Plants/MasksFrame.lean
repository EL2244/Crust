import Ml87.Glaze.Centred.Proof.Plants.MasksReads
-- A copy of `Glaze.Centred.Proof.Plants.MasksFrame` at the constants of ML-DSA-87.
/-! # The calls that read no secret of a run and no part at a corrupt place -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β σ : Type} {C : Finset (Party Γ.ρ)}
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr j : ℕ} {z : Stock Γ π R₀} {X : Fin R → Full Γ}

abbrev Parts (Γ : Setting) := Dig → Option (Party Γ.ρ → Residue × Common.Vec 8 Fq)
/-- The state with other secrets and parts. -/
def put (S : Party Γ.ρ × Dig → Secrets Γ.ρ) (P : Parts Γ) (m : Mach π D R) : Mach π D R := { m with secrets := S, parts := P }
def lift (S : Party Γ.ρ × Dig → Secrets Γ.ρ) (P : Parts Γ) (r : α × Mach π D R) : α × Mach π D R := (r.1, put S P r.2)
variable (C) in
/-- The parts agree at honest places. -/
def Match (P P' : Parts Γ) : Prop := ∀ sid, (P sid).map (fun p l => if l ∈ C then 0 else p l) = (P' sid).map fun p l => if l ∈ C then 0 else p l
theorem Match.at {P P' : Parts Γ} (h : Match C P P') (sid) {l} (hl : l ∉ C) : (P sid).elim 0 (· l) = (P' sid).elim 0 (· l) := by
  have := h sid
  rcases e : P sid with _ | p <;> rcases e' : P' sid with _ | p' <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq] at this
  · rfl
  · simpa [hl] using congrFun this l
variable {S : Party Γ.ρ × Dig → Secrets Γ.ρ} {P : Parts Γ} {m : Mach π D R}
theorem ops_put (h : Match C P m.parts) (sid) : (put S P m).ops C sid = m.ops C sid := funext fun l => by
  unfold Mach.ops; split
  · rfl
  · next c =>
    have e (o : Option (Party Γ.ρ → Residue × Common.Vec 8 Fq)) : (o.elim 0 fun p => ((p l).1, (p l).2, 0) : Opened₅) = ((o.elim 0 (· l)).1, (o.elim 0 (· l)).2, 0) := by
      cases o <;> rfl
    show (P sid).elim _ _ = _
    rw [e, e, h.at sid c]
theorem allows_put (h : Match C P m.parts) (y) : (put S P m).Allows C n Qr y ↔ m.Allows C n Qr y := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> try rfl
  cases x <;> try rfl
  simp only [Mach.Allows, Mach.Fits, ops_put h]; rfl
theorem after_put (y a) : (put S P m).after C y a = put S P (m.after C y a) := by
  have note (y) : (put S P m).note y = put S P (m.note y) := by cases y <;> rfl
  rcases y with _ | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> try rfl
  · exact note y
  · cases x <;> rfl
  · cases x <;> first | rfl | exact note _ | (simp only [Mach.after]; split <;> rfl)
theorem map_stop (f : α → β) (v) : f <$> (stop v : Code π D R α) = stop v := by
  simp only [stop, Functor.map_map]; exact congrArg (· <$> _) (funext fun e => e.elim)
theorem serve_put {Q : Type} {A : Q → Type} {h h' : (x : Q) → Mach π D R → Code π D R (A x × Mach π D R)} (e : ∀ x m, h' x (put S P m) = lift S P <$> h x m)
    (p : Prog Q A α) (m) : p.serve h' (put S P m) = lift S P <$> p.serve h m := (serve_abs (put S P) (fun x m => (e x m).symm) p m).symm
theorem map_put {p p' : Code π D R (α × Mach π D R)} {f f' : α × Mach π D R → β × Mach π D R} (e : p' = lift S P <$> p) (c : ∀ a, f' (lift S P a) = lift S P (f a)) :
    f' <$> p' = lift S P <$> f <$> p := by simp only [e, Functor.map_map, c]
theorem asking_put (hj : j = 3 ∨ j = 4) (c x) : asking C j c x (put S P m) = lift S P <$> asking C 4 c x m := by
  rcases hj with rfl | rfl <;> cases x <;> simp only [asking, Nat.reduceLeDiff, if_false, Option.elim, Functor.map_map] <;> rfl
theorem agreeing_put (hj : j = 3 ∨ j = 4) (i r out l) : agreeing C U j X i r out l (put S P m) = lift S P <$> agreeing C U 4 X i r out l m := by
  rcases hj with rfl | rfl <;> simp only [agreeing, Nat.reduceLeDiff, if_false] <;> split <;> simp only [Functor.map_map] <;> rfl
theorem numbering_put (hj : j = 3 ∨ j = 4) (sid cms) : numbering C U j X sid cms (put S P m) = put S P <$> numbering C U 4 X sid cms m := by
  unfold numbering
  show (if h : m.Full C sid cms ∧ m.number sid = none ∧ m.count < R then _ else _) = _
  rcases hj with rfl | rfl <;> split <;> simp only [Nat.reduceLeDiff, if_true, le_refl, map_bind, map_pure, Functor.map_map] <;> rfl
/-- The call is not an opening, and at level 3 no commitment. -/
def Quiet (j : ℕ) : Inner π Γ → Prop | .act _ _ (.open _) => False | .act _ _ (.commit _) => j = 4 | _ => j = 3 ∨ j = 4
theorem answer_put {y} (h : Quiet j y) : answer test C U j z X y (put S P m) = lift S P <$> answer test C U 4 z X y m := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  case ask => exact asking_put h c x
  case act =>
    cases x
    case «open» => exact h.elim
    case describe => exact asking_put h (some i) .describe
    case agree => exact agreeing_put h ..
    case check => simp only [answer, acting, serve_put (fun l _ => agreeing_put h i _ false l), Functor.map_map]; rfl
    case coin r =>
      have (c : Dig) := numbering_put (C := C) (U := U) (X := X) (S := S) (P := P) (m := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }) h r.sid r.cms
      rcases h with rfl | rfl <;> simp only [answer, acting, Nat.reduceLeDiff, if_true, map_bind, Functor.map_map, pure_bind, bind_assoc] <;>
        exact bind_congr fun c => bind_congr fun _ => bind_congr fun _ => (congrArg _ (this c)).trans (Functor.map_map ..)
    case session kid y =>
      have five : j ≤ 5 := by rcases h with rfl | rfl <;> norm_num
      simp only [answer, acting, five, Nat.reduceLeDiff, if_true]
      show (m.stored i kid).elim _ _ = _
      cases m.stored i kid with
      | none => rfl
      | some s =>
        simp only [Option.elim]
        refine map_put (serve_put (fun x _ => ?_) _ m) fun _ => rfl
        cases x
        · simp only [Functor.map_map]; rfl
        · exact asking_put h ..
    case draw r coins =>
      rcases h with rfl | rfl <;> simp only [answer, acting, Nat.reduceLeDiff, if_true, if_false, le_refl, map_bind] <;>
        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_ <;> show (m.number r.sid).elim _ _ = _ <;> cases m.number r.sid <;> rfl
    case commit => cases h; simp only [answer, acting, le_refl, if_true, Functor.map_map]; rfl
    all_goals rcases h with rfl | rfl <;>
      simp only [answer, acting, keyOf, Nat.reduceLeDiff, if_true, if_false, le_refl, map_bind, map_pure, Functor.map_map, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, false_and] <;> rfl
  all_goals rcases h with rfl | rfl <;> simp only [answer, Nat.reduceLeDiff, if_true, map_pure, Functor.map_map] <;> rfl
theorem machine_put {y} (h : Quiet j y) (a : Match C P m.parts) : machine test C U n Qr j z X y (put S P m) = lift S P <$> machine test C U n Qr 4 z X y m := by
  have : 1 ≤ j := by rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> (try cases x) <;> simp only [Quiet] at h <;> omega
  simp only [machine, this, allows_put a, true_and, Nat.one_le_ofNat]
  split
  · exact (map_stop ..).symm
  · simp only [answer_put h, Functor.map_map, lift, after_put]

/-! ## What these calls keep -/
theorem ends_leaves {Q τ : Type} {A : Q → Type} {h : Host A τ} {p : Prog Q A α} {L : α → Prop} (l : Leaves L p) {t r} (hr : .inr r ∈ (ends h p t).support) : L r.1 := by
  induction p generalizing t with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact l
  | draw _ f ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) hb
  | ask x f ih =>
    obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb
    · exact ih y.1 (l _) hb
variable (X) in
structure Eff (m m' : Mach π D R) : Prop where
  (parts : m'.parts = m.parts) (echo : m'.echo = m.echo) (owner : ∀ y c, m.owner y = some c → m'.owner y = some c)
  (number : ∀ y k, m.number y = some k → m'.number y = some k) (seed : ∀ y s, m.seed y = some s → m'.seed y = some s)
  (new : ∀ y s, m'.seed y = some s → m.seed y = some s ∨ ∃ k, m.number y = some k ∧ s.2 = (X k).1.1)
variable {u : Link Γ R₀ → Shared32}
theorem eff {y} (q : Quiet 4 y) {s : State π D R R₀} {r} (hr : .inr r ∈ (joint test C U n Qr 4 5 z u X y s).support) :
    Eff X s.1 r.2.1 ∧ (Quiet 3 y → ∀ x, r.2.1.made x ≠ none → s.1.made x ≠ none) := by
  obtain ⟨al, a, ha, rfl⟩ := mem_joint (by norm_num) hr
  obtain ⟨m, s⟩ := s
  have base : a.1.2.parts = m.parts ∧ a.1.2.echo = m.echo ∧ a.1.2.made = m.made ∧ a.1.2.owner = m.owner ∧ a.1.2.seed = m.seed ∧
      ∀ y k, m.number y = some k → a.1.2.number y = some k := by
    have same {m'} (e : Plants.Alike m m') : m'.parts = m.parts ∧ m'.echo = m.echo ∧ m'.made = m.made ∧ m'.owner = m.owner ∧ m'.seed = m.seed ∧
      ∀ y k, m.number y = some k → m'.number y = some k := by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩
    by_cases mv : y.moves
    · refine same (ends_leaves (L := fun r => Plants.Alike m r.2) ?_ ha)
      rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> (try cases x) <;> first | exact lv_map (lv_all _ fun _ => rfl) | exact lv_seq _ fun _ => lv_map (lv_all _ fun _ => rfl) | cases mv
    have e := ((keeps_answer y mv).ends ha).1
    rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> (try cases x) <;> try exact same e
    · obtain ⟨c, ⟨e, -⟩ | ⟨-, f, _, _, e⟩⟩ := e <;> rw [e] <;> refine ⟨rfl, rfl, rfl, rfl, rfl, fun y k h => ?_⟩
      · exact h
      · exact (update_of_ne (by rintro rfl; cases f.symm.trans h) ..).trans h
    · exact q.elim
  obtain ⟨⟨a, m'⟩, t⟩ := a
  dsimp only at base
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := base
  have plain {m''} (p : m''.parts = m'.parts ∧ m''.echo = m'.echo ∧ m''.made = m'.made ∧ m''.owner = m'.owner ∧ m''.seed = m'.seed ∧ m''.number = m'.number) (A : Prop) :
      Eff X m m'' ∧ (A → ∀ x, m''.made x ≠ none → m.made x ≠ none) := by
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := p
    exact ⟨⟨p₁.trans e₁, p₂.trans e₂, by simp [p₄, e₄], p₆ ▸ e₆, by simp [p₅, e₅], fun _ _ h => .inl (by rwa [p₅, e₅] at h)⟩, fun _ x => by simp [p₃, e₃]⟩
  have note (y) := plain (m'' := m'.note y) (by cases y <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  rcases y with _ | y | ⟨_, x⟩ | ⟨i, run, x⟩ | _ | _ <;> (try cases x) <;> try first | (refine plain ?_ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) | exact note _ _
  case greet cm sid =>
    refine ⟨⟨e₁, e₂, fun y c h => ?_, e₆, by simp [Mach.after, e₅], fun _ _ h => .inl (e₅ ▸ h)⟩, fun _ x => by simp [Mach.after, e₃]⟩
    exact (update_of_ne (by rintro rfl; cases al.2.2.1.symm.trans h) ..).trans (e₄ ▸ h)
  case meet => exact plain (by simp only [Mach.after]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) _
  case draw r coins =>
    have new : ∃ k, m.number r.sid = some k ∧ r.a = (X k).1.1 := by
      refine ends_leaves (L := fun _ => _) ?_ ha
      simp only [answer, acting, Nat.reduceLeDiff, if_true, if_false, le_refl, true_and]
      refine lv_seq _ fun _ => lv_seq _ fun _ => ?_
      unfold stopIf; split
      · exact lv_bind (P := fun _ => False) (fun e => e.elim) fun _ => False.elim
      · next c => exact lv_all _ fun _ => by simpa [shows, early] using (not_or.1 c).2
    refine ⟨⟨e₁, e₂, by simp [Mach.after, e₄], e₆, fun y s h => ?_, fun y s h => ?_⟩, fun _ x => by simp [Mach.after, e₃]⟩ <;> by_cases c : y = r.sid
    · subst c; exact (update_self ..).trans (congrArg some (al.2.2.2.2.2.2.2 s h).symm)
    · exact (update_of_ne c ..).trans (e₅ ▸ h)
    · subst c; cases (update_self ..).symm.trans h; exact .inr new
    · exact .inl (e₅ ▸ (update_of_ne c ..).symm.trans h)
  case commit => exact ⟨⟨e₁, e₂, by simp [Mach.after, e₄], e₆, by simp [Mach.after, e₅], fun _ _ h => .inl (e₅ ▸ h)⟩, fun c => by cases c⟩
/-- These calls read no cell of a mask. -/
theorem fetch_free {i cm} {y : Use Γ.ρ} (h : Plain (π := π) (E := Ext D R) (.safe (.use i cm y)) ∨ ¬ Disjoint y.group C) : Free Plain (fetch C i cm y : Code π D R _) :=
  .ite (fun c => .call (h.resolve_right (not_not.2 c))) fun _ => .bind (.call trivial) fun _ => by cases y <;> exact .call trivial
theorem stop_free (v) : Free Plain (stop v : Code π D R α) := .map _ (.call trivial)
theorem machine_free {y} (q : Quiet 4 y) : Free Plain (machine test C U n Qr 4 z X y m) := by
  have asks (c x m) : Free Plain (asking (D := D) (R := R) (π := π) C 4 c x m) := by
    cases x <;> simp only [asking, Nat.reduceLeDiff, if_false, Option.elim, register] <;> first | exact trivial | exact .map _ (.map _ (.sample _))
  have agrees (i r o l m) : Free Plain (agreeing (D := D) (π := π) C U 4 X i r o l m) := by
    simp only [agreeing, Nat.reduceLeDiff, if_false]
    refine .ite (fun _ => .map _ (fetch_free (y := .agree ..) (.inl trivial))) fun _ => .map _ ?_
    unfold cell; exact .elim (.map _ (.sample _)) fun _ => .pure _
  have stops (A v) : Free Plain (stopIf A v : Code π D R _) := .ite (fun _ => stop_free _) fun _ => trivial
  refine .ite (fun _ => stop_free _) fun _ => .map _ ?_
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  case ask => exact asks ..
  case close =>
    refine .map _ (.ite (fun _ => ?_) fun c => absurd (by norm_num) c)
    have := via_accepts' (fun b => (offer (.inl (.inl (.inl b))) : Code π D R _)) call
    simp only [via_call] at this
    rw [← this]; exact .via (fun _ => .call trivial) _
  case act =>
    cases x
    case «open» => exact q.elim
    case describe => exact asks (some i) .describe m
    case agree => exact agrees ..
    case check => exact .map _ (.serve (fun _ _ => agrees ..) _ _)
    case session =>
      simp only [answer, acting, Nat.reduceLeDiff, if_true]
      refine .elim trivial fun _ => .map _ (.serve (fun x _ => ?_) _ _)
      cases x <;> [exact .map _ (.call trivial); exact asks ..]
    all_goals
      simp only [answer, acting, numbering, across, Nat.reduceLeDiff, if_true, if_false, le_refl]
      repeat' first | exact trivial | exact stops .. | exact .call trivial | exact .sample _ | exact .closed _ | exact fetch_free (.inl trivial) | split | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_
  all_goals first | exact trivial | exact .map _ (.call trivial)

end Glaze.Game.Generated.Plants.Masking
