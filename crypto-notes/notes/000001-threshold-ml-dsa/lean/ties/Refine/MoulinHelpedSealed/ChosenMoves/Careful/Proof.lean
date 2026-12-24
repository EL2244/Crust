import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Bounds
/-! # The layer that drops other starts -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Careful
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Rest upper part)
open scoped ENNReal
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem} {X : Tables}

theorem after_some {β γ : Type} {r : Aeneas.Std.Result β} {f : β → Option γ} {y} (h : MoulinHelpedSealed.after r f = some y) : ∃ x, f x = some y := by
  unfold MoulinHelpedSealed.after at h; split at h
  · exact ⟨_, h⟩
  · cases h
theorem elim_some {β γ : Type} {o : Option β} {a : Option γ} {f : β → Option γ} {y} (h : o.elim a f = some y) : a = some y ∨ ∃ j, f j = some y := by
  cases o; exacts [.inl h, .inr ⟨_, h⟩]
/-- The name and the public part on which a bid starts a new party. -/
def joining : Command (types G Unit) ⊕ Bid → Option (Bytes × KeyInfo) | .inr (.open _ task _ _ (some key) ..) => some (part task 5, key) | _ => none
theorem checked_joins {s} {x x' : Command (types G Unit) ⊕ Bid} (h : checked s x = some x') : (∀ z ∈ joining x', z ∈ s) ∧ (∀ i run, Call.makes (.step i run x') = Call.makes (.step i run x)) ∧
    (x'.map id fun _ => (.copy 0 0 : Order G)) = x.map id fun _ => .copy 0 0 := by
  rcases x with c | ⟨p, task, period, u, _ | key, old, new⟩ | _ | _ | _
  case inr.open.some =>
    rw [checked] at h; split_ifs at h with c
    · cases h; exact ⟨fun z m => by cases m; exact c, fun _ _ => rfl, rfl⟩
    · obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 h
      have a : Matches (part task 5) key z := by simpa using List.find?_some e
      exact ⟨fun y m => by cases m; rw [← a.1]; exact List.mem_of_find?_eq_some e, fun _ _ => rfl, rfl⟩
  all_goals cases h; exact ⟨nofun, fun _ _ => rfl, rfl⟩
/-- Only the first call of a new party notes a trusted part. -/
theorem trusts_of {pk i seed hedge d x y} (h : step X pk i seed hedge d x = some y) : ∀ z ∈ y.1.trusts, z ∈ joining (G := G) x := by
  intro z m
  rcases x with c | ⟨p, task, period, u, joins, old, new⟩ | ⟨p, p'⟩ | ⟨p, f⟩ | ⟨p, k, report, f⟩
  · cases c <;> cases h <;> cases m
  · cases joins <;> simp only [step, opens, reading, sharing] at h <;>
    repeat' first | (replace h := after_some h; obtain ⟨_, h⟩ := h) | (replace h := elim_some h; obtain h | ⟨_, h⟩ := h) | split at h | (cases h <;> first | exact m | cases m)
  · cases h; cases m
  · simp only [step] at h
    obtain h | ⟨s, h⟩ := elim_some h
    · cases h; cases m
    simp only [feeds] at h
    repeat' first | (replace h := after_some h; obtain ⟨_, h⟩ := h) | (replace h := Option.map_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := h) | split at h | (cases h; cases m)
  · simp only [step] at h
    obtain h | ⟨s, h⟩ := elim_some h
    · cases h; cases m
    simp only [files] at h
    repeat' first | (replace h := after_some h; obtain ⟨_, h⟩ := h) | split at h | (cases h; cases m)
/-- The layer without its empty side. -/
def kept : (x : Call G) → List (Bytes × KeyInfo) → Prog (Call G) Call.Reply (x.Reply × List (Bytes × KeyInfo))
  | .step i run x, s => (checked s x).elim (pure (none, s)) fun x => .ask (.step i run x) fun y => .ret (y, (y.bind fun y => y.stored.map (y.name, ·)).toList ++ s)
  | x, s => .ask x fun y => .ret (y, s)
theorem guard_eq (A : Adversary G α) (y) : (guard G α).run A y = Prod.fst <$> (A y).serve kept [] := by
  have (p : Prog (Call G) Call.Reply α) (s : List (Bytes × KeyInfo)) (U) :
      Prod.fst <$> (p.serve (guard G α).host s >>= fun r => (guard G α).last r.1 r.2).serve (keeps (guard G α).ν) U = Prod.fst <$> p.serve kept s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      cases x with
      | step i run x =>
        rcases c : checked s x with _ | x' <;> simp only [Prog.serve, guard, kept, c, Option.elim]
        exacts [ih _ _, congrArg (Prog.ask _) (funext fun y => ih _ _)]
      | _ => exact congrArg (Prog.ask _) (funext fun y => ih _ _)
  exact this _ _ _
theorem kept_calls (o : Call G → Bool) (ho : ∀ i run x x' s, checked s x = some x' → o (.step i run x') = o (.step i run x)) (p : Prog (Call G) Call.Reply α) :
    ∀ n s, Law.Calls o p n → Law.Calls o (Prod.fst <$> p.serve kept s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s u b m => ih b n s (u b m)
  | ask x k ih =>
    intro n s u
    cases x with
    | step i run x =>
      rcases c : checked s x with _ | x' <;> simp only [Prog.serve, kept, c, Option.elim]
      · exact Law.calls_mono (ih _ _ _ (u.2 none)) (Nat.sub_le ..)
      · exact ⟨ho i run x x' s c ▸ u.1, fun r => ho i run x x' s c ▸ ih _ _ _ (u.2 _)⟩
    | _ => exact ⟨u.1, fun r => ih r _ _ (u.2 r)⟩
/-- The list holds the stored parts, and the record is trusted and fed with bytes. -/
def Noted (w : World K G) (s : List (Bytes × KeyInfo)) : Prop := s = stored w.log ∧ Fed w.log ∧ Trusted w.log
theorem noted_step {w : World K G} {s} (h : Noted w s) (i run x) (c : ∀ z ∈ joining x, z ∈ s) : let r := World.move X (.step i run x) w
    Noted r.2 ((r.1.bind fun y => y.stored.map (y.name, ·)).toList ++ s) := by
  simp only [World.move]
  split
  swap; · exact h
  split
  swap; · exact h
  rename_i y e
  refine ⟨?_, fun j r p u v n m => (List.mem_cons.1 m).elim (fun m => by cases x <;> cases m) (h.2.1 _ _ _ _ _ _), fun l j r u v n l' m z t => ?_⟩
  · rw [h.1]; simp only [stored, Log.add, List.filterMap_cons, Option.bind_some]; cases y.1.stored <;> rfl
  · rcases l with _ | ⟨_, l⟩
    · cases m
      obtain ⟨ev, m, q⟩ := List.mem_filterMap.1 (h.1 ▸ c z (trusts_of e z t))
      cases ev with
      | step j r u v n => obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 q; exact ⟨j, r, u, v, n, m, a, rfl⟩
      | corrupt => cases q
    · exact h.2.2 l j r u v n l' (List.cons.inj m).2 z t
theorem law_ask {β : Type} (m : (x : Call G) → World K G → x.Reply × World K G) (x : Call G) (k : x.Reply → Prog (Call G) Call.Reply β) (w) :
    lawWith (fun x w => .pure (m x w)) (.ask x k) w = lawWith (fun x w => .pure (m x w)) (k (m x w).1) (m x w).2 := PMF.pure_bind ..
theorem simulates (p : Prog (Call G) Call.Reply α) {φ ψ : α × World K G → ℝ≥0∞} (hφ : ∀ a w, Fed w.log → Trusted w.log → φ (a, w) ≤ ψ (a, w)) : ∀ (w : World K G) s, Noted w s →
    avg (lawWith (fun x w => .pure (move X x w)) p w) φ ≤ avg (lawWith (fun x w => .pure (World.move X x w)) (Prod.fst <$> p.serve kept s) w) ψ := by
  induction p with
  | ret a => exact fun w s h => (avg_pure ..).trans_le ((hφ a w h.2.1 h.2.2).trans_eq (avg_pure ..).symm)
  | draw q k ih => exact fun w s h => (avg_bind ..).trans_le ((Hop.avg_le_avg fun b _ => ih b w s h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro w s h
    cases x with
    | step i run x =>
      rw [law_ask (move X), move, ← h.1]
      rcases c : checked s x with _ | x' <;> simp only [Prog.serve, kept, c, Option.elim]
      · exact ih _ _ _ h
      · exact (ih _ _ _ (noted_step h i run x' (checked_joins c).1)).trans_eq (congrArg (avg · ψ) (law_ask (World.move X) (.step i run x')
          (fun y => Prod.fst <$> (k y).serve kept ((y.bind fun y => y.stored.map (y.name, ·)).toList ++ s)) w).symm)
    | _ => exact (congrArg (avg · φ) (law_ask ..)).trans_le ((ih _ _ _ h).trans_eq (congrArg (avg · ψ) (law_ask (World.move X) _ (fun y => Prod.fst <$> (k y).serve kept s) w).symm))
theorem chance_le {r} {win win' : Goal (layered (wire K G)) α} (h : ∀ a c, Fed c.log → Trusted c.log → win a c = win' a c) (A) :
    chance K r win A ≤ ChosenMoves.chance K r win' ((guard G α).run A) := by
  have one (X : Tables) : play X win A True ≤ ChosenMoves.play X win' ((guard G α).run A) True := by
    have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
    rw [← avg_true, ← avg_true, play, ChosenMoves.play, bind', bind']
    refine Hop.avg_le_avg fun hedge _ => ?_
    rw [bind', bind']
    refine Hop.avg_le_avg fun seed _ => ?_
    rw [bind', bind', guard_eq]
    refine simulates _ (fun a w f t => ?_) _ _ ⟨by simp [stored, List.filterMap_map], fun _ _ _ _ _ _ m => by simp at m, fun l _ _ _ _ _ l' m => ?_⟩
    · dsimp only; rw [h a w.read f t]
    · have : _ ∈ G.corrupt.toList.map (fun j => (Event.corrupt j : Event (layered (wire K G)))) := m ▸ List.mem_append_right l (.head l')
      simp at this
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun _ => PMF.coe_le_one _ _) ?_))))
    (le_iInf fun u => le_iInf fun m => le_iInf fun b => iInf_le_of_le u (iInf_le_of_le m (iInf_le_of_le (fun d => (one _).trans (b d)) le_rfl)))
  have : MeasureTheory.IsProbabilityMeasure Refine.Helped.Drawn.dist := by unfold Refine.Helped.Drawn.dist; infer_instance
  simp
theorem guard_paced {A : Adversary G α} {M S} (h : Paced A M S) : Paced ((guard G α).run A) M S :=
  ⟨fun i => by rw [guard_eq]; exact kept_calls _ (fun _ _ _ _ _ _ => rfl) _ _ _ (h.1 i),
    fun i => by rw [guard_eq]; exact kept_calls _ (fun _ _ _ _ _ c => (checked_joins c).2.1 _ _) _ _ _ (h.2 i)⟩
theorem guarded : Guarded := fun G K r =>
  ⟨chance_le fun a c f t => by simp only [forging, forged, Capped, f, t, and_true], chance_le fun a c f t => by simp only [finding, RealKem.exposed, Capped, f, t, and_true],
    fun α A n M S => ⟨fun h i => by rw [guard_eq]; exact kept_calls _ (fun _ _ _ _ _ _ => rfl) _ _ _ (h i), guard_paced⟩⟩
theorem guard_gains {A : Adversary G α} {M} {v : Gains} (h : Sends Call.isOra A M) : (v.Bounds Call.isOra A → v.Bounds Call.isOra ((guard G α).run A)) ∧
    (v.Back Call.isOra A → v.Back Call.isOra ((guard G α).run A)) := by
  have profile : (guard G α).Profile Call.isOra Call.isOra id := fun x s u => by
    cases x with
    | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | fn f => exact ⟨.ask (.inl (.fn f)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | key => cases u
    | step => cases u
  have steps : (guard G α).Steps Call.isOra (onBelow Call.isOra) (fun _ => True) 0 := ⟨fun _ => trivial, fun x (s : List (Bytes × KeyInfo)) u _ => by
    cases x with
    | ora z => exact (u rfl).elim
    | fn f => exact (u rfl).elim
    | key j => exact ⟨le_rfl, fun _ => trivial⟩
    | step i run x =>
      rcases c : checked s x with _ | x' <;> simp only [guard, c, Option.elim]
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩], fun _ _ _ => trivial⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (guard G α) _ _ A M h).1 _ _ steps
  have same : v.under id 0 = v := by cases v; simp [Gains.under]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := (Hop.passes _ _ _ _ _ _ _ _ (guard G α) _ _ _ profile).1 ⟨[]⟩ A v _ own hv
    rwa [zero_mul, same] at this
  · have := Hop.back.1 _ _ _ _ _ _ _ _ (guard G α) _ _ _ A v _ profile ⟨[]⟩ own hv
    rwa [zero_mul, same] at this
theorem log_move (i run x) (w : World K G) : let r := move X (.step i run x) w
    r.2.log = r.1.elim w.log fun y => w.log.add (.step i run (x.map id fun _ => .copy 0 0) y []) := by
  rcases c : checked (stored w.log) x with _ | x' <;> simp only [move, c, Option.elim]
  rw [← (checked_joins c).2.2]
  simp only [World.move]; split
  · split <;> rfl
  · rfl
theorem stricter : Stricter := fun G K α P p => by
  refine ⟨fun X => ?_, fun o => ?_⟩
  · induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun w => congrArg (PMF.bind q) (funext fun b => ih b w)
    | ask x k ih =>
      intro w
      cases x with
      | step i run x =>
        by_cases c : P w.log i run x
        · simp only [Prog.serve, track, if_pos c]
          refine (law_ask (strict P X) (.step i run x) k w).trans (Eq.trans ?_ (law_ask (move X) (.step i run x)
            (fun y => Prod.fst <$> (k y).serve (track P) (y.elim w.log fun y => w.log.add (.step i run (x.map id fun _ => .copy 0 0) y []))) w).symm)
          rw [strict, if_pos c, ih, log_move]
        · simp only [Prog.serve, track, if_neg c]
          refine (law_ask (strict P X) (.step i run x) k w).trans ?_
          rw [strict, if_neg c]; exact ih _ _
      | _ => exact (law_ask ..).trans ((ih _ _).trans (law_ask (move X) _ (fun y => Prod.fst <$> (k y).serve (track P) w.log) w).symm)
  · induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw q k ih => exact fun n s u b m => ih b n s (u b m)
    | ask x k ih =>
      intro n s u
      cases x with
      | step i run x =>
        by_cases c : P s i run x
        · simp only [Prog.serve, track, if_pos c]; exact ⟨u.1, fun r => ih _ _ _ (u.2 _)⟩
        · simp only [Prog.serve, track, if_neg c]; exact Law.calls_mono (ih _ _ _ (u.2 none)) (Nat.sub_le ..)
      | _ => exact ⟨u.1, fun r => ih r _ _ (u.2 r)⟩
theorem unforgeable_of (b : ChosenMoves.Unforgeable) : Unforgeable := fun G T K r n M S A h c f a m =>
  ((guarded G K r).1 A).trans (b G T K r n M S _ h c f (((guarded G K r).2.2 _ A n M S).1 a) (guard_paced m))
theorem secret_of (b : ChosenMoves.Secret) : Secret := fun G T K r n M S pre A h c f a m =>
  ((guarded G K r).2.1 A).trans (b G T K r n M S pre _ h c f (((guarded G K r).2.2 _ A n M S).1 a) (guard_paced m))
theorem unforgeableQuantum_of (t : Transfer) (b : UnforgeableBy) : UnforgeableQuantum := fun G T K r n d h M S A u c f a m =>
  have p := guard_paced m
  near_down (b G T K n d h M S _ u.kem u.even c f ((lift_gains p.1).1 ((guard_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)))
    ((lift_gains p.1).2 ((guard_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p)) (((guarded G K r).1 _).trans ((t G K r u).1 _))
theorem secretQuantum_of (t : Transfer) (b : SecretBy) : SecretQuantum := fun G T K r n d h M S pre A u c f a m =>
  have p := guard_paced m
  near_down (b G T K n d h M S pre _ u.kem u.even c f ((lift_gains p.1).1 ((guard_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)))
    ((lift_gains p.1).2 ((guard_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p)) (((guarded G K r).2.1 _).trans ((t G K r u).2 _))
theorem byFinder_of (t : Transfer) (b : SecretByFinder) : SecretQuantumByFinder := fun G T K r n d h M S A u c f a m =>
  have p := guard_paced m
  near_down (b G T K n d h M S _ u.kem u.even c f ((lift_gains p.1).1 ((guard_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)))
    ((lift_gains p.1).2 ((guard_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p)) (((guarded G K r).2.1 _).trans ((t G K r u).2 _))
end Refine.MoulinHelpedSealed.ChosenMoves.Careful
