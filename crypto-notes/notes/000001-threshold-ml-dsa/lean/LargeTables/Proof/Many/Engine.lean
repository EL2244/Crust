import LargeTables.Proof.Many.EngineSwap

/-! # From messages to the functionality, for many runs -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame Bridging
open MoulinCores (Costs costs_iff)
open MoulinCores.Run.Swap (calls_aside)
open MoulinTables (Shares)
open SeedEngine.Setting (Few)
namespace Several
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair)
section
variable {Q Z β α : Type} {A : Q → Type} {B : Z → Type}
/-- A move without its number. -/
def strip : Moves F k Z → Bytes ⊕ F.Turn Z | .inl z => .inl z | .inr x => .inr x.2
theorem costs_plain {c : Bytes ⊕ F.Turn Z → ℕ} {P : F.Players k Z β B α} {n : ℕ} : Costs c P.plain n ↔ Costs (c ∘ strip) P n := by
  induction P generalizing n with
  | ret a => exact Iff.rfl
  | draw l g ih => exact forall₂_congr fun b _ => ih b
  | ask x g ih => rcases x with z | x <;> exact and_congr Iff.rfl (forall_congr' fun r => ih r)
theorem costs_of_map {Q γ δ : Type} {R : Q → Type} {c : Q → ℕ} {x : Prog Q R γ} {f : γ → δ} {n : ℕ} (h : Costs c (f <$> x) n) : Costs c x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_strip {o : Bytes ⊕ F.Turn Z → Bool} {P : F.Players k Z β B α} {γ : Type} {f : α → γ} {n : ℕ} (h : Law.Calls o (f <$> P.plain) n) :
    Law.Calls (o ∘ strip) P n := costs_iff.1 (costs_plain.1 (costs_of_map (costs_iff.2 h)))
theorem few_strip {ι γ : Type} {f : (c : Bytes ⊕ F.Turn Z) → Two (fun _ => Out) (Turn.Reply β B) c → Option ι} {g : α → γ} {P : F.Players k Z β B α} {m S}
    (h : Few f m (g <$> P.plain) S) : Few (fun | .inl z, r => f (.inl z) r | .inr x, r => f (.inr x.2) r) m P S := by
  induction P generalizing S with
  | ret a => exact h
  | draw l x ih => exact fun b => ih b (h b)
  | ask x y ih => rcases x with z | x <;> exact fun r => ih r (h r)
variable {o : Q → Bool}
abbrev markAll (o : Q → Bool) : (Q ⊕ Bytes) ⊕ F.Tagged k → Bool := Sum.elim (Sum.elim o fun _ => false) fun _ => false
theorem calls_tag (r : Fin k) {x : F.Code Q A α} {n} (h : x.Calls (marked o) n) : (Frame.tag r x).Calls (markAll o) n := by
  refine (Calls.via (k := 1) ?_ h).mono (by omega)
  rintro (((c | z) | (_ | _)) | z)
  · simpa using Calls.call (o := markAll (F := F) (k := k) o) (.inl (.inl c))
  all_goals exact Calls.call_zero rfl _
theorem calls_hostAll (E : Ports F Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ e y, (E.store e y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0)
    (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat) (start : ∀ j x a, (E.start j x a).Calls o (c (.inr (.start j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat) (M : Fin k → Mat) (x s) :
    (hostAll C C' N ν E M x s).Calls (markAll o) (1 * ((c ∘ strip) x).toNat) := by
  rcases x with z | ⟨r, x⟩
  · exact (Calls.call_zero rfl _).map
  · have h (g) := calls_tag r (calls_hosting C C' N ν false E store result draw start pass (keyAt (M r)) (.inr x) g)
    cases x
    case start => exact Calls.ite (h _).map.map trivial
    case draw => exact (h _).map.map
    all_goals exact (h _).map
theorem calls_endAll (m) (h : F.Homes k) : (endAll (A := A) m h).Calls (Sum.elim o fun _ => false) 0 := by
  unfold endAll
  cases (h.home m.1).desk.book.key with
  | none => trivial
  | some key =>
    refine Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl
    simp only [Option.elim]
    exact Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl
theorem calls_playAll (E : Ports F Q A Z β B) {c : Bytes ⊕ F.Turn Z → Bool} (store : ∀ e y, (E.store e y).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0)
    (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat) (start : ∀ j x a, (E.start j x a).Calls o (c (.inr (.start j x))).toNat)
    (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat) {P : F.Players k Z β B (Fin k × Bytes × Sig)} {n} (h : Prog.Calls (c ∘ strip) P n) :
    (closed (playAll C C' N E ν P)).Calls o n := by
  rw [playAll_eq]
  exact calls_aside _ (Calls.sample_bind fun M => Calls.bind_le (a := 1 * n) (b := 0)
    (calls_aside _ (Calls.serve (calls_hostAll C C' N ν E store result draw start pass M) h _)) (fun r => calls_endAll ..) (by omega))
end
theorem few_playAll {P : F.Forgers k} {m}
    {f : (c : Moves F k F.Mail) → c.Ans F.setting.Sent (fun z : F.Mail => Call.Ans _ z.call) → Option (F.Order × (p.Party → F.Dg))}
    (hf : ∀ r j x a, f (.inr (r, .start j x)) (some a) = some x) (h : Few f m P ∅) : Few Call.taken m (closed (playAll C C' N F.mailPorts ν P)) ∅ := by
  have q : ∀ (c : F.setting.Call) r, isStart c = false → Call.taken c r = none := by rintro (_ | _ | _ | _ | _ | _ | _) r e <;> first | rfl | cases e
  rw [playAll_eq]
  refine Adds.few (Adds.aside _ (Adds.bind (x := sample _) (T := fun _ S => S = ∅) (fun _ => rfl) fun M S₀ e₀ => ?_))
  subst e₀
  refine (Adds.bind (T := fun _ S => #S ≤ m) (Adds.aside _ (Adds.host (f := f) Sum.inl ?_ h (empty_subset _) _)) fun r S hS => ?_)
  · intro c s S
    by_cases e : ∃ r j x, c = .inr (r, .start j x)
    · obtain ⟨r, j, x, rfl⟩ := e
      have one (a : F.setting.Priv) (g : Option (F.Dg × F.setting.Sent) → F.Home) : Adds (Bridging.up (Bridging.up Call.taken)) (Frame.tag r (port (F.mailPorts.start j x a) >>= fun b =>
          (pure (b, g b) : F.Code _ _ _))) S fun o S' => ∀ y ∈ S', y ∈ S ∨ ∃ z, f (.inr (r, .start j x)) o.1 = some z ∧ Sum.inl z = y := by
        rintro (_ | a)
        · exact fun y hy => .inl (by simpa [Bridging.up, Call.taken] using hy)
        · exact fun y hy => (by simpa [Bridging.up, Call.taken] using hy : y = .inl x ∨ y ∈ S).symm.imp_right fun e => ⟨x, hf .., e.symm⟩
      simp only [hostAll, Homes.move]
      split
      · refine Adds.map (Adds.map (T := fun o S' => ∀ y ∈ S', y ∈ S ∨ ∃ z, f (.inr (r, .start j x)) o.1 = some z ∧ Sum.inl z = y) ?_
          (T' := fun o S' => ∀ y ∈ S', y ∈ S ∨ ∃ z, f (.inr (r, .start j x)) o.1 = some z ∧ Sum.inl z = y) fun _ _ h => h) fun _ _ h => h
        simp only [within, turn, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
        split
        · split
          exacts [fun a => one a _, one 0 _]
        · exact fun _ h => .inl h
      · exact fun _ h => .inl h
    · have := calls_hostAll (o := isStart) C C' N ν F.mailPorts (c := fun | .inr (.start ..) => true | _ => false) (fun _ _ => Calls.call_zero rfl _)
        (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_one _) (by rintro (_ | _ | _) <;> exact Calls.call_zero rfl _) M c s
      refine id_map (hostAll C C' N ν F.mailPorts M c s) ▸ (Adds.quiet (o := markAll isStart) ?_ (this.mono ?_) S).map fun _ _ e _ h => .inl (e ▸ h)
      · rintro ((c | _) | _) r e <;> first | rfl | exact q c r e
      · rcases c with _ | ⟨r, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> first | exact le_rfl | exact (e ⟨_, _, _, rfl⟩).elim
  · refine id_map (endAll r.1 r.2) ▸ (Adds.quiet (o := Sum.elim isStart fun _ => false) ?_ (calls_endAll ..) S).map fun _ _ e => e ▸ hS
    rintro (c | _) r e <;> first | rfl | exact q c r e
theorem bound_playAll {P : F.Forgers k} {K : Setting.Counts} (h : P.Counts K) : K.Bound (closed (playAll C C' N F.mailPorts ν (prune P))) := by
  refine ⟨calls_playAll C C' N ν _ ?_ ?_ ?_ ?_ ?_ (prune_calls (calls_strip h.1)), calls_playAll C C' N ν _ ?_ ?_ ?_ ?_ ?_ (prune_calls (calls_strip h.2.1)),
    calls_playAll C C' N ν _ ?_ ?_ ?_ ?_ ?_ (prune_calls (calls_strip h.2.2.1)), few_playAll C C' N ν (fun _ _ _ _ => rfl) (few_prune (few_strip h.2.2.2))⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
theorem allToRuns_same {P P' : F.Forgers k} (e : P.Same P') : (allToRuns C C' X P).Same (allToRuns C C' X P') := by
  rw [allToRuns_eq, allToRuns_eq]; exact Prog.Same.right _ fun _ => (e.serve _ _).map _
theorem allToRuns_plain (P : F.Forgers k) : (·.2) <$> (allToRuns C C' X P).plain = toRuns C C' X ((·.2) <$> P.plain) := by
  rw [allToRuns_eq, toRuns_eq, Players.plain, Players.plain, via_bind, via_sample, _root_.map_bind]
  refine congrArg _ (funext fun t => ?_)
  rw [via_map, via_serve, serve_map, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext c s
  rcases c with _ | ⟨r, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩
  case inr.start | inr.engine =>
    simp only [relayAll, serve_call, Bridging.relay, via_via]; congr; funext c; rcases c with (_ | _ | _ | _) | _ <;> rfl
  all_goals rfl
end Several
open Several

theorem allToRuns_of (good : ProgramsGood) (engine : Realizes) : AllToRuns := by
  intro p F X C C' Q k ν P N h h' n m J hN hP
  have ok := good p F X C' J.frame J.rules
  have same := Prog.Same.of_alike (prune_alike P)
  have hP' : Player.Calls ((·.2) <$> P.plain) h h' n m :=
    ⟨Law.calls_map.2 hP.1, Law.calls_map.2 hP.2.1, Law.calls_map.2 hP.2.2.1, Law.calls_map.2 hP.2.2.2⟩
  obtain ⟨-, c₁, c₂⟩ := toRuns_of good engine p F X C C' Q false ν _ N h h' n m J hN hP'
  rw [← allToRuns_plain] at c₁ c₂
  refine ⟨?_, ⟨Law.calls_map.1 c₁.1, Law.calls_map.1 c₁.2.1, Law.calls_map.1 c₁.2.2.1, Law.calls_map.1 c₁.2.2.2⟩, Law.calls_map.1 c₂.1, Law.calls_map.1 c₂.2⟩
  have e := engine F.setting C C' X.profile F.load J.frame.engine J.sets.1 J.sets.2 ok load_nonneg Prop _ N (bound_playAll C C' Q ν hN)
  rw [idealAll_eq, (playAll_same C C' Q ν _ same).env_law, (playAll_same C C' Q ν _ (allToRuns_same C C' X same)).env_law] at e
  rw [allOnMessages, allOnRuns, Env.Pr, Env.Pr, ← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e

end LargeTables.Run
