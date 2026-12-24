import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Refused.Proof.Exact
/-! # The swap plays the game exactly, keeps counts, and leaves no loss by commands -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S}

/-! ## Logs -/
theorem mem_voided {i run x o n} : .step i run x o n ∈ w.voided.events ↔ ∃ y, voided y = x ∧ .step i run y o n ∈ w.events := by
  refine List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun ⟨y, e, m⟩ => ⟨_, m, e ▸ rfl⟩⟩
  cases e <;> cases h
  exact ⟨_, rfl, m⟩
theorem corrupt_voided : w.voided.Corrupt = w.Corrupt := by
  funext i
  refine propext (List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩)
  cases e <;> cases h
  exact m
theorem voided_inl {y : Command τ ⊕ S.In} {t} (e : voided y = .inl t) : ∃ t', y = .inl t' := by
  rcases y with _ | _
  exacts [⟨_, rfl⟩, by cases e]
theorem voided_eq {y : Command τ ⊕ S.In} {t} (h : ∀ a b c, t ≠ .reshare a b c) (e : voided y = .inl t) : y = .inl t := by
  rcases y with (_ | _ | _ | _ | _) | _
  case inl.reshare => exact absurd (Sum.inl.inj e).symm (h _ _ _)
  all_goals exact e
theorem started_voided {i run t} (h : ∀ a b c, t ≠ .reshare a b c) : w.voided.Started i run t ↔ w.Started i run t := by
  refine ⟨fun ⟨o, n, m⟩ => ?_, fun ⟨o, n, m⟩ => ⟨o, n, mem_voided.2 ⟨_, ?_, m⟩⟩⟩
  · obtain ⟨y, e, m⟩ := mem_voided.1 m
    exact ⟨o, n, voided_eq h e ▸ m⟩
  · cases t with
    | reshare a b c => exact absurd rfl (h a b c)
    | _ => rfl
theorem unstarted_voided {i run} : (∀ t, ¬ w.voided.Started i run t) ↔ ∀ t, ¬ w.Started i run t := by
  refine ⟨fun h t ⟨o, n, m⟩ => ?_, fun h t ⟨o, n, m⟩ => ?_⟩
  · cases t <;> exact h _ ⟨o, n, mem_voided.2 ⟨_, rfl, m⟩⟩
  · obtain ⟨y, e, m⟩ := mem_voided.1 m
    obtain ⟨t', rfl⟩ := voided_inl e
    exact h t' ⟨o, n, m⟩
theorem void_of_started {i run h new aux} (s : w.voided.Started i run (.reshare h new aux)) : h.com.T = 1 ∧ h.com.parties = ∅ := by
  obtain ⟨o, n, m⟩ := s
  obtain ⟨y, e, -⟩ := mem_voided.1 m
  rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
  exact ⟨rfl, rfl⟩
theorem keygen_voided {i run c a} : w.voided.Started i run (.keygen c a) ↔ w.Started i run (.keygen c a) :=
  started_voided fun _ _ _ => nofun
theorem sign_voided {i run r} : w.voided.Started i run (.sign r) ↔ w.Started i run (.sign r) :=
  started_voided fun _ _ _ => nofun
theorem noted_voided : w.voided.Noted = w.Noted := by
  funext i run y
  refine propext ⟨fun ⟨x, o, n, m, u⟩ => ?_, fun ⟨x, o, n, m, u⟩ => ⟨_, o, n, mem_voided.2 ⟨x, rfl, m⟩, u⟩⟩
  obtain ⟨x', -, m⟩ := mem_voided.1 m
  exact ⟨x', o, n, m, u⟩
theorem party_voided : w.voided.Party = w.Party := rfl
theorem honest_voided : M.Honest w.voided = M.Honest w := by
  funext h c; simp only [Model.Honest, party_voided, corrupt_voided, noted_voided]
theorem fit_voided : M.Fit w.voided = M.Fit w := by funext h; simp only [Model.Fit, honest_voided]
theorem enough_voided : M.Enough w.voided = M.Enough w := by funext h P; simp only [Model.Enough, honest_voided]
theorem born_voided : w.voided.Born = w.Born := by
  funext h
  simp only [Log.Born, party_voided, noted_voided, keygen_voided]
  rfl
theorem approved_voided : w.voided.Approved = w.Approved := by
  funext c r; simp only [Log.Approved, party_voided, sign_voided]
theorem released_voided : w.voided.Released = w.Released := by
  funext y c r; simp only [Log.Released, party_voided, noted_voided, sign_voided]
theorem answered_voided : w.voided.Answered = w.Answered := by funext c r; simp only [Log.Answered, released_voided]
theorem echoed_voided : w.voided.Echoed = w.Echoed := by funext c r; simp only [Log.Echoed, party_voided, noted_voided]
theorem trivial_voided : M.Trivial w.voided = M.Trivial w := by
  funext did exact h m
  simp only [Model.Trivial, honest_voided, enough_voided, answered_voided, echoed_voided]
/-- A move is agreed on such a log only if the corrupt parties alone reach the threshold. -/
theorem agreed_voided {strict h new} (a : M.Agreed w.voided strict h new) :
    strict ∧ h.com.T ≤ #{c ∈ h.com.parties | ¬ M.Honest w h c} := by
  obtain ⟨aux, a⟩ := a
  cases strict
  · obtain ⟨c, m, i, -, run, s⟩ := a
    rw [(void_of_started s).2] at m; cases m
  · rw [if_pos rfl, enough_voided] at a
    refine ⟨rfl, a.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.resolve_left ?_⟩)⟩
    rintro ⟨i, -, run, s⟩
    have m := (mem_filter.1 hc).1
    rw [(void_of_started s).2] at m; cases m
theorem line_voided {strict h h'} : M.Line w.voided strict h h' ↔ h' = h := by
  refine ⟨fun l => ?_, fun e => e ▸ .first⟩
  cases l with
  | first => rfl
  | next _ a _ p =>
    obtain ⟨_, _, _, _, s, _⟩ := p
    have := (agreed_voided a).2
    rw [(void_of_started s).1, (void_of_started s).2] at this
    simp at this
theorem reach_of_voided {strict h h'} (r : M.Reach w.voided strict h h') : M.Reach w strict h h' := by
  induction r with
  | first => exact .first
  | next _ a ih =>
    obtain ⟨rfl, b⟩ := agreed_voided a
    exact .next ih ⟨a.choose, b.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, .inr (mem_filter.1 hc).2⟩)⟩
theorem protects_voided {strict h} (p : M.Protects w strict h) : M.Protects w.voided strict h :=
  ⟨by rw [born_voided]; exact p.1, fun h' r => by rw [fit_voided]; exact p.2 h' (reach_of_voided r)⟩
theorem protects_voided_iff (tol : ∀ c B, M.tolerates c B → #B < c.T) {strict h} :
    M.Protects w.voided strict h ↔ w.Born h ∧ M.Fit w h := by
  refine ⟨fun p => ⟨born_voided ▸ p.1, fit_voided ▸ p.2 h .first⟩, fun ⟨b, f⟩ => ⟨by rw [born_voided]; exact b, fun h' l => ?_⟩⟩
  rw [fit_voided]
  induction l with
  | first => exact f
  | next _ a ih => exact absurd (agreed_voided a).2 (tol _ _ ih).not_ge
theorem new_voided {did exact level f} (n : M.New w did exact level f) : M.New w.voided did exact level f :=
  fun h l => by rw [trivial_voided, line_voided.1 l]; exact n _ .first
theorem forged_le_voided (level) {P : Log S → Forgery τ → Prop} (h : ∀ w f, P w f → P w.voided f) (E C A) :
    M.adv E C (M.forged level P) A ≤ M.adv E C (M.forged level P).voided A := by
  refine adv_le (fun f g => ?_) E C A
  simp only [Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_voided b⟩, h _ _ c⟩
theorem swapPlain : SwapPlain := fun τ O RO S M => by
  refine ⟨fun w strict h => ⟨fun _ => line_voided, protects_voided, fun tol => protects_voided_iff tol⟩,
    fun E C level => ⟨fun win m A => ?_, fun K A => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact forged_le_voided level (fun w f n => by rw [approved_voided]; exact new_voided n) E C A
    · exact forged_le_voided level (fun w f n => by rw [answered_voided]; exact new_voided n) E C A
    · exact forged_le_voided level (fun w f n y => by rw [released_voided]; exact new_voided (n y)) E C A
  · refine adv_le (fun ⟨f, s⟩ g => ?_) E C A
    simp only [Goal.voided, Model.strong, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret
      fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_voided b⟩, c.imp_left fun n => by rw [released_voided]; exact new_voided n⟩

/-! ## The play -/
/-- The swap's answers. -/
def swapHost (x : Move S) (u : Unit) : Prog (Move S) Move.Reply (x.Reply × Unit) := (S.swap (α := Unit)).host x u
theorem swap_run (A : Adversary S α) (y) : S.swap.run A y = Prod.fst <$> (A y).serve swapHost () := rfl
theorem voided_isLeft (x : Command τ ⊕ S.In) : (voided x).isLeft = x.isLeft := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
/-- The game below the swap answers as the game itself, with its log voided. -/
theorem swap_answer (ok : M.Deaf) (x) (g : Config S) : (swapHost x ()).serve M.answer { g with log := g.log.voided } =
    (fun r => ((r.1, ()), { r.2 with log := r.2.log.voided })) <$> M.answer x g := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [swapHost, Scheme.swap, serve_map, serve_call]
  · rfl
  · simp only [answer_step, Config.step, corrupt_voided, ok.allows, ok.step, voided_isLeft, unstarted_voided]
    split_ifs
    · simp only [_root_.map_bind]; rfl
    · rfl
  · simp only [Model.answer, corrupt_voided, ok.corruptible]
    split_ifs <;> rfl
  · simp only [Model.answer, corrupt_voided]
    split_ifs
    · simp only [Functor.map_map]
    · rfl
theorem swapOneMove : SwapOneMove := fun _ _ _ _ _ _ ok g x => swap_answer ok x g
theorem swap_serve (ok : M.Deaf) (p : Prog (Move S) Move.Reply α) (g : Config S) :
    (p.serve swapHost ()).serve M.answer { g with log := g.log.voided } =
      (fun r => ((r.1, ()), { r.2 with log := r.2.log.voided })) <$> p.serve M.answer g := by
  induction p using Prog.induction_do generalizing g with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, swap_answer ok, bind_map_left, _root_.map_bind, ih]
theorem voided_start (pub : τ.Pub) (l : List τ.Id) : (⟨pub, l.map .corrupt⟩ : Log S).voided = ⟨pub, l.map .corrupt⟩ :=
  congrArg (Log.mk pub) (by rw [List.map_map]; rfl)
theorem swapExact : SwapExact := fun τ O α RO S M ok E C win A => by
  refine congrArg E.Pr ?_
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine congrArg (S.setup >>= ·) (funext fun d => ?_)
  have := swap_serve ok (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  rw [voided_start] at this
  rw [swap_run, serve_map, this, bind_map_left, bind_map_left]
  rfl

/-! ## Counts -/
theorem swapHost_calls {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y)) (x u) :
    (swapHost x u).Calls o (o x).toNat ∧ Law.Calls o (swapHost x u) (o x).toNat := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  case step => exact ⟨⟨(congrArg Bool.toNat (h i run x)).le, fun _ => trivial⟩, (congrArg Bool.toNat (h i run x)).le, fun _ => trivial⟩
  all_goals exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem swapCounts : SwapCounts := fun τ O α RO S => by
  have pw : Law.Pointwise Move.isOracle Move.isOracle 1 (swapHost (S := S)) := fun x s hx => by
    cases x with
    | oracle z => exact ⟨call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases hx
  refine ⟨fun A y => ⟨fun o n h => ⟨fun u => ?_, fun u => ?_⟩, fun P u => ?_⟩, fun B j q d n u => ⟨⟨u.1, fun y => ?_⟩, fun y => ?_, fun P l y => ?_⟩⟩
  · rw [swap_run]
    exact Law.calls_map.2 (one_mul n ▸ calls_serve (k := 1) (fun x s => by simpa using (swapHost_calls h x s).2) u _)
  · rw [swap_run]
    generalize A y = p at u
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b _ (u b)
    | ask x k ih =>
      rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
      case step => exact ⟨(congrArg Bool.toNat (h i run x)).le.trans u.1, fun r => (h i run x).symm ▸ ih r _ (u.2 r)⟩
      all_goals exact ⟨u.1, fun r => ih r _ (u.2 r)⟩
  · rw [swap_run]
    exact Hop.leaves_bind (leaves_serve u _ _) fun _ a => a
  · exact caps_serve (h := swapHost) (fun x s => (swapHost_calls (fun _ _ _ => rfl) x s).2)
      (fun f s v => mul_one j ▸ Quantum.plain_served pw v s) (u.2 _) _
  · generalize e : S.swap (α := α) = c
    have pw : Law.Pointwise Move.isOracle Move.isOracle 1 c.host := e ▸ pw
    refine (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr ?_
    exact Alike.bind_right _ fun v => Quantum.shadow_serve c.last (u.2 v.1) (fun f w => Quantum.stays_plain pw w) _ _
  · exact leaves_tree swapHost (l _) _
theorem serve_plain {σ β : Type} {h : (x : Move S) → σ → Prog (Move S) Move.Reply (x.Reply × σ)}
    (e : ∀ z s, h (.oracle z) s = (·, s) <$> call (Move.oracle z)) {f : Prog (Move S) Move.Reply β} {j} (u : Law.Plain Move.isOracle f j) (s) :
    Prod.fst <$> f.serve h s = f := by
  induction f generalizing j with
  | ret a => rfl
  | draw q k ih => exact u.elim
  | ask x k ih =>
    cases x with
    | oracle z =>
      show Prod.fst <$> (h (.oracle z) s >>= fun r => (k r.1).serve h r.2) = _
      rw [e]
      exact congrArg (Prog.ask _) (funext fun r => ih r (u.2.2 r))
    | _ => cases u.1
theorem routines : Routines := fun τ O α RO S M R C B ok j q d n plain u =>
  ⟨⟨u.1, fun y => caps_serve (h := host M R) (host_calls M R _)
      (fun f s v => (serve_plain (h := host M R) (fun _ _ => rfl) (plain f v) s).symm ▸ v) (u.2 _) _⟩,
    u.1, fun y => caps_serve (h := swapHost) (fun x s => (swapHost_calls (fun _ _ _ => rfl) x s).2)
      (fun f s v => (serve_plain (h := swapHost) (fun _ _ => rfl) (plain f v) s).symm ▸ v) (u.2 _) _⟩
end Common.Threshold.Refused.Proof
