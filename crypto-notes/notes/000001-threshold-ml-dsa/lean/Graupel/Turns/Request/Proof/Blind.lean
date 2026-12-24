import Graupel.Turns.Request.Statement.Claim
import Graupel.Turns.Request.Proof.Recall
/-! # Graupel's model and goals do not read the shares of z in the log -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold

/-! ## The notions of the common game read few facts of a log -/
section
variable {τ : Types} {O : Type} {RO : O → Type} {S S' : Scheme τ O RO} {M : Model S} {M' : Model S'} {w : Log S} {w' : Log S'}
/-- Two logs, of two schemes and models, that agree on what the notions of the common game read. -/
structure Agree (M : Model S) (w : Log S) (M' : Model S') (w' : Log S') : Prop where
  card : S.card w.pub = S'.card w'.pub
  given : S.given w.pub = S'.given w'.pub
  echo : S.echo = S'.echo
  tolerates : M.tolerates = M'.tolerates
  mobile : M.mobile = M'.mobile
  corrupt : w.Corrupt = w'.Corrupt
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
namespace Agree
variable (h : Agree M w M' w')
include h
theorem symm : Agree M' w' M w :=
  ⟨h.card.symm, h.given.symm, h.echo.symm, h.tolerates.symm, h.mobile.symm, h.corrupt.symm, h.started.symm, h.noted.symm⟩
theorem party : w.Party = w'.Party := by unfold Log.Party; rw [h.card]
theorem honest : M.Honest w = M'.Honest w' := by unfold Model.Honest; rw [h.party, h.corrupt, h.mobile, h.noted]
theorem enough : M.Enough w = M'.Enough w' := by unfold Model.Enough; rw [h.honest]
theorem fit : M.Fit w = M'.Fit w' := by unfold Model.Fit; rw [h.honest, h.tolerates]
theorem born : w.Born = w'.Born := by unfold Log.Born; rw [h.given, h.party, h.started, h.noted]
theorem agreed : M.Agreed w = M'.Agreed w' := by unfold Model.Agreed; rw [h.party, h.started, h.enough]
theorem reach_imp {b k k'} (r : M.Reach w b k k') : M'.Reach w' b k k' := by
  induction r with
  | first => exact .first
  | next _ a ih => exact ih.next (h.agreed ▸ a)
theorem reach : M.Reach w = M'.Reach w' := by ext; exact ⟨h.reach_imp, h.symm.reach_imp⟩
theorem line_imp {b k k'} (r : M.Line w b k k') : M'.Line w' b k k' := by
  induction r with
  | first => exact .first
  | next _ a m p ih => exact ih.next (h.agreed ▸ a) m (h.party ▸ h.started ▸ h.noted ▸ p)
theorem line : M.Line w = M'.Line w' := by ext; exact ⟨h.line_imp, h.symm.line_imp⟩
theorem protects : M.Protects w = M'.Protects w' := by unfold Model.Protects; rw [h.born, h.reach, h.fit]
theorem released : w.Released = w'.Released := by unfold Log.Released; rw [h.party, h.started, h.noted]
theorem answered : w.Answered = w'.Answered := by unfold Log.Answered; rw [h.released]
theorem echoed : w.Echoed = w'.Echoed := by unfold Log.Echoed; rw [h.echo, h.party, h.noted]
theorem trivial : M.Trivial w = M'.Trivial w' := by unfold Model.Trivial; rw [h.honest, h.answered, h.echoed, h.enough]
theorem new : M.New w = M'.New w' := by unfold Model.New; rw [h.line, h.trivial]
end Agree
variable {W : Rule S}
theorem mem_cut {i run x o n} : .step i run x o n ∈ (W.cut w).events ↔ ∃ y, o = W.read (W.sent y) ∧ .step i run x y n ∈ w.events := by
  refine List.mem_map.trans ⟨?_, fun ⟨y, e, m⟩ => ⟨_, m, e ▸ rfl⟩⟩
  rintro ⟨_ | _, m, e⟩ <;> cases e
  exact ⟨_, rfl, m⟩
theorem agree_cut : Agree M (W.cut w) M w := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> ext
  · refine List.mem_map.trans ⟨?_, fun m => ⟨_, m, rfl⟩⟩
    rintro ⟨_ | _, m, e⟩ <;> cases e
    exact m
  · exact ⟨fun ⟨_, n, m⟩ => let ⟨y, _, m⟩ := mem_cut.1 m; ⟨y, n, m⟩, fun ⟨y, n, m⟩ => ⟨_, n, mem_cut.2 ⟨y, rfl, m⟩⟩⟩
  · exact ⟨fun ⟨x, _, n, m, u⟩ => let ⟨y, _, m⟩ := mem_cut.1 m; ⟨x, y, n, m, u⟩,
      fun ⟨x, y, n, m, u⟩ => ⟨x, _, n, mem_cut.2 ⟨y, rfl, m⟩, u⟩⟩
theorem Rule.Tied.agree {g' k g} (h : W.Tied g' (k, g)) : Agree (W.model M) g'.log M g.log :=
  ⟨congrArg S.card h.pub, congrArg S.given h.pub, rfl, rfl, rfl, h.corrupt, by ext; exact h.started .., by ext; exact h.noted ..⟩
end

/-! ## Graupel's own notions -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} (w : Log (Graupel.scheme F T N))
theorem cut_blocks : blocks F T N ((rule F T N).cut w) = blocks F T N w := by
  unfold blocks Rule.cut
  rw [List.map_map]
  refine congrArg (fun f => (w.events.map f).sum) (funext fun e => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _)) | _, _, _⟩ | _ <;> rfl
theorem cut_attempts : attempts F T N ((rule F T N).cut w) = attempts F T N w := by
  unfold attempts; rw [(agree_cut (M := Graupel.model F T N)).started]
theorem cut_allows : (Graupel.model F T N).allows ((rule F T N).cut w) = (Graupel.model F T N).allows w := by
  funext i r x
  show (blocks F T N ((rule F T N).cut (w.add (.step i r x Output.refused []))) ≤ _ ∧
    (attempts F T N ((rule F T N).cut (w.add (.step i r x Output.refused [])))).ncard ≤ _) = _
  rw [cut_blocks, cut_attempts]; rfl
theorem sent_same {y y'} (h : Sent.same y = sent y') : y' = y := by cases y' <;> cases h <;> rfl
theorem sent_locks {x y} (h : Sent.locks x = sent y) : ∃ x', y = .responseShares x' := by
  cases y <;> cases h
  exact ⟨_, rfl⟩
theorem cut_values {x y} (h : Output.valueShares x = read (sent y)) : y = .valueShares x := by
  cases y <;> cases h
  rfl
theorem cut_responses {x y} (h : Output.responseShares x = read (sent y)) : ∃ x', y = .responseShares x' := by
  cases y <;> cases h
  exact ⟨_, rfl⟩
theorem cut_finished : Finished F T N ((rule F T N).cut w) = Finished F T N w := by
  have a := agree_cut (M := Graupel.model F T N) (W := rule F T N) (w := w)
  ext y c r
  unfold Finished
  rw [a.started, a.noted]
  refine and_congr_right fun _ => exists_congr fun run => ⟨?_, ?_⟩
  · rintro ⟨x, x', s, n, u, v⟩
    obtain ⟨_, e, u⟩ := mem_cut.1 u
    obtain ⟨_, e', v⟩ := mem_cut.1 v
    obtain rfl := cut_values e
    obtain ⟨x', rfl⟩ := cut_responses e'
    exact ⟨x, x', s, n, u, v⟩
  · rintro ⟨x, x', s, n, u, v⟩
    exact ⟨x, _, s, n, mem_cut.2 ⟨_, rfl, u⟩, mem_cut.2 ⟨_, rfl, v⟩⟩
theorem cut_unsigned (m) : Unsigned F T N m ((rule F T N).cut w) = Unsigned F T N m w := by
  have a := agree_cut (M := Graupel.model F T N) (W := rule F T N) (w := w)
  funext f
  cases m
  · simp only [Unsigned, a.new, a.released]
  · simp only [Unsigned, a.new, cut_finished]
theorem cut_valid (l f) : (Graupel.model F T N).valid ((rule F T N).cut w) l f = (Graupel.model F T N).valid w l f := by
  unfold Model.valid; rw [(agree_cut (M := Graupel.model F T N)).protects]; rfl
theorem cut_answered : answered F T N ((rule F T N).cut w) = answered F T N w := by
  have a := agree_cut (M := Graupel.model F T N) (W := rule F T N) (w := w)
  unfold answered; rw [a.enough, a.honest, cut_finished]
theorem cut_request : requestOf F T N ((rule F T N).cut w) = requestOf F T N w := by
  funext c run
  unfold requestOf Rule.cut
  rw [List.findSome?_map]
  refine congrArg (w.events.findSome? ·) (funext fun e => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem cut_bodies : bodiesOf F T N ((rule F T N).cut w) = bodiesOf F T N w := by
  funext c rid
  unfold bodiesOf Rule.cut
  simp only [List.findSome?_map]
  refine congrArg₂ Option.bind (congrArg (w.events.findSome? ·) (funext fun e => ?_))
    (funext fun run => congrArg (w.events.findSome? ·) (funext fun e => ?_))
  · rcases e with ⟨_, _, _, y, _⟩ | _
    · cases y <;> rfl
    · rfl
  · rcases e with ⟨_, _, _ | x, y, _⟩ | _
    · rfl
    · cases x <;> cases y <;> rfl
    · rfl
theorem cut_marks (h msg) : marks F T N ((rule F T N).cut w) h msg = marks F T N w h msg := by
  have a := agree_cut (M := Graupel.model F T N) (W := rule F T N) (w := w)
  have same : AnsweredOn F T N ((rule F T N).cut w) = AnsweredOn F T N w := by
    unfold AnsweredOn; rw [a.enough, a.honest, cut_finished]
  unfold marks
  rw [cut_request, cut_bodies, same]
  refine congrArg (digest shake w.pub.pk msg >>= ·) (funext fun μ => congrArg (List.flatten <$> ·) ?_)
  unfold Rule.cut
  rw [List.mapM_map]
  refine congrArg (w.events.mapM ·) (funext fun e => ?_)
  rcases e with ⟨_, _, _ | x, y, _⟩ | _
  · rfl
  · cases x <;> cases y <;> rfl
  · rfl
variable {α : Type}
theorem blind {win : Goal (Graupel.scheme F T N) α} (h : ∀ a g, win a { g with log := (rule F T N).cut g.log } = win a g) :
    (rule F T N).Blind (Graupel.model F T N) win := ⟨cut_allows, fun _ => rfl, h⟩
theorem blind_goal (m) : (rule F T N).Blind (Graupel.model F T N) (goal F T N m) := blind fun f g => by
  simp only [goal, Model.forged, cut_valid, cut_unsigned]
theorem blind_more : (rule F T N).Blind (Graupel.model F T N) ((Graupel.model F T N).oneMore (answered F T N)) :=
  blind fun ⟨h, m, l⟩ g => by
    simp only [Model.oneMore, cut_answered, (agree_cut (M := Graupel.model F T N)).protects]; rfl
theorem cut_unmarked (f) (g : Config (Graupel.scheme F T N)) :
    unmarked F T N f { g with log := (rule F T N).cut g.log } = unmarked F T N f g := by
  simp only [unmarked, cut_valid, cut_marks]
theorem cut_twice (f) (g : Config (Graupel.scheme F T N)) :
    twice F T N f { g with log := (rule F T N).cut g.log } = twice F T N f g := by
  simp only [twice, cut_valid]; rfl
theorem blind_strong : (rule F T N).Blind (Graupel.model F T N)
    (fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))) := blind fun y g => by
  simp only [cut_unmarked, cut_twice]
end Graupel.OnRequest
