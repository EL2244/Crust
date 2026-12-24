import Common.Channels.Quantum.Proof.CoreFix
/-! # Late values, ideal pads and the board, from a full table of `G` -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ) (bad : τ.Id → Prop)
  (Z : Prog (Core Γ) Core.Ans Prop)

/-- The first state of the parts, with ideal commitments on the table `G`. -/
def startX (G : GTable Γ) (pads : Bool) : Ix Γ → Part Γ
  | .com c j => .com false (fun r => G (c, j, r), none)
  | i => start bad pads false i
theorem late_full (G : GTable Γ) :
    win (layered bad false) Z (.init, startX bad G true) ≤ win (layered bad true) Z (.init, startX bad G true) := by
  refine win_le_of_cp (I := fun a b => a.1 = b.1 ∧ Late.Inv a.1 a.2 b.2) ?_ Z ⟨rfl, fun _ _ => rfl, fun _ => ⟨_, _, rfl⟩,
    fun _ _ => ⟨_, _, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => nomatch h⟩
  rintro x ⟨s, u⟩ ⟨_, u'⟩ ⟨rfl, I⟩
  dsimp only at I
  rw [layered_eq, layered_eq]
  refine Coupled.map (Cp.imp (Rel := Late.Out) ?_ fun _ _ h => ⟨congrArg (·.1) h.1, congrArg (·.2) h.1, h.2⟩)
  cases x with
  | hear i e =>
    simp only [layer]
    split_ifs
    · exact Coupled.pure ⟨rfl, I⟩
    · exact Late.kept ((Late.only_prims ..).map _) (leaves_bind' (leaves_via (leaves_hear i _ e) _) fun r h =>
        Late.keeps_set i ⟨h.1, h.2.2.1⟩ _ _) I
  | emit i n x =>
    simp only [layer]
    split_ifs
    exacts [Coupled.pure ⟨rfl, I⟩, Late.emit bad I i n _ x]
  | prim c y =>
    simp only [layer]
    split_ifs
    · cases y
      · exact Coupled.pure ⟨rfl, I⟩
      · exact Late.kept ⟨trivial, fun _ => trivial⟩ (fun _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩) I
      · exact Coupled.pure ⟨rfl, I.congr (fun _ => ⟨rfl, rfl⟩) rfl⟩
    · exact Coupled.pure ⟨rfl, I⟩
theorem pads_full (G : GTable Γ) :
    win (layered bad true) Z (.init, startX bad G true) ≤ win (layered bad true) Z (.init, startX bad G false) := by
  rw [win_layered, win_layered]
  have := par_switch part' (startX bad G true) (startX bad G false) (fun _ => 0) 0 0 (fun _ _ _ => .inr rfl)
    (fun i A s n _ _ => ?_) (Prod.fst <$> Z.serve (layer bad true) .init) le_rfl (spent_zero _)
  · simpa using this
  rw [add_zero]
  cases i with
  | padV v =>
    let tr : (x : Op Γ) → Prog (Pads.Call τ.Id ρ.V) (fun _ => ρ.V) x.Ans := fun | .padV x => call x | x => pure x.idle
    simp only [startX, start, if_true, Bool.false_eq_true, if_false]
    rw [win_alone part' _ tr (Pads.real (honest bad v.1.2)) (.realV _) fun x a => by cases x <;> simp [tr, part', lawWith_call, PMF.pure_map],
      win_alone part' _ tr (Pads.ideal (honest bad v.1.2)) (.idealV _) fun x a => by cases x <;> simp [tr, part', lawWith_call, PMF.pure_map],
      win, win, ← Pads.real_eager _ _ ind, Pads.starts, Pads.ideal_eager _ _ ind (by simp)]
  | padD v =>
    let tr : (x : Op Γ) → Prog (Pads.Call τ.Id ρ.D) (fun _ => ρ.D) x.Ans := fun | .padD x => call x | x => pure x.idle
    simp only [startX, start, if_true, Bool.false_eq_true, if_false]
    rw [win_alone part' _ tr (Pads.real (honest bad v.1.2)) (.realD _) fun x a => by cases x <;> simp [tr, part', lawWith_call, PMF.pure_map],
      win_alone part' _ tr (Pads.ideal (honest bad v.1.2)) (.idealD _) fun x a => by cases x <;> simp [tr, part', lawWith_call, PMF.pure_map],
      win, win, ← Pads.real_eager _ _ ind, Pads.starts, Pads.ideal_eager _ _ ind (by simp)]
  | _ => rfl
variable {bad} in
theorem board_hearX {s : IdealSt Γ} {w : Extra Γ} (h : Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) (i e) :
    Cp (fun r r' => r.1 = r'.1 ∧ Matched bad r.2 r'.2) (layered bad true (.hear i e) (lay s, partsOf bad s.sim w))
      (lawOf (trustX g bad) (.hear i e) s) := by
  simp only [layered, under, lawOf, layer, trustX]
  split_ifs with hi
  · erw [lawWith, PMF.pure_map, law_pure]; exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
  rw [law_onBoard, lawWith_map, PMF.map_comp, hearX, lawWith_seq, PMF.map_bind, PMF.map]
  refine (((run_seen bad (noKey_hear ..) hi s.sim w _).left fun r m => lawWith_leaves (leaves_via (leaves_hear i _ e) _) _ r m).left
    fun r m => lawWith_leaves (leaves_via (leaves_hear' i _ e) _) _ r m).bind ?_
  rintro ⟨⟨ok, l⟩, u⟩ ⟨⟨_, s'⟩, b⟩ ⟨⟨⟨e1, e2, ⟨G, T, e3⟩, e4⟩, k⟩, k'⟩
  dsimp only at e1 e2 e3 e4 k k'
  subst e1 e2 e3 e4
  erw [lawWith_seq, lawWith_call, PMF.pure_bind, PMF.pure_map]
  refine Coupled.pure ⟨rfl, rfl, w, rfl, h.same ⟨k', k.2.2.1, k.1, k.2.1⟩ ⟨rfl, rfl, rfl, rfl⟩ fun j e' a h1 h2 => ?_⟩
  by_cases c : j = i
  · subst c
    simp only [update_self] at h1
    split_ifs at h1 with o
    cases h1
    refine ⟨?_, (k.2.2.2 o a h2).1⟩
    cases e <;> cases h2
    exact ⟨_, by simp only [Board.look, o, if_true, offerX]; exact @update_self _ _ (_) _ _ _⟩
  · simp only [update_of_ne c] at h1
    simp only [Board.look]
    rw [@update_of_ne _ _ (_) _ _ c]
    exact h.offer j e' a h1 h2
theorem board_full : win (layered bad true) Z (.init, startX bad (tableOf g fun _ => none) false) ≤
    win (lawOf (trustX g bad)) Z (initX g bad) := by
  refine win_le_of_cp (I := Matched bad) ?_ Z ⟨rfl, _, by funext y; cases y <;> rfl, Shape.init⟩
  rintro x ⟨l, u⟩ s ⟨rfl, w, rfl, h⟩
  cases x
  exacts [board_hearX g h _ _, board_emit h _ _ _, board_prim h _ _]
end Common.Channels.Fixed
