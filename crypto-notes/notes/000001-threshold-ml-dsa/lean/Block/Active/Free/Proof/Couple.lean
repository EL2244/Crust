import Block.Active.Free.Proof.Screen
/-! # The two games have one value -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinUnaided.Active.Keyed (Fine any)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinBlock.Active.Keyed (answer sided)
variable {u : ℕ} {w : Known T σ} {g : State Q T L n}

/-! ## The reduction behind the screen -/
def behind (party : Fin σ.U → Fin Z.n) (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (w : Known T σ) (g : State Q T L n) := run (p.serve (screen party) w) g
theorem behind_bind {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (f : β → Prog (Moved Q T L n κ σ X) Moved.Ans γ) :
    behind party (p >>= f) w g = behind party p w g >>= fun r => behind party (f r.1.1) r.1.2 r.2 := by simp only [behind, serve_seq, run_bind]
abbrev Both {β : Type} (r : β × ℕ × Known T σ × State Q T L n) (r' : ((β × ℕ × ℕ) × Known T σ) × State Q T L n) : Prop :=
  r = (r'.1.1.1, r'.1.1.2.1, r'.1.2, cut r'.2) ∧ r'.1.1.2.2 = r'.1.2.runs.length ∧ Holds r'.1.1.2.1 r'.1.2 r'.2
theorem forward (I : Holds u w g) (y : Moved Q T L n κ σ X) (o : Sound w g y) {f : y.Ans → ℕ} (hf : ∀ r, f r = runsAfter y r w.runs.length) :
    Twin Both (onward party y u w (cut g)) (behind party (.ask y fun r => .ret (r, u, f r)) w g) := by
  rw [Prog.ask_eq, behind_bind, behind, serve_call]
  refine Twin.bind (f := fun r => .ret (r.1.1, u, r.1.2, r.2)) (screen_twin I y o) ?_
  rintro ⟨_, g₀⟩ ⟨⟨r, w'⟩, g'⟩ ⟨rfl, e₀, J, e⟩
  obtain rfl : g₀ = cut g' := e₀
  exact .ret ⟨rfl, (hf r).trans e.symm, J⟩
theorem cited_honest {j} {t : Job Z C R} {old} (h : cited j t = some old) : Z.card j ∉ C := by
  obtain ⟨_ | _ | _⟩ := t <;> simp only [cited] at h
  · cases h
  · split_ifs at h with e
    have := (Finset.mem_sort _).1 (List.mem_of_mem_head? e)
    exact fun q => (Finset.mem_sdiff.1 this).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
  · cases h
set_option maxHeartbeats 1000000 in
theorem move_twin (I : Holds u w g) (y : Moved Q T L n κ σ X) :
    Twin Both (testing party y (u, w, cut g)) (behind party (taking y (u, w.runs.length)) w g) := by
  have no {β : Type} (b : β) : Twin Both (pure (b, u, w, cut g) : Heard T κ σ X _) (behind party (pure (b, u, w.runs.length)) w g) := .ret ⟨rfl, rfl, I⟩
  have gen (y : Moved Q T L n κ σ X) (o : Sound w g y) (e : ∀ r, w.runs.length = runsAfter y r w.runs.length)
      (e₁ : testing party y (u, w, cut g) = onward party y u w (cut g)) (e₂ : taking y (u, w.runs.length) = .ask y fun r => .ret (r, u, w.runs.length)) :
      Twin Both (testing party y (u, w, cut g)) (behind party (taking y (u, w.runs.length)) w g) := by rw [e₁, e₂]; exact forward I y o e
  rcases y with (_ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | ⟨c, r, h, x, t⟩ | ⟨c, v, t⟩ | _ | _) | _) | _) | _⟩) | y
  · exact gen _ trivial (fun _ => rfl) rfl rfl
  · rw [testing, taking]; split_ifs with b
    · exact no _
    · refine forward I (.inl (.step i k x)) (lt_of_not_ge fun q => b ?_) fun _ => rfl
      rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> first | exact q | trivial
  iterate 5 exact gen _ trivial (fun _ => rfl) rfl rfl
  · rw [testing, taking]
    rcases ct : cited j t with _ | old
    · exact forward I (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) (fun q => by rw [ct] at q; cases q) fun _ => rfl
    dsimp only
    by_cases b : u < Q.blocks
    swap; · rw [if_neg b, if_neg b]; exact no _
    rw [if_pos b, if_pos b]
    obtain ⟨y, g', e', same, J, tok, took⟩ := join_step I (cited_honest ct) w.runs.length old
    rw [Prog.ask_eq, behind_bind, behind, serve_call]
    show Twin _ _ (run (one (.inl (.step _ _ _)) >>= fun r => pure (r, w)) g >>= _)
    rw [run_bind, step_eq]
    show Twin _ _ ((Prog.bind (Prog.via _ (Prog.bind (answer (.step _ _ _) g) _)) _ >>= _) >>= _)
    rw [e']
    refine .skip ?_
    show Twin _ _ (behind party (ite (∃ z ∈ some y, z.2 ≠ []) _ _) w g')
    have st : (∃ z ∈ some y, z.2 ≠ []) ↔ (((cut g).state (Z.card j)).1.1.stored old).isSome := Iff.trans (by simp) tok
    by_cases q : ∃ z ∈ some y, z.2 ≠ []
    · rw [if_pos q, if_pos (st.1 q), ← same]
      exact forward J (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) (fun _ => took (tok.2 (st.1 q))) fun _ => rfl
    · rw [if_neg q, if_neg (mt st.2 q), ← same]
      exact .ret ⟨rfl, rfl, J⟩
  · exact gen _ trivial (fun _ => rfl) rfl rfl
  · rw [testing, taking]; split_ifs with b
    exacts [forward I (.inl (.ideal e (.inl (.engine (.inl (.reply c r h x t)))))) trivial fun _ => rfl, no _]
  · exact forward I (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) rfl fun _ => rfl
  all_goals exact gen _ trivial (fun _ => rfl) rfl rfl
theorem serve_twin (p : Prog (Moved Q T L n κ σ X) Moved.Ans β) (I : Holds u w g) :
    Twin Both (p.serve (testing party) (u, w, cut g)) (behind party (p.serve taking (u, w.runs.length)) w g) := by
  induction p generalizing u w g with
  | ret b => exact .ret ⟨rfl, rfl, I⟩
  | draw d k ih => exact .draw fun b => ih b I
  | ask y k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, serve_seq, serve_call, behind_bind]
    refine (move_twin I y).bind ?_
    rintro _ ⟨⟨⟨r, u', m⟩, w'⟩, g'⟩ ⟨rfl, e, J⟩
    obtain rfl : m = w'.runs.length := e
    exact ih r J
theorem plain_cut (w : Log (U Q T L n)) : plain (cutLog w) = cutLog (plain w) := by
  simp only [plain, cutLog, List.filter_map]
  congr 3
  funext e; cases e <;> rfl
theorem High.plain {w : Log (U Q T L n)} (h : High u w) : High u (plain w) := fun i k x o l m q => by
  obtain ⟨e, m, d⟩ := List.mem_map.1 m
  rcases e with ⟨_, _, y, _, _⟩ | _ <;> cases d
  obtain ⟨a, c, old, rfl⟩ := h _ _ _ _ _ m q
  exact ⟨a, c, old, rfl⟩
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem readers_twin (win : Goal (heard Q T L n).onBoard α) (hw : ∀ a u w, High u w → logged win a (cutLog w) = logged win a w) (A : Player Q T L n κ σ X α) :
    Twin Eq (readers party win A) (Active.readers win (screened party (taken A))) := by
  unfold readers Active.readers readGame
  refine Twin.bind (Twin.same (P := fun r : Unit × (ℕ → (heard Q T L n).State) × (heard Q T L n).Shared =>
    (r.2.1 = fun _ => (.init, ∅)) ∧ r.2.2.1.2 = .init) ?_) ?_
  · refine EngineWire.Apart.leaves_via ?_ _
    exact EngineWire.Apart.leaves_bind (EngineWire.Apart.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨rfl, rfl⟩
  rintro _ ⟨pub, st, ⟨s, _⟩, z⟩ ⟨rfl, rfl, rfl⟩
  let g : State Q T L n := ⟨⟨pub, C.toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _), ((s, .init), z), .init _, ()⟩
  have I : Holds (σ := σ) 0 ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ g :=
    ⟨fun i => by simp [g, Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, fun _ _ _ _ _ m => by simp [g] at m,
      by simp [g, attempts, Log.Started], nofun⟩
  have c : cut g = ⟨g.log, g.state, opened g.shared.1, g.shared.2⟩ := by
    simp only [cut, cutLog, cutState, g, Set.empty_inter]
    rw [List.filter_eq_self.2 (by simp [low])]
  have := serve_twin (party := party) (A (pub, fun i => if i ∈ C then some ((.init, ∅), .init _) else none)) I
  rw [c] at this
  have e {γ : Type} (p : Prog (Moved Q T L n κ σ X) Moved.Ans (α × γ)) (w : Known T σ) : run (Prod.fst <$> (Prod.fst <$> p).serve (screen party) w) g =
      behind party p w g >>= fun r => pure (r.1.1.1, r.2) := by
    simp only [behind, run, Keyed.raised, via_map, Common.serve_map, Functor.map_map]; rfl
  show Twin _ (_ >>= _) (run (Prod.fst <$> Prog.serve (screen party) (Prod.fst <$> _) _) g >>= _)
  rw [e]
  refine Eq.mpr (congrArg (Twin _ _) (Prog.bind_assoc ..)) (this.bind ?_)
  rintro _ ⟨⟨⟨a, u', _⟩, w'⟩, g'⟩ ⟨rfl, -, J⟩
  show Twin _ ((logged win a (plain (cutLog g'.log))).via _) ((logged win a (plain g'.log)).via _)
  rw [plain_cut, hw a u' _ J.high.plain]
  exact .refl _
theorem unvoided_twin {O K Y Z X' : Type} {RO : O → Type} {π : MoulinUnaided.KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y]
    [AddCommGroup K] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context π κ σ Z) → K) (F : K → X' ⊕ π.Lab → Y × K) (hashed : π.H → X')
    {D D' : MoulinUnaided.Crossed.Reader π κ σ O RO Z K Y} (h : Twin Eq D D') :
    Twin Eq (MoulinUnaided.Crossed.unvoided party F₀ F hashed D) (MoulinUnaided.Crossed.unvoided party F₀ F hashed D') :=
  .draw fun _ => Twin.via _ (Twin.map ((h.served _ _).mono fun _ _ e => e.1))
theorem game_eq (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : game party win A = sided (Q := Q) (readers party win A) := by
  unfold game sided
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with ((_ | (_ | _) | _) | _) | _ <;> rfl
theorem game_eq' (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : Active.game win A = sided (Q := Q) (Active.readers win A) := by
  unfold Active.game sided
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with ((_ | (_ | _) | _) | _) | _ <;> rfl
theorem same_of [AddCommGroup (Octets 32)] (F₀ Ψ) (win : Goal (heard Q T L n).onBoard α) (hw : ∀ a u w, High u w → logged win a (cutLog w) = logged win a w)
    (A : Player Q T L n κ σ X α) : chance party F₀ Ψ win A = Keyed.chance party F₀ Ψ win (taken A) := by
  unfold chance Keyed.chance
  rw [game_eq, game_eq']
  exact Twin.pr (unvoided_twin _ _ _ _ ((readers_twin win hw A).via _)) _
theorem early_cut (a : Forgery τ) (u) (w : Log (heard Q T L n).onBoard) (h : High u w) : logged (Plain.early _) a (cutLog w) = logged (Plain.early _) a w := by
  have pair {i k t y} (nc : ∀ c old, t ≠ .other (.coin c old)) : (cutLog w).Started i k t ∧ (cutLog w).Noted i k y ↔ w.Started i k t ∧ w.Noted i k y :=
    ⟨fun q => ⟨(started_cut.1 q.1).1, (noted_cut.1 q.2).1⟩, fun q => ⟨(h.started nc).2 q.1, noted_cut.2 ⟨q.2, h.low q.1 nc⟩⟩⟩
  have born : (cutLog w).Born a.origin ↔ w.Born a.origin := or_congr_right (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists₂_congr fun _ _ => pair nofun)
  have ans (c r) : (cutLog w).Answered c r ↔ w.Answered c r := exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => pair nofun
  simp only [logged, onLog, Plain.early, Plain.Unsigned, born, ans, corrupt_cut]
omit [Params] in
theorem same : Same := fun _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ Ψ A => same_of F₀ Ψ _ early_cut A
end MoulinBlock.Active.Free
