import MoulinCores.Proof.Engine.Specified.First
import MoulinCores.Proof.Engine.Specified.SecondBound

/-! # First kind on the specified engine: the counts and the bound -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Frame.Supply (Post Port moves onKem kemError kemTerms overKem onDeal dealError dealTerms)
open Run.Stack Enters First.Swap Supplied
open Run.Swap (few_serve few_less onLeft few_aside)
namespace Stack
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C')
  {B α : Type} {RB : B → Type} (N : Counts) (ν : Vec 5 Short → PMF Pair) {Y : Type} {show' : Vec 5 ℤ → PMF Y}
/-- A class of calls, on the moves of the adversary. -/
def onMove (c : Class (B := B) K) : Bytes ⊕ Turn F (K.Post B) → Bool
  | .inr (.draw _) => c.draws | .inr (.start ..) => c.starts | .inr (.engine z) => c.posts z | _ => false
theorem calls_shown (c : Class (B := B) K) {P : Y → Caller K B RB (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls (onMove K c) n) :
    (play panel N ν (ports K B RB) show' P).Calls (onPort K c.mark) n :=
  calls_play panel N ν _ (c := onMove K c) (fun _ _ _ => class_store K c ..) (fun _ _ _ => class_store K c ..) (fun _ _ _ => class_store K c ..)
    (class_result K c) (class_draw K c) (class_start K c) (class_pass K c) h
theorem few_shown {P : Y → Caller K B RB (Bytes × Sig)} {h h' u m n b} (hb : ∀ w, Calls (P w) h h' u m n b) :
    Few (Run.Stack.taken K) b (play panel N ν (ports K B RB) show' P) ∅ := by
  let o : K.Port B → Bool := fun | .top (.inr (.run (.start ..))) => true | _ => false
  let f := onLeft (U := Wire.First.Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (Run.Stack.taken (RB := RB) K))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with (((_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _) | _ | _) | _) | _ <;> first | rfl | cases h
  rw [play_eq]
  refine few_aside _ (few_aside _ fun key w => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) fun _ => e) (hb w).names _)
  let st : Bytes ⊕ Turn F (K.Post B) → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : st c = false) := Few.bind ho
    ((calls_hosting panel N ν (ports K B RB) (o := o) (c := st) (fun _ _ _ => Prog.Calls.call_zero rfl _) (fun _ _ _ => Prog.Calls.call_zero rfl _)
      (fun _ _ _ => Prog.Calls.call_zero rfl _) (fun _ _ => Prog.Calls.call_zero rfl _) (fun _ => Prog.Calls.call_zero rfl _)
      (fun _ _ _ => Prog.Calls.call_one _) (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact Prog.Calls.call_zero rfl _) key c s).mono
      (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with z | z | d | j | ⟨j, x | x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z
  case inr.start.inl =>
    simp only [hosting, turn, common, Frame.turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
    · exact few_less (hk _)
  case inr.start.inr =>
    show Few f b (ite _ _ _ >>= k) S
    rw [if_pos nofun]
    exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl

variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (u v w : ℕ)
/-- The price of a move. -/
def onPosts : Bytes ⊕ Turn F (K.Post B) → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine z) => (4 * u + F.perMove * w) * z.steps.toNat | _ => 4 * u + F.perMove * w
theorem costs_relayed {P : Caller K B RB α} {n} (h : Costs (onPosts K u v w) P n) : Costs (onRun u v w) (relayed K X opens Z P) n := by
  rw [relayed_eq]
  refine fun l _ => Costs.map (Costs.serve ?_ h _)
  have act (z) : Costs (onRun (F := F) (C := C) (C' := C') u v w) (move (.inr (.engine z))) ((4 * u + F.perMove * w) * (isEnter z).toNat) := Costs.call le_rfl
  rintro (z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | _ | z) s
  rotate_left 3
  · simp only [relay, deeper, stack_draw]
    split
    exacts [via_map .. ▸ Costs.map (Costs.call le_rfl), trivial]
  · simp only [relay, deeper, stack_start, via_bind, via_call]
    refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    cases a
    exacts [trivial, via_map .. ▸ Costs.map (costs_moves act (started_quiet K X Z l (fun _ _ => rfl) ..) (started_quiet K X Z l (fun _ h => h) ..))]
  rotate_left 5
  · exact costs_moves act (post_user K X opens Z l z s) (post_enters K X opens Z l z s)
  all_goals exact Costs.map (Costs.call le_rfl)
end Stack
open Stack

theorem idealIsRuns : IdealIsRuns := fun _ _ panel _ _ K X N ν _ _ _ _ opens Z P => ideal_runs panel K X opens Z N ν P

theorem specifiedCalls : SpecifiedCalls := fun p F panel C C' K X N B RB h h' u m n b => by
  refine ⟨fun ν Y show' P hP => ?_, fun opens Z α P hP => ?_⟩
  · have := counted K (G := play panel N ν (ports K B RB) show' P) (u := u) (m := m) (n := n) (b := b)
      (fun | .hashes => 0 | .raw => u | .brings => n | .sends _ => 0 | _ => m) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (few_shown panel K N ν hP)
    · exact ⟨this.1, this.2, fun o q hq => calls_joint K (o := (Class.sends o).mark) (fun _ _ _ => rfl) (calls_shown panel K N ν (.sends o) fun w =>
        (hq w).of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e))⟩
    intro c hc
    refine calls_shown panel K N ν c fun w => ?_
    cases c
    case sends => exact absurd rfl (hc _)
    case hashes => exact (Prog.Calls.none _ 0).of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    case raw => exact (hP w).raw.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    case brings => exact (hP w).starts.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    all_goals exact (hP w).moves.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) e <;> first | exact e | rfl | cases e)
  · have k (u v w) : Costs (onWire u v w) (translate panel N X (relayed K X opens Z P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
      costs_translate panel N X u v w (costs_relayed K X opens Z u v w
        (((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _)).mono
          (by rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | z) <;> simp [Stack.onPosts]) le_rfl))
    refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
    all_goals rintro (z | z | _ | _ | _) <;> simp [onWire]

theorem onSpecified_of (good : ProgramsGood) (runs : OverRuns) (wire : MoulinCores.Wire.First.Joined) (counts : JoinedCounts) (whole : Specified.Whole) :
    OnSpecified := by
  intro p F panel C C' K X N d z h h' u m n b ε a s T ok rings m' ends counted
  obtain ⟨pre, sub⟩ := premises K X good T.1 ok
  obtain ⟨kem, deal⟩ := whole _ K.hash K.streams K.setup ok.setup K.serves X.profile X.matching _ z pre sub K.intake K.form
    { hashes := 0, steps := m, salts := m, tests := m, names := b } u m n
  have last {B : Type} {RB : B → Type} (opens) (Z : K.setup.Simulator B RB) (P : Opened → Caller K B RB (Bytes × Sig)) (hP : ∀ w, Calls (P w) h h' u m n b) :
      Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (play panel N d.draw (ports K B RB) opened P)) ≤
        ends (forging panel K X N opens Z P) ∧ counted (forging panel K X N opens Z P) := by
    have c (w) := (specifiedCalls p F panel C C' K X N B RB h h' u m n b).2 opens Z _ (P w) (hP w)
    rw [idealIsRuns]
    exact ⟨((runs p F panel C C' X N z.k ε T rings).2 _ _).trans ((wire p F.rings panel C C'.1 N).2 d _ _ _ _ ε a s rings T.1.setting.within C'.2 c),
      fun k => ((counts p C C'.1 N _ h' m' k).2 F.rings).2 panel _ c⟩
  clear_value ends counted
  refine ⟨fun W D P q q' hP => ?_, fun D P e q hP => ?_⟩
  · obtain ⟨c₁, c₂, c₃⟩ := (specifiedCalls p F panel C C' K X N _ _ h h' u m n b).1 d.draw _ opened P fun w => (hP w).1
    have x := kem W D _ q q' c₁ c₂ ((c₃ _ q fun w => (hP w).2.1).of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) e <;> exact e))
      ((c₃ _ q' fun w => (hP w).2.2).of_le (by rintro (((_ | _) | _) | _) e <;> exact e))
    have y := last (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onKem, kemError, Frame.Supply.cost, kemTerms, overKem] at x ⊢
    linarith [y.1]
  · obtain ⟨c₁, c₂, c₃⟩ := (specifiedCalls p F panel C C' K X N _ _ h h' u m n b).1 d.draw _ opened P fun w => (hP w).1
    have x := deal D _ e q c₁ c₂ ((c₃ _ e fun w => (hP w).2.1).of_le (by rintro ((_ | _) | _) e <;> exact e))
      ((c₃ _ q fun w => (hP w).2.2).of_le (by rintro ((_ | _) | _) e <;> exact e))
    have y := last Specified.Dealing.Post.opens (Specified.dealtSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onDeal, dealError, Frame.Supply.cost, dealTerms] at x ⊢
    linarith [y.1]

end MoulinCores.Run.First
