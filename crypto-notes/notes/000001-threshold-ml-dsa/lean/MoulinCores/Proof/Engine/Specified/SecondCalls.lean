import MoulinCores.Proof.Engine.Specified.Second
import MoulinCores.Proof.Engine.Specified.Counts

/-! # Second kind on the specified engine: the counts of calls -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Run.Frame Frame.Supply Enters Swap
namespace Stack
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (N : Counts) {ν : Vec 5 Short → PMF Pair}
theorem shown_eq {Q Z β : Type} {A : Q → Type} {B' : Z → Type} (E : Ports F C C' Q A Z β B') (P : Opened → F.Player Z β B' (Bytes × Sig)) :
    playShown ν N E P = aside (fun _ => unif Out) (aside Wire.Table.law do
      let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
      let r ← (P w).serve (hosting ν N E key) {}
      pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)) := by
  unfold playShown
  congr! 7
theorem same_joint {G G' : Prog (K.Port B) (Port.Ans RB) α} (e : G.Same G') : (K.joint G).Same (K.joint G') := (e.serve _ _).map _
/-- A class of calls, on the moves of the adversary. -/
def onMove (c : Class (B := B) K) : Bytes ⊕ F.Turn (K.Post B) → Bool
  | .inr (.draw _) => c.draws | .inr (.start ..) => c.starts | .inr (.engine z) => c.posts z | _ => false
theorem calls_shown (c : Class (B := B) K) {P : Opened → K.Player B RB (Bytes × Sig)} {n} (h : ∀ w, (P w).Calls (onMove K c) n) :
    (playShown ν N (K.ports B RB) P).Calls (onPort K c.mark) n := by
  rw [shown_eq]
  exact calls_aside _ (calls_aside _ (Prog.Calls.sample_bind fun key => Prog.Calls.sample_bind fun w => Prog.Calls.bind_le (a := 1 * n) (b := 0)
    (Prog.Calls.serve (calls_hosting N _ (c := onMove K c) (fun _ _ _ => class_store K c ..) (class_result K c) (class_draw K c) (class_start K c)
      (class_pass K c) _) (h _) _)
    (fun r => Prog.Calls.bind_le (Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) (fun _ => Prog.Calls.pure _ 0) le_rfl) (by omega)))
theorem few_shown {P : Opened → K.Player B RB (Bytes × Sig)} {h h' u m n b} (hb : ∀ w, Calls (P w) h h' u m n b) :
    Few (taken K) b (playShown ν N (K.ports B RB) P) ∅ := by
  let o : K.Port B → Bool := fun | .top (.inr (.run (.start ..))) => true | _ => false
  let f := onLeft (U := Wire.Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) (taken (RB := RB) K))
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with (((_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _) | _ | _) | _) | _ <;> first | rfl | cases h
  rw [shown_eq]
  refine few_aside _ (few_aside _ fun key w => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) fun _ => e) (hb w).names _)
  let st : Bytes ⊕ F.Turn (K.Post B) → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : st c = false) := Few.bind ho
    ((calls_hosting N (ν := ν) (K.ports B RB) (o := o) (c := st) (fun _ _ _ => Prog.Calls.call_zero rfl _)
      (fun _ _ => Prog.Calls.call_zero rfl _) (fun _ => Prog.Calls.call_zero rfl _) (fun _ _ _ => Prog.Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact Prog.Calls.call_zero rfl _) key c s).mono (by rw [h]; rfl)) fun r => few_less (hk r)
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  case inr.start.inl =>
    simp only [hosting, turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
  case inr.start.inr => exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl

variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (u v w : ℕ)
/-- The price of a move. -/
def onPosts : Bytes ⊕ F.Turn (K.Post B) → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine z) => (4 * u + F.perMove * w) * z.steps.toNat | _ => 4 * u + F.perMove * w
theorem costs_through {P : K.Player B RB α} {n} (h : Costs (onPosts K u v w) P n) : Costs (onRun u v w) (K.through X opens Z P) n := by
  rw [through_eq]
  refine fun l _ => Costs.map (Costs.serve ?_ h _)
  have act (z) : Costs (onRun (F := F) (C := C) (C' := C') u v w) (move (.inr (.engine z))) ((4 * u + F.perMove * w) * (isEnter z).toNat) := Costs.call le_rfl
  rintro (z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | z) s
  rotate_left 3
  · simp only [relay, down, stack_draw]
    split
    exacts [via_map .. ▸ Costs.map (Costs.call le_rfl), trivial]
  · simp only [relay, down, stack_start, via_bind, via_call]
    refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    cases a
    exacts [trivial, via_map .. ▸ Costs.map (costs_moves act (started_quiet K X Z l (fun _ _ => rfl) ..) (started_quiet K X Z l (fun _ h => h) ..))]
  rotate_left 3
  · exact costs_moves act (post_user K X opens Z l z s) (post_enters K X opens Z l z s)
  all_goals exact Costs.map (Costs.call le_rfl)
/-- The premises of the specified engine. -/
theorem premises (good : ProgramsGood) {z} (J : Joined X z.k) (ok : K.Ok X z) :
    Specified.Premises K.streams X.profile X.matching (F.hidden C C') z ∧ ∀ U ∈ F.hidden C C', (F.setting C C').corrupt ⊆ U.1 :=
  ⟨⟨J.setting, (good p F C C' X J.profile J.frame J.rules J.setting.within).1, J.fields.1, fun c _ => J.fields.2 c, .inl ok.link, ok.reads, ok.timed, ok.enough, ok.most,
    mem_singleton_self _⟩, fun _ hU => mem_singleton.1 hU ▸ J.setting.within⟩
end Stack

end MoulinCores.Run
