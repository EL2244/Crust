import Rime.Proof.OpenSessions.ShapeCount
open Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α : Type} {R : Q → Type} {c : Q → Bool} {a s : ℕ}
theorem spends_true {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Spends c p n fun _ _ => True := Law.calls_iff.1 h
theorem read_calls {h : (x : Pt ℓ W) → Prog Q R x.Ans} (hh : ∀ x, Law.Calls c (h x) a) (st : Stem ℓ W) (x) :
    Law.Calls c (st.read h x) a := by cases st <;> exact hh _
theorem drawn_costs {h : (x : Pt ℓ W) → Kept ℓ W → Prog Q R x.Ans} {f : Bytes → Prog Q R Out} (hh : ∀ x K, Law.Calls c (h x K) a)
    (hf : ∀ y, Law.Calls c (f y) a) {sign} (hs : ∀ i k msg rnd, Law.Calls c (sign i k msg rnd) s) :
    Sim.Costs { drawn h f with sign := sign } c a s :=
  ⟨hh, hf, fun _ _ _ K => Law.calls_map.2 (read_calls (hh · K) ..), hs, fun _ _ => .up (calls_sample _), fun _ _ => calls_sample _,
    fun _ _ _ _ => trivial, calls_sample _, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => eager_calls hf ..⟩
theorem first_calls (n : ℕ) : Law.Calls c (first : Prog Q R (Input ℓ W × State ℓ W)) n := fun _ _ _ _ _ _ => trivial
theorem box_calls {f : Bytes → Prog Q R Out} {draw : Place → Prog Q R (Option (Fin ℓ.K → Pair))} (hf : ∀ y, Law.Calls c (f y) a)
    (hd : ∀ P, Law.Calls c (draw P) s) (x : Tries.Call ℓ) (hx : ¬ x.isOra) (t) :
    Law.Calls c (boxAnswer W f draw x t) (s + ℓ.K * (16 * a)) := by
  obtain ⟨t, won⟩ := t
  cases x
  case f => exact (hx rfl).elim
  case bind =>
    simp only [boxAnswer]; split <;> [skip; trivial]
    refine calls_ite (calls_add (hd _) fun o => ?_) trivial
    rcases o with _ | x
    exacts [trivial, calls_add (m := 0) (calls_each fun _ => steer_calls hf ..) fun _ => trivial]
  all_goals simp only [boxAnswer, Law.calls_map, Tries.answer]
  case tries => split; exact fun _ _ => trivial; trivial
  case deal | load => trivial
  case sign => split; split; trivial; exact fun _ _ _ _ => trivial; trivial
theorem boxLast_calls {f : Bytes → Prog Q R Out} (hf : ∀ y, Law.Calls c (f y) a) (weak o) (t : Tries.State ℓ × Bool) :
    Law.Calls c (boxLast f weak o t) (7 * a) := by
  unfold boxLast
  refine calls_ite trivial ?_
  cases t.1.key with
  | none => trivial
  | some k => exact Law.calls_map.2 (pointOf_calls hf ..)
theorem twice_calls {next : Prog Q R Strings} (h : Law.Calls c next a) (P) : Law.Calls c (twice (ℓ := ℓ) next P) (ℓ.K * (a + a)) := by
  refine Law.calls_map.2 (calls_each fun _ => calls_add h fun x => ?_)
  cases gaussianSample (32 * P.V, 1) (P.V, 1) x with
  | none => exact Law.calls_map.2 h
  | some y => trivial
theorem otherShapes : OtherShapes := by
  refine ⟨fun ℓ W C' => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ => ?_, fun x s h _ => ?_, fun _ _ _ => trivial⟩,
      ⟨fun _ => ?_, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩,
    fun ℓ W weak => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun o s _ => ?_⟩,
      ⟨fun _ _ _ => trivial, fun x s h _ => ?_, fun o s _ => ?_⟩⟩,
    fun G T C' w hw => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_side _ le_rfl | cases h
  · exact spends_true (Law.calls_map.2 (first_calls _))
  · refine spends_true (Law.calls_mono (n := work ℓ * 1 + 0) ?_ (by omega))
    refine answer_calls (drawn_costs (fun _ _ => ?_) (fun _ => ?_) fun i _ _ _ => ?_) C' x h s
    exacts [calls_one _, calls_one _, by split; exacts [calls_call _ le_rfl, trivial]]
  · exact spends_true (Law.calls_map.2 (first_calls _))
  · refine spends_true (Law.calls_mono (n := work ℓ * 0 + 1) ?_ (by omega))
    refine answer_calls (drawn_costs (fun _ _ => ?_) (fun _ => ?_) fun i _ _ _ => ?_) C' x h s
    exacts [calls_call _ le_rfl, calls_call _ le_rfl, by split; exacts [calls_one _, trivial]]
  · obtain ⟨s, won⟩ := s; cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_side _ le_rfl | cases h
  · exact spends_true (Law.calls_mono (box_calls (a := 1) (fun _ => calls_one _)
      (twice_calls (a := 0) (calls_call _ le_rfl)) x h s) (by omega))
  · exact Law.calls_mono (boxLast_calls (a := 1) (fun _ => calls_one _) ..) (by omega)
  · exact spends_true (Law.calls_mono (box_calls (a := 0) (fun _ => calls_call _ le_rfl)
      (twice_calls (a := 1) (calls_one _)) x h s) (by omega))
  · exact Law.calls_mono (boxLast_calls (a := 0) (fun _ => calls_call _ le_rfl) ..) (by omega)
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..) | cases h
  · refine spends_true (Law.calls_mono (calls_via (c := fun _ => true) (k := 1) (n := w) ?_ fun z => ?_) (by omega))
    · cases x <;> simp only [Dealt.answer]
      case s | f => exact (h rfl).elim
      case tries => exact calls_ite (fun _ _ => trivial) trivial
      case deal | load | name => trivial
      case request =>
        split <;> [skip; trivial]
        refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (hw ..) fun y => ?_) (by omega))
        cases y <;> first | exact calls_one _ | exact calls_ite (calls_one _) trivial
    · cases z <;> exact calls_one _
end Rime.Sess
