import MoulinMajority.Adaptive.Counted.Proof.BankLate
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWave
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
/-! # The replies to looks and moves -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Acts
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open OnBytes.Code (looked moveReply)
variable {G : Setup} {β n : ℕ} {z : Stand G} {w : Val}

/-- The last steps and the public keys, by pointers into the state. -/
theorem watch_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E β n (z : Stand G) w, n < 2 ^ 299 → stand β n z w →
    Ev E w (z.s.runs.map lastStep, z.s.stored.map fun y => (y.1, y.2.1)) looked g (2 ^ 13) :=
  ⟨_, fun E β n z w hn h => by
    have R := (stand_state (ev_id (E := E) h)).place (r' := recorded) 2 fun _ u => u.2.2.2.1
    obtain ⟨adds, p₀, -, -, -, p₄, -⟩ := h.2.1.2.1; have := h.2.1.1.1; have := h.2.1.1.2
    have g : Ev E w () (same (place 0 (place 1 w))) (.comp (placeCode 0) (placeCode 1)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g' : Ev E w () (same (place 2 (place 1 w))) (.comp (placeCode 2) (placeCode 1)) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₃ := Ev.caseOption (·.map fun y : Party G × KeyInfo × Vals => (y.1, y.2.1)) (r' := maybe (Cost.both cnt record))
      (use2 R (ev (0 : ℕ)) fun _ _ q q' => (recAt_made G).spec E 1 z.s.stored 0 _ _ q q' (by omega)) evNone fun y => (ev (y.a.1, y.a.2.1)).some
    refine (ev_five (part (x := ()) (r := same _) 0 rfl g) (part (x := ()) (r := same _) 4 rfl g) (part (x := ()) (r := same _) 0 rfl g') g₃
      (part (x := ()) (r := same _) 1 rfl g') ?_).le (by decide +kernel)
    rintro _ _ _ _ _ rfl rfl rfl q rfl
    refine ⟨_, _, _, _, _, rfl, by rw [p₀, List.length_map]; exact cnt_of (by omega), fun i x e => ?_,
      by rw [h.2.1.2.2.2.1.1, List.length_map]; exact cnt_of (by omega), by rwa [List.head?_map, List.head?_eq_getElem?], fun i y e => ?_⟩
    · have := p₄ i
      rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨a, e, rfl⟩ := e; simp only [e] at this; exact this
    · have := h.2.1.2.2.2.1.2.1 i
      rw [Option.mem_def, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨a, e, rfl⟩ := e; simp only [e] at this; exact ⟨this.2.1, this.2.2.1⟩, Sized.out.trans (by decide +kernel)⟩

/-- The moves to which a party answers. -/
def Spoken : Move G → Prop | .look | .online .look | .online (.ora _) => False | _ => True
/-- A start that is answered has a fit task, and a signing session that opens has few attempts. -/
theorem reply_leaves (h : stand β n z w) {x : Move G} (hx : Spoken x) : Leaves (fun y => ∀ u, heard β n (z.w, z.s) x y.1 u →
    moveReply x (OnBytes.Stored.masked (.move x) z y.1) u) (Stored.answer (.move x) z) := by
  let _ := Bad.of z.fallen
  match x, hx with
  | .reply .., _ | .online (.next ..), _ => exact .of_forall (fun _ _ => id) _
  | .abort c, _ => exact .of_forall (fun y _ => by cases y.1 <;> exact id) _
  | .start j t, _ =>
    refine .map _ ?_
    rw [begin_eq]
    change Leaves _ (pure (ite .., _))
    split_ifs with e
    exacts [fun _ p => ⟨p, fun _ _ => ⟨e.1, mem_seats.2 (mem_sdiff.1 e.2.1).1⟩⟩, fun _ p => ⟨p, nofun⟩]
  | .online (.sign c ts msg), _ =>
    refine .map _ ?_
    rw [open_eq]
    obtain ⟨adds, -, p, -⟩ := h.2.1.2.1
    have p := p c
    rcases e : z.s.runs[c]? with _ | a; · exact fun _ p => ⟨p, nofun⟩
    simp only [e, Option.elim_some] at p ⊢
    rcases e' : a.result with _ | _ | b; iterate 2 exact fun _ p => ⟨p, nofun⟩
    simp only [Option.join_some, Option.elim_some]
    split_ifs with o; swap; · exact fun _ p => ⟨p, nofun⟩
    have q := p.2.2.2.2.2.2.2.1
    rw [show (less adds a).result = _ from e'] at q
    have lt τ m := image_lt q.2.2 (o.2.2 τ m)
    exact .of_forall (fun _ _ p => ⟨p, fun _ _ => ⟨few_tries o.2.1 lt, lt⟩⟩) _
end MoulinMajority.Adaptive.Code.Acts
