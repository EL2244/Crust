import Sylvanite.Witness.TokDesk.CodeRun
import Sylvanite.Proof.Impl.Tokens.DeskBuilds
/-! Consistent lists need not look alike: a source that also admits a file with a date and no list tells two builds apart. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option maxRecDepth 8000
namespace Sylvanite.Tok.Desk.Run
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Impl Impl.Tok Impl.Tok.Cl Tok.Client Tok.Whole Pub Un Un.Toy Wh.Toy Tok.Ind Sylvanite.Ind
open Weak (lists feed lim K fine older)

def handing (y : Bytes) (l : y.length ≤ 1000 := by decide) : Reply := { ev := .Bytes (vec y l), fault := none, broken := none, jitter := 0 }

/-- The same source, and a file with a date and no list. -/
def loose : Feed lists := ⟨none, fun h t x => feed.file h t x ∨ vV x = be 8 0⟩

theorem read_nil : readDirectory [] = none := by
  have : (Json.lex []).bind Json.parse = none := by decide +kernel
  rw [readDirectory]; split
  · rcases e : Json.lex [] with _ | ps
    · rfl
    · rw [e] at this; exact (congrArg (Option.filter _) this :)
  · rfl

theorem loose_consistent : Consistent loose 600 86400 K fine 604800 0 := by
  obtain ⟨a, b, c⟩ := Weak.consistent
  have up {p} (r : loose.Reached p) : feed.Reached p := by
    induction r with
    | init => exact .init
    | next x _ ih => exact ih.next x
  refine ⟨a, fun p r n h h' d x δ rest f g j l => f.elim (b p (up r) n h h' d x δ rest · g j l) fun e => ?_, c⟩
  · have s := of_ok (get64_spec _) g
    have v := of_ok (c_read_directory rest) j
    have : bytesV rest.val = [] := by
      have := congrArg List.length (s.2.2.symm.trans ((congrArg bytesV (deref_val x)).trans e))
      simpa [length_be, bytesV] using this
    rw [this, read_nil] at v
    cases v

theorem in_date (y : Bytes) (l) (e : y.take 8 = be 8 0) : InDate 86400 604800 43200 (vec y l) := by
  obtain ⟨o, go, vo⟩ := WP.spec_imp_exists (get64_spec (vec y l).deref)
  have x : bytesV (vec y l).deref.val = y := by rw [deref_val]; exact vec_val ..
  rcases o with _ | ⟨δ, rest⟩
  · have := congrArg List.length x
    have := congrArg List.length e
    simp [length_be, Slice.length] at *; omega
  have : δ.val = 0 := by
    have := congrArg (fun l => beVal (List.take 8 l)) (x.symm.trans vo.2.2)
    rw [List.take_left' (length_be ..), beVal_be _ _ δ.bv.isLt, e] at this
    exact this.symm.trans (by decide)
  exact ⟨_, _, go, by omega, by omega⟩

theorem passes (y : Bytes) (l) (e : y.take 8 = be 8 0) : desk.filed C (Visits.reading 43200 0 0) (.Bytes (vec y l)) = .ok (.Bytes (vec y l)) := by
  have nv : (Visits.reading 43200 0 0).val = 43200 := by decide +kernel
  obtain ⟨v, p, q⟩ := dates C (Visits.reading 43200 0 0) (vec y l) (by simp [C, usual]) (by rw [nv]; simp [C, usual])
  obtain rfl := q.2 (nv ▸ in_date y l e)
  exact p

theorem file_date : file₀.take 8 = be 8 0 := List.take_left' (length_be ..)

theorem goal_eq : Client.plan c₀ 1 0 43200 = goal := by
  simp [till, begun, Client.top, Client.plan, goal, digest, c₀, dg, chal, show K.value = 0x5303 from rfl]

theorem list_full : listing C 0 43200 (handing file₀ file_len) = .ok (some e₀, [117]) := by
  simp only [listing, Desk.handed, handing, C_admitted.2, C_view, passes _ _ file_date, Engine.val_ok, Option.getD_some, goal_eq, Ind.plain, eventV,
    vV_eq, vec_val, BEvent.plain, Event.map, Client.step, orStop, Event.toBytes, if_pos (file_len.trans (by decide : 1000 ≤ maxList)), listed_eq]
  rfl

theorem list_bare : listing C 0 43200 (handing (be 8 0)) = .error .malformed := by
  have bad : L.list (be 8 0) 604800 43200 = .error .malformed := by
    rw [← List.append_nil (be 8 0), list_dated (by decide) (by decide), read_nil]; rfl
  have l : (Client.listed c₀ {} goal [] [] (be 8 0) : Next _ Unit Unit Ind.Stock) = stop {} .malformed := by
    unfold Client.listed; rw [show c₀.window = 604800 from rfl, show goal.now = 43200 from rfl, bad]
  simp only [listing, Desk.handed, handing, C_admitted.2, C_view, passes (be 8 0) _ rfl, Engine.val_ok, Option.getD_some, goal_eq, Ind.plain, eventV,
    vV_eq, vec_val, BEvent.plain, Event.map, Client.step, orStop, Event.toBytes]
  rw [if_pos (by decide)]
  simp only [l, stop]

/-- Both files are in date; one gives a key, the other an error. So `Feed.Alike` does not follow from `Consistent`. -/
theorem loose_unlike : ¬ loose.Alike 600 86400 K fine := fun h => by
  have R : loose.Reached (43200, ()) := .next (.inl 43200) .init
  have timely (y l e) (f : loose.file () 43200 (vec y l)) : loose.Timely 600 C (43200, ()) 43200 (handing y l) :=
    ⟨by decide, by decide, by simp [C, usual], by decide, _, rfl, f, C_admitted.2.symm ▸ passes y l e⟩
  have := h _ _ R .refl C ⟨rfl, rfl⟩ rfl (by decide) (by decide) (by rw [C_admitted.2]; rfl) 0 0 _ _ _ _ rfl
    (timely file₀ file_len file_date (.inl (.inr (vec_val ..)))) (timely (be 8 0) (by decide) rfl (.inr (vec_val ..)))
  rw [list_full, list_bare] at this
  cases this

variable {Q : Type} {R : Q → Type} {M : Model Q R}

/-- A refill up to its list step, where the two files are named. The guess is whether it goes on. -/
noncomputable def probe : Game M lists Bool := do
  let ask (q : Query lists) : Game M lists q.Ans := call (RG := Query.Ans) q
  let _ ← ask (.setup 0 C 0)
  let _ ← ask (.ask (.inl 43200))
  let _ ← ask (.make 0 1 1#u8 (vec []))
  let _ ← ask (.start 1 (vec [0#8]).deref 0)
  let _ ← ask (.go 1 (handing []))
  let o ← ask (.go 1 { handing file₀ file_len with other := vec (be 8 0) })
  pure (o matches some (.read _))

/-- The ideal state at time `t`, with client 0 set up with `C` and object 1 holding the job `j`. -/
def state (t : ℕ) (j : Option Job) : Ideal lists :=
  { clients := Function.update (fun _ => none) 0 (some (C, {})), jobs := Function.update (fun _ => none) 1 j, now := (t, ()) }
/-- A refill of client 0 in phase `p`. -/
def job (p : Phase) (f : Rec → Bool) : Job := { owner := 0, op := 1#u8, site := vec [], used := true, phase := p, began := 43200, shelf := 1, fresh := f }

attribute [local irreducible] C file₀ in
/-- From this source the ideal client shows which file it was given, so `Indistinct.builds` needs more than `Consistent`. -/
theorem builds_differ {Leak Dev} (one : Dev) (short) : let Y := simulation lim 600 86400 K fine 3#u8 one short M Leak
    Y.play loose lim 600 86400 K probe = pure true ∧ Y.play loose lim 600 86400 K (carried 86400 loose 604800 probe) = pure false := by
  intro Y
  have f₁ : loose.file () 43200 (vec file₀ file_len) := .inl (.inr ((vec_val ..).trans (by unfold file₀; rfl)))
  have f₂ : loose.file () 43200 (vec (be 8 0)) := .inr (vec_val ..)
  have d₁ := in_date file₀ file_len file_date
  have d₂ := in_date (be 8 0) (by decide) rfl
  have st : (vec [0#8]).deref.length = 1 ∧ Engine.bv (vec [0#8]).deref = [0#8] ∧ C.cells.length = 1 := by
    have : Engine.bv (vec [0#8]).deref = [0#8] := by simp [Engine.bv, deref_val, vec_val]
    refine ⟨by simpa [Engine.bv] using congrArg List.length this, this, ?_⟩
    have := congrArg (·.cells.length) C_view
    simpa [cfgV, c₀] using this
  have s₁ : ∃ σ, ideal loose lim 600 86400 K Y (.setup 0 C 0) ({ now := (0, lists.init) }, Y.init) = pure (true, state 0 none, σ) :=
    ⟨_, by simp [ideal, Y, simulation, C_fits, C_admitted, C_roomy, state]; rfl⟩
  obtain ⟨σ, s₁⟩ := s₁
  have s₂ : ideal loose lim 600 86400 K Y (.ask (.inl 43200)) (state 0 none, σ) = pure (((state 43200 none).now, fun _ => none), state 43200 none, σ) := by
    simp only [ideal, state, Feed.pass, loose]
    congr 4
    funext n; by_cases e : n = 0
    · subst e; rfl
    · simp only [Function.update_of_ne e, Option.map_none]
  have s₃ : ideal loose lim 600 86400 K Y (.make 0 1 1#u8 (vec [])) (state 43200 none, σ) =
      pure (true, state 43200 (some { owner := 0, op := 1#u8, site := vec [] }), σ) := by simp [ideal, state]
  have s₄ : ideal loose lim 600 86400 K Y (.start 1 (vec [0#8]).deref 0) (state 43200 (some { owner := 0, op := 1#u8, site := vec [] }), σ) =
      pure (some (.read 0), state 43200 (some (job .marks fun _ => false)), σ) := by
    simp [ideal, state, job, Within, lim, Job.start, st, show (vec [0#8]).val.length = 1 from by simpa [Slice.length, deref_val] using st.1]
  have s₅ : ∃ f τ, ideal loose lim 600 86400 K Y (.go 1 (handing [])) (state 43200 (some (job .marks fun _ => false)), σ) =
      pure (some .file, state 43200 (some (job .list f)), τ) := by
    refine ⟨fun r => Phase.marks.reads = some r, (σ.1, Function.update σ.2 1 (σ.2 1)), ?_⟩
    simp [ideal, state, job, handing, Y, simulation, refill, bit, Phase.wants, Phase.Next, Ideal.effect, Phase.swaps, Mem.write, Phase.ctorIdx, Phase.writes]
  obtain ⟨f, τ, s₅⟩ := s₅
  have s₆ (x : Reply) (y) (e : x.ev = .Bytes y) (g : loose.file () 43200 y) (j : x.jitter = 0) {r} (v : listing C 0 43200 x = r) : ∃ u,
      ideal loose lim 600 86400 K Y (.go 1 x) (state 43200 (some (job .list f)), τ) =
        pure (some (match r with | .ok _ => .read 4 | .error e => .fail e), u) := by
    have : loose.Admits (43200, ()) x := by rintro z v; cases e.symm.trans v; exact g
    cases r <;> exact ⟨_, by simp [ideal, state, job, Y, simulation, refill_list, this, j, v]; rfl⟩
  obtain ⟨_, a₁⟩ := s₆ { handing file₀ file_len with other := vec (be 8 0) } _ rfl f₁ rfl list_full
  obtain ⟨_, a₂⟩ := s₆ { handing (be 8 0) with other := vec (be 8 0) } _ rfl f₂ rfl list_bare
  dsimp only [handing] at *
  constructor
  · simp only [Simulation.play, probe, wrap_bind, wrap_call, s₁, s₂, s₃, s₄, s₅, pure_bind, handing, a₁]
    rfl
  · simp only [Simulation.play, carried, probe, wrap_bind, wrap_map, wrap_call, carry, ask_zero, s₁, s₂, s₃, s₄, s₅, pure_bind, map_pure, handing,
      Option.elim, Function.update_self]
    rw [if_pos ⟨rfl, ⟨f₁, d₁⟩, f₂, d₂⟩, a₂]
    rfl

end Sylvanite.Tok.Desk.Run
