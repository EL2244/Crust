import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
import ExactSeeds.SlotBatch.Proof.Joined.UsableMoved
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
/-! What a call under a key moves, and when it reads the points on the key. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Glass
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front memory)
open SeedEngine.Setting (Call)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Guess (leaves_via)

section Within
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {A : (c : Q) → R c → Prop} {P : α → Prop}
/-- The program makes calls of the class `ok` only, and on answers that meet `A` its result meets `P`. -/
def Within (ok : Q → Prop) (A : (c : Q) → R c → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Within ok A P (k b)
  | .ask c k => ok c ∧ ∀ r, A c r → Within ok A P (k r)
theorem Within.serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hk : ∀ c s, ok c → I s → Leaves (fun r => A c r.1 ∧ I r.2) (k c s)) {p : Prog Q R α} (h : Within ok A P p) {s : σ} (i : I s) :
    Leaves (fun r => P r.1 ∧ I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, i⟩
  | draw l f ih => exact fun b => ih b (h b) i
  | ask c f ih => exact leaves_bind (hk c s h.1 i) fun r hr => ih r.1 (h.2 r.1 hr.1) hr.2
theorem Within.of_quiet {o : Q → Bool} (ho : ∀ c, o c = false → ok c) {p : Prog Q R α} (q : p.Calls o 0) (l : Leaves P p) :
    Within ok A P p := by
  induction p with
  | ret a => exact l
  | draw d f ih => exact fun b => ih b (q b) (l b)
  | ask c f ih =>
    have e : o c = false := by have := q.1; cases ox : o c <;> simp_all
    exact ⟨ho c e, fun r _ => ih r (by simpa using q.2 r) (l r)⟩
theorem Within.left {Z : Type} {V : Z → Type} {ok' : Q ⊕ Z → Prop} {A' : (c : Q ⊕ Z) → Two R V c → Prop}
    (h₁ : ∀ c, ok c → ok' (.inl c)) (h₂ : ∀ c r, A' (.inl c) r → A c r) {p : Prog Q R α} (h : Within ok A P p) :
    Within ok' A' P (p.via fun c => call (R := Two R V) (.inl c)) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask c f ih => exact ⟨h₁ c h.1, fun r a => ih r (h.2 r (h₂ c r a))⟩
end Within

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams}

/-- The party that a call is for. -/
def whose : J.Calls → Option G.H
  | .inl _ => none
  | .inr x => x.party
def Names : J.Calls → Prop
  | .inr (.fix ..) => True
  | _ => False
/-- A call moves its party alone, or it names the known streams. -/
def Frame (c : J.Calls) (st st' : J.State) : Prop :=
  (∀ j, whose c ≠ some j → st'.party j = st.party j) ∧ (st'.known = st.known ∨ (Names c ∧ st.known = none)) ∧
    (Names c → st'.known ≠ none)
theorem frame_same {c : J.Calls} {st : J.State} (n : ¬ Names c) : Frame c st st := ⟨fun _ _ => rfl, .inl rfl, (absurd · n)⟩
theorem frame_put {c : J.Calls} {st : J.State} {i p} (n : ¬ Names c) (w : whose c = some i) : Frame c st (st.put i p) :=
  ⟨fun j h => update_of_ne (by rintro rfl; exact h w) _ _, .inl rfl, (absurd · n)⟩
theorem host_frame (c : J.Calls) (st : J.State) : Leaves (fun r => Frame c st r.2) (host H C a s streams c st) := by
  have any {α : Type} (p : J.Code α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
  have fin {c : J.Calls} {i b B out} (n : ¬ Names c) (w : whose c = some i) :
      Leaves (fun r => Frame c st r.2) (ends H C a s st i b B out) := leaves_then fun _ => frame_put n w
  have act {c : J.Calls} {i x} (n : ¬ Names c) (w : whose c = some i) :
      Leaves (fun r => Frame c st r.2) (acts H C a s streams st i x) := leaves_map (any _) fun _ _ => frame_put n w
  have wait {c : J.Calls} {d : Prop} [Decidable d] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)} (n : ¬ Names c)
      (hk : ∀ B, Leaves (fun r => Frame c st r.2) (k B)) :
      Leaves (fun r => Frame c st r.2) (if d then y.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split
    · cases y
      exacts [frame_same n, hk _]
    · exact frame_same n
  rcases c with (z | z) | x
  · exact leaves_map (any _) fun _ _ => frame_same id
  · exact leaves_map (any _) fun _ _ => frame_same id
  cases x <;> simp only [host]
  case fix =>
    split
    · rename_i k
      exact leaves_map (any _) fun _ _ => ⟨fun _ _ => rfl, .inr ⟨trivial, k⟩, fun _ => nofun⟩
    · rename_i k
      exact ⟨fun _ _ => rfl, .inl rfl, fun _ => k⟩
  case draw => exact leaves_then fun o => by cases o; exacts [frame_same id, frame_put id rfl]
  case start i x =>
    cases J.request x _ _
    · exact frame_same id
    · refine leaves_then fun _ => ?_
      split
      · exact leaves_then fun o => by rcases o with _ | ⟨_, _⟩; exacts [frame_same id, frame_put id rfl]
      · exact frame_same id
  case join => exact wait id fun B => leaves_then fun o => by cases o; exacts [fin id rfl, frame_same id, frame_same id]
  case round => exact wait id fun B => leaves_then fun o => by cases o; exacts [fin id rfl, frame_same id, frame_same id]
  case verdict => exact wait id fun B => leaves_then fun _ => leaves_then fun _ => fin id rfl
  case fail => exact wait id fun B => fin id rfl
  case run i r =>
    cases own _ r
    · exact frame_same id
    · simp only [Option.elim]
      split_ifs
      exacts [act id rfl, frame_same id]
  case closeAttempt i x => cases item _ x; exacts [frame_same id, act id rfl]
  case drop i k x => cases item _ x; exacts [frame_same id, act id rfl]
  all_goals exact act id rfl

/-- The party has no batch and no run. -/
def Blank (p : J.Party) : Prop := p.books = [] ∧ p.sights = [] ∧ p.mind.runs = []
/-- The calls that an engine takes before the streams are named, and its answers. -/
def early : J.E.Call ⊕ G.Hash → Prop
  | .inl (.hash _) | .inl (.draw _) | .inl (.start ..) | .inr _ => True
  | _ => False
def refusing : (c : J.E.Call ⊕ G.Hash) → Two (Call.Ans J.E) Engine.Hash.Ans c → Prop
  | .inl (.draw _), r => r = none
  | .inl (.start ..), r => r = none
  | _, _ => True
theorem acts_blank {st : J.State} (b : ∀ j, Blank (st.party j)) {i x} (hx : Acting i x) :
    Within early refusing (fun r => ∀ j, Blank (r.2.party j)) (acts H C a s streams st i x) := by
  refine .of_quiet (o := onEngine fun _ => true) (fun c h => ?_) (quiet_acts ..) (leaves_mono (leaves_acts hx) ?_)
  · rcases c with c | c
    exacts [(nomatch h), trivial]
  rintro ⟨_, _⟩ ⟨mind, sights, rfl, f, t⟩
  have e : mind.runs = [] := by
    rcases f with f | ⟨r, -, may, -⟩
    · exact List.length_eq_zero_iff.1 (by rw [f.length, (b i).2.2]; rfl)
    · obtain ⟨-, -, -, -, some, -, -, -, -, -, ⟨_, -, from'⟩, -⟩ := may
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ some
      obtain ⟨B, hB, -⟩ := from' y (List.mem_append_left _ hy)
      simp [alone, Party.mem, (b i).1] at hB
  have := (t ⟨by rw [(b i).2.1, (b i).2.2]; rfl, fun n _ _ h => by simp [(b i).2.1] at h⟩).1
  exact put_all (P := fun _ p => Blank p) b ⟨(b i).1, List.length_eq_zero_iff.1 (by rw [this, e]; rfl), e⟩
theorem host_blank {st : J.State} (b : ∀ j, Blank (st.party j)) (c : J.Calls) (n : ¬ Names c) :
    Within early refusing (fun r => ∀ j, Blank (r.2.party j)) (host H C a s streams c st) := by
  have wait {d : Prop} [Decidable d] {i : G.H} {n : ℕ} {k : J.Book → J.Code (J.Answer × J.State)} :
      Within early refusing (fun r => ∀ j, Blank (r.2.party j))
        (if d then (st.party i).books[n]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    rw [(b i).1]
    split <;> exact b
  rcases c with (z | z) | x
  · exact ⟨trivial, fun _ _ => b⟩
  · exact ⟨trivial, fun _ _ => b⟩
  cases x <;> simp only [host]
  case fix => exact absurd trivial n
  case draw => exact ⟨trivial, by rintro _ rfl; exact b⟩
  case start i x =>
    cases J.request x _ _ with
    | none => exact b
    | some r =>
      have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
      simp only [Option.elim_some]
      rw [l, rules_join, pure_bind]
      split_ifs
      · exact ⟨trivial, by rintro _ rfl; exact b⟩
      · exact b
  case join => exact wait
  case round => exact wait
  case verdict => exact wait
  case fail => exact wait
  case run i r =>
    cases own _ r
    · exact b
    · simp only [Option.elim]
      split_ifs
      exacts [acts_blank b (by exact rfl), b]
  case closeAttempt i x => cases item _ x; exacts [b, acts_blank b (by exact rfl)]
  case drop i k x => cases item _ x; exacts [b, acts_blank b (by exact rfl)]
  all_goals exact acts_blank b (by exact rfl)

section On
variable {Q : Type} {R : Q → Type} {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {pk : Online.Key} {key key' : G.H → G.Wires} {read : J.State → G.H → G.Sight → Prog Q R G.Streams}
/-- The three acts of a run. -/
def Runs : J.Calls → Prop
  | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => True
  | _ => False
theorem hostOn_other {c : J.Calls} (n : ¬ Runs c) (st : J.State) : hostOn lift H C pk key read c st =
    (host H C pk.1 (standIn pk.2) (fun _ _ => Classical.arbitrary _) c st).via lift := by
  rcases c with c | x
  · rfl
  · cases x <;> first | rfl | exact absurd trivial n
theorem hostOn_frame (c : J.Calls) (st : J.State) : Leaves (fun r => Frame c st r.2) (hostOn lift H C pk key read c st) := by
  by_cases n : Runs c
  · have any {α : Type} (p : Prog Q R α) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
    rcases c with c | x
    · exact n.elim
    cases x <;> simp only [Runs] at n <;> simp only [hostOn]
    case run i r =>
      cases own _ r
      · exact frame_same id
      · simp only [Option.elim]
        split_ifs
        exacts [leaves_map (any _) fun _ _ => frame_put id rfl, frame_same id]
    all_goals exact leaves_map (any _) fun _ _ => frame_put id rfl
  · rw [hostOn_other n]; exact leaves_via (host_frame c st) _
theorem rules_idle {i : G.H} {reqs p} {r : RunReq Γ.N} (e : r.attempts = []) :
    rules (J := J) H C a s i reqs (.start i r) p = pure (.refused, p) := by
  simp only [rules, memory]
  rw [if_neg fun h => h.2.2.2.2.2.1 e]
  rfl
/-- A party with no batch and no run refuses the acts of a run. -/
theorem hostOn_blank {c : J.Calls} (n : Runs c) {st : J.State} (b : ∀ i ∈ whose c, Blank (st.party i)) :
    ∃ o st', hostOn lift H C pk key read c st = pure (o, st') ∧ hostOn lift H C pk key' read c st = pure (o, st') ∧
      ∀ j, Blank (st.party j) → Blank (st'.party j) := by
  have keep (i : G.H) (j) (h : Blank (st.party j)) :
      Blank ((st.put i { st.party i with mind := (st.party i).mind, sights := (st.party i).sights }).party j) := by
    rwa [show st.put i _ = st from congrArg (State.mk _) (update_eq_self _ _)]
  rcases c with c | x
  · exact n.elim
  cases x <;> simp only [Runs] at n
  case run i r =>
    obtain ⟨e, -⟩ := b i rfl
    simp only [hostOn]
    cases o : own (st.party i).books r with
    | none => exact ⟨_, _, rfl, rfl, fun _ h => h⟩
    | some r' =>
      have z : r'.attempts = [] := by
        rw [e] at o
        cases l : r.attempts with
        | nil =>
          simp only [own, l, List.mapM_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff,
            Option.some.injEq] at o
          obtain ⟨_, -, rfl⟩ := o
          rfl
        | cons y l' => simp [own, l, item, byDigest] at o
      simp only [Option.elim_some]
      split_ifs
      swap
      · exact ⟨_, _, rfl, rfl, fun _ h => h⟩
      refine ⟨.refused, _, ?_, ?_, keep i⟩ <;>
      · simp only [front, sideOn, rules_idle z, via_pure, pure_bind, ite_self]
        rfl
  case approved i _ _ =>
    obtain ⟨-, e, -⟩ := b i rfl
    refine ⟨.refused, _, ?_, ?_, keep i⟩ <;>
    · simp only [hostOn, front, Party.mem, e, List.getElem?_nil]
      rfl
  case reply i _ _ _ =>
    obtain ⟨-, e, -⟩ := b i rfl
    refine ⟨.refused, _, ?_, ?_, keep i⟩ <;>
    · simp only [hostOn, front, Party.mem, e, List.getElem?_nil]
      rfl
theorem hostOn_key {c : J.Calls} {st : J.State} (h : ∀ i ∈ whose c, key i = key' i ∨ Blank (st.party i)) :
    hostOn lift H C pk key read c st = hostOn lift H C pk key' read c st := by
  by_cases n : Runs c
  · by_cases b : ∀ i ∈ whose c, Blank (st.party i)
    · obtain ⟨_, _, e, e', -⟩ := hostOn_blank (lift := lift) (H := H) (C := C) (pk := pk) (key := key) (key' := key') (read := read) n b
      rw [e, e']
    · have side (i) (hi : whose c = some i) : sideOn lift H C pk key read st i = sideOn lift H C pk key' read st i := by
        have : key i = key' i := (h i hi).resolve_right fun k => b fun j hj => Option.some.inj (hi.symm.trans hj) ▸ k
        simp only [sideOn, this]
      rcases c with c | x
      · exact n.elim
      cases x <;> simp only [Runs] at n <;> simp only [hostOn, side _ rfl]
  · rw [hostOn_other n, hostOn_other n]
end On
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Glass
