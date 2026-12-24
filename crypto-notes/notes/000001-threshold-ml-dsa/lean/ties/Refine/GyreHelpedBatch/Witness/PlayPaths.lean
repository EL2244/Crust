import Refine.GyreHelpedBatch.Proof.Play.Model
import Refine.GyreHelped.Witness.Paths
import GyreHelped.Engine.Witness.Relay.Wins
import GyreHelped.Engine.Witness.Relay.Tables
/-! # Paths of the game on the code, on fixed answers of the private oracles -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {O : Oracles} {key : Keys c} {α β : Type}

/-- One answer for each private oracle. -/
abbrev Fixed (c : Scene) := (x : Oracle c.p lock) → Raw x
/-- Every path, on the answers `F` and on draws inside their supports, ends in a value that meets `Φ`. -/
def All (F : Fixed c) : Run' c α → (α → Prop) → Prop
  | .ret a, Φ => Φ a
  | .draw l k, Φ => ∀ x ∈ l.support, All F (k x) Φ
  | .ask (.inl e) _, _ => e.elim
  | .ask (.inr z) k, Φ => All F (k (F z)) Φ
variable {F : Fixed c}
theorem All.mono {q : Run' c α} {Φ Ψ : α → Prop} (h : All F q Φ) (i : ∀ a, Φ a → Ψ a) : All F q Ψ := by
  induction q with
  | ret a => exact i a h
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]
theorem all_bind {q : Run' c α} {f : α → Run' c β} {Φ : β → Prop} : All F (q >>= f) Φ ↔ All F q fun a => All F (f a) Φ := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun x _ => ih x
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]
theorem all_pure {a : α} {Φ : α → Prop} : All F (pure a) Φ ↔ Φ a := Iff.rfl
/-- The model's answers. -/
def cooked (F : Fixed c) : Engine.Witness.Fix c.p lock := fun x => cook x (F x)
theorem all_lift {q : Host c α} {Φ : α → Prop} : All F (q.via lift) Φ ↔ Goes (cooked F) q Φ := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun x _ => ih x
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]
theorem raw_support (x : Oracle c.p lock) (v : Raw x) : v ∈ (Raw.law x).support := by
  cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- Such a path has a positive chance. -/
theorem All.can {q : Run' c α} {Φ : α → Prop} (h : All F q Φ) (T : Tab c) (hT : ∀ x v, T x = some v → v = F x) :
    ∃ a T', Φ a ∧ Can (a, T') (q.serve (keeps Raw.law) T) := by
  induction q generalizing T with
  | ret a => exact ⟨a, T, h, .pure rfl⟩
  | draw l k ih =>
    obtain ⟨x, hx⟩ := l.support_nonempty
    obtain ⟨a, T', h1, h2⟩ := ih x (h x hx) T hT
    exact ⟨a, T', h1, Can.bind (p := sample l) (.sample hx) h2⟩
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    cases e : T z with
    | some v =>
      obtain rfl := hT z v e
      obtain ⟨a, T', h1, h2⟩ := ih _ h T hT
      refine ⟨a, T', h1, Can.bind (p := keeps Raw.law (.inr z) T) (a := (F z, T)) ?_ h2⟩
      simp only [keeps, e]; exact .pure rfl
    | none =>
      obtain ⟨a, T', h1, h2⟩ := ih _ h (update T z (some (F z))) fun x v hv => by
        by_cases s : x = z
        · subst s; rw [update_self] at hv; exact (Option.some.inj hv).symm
        · rw [update_of_ne s] at hv; exact hT x v hv
      refine ⟨a, T', h1, Can.bind (p := keeps Raw.law (.inr z) T) (a := (F z, update T z (some (F z)))) ?_ h2⟩
      simp only [keeps, e]
      exact Can.bind (p := sample _) (.sample (raw_support z _)) (.pure rfl)

/-- Every path of the forger's program against the game's host. -/
def Plays (O : Oracles) (key : Keys c) (F : Fixed c) (ω : Table c.p lock) (q : Prog (Ask c) Ask.Reply α) (st : State c)
    (Φ : α → State c → Prop) : Prop := All F (q.serve (host O key ω) st) fun r => Φ r.1 r.2
variable {ω : Table c.p lock} {st : State c}
theorem Plays.bind {q : Prog (Ask c) Ask.Reply α} {f : α → Prog (Ask c) Ask.Reply β} {Φ Ψ} (h : Plays O key F ω q st Φ)
    (h' : ∀ a st', Φ a st' → Plays O key F ω (f a) st' Ψ) : Plays O key F ω (q >>= f) st Ψ := by
  unfold Plays; rw [serve_bind', all_bind]; exact h.mono fun r hr => h' _ _ hr
theorem Plays.mono {q : Prog (Ask c) Ask.Reply α} {Φ Ψ} (h : Plays O key F ω q st Φ) (i : ∀ a st', Φ a st' → Ψ a st') :
    Plays O key F ω q st Ψ := All.mono h fun _ hr => i _ _ hr
theorem plays_pure {a : α} {Φ} (h : Φ a st) : Plays O key F ω (pure a) st Φ := h
def request (a : Ask c) : Prog (Ask c) Ask.Reply a.Reply := call (R := Ask.Reply) a
theorem plays_request {a : Ask c} {Φ} (h : All F (host O key ω a st) fun r => Φ r.1 r.2) : Plays O key F ω (request a) st Φ :=
  (all_bind (q := host O key ω a st) (f := fun r => pure (r.1, r.2))).2 h

/-- What follows the moves of a request. -/
def rest (O : Oracles) (key : Keys c) (ω : Table c.p lock) (a : Ask c) (st : State c) (g : F11) (y : (a.Reply × Hint c × Book c) × Rec c) :
    Run' c (a.Reply × State c) :=
  if y.1.2.1 matches .skip then pure (y.1.1, { st with book := y.1.2.2, record := y.2 }) else do
    let O' ← ideal O key ω g a.signer y.1.2.1
    pure <| match some? fun z => @act c key (calls O') ω y.2 y.1.2.1 a st.code = ok z with
      | some (some v', x) => (v', ⟨y.1.2.2, y.2, x, st.failed ∨ a.answers v' ≠ a.answers y.1.1⟩)
      | some (none, x) => (y.1.1, ⟨y.1.2.2, y.2, x, st.failed⟩)
      | none => (y.1.1, ⟨y.1.2.2, y.2, st.code, True⟩)
theorem all_host {a : Ask c} {Φ} (h : ∀ g, Goes (cooked F) ((shim O key a st.book).serve (answerAt g ω) st.record)
    fun y => All F (rest O key ω a st g y) Φ) : All F (host O key ω a st) Φ :=
  fun g _ => (all_bind (f := rest O key ω a st g)).2 (all_lift.2 (h g))

/-- The table that holds all answers. -/
def full (F : Fixed c) : Tab c := fun x => some (F x)
theorem under_of_can {q : Host c α} {a} (h : Engine.Witness.Can (cooked F) q a) : Under (full F) q a := by
  induction q with
  | ret b => exact h
  | draw l k ih => exact let ⟨x, _, h⟩ := h; ⟨x, ih x h⟩
  | ask z k ih => rcases z with e | z; exacts [e.elim, ⟨F z, rfl, ih _ h⟩]

/-! ## Free moves -/

def nothing : (mv : Move c.p lock) → mv.Reply
  | .coin _ | .oracle _ => 0
  | .start .. | .keygen .. | .nonce _ | .round1 .. | .round2 .. | .round3 .. => none
  | .accept .. | .receive .. => false
  | .handoff .. | .join .. | .deal .. | .take .. | .send _ | .shown .. | .echo _ | .pass _ | .lists .. | .sealed .. | .toss _ => []
/-- A move of the model as a request. -/
def pass (mv : Move c.p lock) : Prog (Ask c) Ask.Reply mv.Reply := if h : Free mv then request (.model ⟨mv, h⟩) else pure (nothing mv)
def bound (mv : Move c.p lock) : Bool := decide ¬ Free mv
/-- No party of the crate exists yet, no call failed, and the book knows who stored a key. -/
structure Quiet (O : Oracles) (key : Keys c) (F : Fixed c) (ω : Table c.p lock) (st : State c) : Prop where
  good : Good O key ω (full F) st.book st.record st.code
  book : st.book = { (Book.empty : Book c) with stored := st.book.stored }
  code : st.code = ⟨fun _ => none, fun _ _ => none⟩
  fine : ¬ st.failed
  stored : ∀ y ∈ st.record.accepted, (y.1, y.2.1) ∈ st.book.stored
theorem answerAt_free {mv : Move c.p lock} (h : Free mv) (g s) : answerAt g ω mv s = answer H GyreHelped.expand slots ω mv s := by
  cases mv <;> first | rfl | exact h.elim
theorem accepted_free {mv : Move c.p lock} (f : Free mv) (n : ∀ i r rc, mv ≠ .receive i r rc) (s : Rec c) :
    Leaves (fun y => y.2.accepted = s.accepted) (answer (Q := W.Q) (R := W.R) H GyreHelped.expand slots ω mv s) := by
  have proc (mv) {n} (hn : Sum.isRight n = true) : Leaves (fun y => y.2.accepted = s.accepted)
      (procStep (Q := W.Q) (R := W.R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s) := by
    obtain ⟨n, rfl⟩ := Sum.isRight_iff.1 hn
    unfold procStep
    dsimp only
    split
    · split
      · refine leaves_map _ (leaves_all _ fun y => ?_)
        dsimp only
        split <;> (try split_ifs) <;> rfl
      · split
        · show (_ : _ × Rec c).2.accepted = _
          split_ifs <;> rfl
        · rfl
    · rfl
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => rfl)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => rfl)
  | keygen x r => show (_ : _ × Rec c).2.accepted = _; split_ifs <;> rfl
  | receive i r rc => exact absurd rfl (n i r rc)
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact proc _ f
  | _ => exact f.elim
theorem plays_free {q : Prg c.p lock α} (hq : q.Calls bound 0) {Φ} (h : Must (cooked F) H GyreHelped.expand slots ω q st.record Φ)
    (hs : Quiet O key F ω st) : Plays O key F ω (q.via pass) st fun a st' => Φ a st'.record ∧ Quiet O key F ω st' := by
  induction q generalizing st with
  | ret a => exact ⟨h, hs⟩
  | draw l k ih => exact fun x hx => ih x (hq x) (h x hx) hs
  | ask mv k ih =>
    have f : Free mv := by have := hq.1; simpa [bound] using this
    refine Plays.bind (q := pass mv) (Φ := fun v st' => Must (cooked F) H GyreHelped.expand slots ω (k v) st'.record Φ ∧ Quiet O key F ω st') ?_
      fun v st' hv => ih v (by simpa using hq.2 v) hv.1 hv.2
    rw [pass, dif_pos f]
    refine plays_request (all_host fun g => ?_)
    have good {v k' s'} (u : Engine.Witness.Can (cooked F) ((shim O key (.model ⟨mv, f⟩) st.book).serve (answerAt g ω) st.record)
        ((v, .skip, k'), s')) : Good O key ω (full F) k' s' st.code :=
      (step_model _ ω _ _ _ _ g v .skip k' s' hs.good (under_of_can u)).elim (·.2) fun n => absurd rfl n.1
    by_cases e : ∃ i r rc, mv = .receive i r rc
    · obtain ⟨i, r, rc, rfl⟩ := e
      refine Engine.Witness.goes_bind.2 ?_
      replace h : Goes (cooked F) (answer H GyreHelped.expand slots ω (.receive i r rc) st.record) _ := h
      show Goes (cooked F) (answer H GyreHelped.expand slots ω (.receive i r rc) st.record) _
      simp only [answer, answerWith] at h ⊢
      have good' {v s'} (u : (v, s') = _) := good (v := v) (s' := s') (Engine.Witness.can_bind (q := answer H GyreHelped.expand slots ω
        (.receive i r rc) st.record) (a := (v, s')) u.symm rfl)
      simp only [answer, answerWith] at good'
      split_ifs at h good' ⊢
      · refine ⟨h, good' rfl, by rw [hs.book]; rfl, hs.code, hs.fine, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with m | m
        · exact List.mem_cons_of_mem _ (hs.stored y m)
        · obtain rfl := List.mem_singleton.1 m; exact List.mem_cons_self
      · exact ⟨h, good' rfl, hs.book, hs.code, hs.fine, hs.stored⟩
    · have sh : shim O key (.model ⟨mv, f⟩) st.book = (·, .skip, st.book) <$> Play.move mv := by
        cases mv <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ e
      rw [sh] at good ⊢
      refine Engine.Witness.goes_bind.2 ?_
      rw [answerAt_free f]
      refine (Engine.Witness.Goes.can h).mono fun y hy => ⟨hy.1, good (Engine.Witness.can_bind (q := answerAt g ω mv st.record) (a := y)
        (answerAt_free f g _ ▸ hy.2) rfl), hs.book, hs.code, hs.fine, ?_⟩
      have := Leaves.of_possible (accepted_free f (fun i r rc n => e ⟨i, r, rc, n⟩) st.record) (Engine.Witness.Can.not_leaves hy.2)
      exact this ▸ hs.stored
theorem relayKey_free (w : Own c.p lock) (r : Run c.p) : (relayKey GyreHelped.expand slots w r).Calls bound 0 := by
  have z {Q R} {β β' : Type} {o} {q : Prog Q R β} {f : β → Prog Q R β'} (hq : q.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
      (q >>= f).Calls o 0 := hq.bind_le hf le_rfl
  have one (mv : Move c.p lock) (h : Free mv) : (Engine.Witness.move mv).Calls bound 0 := ⟨by simp [bound, h], fun _ => trivial⟩
  have step (st : Engine.Witness.Step c.p) (n : ℕ) : (st.ask (.inr n) : Prg c.p lock _).Calls bound 0 := by
    cases st <;> exact one _ rfl
  have all {n} {β} {f : Fin n → Prg c.p lock β} (h : ∀ i, (f i).Calls bound 0) : (each n f).Calls bound 0 := by
    simpa using Prog.Calls.each h
  have drive {γ} (ns hold) (P : Plan 1 Unit γ) (D) :
      ((Engine.Witness.keyCrew (L := lock) r ns hold).drive GyreHelped.expand slots w P D).Calls bound 0 := by
    have ask (D st) : ((Engine.Witness.keyCrew (L := lock) r ns hold).askAll GyreHelped.expand slots w D st).Calls bound 0 :=
      all fun j => (Prog.Calls.pure _ _).ite (step _ _)
    have tell (st) : ((Engine.Witness.keyCrew (L := lock) r ns hold).tellAll st).Calls bound 0 :=
      all fun j => (Prog.Calls.pure _ _).ite (step _ _)
    induction P generalizing D with
    | deal r n k ih => exact z (ask _ _) fun _ => ih _
    | take k ih => exact z (tell _) fun _ => ih _
    | «show» v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | echo k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _
    | list v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | sealed v k ih => exact z (ask _ _) fun _ => z (tell _) fun _ => ih _ _
    | coin t k ih => exact z (one _ trivial) fun _ => z (tell _) fun _ => ih _ _
    | pass a => trivial
    | stop => trivial
  refine z (all fun j => (Prog.Calls.pure _ _).ite (one _ trivial)) fun ns => z (all fun i => (Prog.Calls.pure _ _).ite
    ((Prog.Calls.pure _ _).ite (z (one _ trivial) fun _ => step _ _))) fun hold => z (drive _ _ _ _) fun y =>
    z (all fun i => (Prog.Calls.pure _ _).ite (one _ trivial)) fun _ => trivial
end Refine.GyreHelpedBatch.Play.Witness
