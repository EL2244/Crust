import Sylvanite.Proof.Math.Uc.MeaningBaseMore
import Sylvanite.Witness.Uc.Privacy
/-! The functionality uses the inputs of a session only for their lengths and to read its outputs. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type} {v : Bool} {lim : ℕ∞}

def zeroed (xs : List Bytes) : List Bytes := xs.map fun x => List.replicate x.length 0

def Session.erase (s : Session) : Session := { s with inputs := zeroed s.inputs }

/-- The books with every input replaced by zeros. -/
def Fn.erase (f : Fn) : Fn := { f with sessions := f.sessions.map (Option.map Session.erase) }

theorem zeroed_eq {x y : List Bytes} (h : SameLengths x y) : zeroed x = zeroed y := by
  have := congrArg (List.map (List.replicate · (0 : Byte))) h
  simpa [zeroed, Function.comp_def] using this

@[simp] theorem length_zeroed (x : List Bytes) : (zeroed x).length = x.length := by simp [zeroed]
@[simp] theorem lens_zeroed (x : List Bytes) : (zeroed x).map List.length = x.map List.length := by
  simp [zeroed, Function.comp_def]

theorem started_erase (f : Fn) (pre r t p) : f.erase.started pre r t p = f.started pre r t p := by
  simp only [Fn.started, Fn.erase, List.any_map]
  congr 1; funext s; cases s <;> rfl

theorem get_erase (f : Fn) (j : ℕ) :
    f.erase.sessions[j]?.join = f.sessions[j]?.join.map Session.erase := by
  simp only [Fn.erase, List.getElem?_map]
  rcases f.sessions[j]? with _ | _ | s <;> rfl

theorem grant_erase (f : Fn) (tk pre n i t req) :
    Fn.grant pre { f with tickets := tk } n i t req =
      { Fn.grant pre { f.erase with tickets := tk } n i t req with sessions := f.sessions } := by
  have h : ∀ r p, Fn.started pre { f.erase with tickets := tk } r t p =
      Fn.started pre { f with tickets := tk } r t p := fun r p =>
    started_erase { f with tickets := tk } pre r t p
  have h' : ∀ p, Fn.served pre { f.erase with tickets := tk } i t p =
      Fn.served pre { f with tickets := tk } i t p := fun _ => rfl
  simp only [Fn.grant, h, h']
  have : ({ f.erase with tickets := tk } : Fn).keys = ({ f with tickets := tk } : Fn).keys := rfl
  rw [this]
  split_ifs <;> rfl

theorem plain_erase {q : Call free} (hq : q.Plain) (t : X.σ) (f : Fn) :
    functionality S X v lim q (t, f) =
      (fun o => (o.1, o.2.1, { o.2.2 with sessions := f.sessions })) <$>
        functionality S X v lim q (t, f.erase) := by
  have hk : f.erase.keys = f.keys := rfl
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  case cli.start => exact hq.elim
  case cli.finish => exact hq.elim
  case eval =>
    simp only [functionality, hk]
    split_ifs
    · rfl
    simp only [sim_eq, map_def, bind_assoc', pure_bind']
    congr 1; funext o
    split_ifs
    · rfl
    rw [grant_erase]
    simp only [bind_assoc', pure_bind', pure_def]
  case value =>
    simp only [functionality, hk]
    split_ifs
    · rfl
    simp only [sim_eq, map_def, bind_assoc', pure_bind']
    congr 1; funext o
    split_ifs
    · rfl
    simp only [bind_assoc', pure_bind']
    rfl
  case check =>
    simp only [functionality, hk]
    split_ifs
    · rfl
    simp only [sim_eq, map_def, bind_assoc', pure_bind']
    congr 1; funext o
    split_ifs <;> simp only [bind_assoc', pure_bind', pure_def] <;> rfl
  all_goals
    simp only [functionality, hk]
    try split_ifs
    all_goals first | rfl | (simp only [sim_eq, map_def, bind_assoc', pure_bind', pure_def]; rfl)

/-- The session that a start appends. -/
def begun (f : Fn) (k : ℕ) (tag : Bytes) (xs : List Bytes) (req : Option Bytes) : Option Session :=
  f.held[k]?.join.bind fun ref => req.map (⟨ref, tag, ·, xs, true⟩)

theorem start_erase (k tag xs) (t : X.σ) (f : Fn) :
    functionality (free := free) S X v lim (.cli (.start k tag xs)) (t, f) =
      (fun o => (o.1, o.2.1, { f with
        tickets := o.2.2.tickets, sessions := f.sessions ++ [begun f k tag xs o.1.2] })) <$>
        functionality (free := free) S X v lim (.cli (.start k tag (zeroed xs))) (t, f.erase) := by
  have hk : f.erase.held = f.held := rfl
  have hl : f.erase.sessions.length = f.sessions.length := by simp [Fn.erase]
  simp only [functionality, hk, begun]
  rcases f.held[k]?.join with _ | ref
  · rfl
  have hf : ∀ tk req, Fn.fresh S.reqId { f.erase with tickets := tk } ref tag req =
      Fn.fresh S.reqId { f with tickets := tk } ref tag req := fun tk req => by
    unfold Fn.fresh; rw [← started_erase { f with tickets := tk }]; rfl
  have key : ∀ j j' l l', j = j' → l = l' → (simT X (.inr (.start j k tag l)) t f.corrupt f.tickets :
      W.M.Prog ((List Leak × Option Bytes) × X.σ × Tickets)) =
      simT X (.inr (.start j' k tag l')) t f.corrupt f.tickets := by rintro _ _ _ _ rfl rfl; rfl
  simp only [sim_eq, map_def, bind_assoc', pure_bind', pure_def, length_zeroed, hf]
  exact congrArg (· >>= _) (key _ _ _ _ hl.symm (lens_zeroed xs).symm)

/-- A finish up to the choice of the functions. -/
def settled (v : Bool) (lim : ℕ∞) (j : ℕ) (resp : Bytes) (t : X.σ) (f : Fn) :
    W.M.Prog ((List Leak × Option (List Index)) × X.σ × Tickets × ℕ) :=
  match f.sessions[j]?.join with
  | none => pure (([], none), t, f.tickets, f.rejected)
  | some s => if lim ≤ f.rejected then pure (([], none), t, f.tickets, f.rejected) else
    (fun o => match if s.isOpen then Fn.settle S.reqId { f with tickets := o.2.2 } v s resp o.1.2
        else none with
      | none => ((o.1.1, none), o.2.1, o.2.2, f.rejected + 1)
      | some (is, g) => ((o.1.1, some is), o.2.1, g.tickets, f.rejected)) <$>
      simT X (.inr (.finish j resp)) t f.corrupt f.tickets

/-- The sessions after a finish. -/
def closedAt (lim : ℕ∞) (j : ℕ) (f : Fn) : List (Option Session) :=
  match f.sessions[j]?.join with
  | none => f.sessions
  | some s => if lim ≤ f.rejected then f.sessions else f.sessions.set j (some { s with isOpen := false })

theorem spend_sessions (f : Fn) (ss i t n) : Fn.spend { f with sessions := ss } i t n =
    (f.spend i t n).map fun g => { f with sessions := ss, tickets := g.tickets } := by
  simp only [Fn.spend]; split_ifs <;> rfl

theorem settle_form (f : Fn) (pre s resp l) : Fn.settle pre f v s resp l =
    (if (f.owner s.ref).any fun i => ((i, s.tag, s.req), resp) ∈ f.answers
      then some (s.inputs.map fun _ => none) else l).bind fun ls =>
    if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
      ((f.owner s.ref).elim (some f) fun i => if f.served pre i s.tag (pre s.req) then some f
        else f.spend i s.tag (ls.count none)).map fun g => (ls.map (f.index s.ref), g) else none := by
  have key : ∀ ls : List (Option Bytes), (do
      guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none)))
      let g ← match f.owner s.ref with
        | some i => if f.served pre i s.tag (pre s.req) then f else f.spend i s.tag (ls.count none)
        | none => f
      pure (ls.map (f.index s.ref), g) : Option _) =
      if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
      ((f.owner s.ref).elim (some f) fun i => if f.served pre i s.tag (pre s.req) then some f
        else f.spend i s.tag (ls.count none)).map fun g => (ls.map (f.index s.ref), g) else none := by
    intro ls
    by_cases g : ls.length = s.inputs.length ∧ (v → ls.all (· = none))
    · simp only [guard, if_pos g]
      rcases f.owner s.ref with _ | i
      · rfl
      · dsimp only [Option.elim]
        split_ifs
        · rfl
        · rcases f.spend i s.tag _ with _ | g <;> rfl
    · simp only [guard, if_neg g]; rfl
  simp only [← key]
  unfold Fn.settle
  dsimp only
  split_ifs <;> rfl

theorem settle_sessions (f : Fn) (ss ss' pre s resp l) :
    Fn.settle pre { f with sessions := ss } v s resp l =
      (Fn.settle pre { f with sessions := ss' } v s.erase resp l).map fun o =>
        (o.1, { f with sessions := ss, tickets := o.2.tickets }) := by
  have e : (zeroed s.inputs).map (fun _ => (none : Option Bytes)) = s.inputs.map fun _ => none := by
    simp [zeroed, Function.comp_def]
  simp only [settle_form, Session.erase, e, length_zeroed, spend_sessions, Fn.owner, Fn.served,
    Option.map_bind]
  refine congrArg _ (funext fun ls => ?_)
  dsimp only [Function.comp]
  split_ifs
  · rcases List.idxOf? (some s.ref) f.keys with _ | i
    · rfl
    · dsimp only [Option.elim]
      split_ifs
      · rfl
      · rcases f.spend i s.tag _ with _ | g <;> rfl
  · rfl

theorem settle_true {f : Fn} {pre s resp l is g} (h : Fn.settle pre f true s resp l = some (is, g)) :
    is = s.inputs.map fun _ => f.index s.ref none := by
  rw [settle_form, Option.bind_eq_some_iff] at h
  obtain ⟨ls, -, h⟩ := h
  split_ifs at h with c
  obtain ⟨g', -, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  obtain ⟨c1, c2⟩ := c
  have c2 := c2 rfl
  refine List.ext_getElem (by simp [c1]) fun n h1 h2 => ?_
  simp only [List.all_eq_true, decide_eq_true_eq] at c2
  simp [c2 _ (List.getElem_mem (by simpa using h1))]

section run
variable {τ : Type} {h : ∀ q : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) q × τ)}
  {G : Point → O} (hG : ∀ p t, h (.inr (.inr p)) t = PMF.pure (G p, t))
include hG

theorem run_read (p : Point) (t : τ) : (read (W := W) p).run h t = PMF.pure (G p, t) :=
  (run_ask h (.inr (.inr p)) t).trans (hG p t)

theorem run_reads {β} (g : β → Point) (l : List β) (t : τ) :
    (l.mapM fun p => W.bytes <$> read (W := W) (g p)).run h t =
      PMF.pure (l.map fun p => W.bytes (G (g p)), t) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, run_read hG, ih]

/-- The outputs of session `j` under the functions `is`. -/
def outputs (W : World Q R O) (G : Point → O) (f : Fn) (j : ℕ) (is : List Index) : List Bytes :=
  f.sessions[j]?.join.elim [] fun s => (is.zip s.inputs).map fun p => W.bytes (G (p.1, s.tag, p.2))

theorem finish_erase (j resp) (t : X.σ) (f : Fn) (u : τ) :
    (functionality (free := free) S X v lim (.cli (.finish j resp)) (t, f)).run h u =
      ((settled S X v lim j resp t f.erase).run h u).map fun o =>
        (((o.1.1.1, o.1.1.2.map (outputs W G f j)), o.1.2.1, { f with
          tickets := o.1.2.2.1, rejected := o.1.2.2.2, sessions := closedAt lim j f }), o.2) := by
  have hr : f.erase.rejected = f.rejected := rfl
  simp only [functionality, settled, closedAt, get_erase, hr]
  rcases hs : f.sessions[j]?.join with _ | s
  · simp [PMF.pure_map, Fn.erase]
  by_cases hl : lim ≤ f.rejected
  · simp [hl, PMF.pure_map, Fn.erase]
  simp only [Option.map_some, if_neg hl, sim_eq, run_bind, run_map, PMF.bind_map, PMF.map_comp]
  rw [PMF.map]
  refine congrArg _ (funext fun o => ?_)
  have : s.erase.isOpen = s.isOpen := rfl
  simp only [Function.comp, this]
  by_cases ho : s.isOpen
  · simp only [if_pos ho]
    rw [settle_sessions { f with tickets := o.1.2.2 } _ f.erase.sessions]
    dsimp only [Fn.erase]
    rcases Fn.settle _ _ _ _ _ _ with _ | ⟨is, g⟩
    · rfl
    · simp [run_reads hG (fun p : Index × Bytes => (p.1, s.tag, p.2)), PMF.pure_map, outputs, hs]
  · simp only [if_neg ho]; rfl
end run

end Sylvanite.Final.Uc
