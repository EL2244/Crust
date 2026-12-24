import Sylvanite.Spec.Lemmas.Math.Passwords.HardenOblDefs
import Sylvanite.Proof.Math.Passwords.HardenOblKit
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.EncRun
import Sylvanite.Proof.Math.Final.IdealFn
/-! The game `oblivious` without passwords, names and data keys: verdicts come from tags and function names. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden

/-- A name for a function and a tag. -/
noncomputable def enc (p : Uc.Index × Bytes) : Bytes :=
  List.replicate ((exists_injective_nat (Uc.Index × Bytes)).choose p) 0
theorem enc_inj : Function.Injective enc := fun _ _ h =>
  (exists_injective_nat _).choose_spec (by simpa [enc] using congrArg List.length h)

def zeros (n : ℕ) : Bytes := List.replicate n 0
def blankS (s : Uc.Session) : Uc.Session := { s with inputs := s.inputs.map fun x => zeros x.length }
/-- The functionality's state with each input replaced by zeros of the same length. -/
def erase (f : Uc.Fn) : Uc.Fn := { f with sessions := f.sessions.map (Option.map blankS) }

variable {O Leak : Type} (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {W : Uc.World Bytes H O} (X : Uc.Simulator M W Leak) (ver : Bool) (shape : Bytes → Option Shape)

/-- Finishes session `j` on the response `resp`, up to the reads: it returns the session and the indices of the
functions that give its outputs. -/
noncomputable def finS (j : ℕ) (resp : Bytes) (s : HS X) :
    W.M.Prog (Option (Uc.Session × List Uc.Index) × HS X) :=
  match s.2.2.sessions[j]?.join with
  | none => Pure.pure (none, s)
  | some x => (fun o =>
      let f := { o.2.2 with sessions := o.2.2.sessions.set j (some { x with isOpen := false }) }
      match if x.isOpen then f.settle S.reqId ver x resp o.1.2 else none with
      | none => (none, o.1.1 ++ s.1, o.2.1, { f with rejected := f.rejected + 1 })
      | some (is, f) => (some (x, is), o.1.1 ++ s.1, o.2.1, f)) <$> Uc.sim X (.inr (.finish j resp)) s.2

/-- A session's output is the name of its function and tag. -/
noncomputable def scall : ∀ q : Call ℕ ℕ ℕ, HS X → W.M.Prog (q.Ans × HS X)
  | .oprf (.finalize j r), s =>
    Prod.map (·.bind fun o => o.2.head?.map fun i => enc (i, o.1.tag)) id <$> finS S X ver j r s
  | q, s => hcall hard S X ver q s

structure JobS where
  p : Waiting ℕ
  v : Sides
  /-- For a check: the tag and name that make it pass, and whether the record is stale. -/
  kind : Option (Option (Bytes × Bytes) × Bool)

structure Sym where
  keys : List (Key ℕ) := []
  jobs : List (Option JobS) := []
  opened : List (Bytes × Bool × Sides) := []
  stored : List (Record × Bytes × Bytes × Sides) := []
  unknown : List (Bytes × Bytes) := []

namespace Sym
variable (s : Sym)
def begin (c : Cfg) (first : Web ℕ → Party ℕ ℕ ℕ (Bytes × JobS)) : Hon ℕ ℕ ℕ (Except Err Bytes × Sym) :=
  (fun r => (r.map Prod.fst, { s with jobs := s.jobs ++ [r.toOption.map Prod.snd] })) <$>
    (Cfg.web { c with decoy := zeros 32 } s.keys >>= first).run

def go (w : Web ℕ) (r : Record) (n : ℕ) (v : Sides) (kind : Option (Option (Bytes × Bytes) × Bool)) : Party ℕ ℕ ℕ (Bytes × JobS) :=
  (fun o => (o.1, ⟨o.2, v, kind⟩)) <$> start shape w [] (zeros num(digestBytes)) r n
def stale (w : Web ℕ) (r : Record) : Bool := decide (r.kref ≠ w.key.1 ∨ r.stretch ≠ w.stretch)

/-- The unknown account whose handle the call needs. -/
def need : Blind → Option (Bytes × Bytes)
  | .verify _ (.inr a) _ => if ∃ u ∈ s.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then none else some a
  | _ => none

/-- One call of the symbolic game; `h` is the handle of the account that `need` names. -/
def step (h : Bytes) : ∀ q : Blind, Sym → Hon ℕ ℕ ℕ (q.Ans × Sym)
  | .load pk kref, s => (fun k => (k.isSome, { s with keys := s.keys ++ k.toList.map (kref, ·) })) <$>
      Comp.ask (R := Call.Ans) (.oprf (.validate pk kref))
  | .enrol c a pw secret, s => if secret.1.length ≠ secret.2.length then Pure.pure (.error .malformed, s) else
    s.begin c fun w => do
      check .malformed (secret.1.length = 32)
      let r := w.blank (← rand 32)
      go shape w r (← enrolment shape r.kref) (a, pw) none
  | .verify c (.inl i) pw, s =>
    match s.stored[i]? with
    | some (r, tag, lab, a, e) => if (pw.1 = e.1) ≠ (pw.2 = e.2) then Pure.pure (.error .malformed, s) else
      s.begin c fun w => go shape w r 1 (a, pw) (some (if pw.1 = e.1 then some (tag, lab) else none, stale w r))
    | none => Pure.pure (.error .malformed, s)
  | .verify c (.inr a) pw, s =>
    if ∃ u ∈ s.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then Pure.pure (.error .malformed, s) else
    begin { s with unknown := a :: s.unknown } c fun w =>
      go shape w (w.blank h) 1 (a, pw) (some (none, stale w (w.blank h)))
  | .rekey c i, s => s.opened[i]?.elim (Pure.pure (.error .malformed, s)) fun o => s.begin c fun w => do
      let n ← enrolment shape (w.blank o.1).kref
      check .malformed o.2.1
      go shape w (w.blank o.1) n o.2.2 none
  | .finish j resp, s =>
    let t := { s with jobs := s.jobs.set j none }
    match s.jobs[j]?.join with
    | none => Pure.pure (.error .malformed, s)
    | some ⟨p, v, none⟩ => (fun r => (r.map fun _ => (),
        { t with stored := s.stored ++ r.toOption.toList.map (p.record, p.tag, ·, v) })) <$>
        (do let lab ← agree p.states resp; discard (lift p.record.bytes); Pure.pure lab : Party ℕ ℕ ℕ _).run
    | some ⟨p, v, some (ex, stale)⟩ => (fun r => (r,
        { t with opened := s.opened ++ r.toOption.toList.map fun _ => (p.record.handle, stale, v) })) <$>
        (do let lab ← agree p.states resp; check .denied (ex = some (p.tag, lab)) : Party ℕ ℕ ℕ _).run
end Sym

section
variable {Q : Type} {R : Q → Type} (up : ∀ {β}, W.M.Prog β → Comp Q R β) (hd : Bytes × Bytes → Comp Q R Bytes)

noncomputable def symStep : ∀ q : (M.E ⊕ Bytes) ⊕ (Blind ⊕ Unit), Sym × HS X →
    Comp Q R (SumR (SumR M.RE H) (SumR Blind.Ans fun _ => List Leak) q × (Sym × HS X))
  | .inl q, s => up ((fun o => (o.1, s.1, s.2.1, o.2)) <$> Uc.sim X (.inl q) s.2.2)
  | .inr (.inl q), s => (s.1.need q).elim (Pure.pure []) hd >>= fun h =>
      up ((fun o => (o.1.1, o.1.2, o.2)) <$> (Sym.step shape h q s.1).sim (scall hard S X ver) s.2)
  | .inr (.inr _), s => Pure.pure (s.2.1, s)

/-- The game with the handles of unknown accounts given by `hd`. -/
noncomputable def sym (A : Adv M Leak Blind Blind.Ans Bool) : Comp Q R Bool :=
  Prod.fst <$> A.sim (symStep hard S X ver shape @up hd) ({}, [], X.init, {})
end

/-- The handle as the web server computes it from the secret `d`. -/
def handle (b : Bool) (d : Bytes) (a : Bytes × Bytes) : W.M.Prog Bytes :=
  first 32 <$> Uc.hash (domain ++ frame "decoy handle" [d, Back.pick b a])

/-- The game in the ideal world for a given secret. -/
noncomputable def from' (b : Bool) (d : Bytes) (A : Adv M Leak Blind Blind.Ans Bool) : W.M.Prog Bool :=
  Prod.fst <$> A.sim (hybStep hard S X ver (oblivious shape b)) ({ decoy := d }, [], X.init, {})

/-! ### The functionality on erased states -/
def eraseH (s : HS X) : HS X := (s.1, s.2.1, erase s.2.2)

@[simp] theorem started_erase (f : Uc.Fn) (pre r t p) : (erase f).started pre r t p = f.started pre r t p := by
  simp only [Uc.Fn.started, erase, List.any_map]
  congr 1; funext s; cases s <;> rfl

theorem spend_erase (f : Uc.Fn) (i t n) : (erase f).spend i t n = (f.spend i t n).map erase := by
  unfold Uc.Fn.spend
  by_cases h : i ∈ f.corrupt
  · rw [if_pos h, if_pos (show i ∈ (erase f).corrupt from h)]; rfl
  · rw [if_neg h, if_neg (show i ∉ (erase f).corrupt from h)]
    by_cases h : f.tickets i t < n
    · rw [if_pos h, if_pos (show (erase f).tickets i t < n from h)]; rfl
    · rw [if_neg h, if_neg (show ¬ (erase f).tickets i t < n from h)]; rfl

theorem sim_erase (q) (t : X.σ) (f : Uc.Fn) :
    Uc.sim X q (t, erase f) = (fun o => (o.1, o.2.1, erase o.2.2)) <$> Uc.sim X q (t, f) := by
  have : ∀ q f, Uc.access (W := W) q (erase f) = (fun o => (o.1, erase o.2)) <$> Uc.access q f := by
    rintro ((e | q | p) | ⟨i, t, x⟩) f
    · simp only [Uc.access, Functor.map_map]; rfl
    · simp only [Uc.access, Functor.map_map]
    · simp only [Uc.access]
      by_cases h : f.locked p
      · rw [if_pos h, if_pos (show (erase f).locked p by rcases p with ⟨_ | _, _⟩ <;> exact h)]; rfl
      · rw [if_neg h, if_neg (show ¬ (erase f).locked p by rcases p with ⟨_ | _, _⟩ <;> exact h), Functor.map_map]
    · simp only [Uc.access, spend_erase]
      cases f.spend i t 1
      · rfl
      · simp only [Option.map_some, Functor.map_map]
  simp only [Uc.sim, sim_map_state erase this, Functor.map_map]

theorem settle_erase (f : Uc.Fn) (pre s r v) :
    (erase f).settle pre ver (blankS s) r v = (f.settle pre ver s r v).map (Prod.map id erase) := by
  have e : (erase f).owner s.ref = f.owner s.ref := rfl
  have e' : ∀ i t p, (erase f).served pre i t p = f.served pre i t p := fun _ _ _ => rfl
  simp only [Uc.Fn.settle, blankS, List.map_map, List.length_map, Function.comp_def, Option.bind_eq_bind, e, e', spend_erase]
  rw [show (erase f).answers = f.answers from rfl, apply_ite (Option.map _)]
  congr 1
  all_goals
    rw [Option.map_bind]
    congr 1; funext ls
    simp only [Function.comp_def, Option.map_bind]
    congr 1; funext _
    cases f.owner s.ref
    · rfl
    · dsimp only; split_ifs
      · rfl
      · cases f.spend ..  <;> rfl

theorem settle_some {f g : Uc.Fn} {pre s r v is} (e : f.settle pre ver s r v = some (is, g)) :
    is.length = s.inputs.length ∧ g.sessions = f.sessions := by
  simp only [Uc.Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, hg, e⟩ := e
    have hl : ls.length = s.inputs.length := by
      by_contra h; simp [guard, h] at hg
    split at e
    · split_ifs at e
      · cases e; exact ⟨by simp [hl], rfl⟩
      · obtain ⟨g', h, e⟩ := Option.bind_eq_some_iff.1 e
        cases e
        unfold Uc.Fn.spend at h
        split_ifs at h <;> cases h <;> exact ⟨by simp [hl], rfl⟩
    · cases e; exact ⟨by simp [hl], rfl⟩

/-- The real call is `finS` and the reads. -/
theorem hcall_fin (j r) (s : HS X) : hcall hard S X ver (.oprf (.finalize j r)) s =
    finS S X ver j r s >>= fun o => o.1.elim (Pure.pure (none, o.2)) fun x => (fun ys => (ys.head?, o.2)) <$>
      (x.2.zip x.1.inputs).mapM fun p => W.bytes <$> Uc.read (p.1, x.1.tag, p.2) := by
  obtain ⟨l, t, f⟩ := s
  simp only [hcall, fcall, Uc.functionality, finS]
  cases f.sessions[j]?.join with
  | none => rfl
  | some x =>
    simp only [top_le_iff, ENat.natCast_ne_top, if_false, map_bind, bind_map_left]
    congr 1; funext o
    obtain ⟨⟨l', v⟩, t, f⟩ := o
    dsimp only
    split <;> rename_i e <;> simp only [e]
    · rfl
    · simp

theorem finS_erase (j r) (s : HS X) : finS S X ver j r (eraseH X s) =
    Prod.map (Option.map (Prod.map blankS id)) (eraseH X) <$> finS S X ver j r s := by
  obtain ⟨l, t, f⟩ := s
  have : (erase f).sessions[j]?.join = f.sessions[j]?.join.map blankS := by
    simp only [erase, List.getElem?_map]; rcases f.sessions[j]? with _ | _ | _ <;> rfl
  simp only [finS, eraseH, this]
  cases f.sessions[j]?.join with
  | none => rfl
  | some x =>
    simp only [Option.map_some, sim_erase, Functor.map_map]
    congr 1; funext o
    have e : ({ erase o.2.2 with sessions := (erase o.2.2).sessions.set j (some { blankS x with isOpen := false }) } : Uc.Fn)
        = erase { o.2.2 with sessions := o.2.2.sessions.set j (some { x with isOpen := false }) } := by
      simp only [erase, List.map_set]; rfl
    rw [e, settle_erase, show (blankS x).isOpen = x.isOpen from rfl]
    cases x.isOpen
    · simp [eraseH, erase, List.map_set, blankS]
    · simp only [if_true]; cases Uc.Fn.settle ..
      · simp [eraseH, erase, List.map_set, blankS]
      · rfl

theorem load_erase (pk k) (s : HS X) : hcall hard S X ver (.oprf (.validate pk k)) (eraseH X s) =
    Prod.map id (eraseH X) <$> hcall hard S X ver (.oprf (.validate pk k)) s := by
  obtain ⟨l, t, f⟩ := s
  simp only [hcall, fcall, Uc.functionality, eraseH, sim_erase, map_bind, bind_map_left, map_pure]
  rfl

theorem blind_erase (k t x) (s : HS X) : hcall hard S X ver (.oprf (.blind k t (zeros x.length))) (eraseH X s) =
    Prod.map id (eraseH X) <$> hcall hard S X ver (.oprf (.blind k t x)) s := by
  obtain ⟨l, u, f⟩ := s
  simp only [hcall, fcall, Uc.functionality, eraseH, show (erase f).held = f.held from rfl]
  cases f.held[k]?.join with
  | none => exact congrArg Comp.pure (by simp [erase, eraseH])
  | some ref =>
    have e : (erase f).sessions.length = f.sessions.length := by simp [erase]
    have e' : List.map List.length [zeros x.length] = List.map List.length [x] := by simp [zeros]
    dsimp only
    rw [e, e']
    simp only [sim_erase, map_bind, bind_map_left, map_pure]
    congr 1; funext o
    simp only [Uc.Fn.fresh, started_erase]
    simp [erase, eraseH, blankS, zeros, Function.comp_def]
    exact ⟨rfl, rfl⟩

end Sylvanite.Pw.Obl
