import Block.Proof.First.Gaps
import Common.Tools.Prog
import Common.Tools.Law
import Common.Tools.Hybrid
/-! # What answers a party's calls in the two games, at a fixed table -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem fixed_bind' {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x f ih => exact ih _
theorem fixed_map {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) :
    fixed g (f <$> p) = (fixed g p).map f := fixed_bind' ..
theorem fixed_serve {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind' ..).trans (congrArg _ (funext fun r => ih r.1 r.2))

abbrev PCall := (Oracle ⊕ Ask) ⊕ Act rounds Val F
abbrev PAns : PCall → Type := Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds)
abbrev Real := (Prep × Pair) × Board rounds
abbrev Mid := (Prep × Secrets) × Board rounds
variable (g : Table) (Q : Caps) (bad : ℕ → Prop) (i : ℕ)
def realDraw (_ : ℕ) (t : Task) (N : Named) (s : Pair) : Prog Oracle Oracle.Answer ((ℕ → Fetched) × Pair) := do
  pure (deliver bad t N (← sample (totals s t)) (← sample Extra.law), s)
def midAct : (y : Act rounds Val F) → Mid → y.Ans × Board rounds
  | .passes a, ((b, u), B) => if B.leave i = some a ∧ ∃ x ∈ check g bad u b B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0 then
      (True, { B with heads := B.heads ++ [.passes a] }) else (False, B)
  | y, z => z.2.act bad i y
def real : (c : PCall) → Real → PMF (PAns c × Real)
  | .inl (.inl z), s => .pure (g z, s)
  | .inl (.inr y), s => (fixed g (Prep.answer Q bad (realDraw bad) toss (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr y, s => .pure ((s.2.act bad i y).1, s.1, (s.2.act bad i y).2)
def mid : (c : PCall) → Mid → PMF (PAns c × Mid)
  | .inl (.inl z), s => .pure (g z, s)
  | .inl (.inr y), s => (fixed g (Prep.answer Q bad (draw bad) toss (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr y, s => .pure ((midAct g bad i y s).1, s.1, (midAct g bad i y s).2)
/-- The list of a receiver with what it lacks. -/
def mend (z : Mid) (o : Option (ℕ × LateSeed × (Fin 21 → Fq))) : Option (ℕ × LateSeed × (Fin 21 → Fq)) :=
  o.map fun x => (x.1, x.2.1, x.2.2 + truthList g bad z.1.2 z.1.1 x.1 x.2.1 i)
variable {bad i}
theorem real_step (hon : ¬ bad i) (n x m z) :
    fixed g (((scheme Q).step i n x () m).serve ((scheme Q).link bad i) z) = lawWith (real g Q bad i) (m.step i n x) z := by
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
def liftCall : (y : Oracle ⊕ (scheme Q).Ask) → Prog (Oracle ⊕ (middle g Q).Ask) (Two Oracle.Answer (middle g Q).Ans) (Two Oracle.Answer (scheme Q).Ans y)
  | .inl z => .ask (.inl z) .ret
  | .inr y => .ask (.inr (.inl y)) .ret
theorem mid_step (hon : ¬ bad i) (n x m z) : fixed g (((middle g Q).step i n x () m).serve ((middle g Q).link bad i) z) =
    (lawWith (mid g Q bad i) (m.step i n x) z).map fun r => (((mend g bad i r.2 r.1.1.1, r.1.1.2), r.1.2), r.2) := by
  have e : fixed g ((((scheme Q).step i n x () m).via (liftCall g Q)).serve ((middle g Q).link bad i) z) =
      lawWith (mid g Q bad i) (m.step i n x) z := by
    refine (congrArg (fixed g) ((serve_via ..).trans (serve_via ..))).trans ((fixed_serve ..).trans ?_)
    congr 1; funext c s
    have all : ¬ ∀ j ∈ some i, bad j := fun h => hon (h i rfl)
    obtain ⟨⟨b, u⟩, B⟩ := s
    rcases c with (y | y) | y
    · rfl
    · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans ((fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))))
    · cases y
      case passes a =>
        show PMF.pure (if ¬ (∀ j ∈ some i, bad j) ∧ _ then _ else _) = PMF.pure _
        simp only [midAct, all, not_false_eq_true, true_and, Option.getD_some]
        split_ifs <;> rfl
      all_goals
        show PMF.pure (if ∀ j ∈ some i, bad j then _ else _) = _
        rw [if_neg all]; rfl
  rw [← e]
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans ?_)
  refine congrArg₂ PMF.bind (congrArg (fun f => fixed g (Prog.serve _ (Prog.via f _) _)) (funext fun y => by cases y <;> rfl))
    (funext fun r => ?_)
  obtain ⟨⟨⟨_ | ⟨sid, sd, l⟩, notes⟩, m⟩, ⟨b, u⟩, B⟩ := r <;> rfl

/-! ## Running a party's program -/
def isOra : PCall → Bool | .inl (.inl _) => true | _ => false
def blank (g : Table) : (c : PCall) → PAns c
  | .inl (.inl z) => g z | .inl (.inr (.name ..)) => () | .inl (.inr (.fetch ..)) => none | .inl (.inr (.join _)) => ()
  | .inl (.inr (.coin _)) => none
  | .inr y => Act.idle (τ := τ) y
section
variable {σ α β : Type} {H : (c : PCall) → σ → PMF (PAns c × σ)} {g}
theorem law_each {n : ℕ} {f : Fin n → Party α} {v : Fin n → α} {s : σ} (h : ∀ j, lawWith H (f j) s = .pure (v j, s)) :
    lawWith H (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim ..)
  | succ n ih =>
    rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun j => h _, PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)
theorem law_then {p : Party α} {a : α} {s s' : σ} (h : lawWith H p s = .pure (a, s')) (k : α → Party β) :
    lawWith H (p >>= k) s = lawWith H (k a) s' := by rw [lawWith_seq, h, PMF.pure_bind]
variable (ho : ∀ z s, H (.inl (.inl z)) s = .pure (g z, s))
include ho
theorem law_ora (z s) : lawWith H (ora z) s = .pure (g z, s) := (PMF.bind_pure _).trans (ho z s)
/-- A program that only calls the oracles has one result, whatever else the host does. -/
theorem law_plain {p : Party α} (n : NoDraw p) (c : p.Calls (!isOra ·) 0) (s) : lawWith H p s = .pure (Hop.eval (blank g) p, s) := by
  induction p with
  | ret => rfl
  | draw => exact n.elim
  | ask x k ih =>
    rcases x with (z | _) | _
    · rw [lawWith_ask, ho, PMF.pure_bind]; exact ih _ (n _) (c.2 _)
    all_goals exact absurd c.1 (Nat.not_succ_le_zero 0)
theorem law_digest (pk msg s) : lawWith H (digest (ora <| .hash ·) pk msg) s =
    .pure (Hop.eval g (digest (call <| Oracle.hash ·) pk msg), s) := by
  simp only [digest, law_then (law_ora ho _ _), Hop.eval_bind, Hop.eval_call, Hop.eval_pure]; rfl
theorem law_pick (A mu w s) : lawWith H (pick (ora <| .hash ·) A mu w) s =
    .pure (Hop.eval g (pick (call <| Oracle.hash ·) A mu w), s) := by
  have m {γ : Type} (f : Out → γ) (y) : lawWith H (f <$> ora (.hash y)) s = .pure (f (g (.hash y)), s) := by
    rw [map_eq_pure_bind, law_then (law_ora ho _ _)]; rfl
  have e : Hop.eval g (pick (call <| Oracle.hash ·) A mu w) = (firstPassing fun j => sampleInBall (g (.hash (take 48 (g (.hash
      (hashPoint A mu w j))))))).map fun j => ⟨ranked A w j, take 48 (g (.hash (hashPoint A mu w j))),
        sampleInBall (g (.hash (take 48 (g (.hash (hashPoint A mu w j))))))⟩ := by
    rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each]
    simp only [Hop.eval_map, Hop.eval_call]
    have key (ct c c' : Fin 16 → Bytes) (h : c = c') :
        (firstPassing fun j => sampleInBall (g (.hash (c j)))).map (fun j => (⟨ranked A w j, ct j, sampleInBall (g (.hash (c j)))⟩ : Pick)) =
        (firstPassing fun j => sampleInBall (g (.hash (c' j)))).map fun j => ⟨ranked A w j, ct j, sampleInBall (g (.hash (c' j)))⟩ := by
      rw [h]
    exact key _ _ _ (funext fun j => Hop.eval_map ..)
  rw [e, pick, law_then (law_each fun _ => m _ _), law_then (law_each fun _ => m _ _)]
  exact lawWith_ret ..
end
end Block.Middle
