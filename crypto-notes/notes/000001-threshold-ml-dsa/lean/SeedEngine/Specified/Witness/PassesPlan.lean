import SeedEngine.Specified.Statement.Parties
import SeedEngine.Proof.Honest
import SeedEngine.Keyed.Proof.Local
/-! # An honest coordinator that sends one string to each party

The batch of a plan, where each string holds the private replies of its party. The file shows that it passes under each fixed hash whose
coins meet no node, over any host that acts as the honest parties do. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting
open SeedEngine.Proof.Honest SeedEngine.Proof.Game
open Keyed.Proof (IsFix)
variable {G : Setting} [G.Chosen]

section Code
variable (X : G.Profile) (p : G.Plan) (wrap : G.H → ℕ → G.Msg → G.Str)

/-- The salts, the name and the MACs of the honest targets. -/
abbrev Opened (G : Setting) := (G.H → G.Dg) × G.Dg × (G.H → Option (G.Dg × (G.H → G.Mac)))
/-- The name, the replies at the places of the program, and the results. -/
abbrev Outcome (G : Setting) := G.Dg × G.Replies × (G.H → Option G.Result)

/-- The lasting wires are stored, the honest targets draw salts, and they start on the name. -/
def opening : Prog G.Call (Call.Ans G) (Opened G) := do
  let _ ← inTurn fun l : (s : G.S) × G.Las s => ((p.lasting l.1 l.2).map fun y => call (Call.store l.1 l.2 y.1 y.2)).getD (pure ())
  let d ← p.ask none fun j => call (Call.draw j)
  let ν (j : G.H) := (d j).getD (p.salt j)
  let rid : G.Dg ← call (Call.hash (.name (p.name ν)))
  (ν, rid, ·) <$> p.ask none fun j => call (Call.start j (p.name ν) (p.priv j))

/-- The rounds. Party `j` gets the string `wrap j r m`, where `m` holds the sums of all messages of round `r`. -/
def rounds (ν : G.H → G.Dg) : ℕ → G.View → (G.H → G.Sent) → G.Replies →
    Prog G.Call (Call.Ans G) (G.Replies × Option (G.View × (G.H → G.Sent)))
  | 0, v, o, a => pure (a, some (v, o))
  | n + 1, v, o, a => do
    let P := p.prog
    let r := v.len + 1
    let m := p.gather (P.pub (P.before r a)) o
    let a' : G.Replies := fun x => if P.round x = r then m (.prog x) else a x
    match ← hashing (advance call X P p.lead v (o p.lead).msg (p.write r (P.keep r m))) with
    | none => pure (a', none)
    | some v' => do
      let y (j : G.H) := p.entry j (r + 1) (P.pub (P.before (r + 1) a'))
      let o' ← p.sends X ν v' (fun j => call (Call.reply j 1 (wrap j r m) (y j))) y
      rounds ν n v' o' a'

/-- Verdict, and the reads of the results. No private reply is sent apart. -/
def closing (o : G.H → G.Sent) : Prog G.Call (Call.Ans G) (G.H → Option G.Result) := do
  let _ ← p.ask () fun w => call (Call.verdict w 1 (∑ j, (o j).toward w))
  p.ask none fun w => call (Call.result w 1)

/-- Join, the rounds and Verdict. Corrupt targets run honest code on the streams of the plan. -/
def finishing (x : Opened G) : Prog G.Call (Call.Ans G) (Outcome G) := do
  let P := p.prog
  let mac (j v : G.H) := if p.Honest j then ((x.2.2 j).map (·.2 v)).getD 0 else p.known.join x.2.1 j v
  let o ← p.sends X x.1 ⟨x.2.1, []⟩ (fun v => call (Call.join v 1 (∑ j ∈ P.targets.erase v, mac j v) (p.first v)))
    fun j => p.first j (P.early j (Program.held j (p.known.src x.2.1)))
  let y ← rounds X p wrap x.1 P.last ⟨x.2.1, []⟩ o 0
  match y.2 with
  | none => pure (x.2.1, y.1, fun _ => none)
  | some z => (x.2.1, y.1, ·) <$> closing p z.2

variable (I : Intake G)

/-- Each honest target completes its string to the reply, and finds in it each of its private replies of the round once. -/
def Wraps : Prop := ∀ j r m, p.Honest j → 1 ≤ r → r ≤ p.prog.last → p.Writes r (p.prog.keep r m) →
  (∀ sent, (∀ x, p.prog.when x = r → p.prog.owner x = some j → p.prog.keep r m x = sent x) →
    I.fill p.prog j r sent (wrap j r m) = p.write r (p.prog.keep r m)) ∧
  ((I.split p.prog j r (wrap j r m)).map Sigma.fst).Nodup ∧
  ∀ y, y ∈ I.split p.prog j r (wrap j r m) ↔ p.prog.round y.1 = r ∧ p.prog.target y.1 = some j ∧ y.2 = m (.prog y.1)

/-- The honest parties on tables, who take private replies and the reply in one step. -/
def taken : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L => do
      let r := L.view.len + 1
      let s ← (I.split L.req.prog i r e).foldlM (fun s y => Prod.snd <$> engine X (.aside i n y.1 y.2) s) s
      engine X (.reply i n (I.fill L.req.prog i r L.sent e) entry) s
    | _ => engine X (.reply i n e entry) s
  | c, s => engine X c s

/-- A host whose answers to calls on runs of the program `P` are possible answers of these parties under the hash `g`. -/
structure Acts {σ : Type} (H : (c : G.Call) → σ → PMF (Call.Ans G c × σ)) (abs : σ → G.Real) (J : σ → Prop) (P : G.Program)
    (g : (z : G.Hash) → Hash.Ans G z) : Prop where
  keep : ∀ c s, J s → ∀ r ∈ (H c s).support, J r.2
  sim : ∀ c s, J s → ¬ IsFix c → (∀ Q, c.program X (abs s) = some Q → Q = P) → ∀ r ∈ (H c s).support,
    (r.1, abs r.2) ∈ (fixed g (taken X I c (abs s))).support
end Code

/-- The table that holds all values of a function. -/
def full (g : (z : G.Hash) → Hash.Ans G z) : Tb G := fun z => some (g z)

omit [G.Chosen] in
theorem orc_full {α : Type} (g : (z : G.Hash) → Hash.Ans G z) (q : Prog G.Hash (Hash.Ans G) α) :
    lawWith (orc G) q (full g) = (fixed g q).map (·, full g) := by
  induction q with
  | ret a => exact (PMF.pure_map (·, full g) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih =>
    show (orc G x (full g)).bind _ = _
    rw [show orc G x (full g) = _ from ro_some _ rfl, PMF.pure_bind]
    exact ih _

omit [G.Chosen] in
theorem mem_full {α : Type} {g : (z : G.Hash) → Hash.Ans G z} {q : Prog G.Hash (Hash.Ans G) α} {a : α} {T : Tb G} :
    (a, T) ∈ (lawWith (orc G) q (full g)).support ↔ a ∈ (fixed g q).support ∧ T = full g := by
  rw [orc_full, PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, h, e⟩ => by cases e; exact ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨a, h, by rw [e]⟩⟩

omit [G.Chosen] in
theorem put_put {γ : Type} (r : G.H → ℕ → γ) (i : G.H) (n : ℕ) (b b' : γ) : put (put r i n b) i n b' = put r i n b' := by
  simp [put]

theorem asides_eq {X : G.Profile} {i : G.H} {n : ℕ} (l : List ((p : G.Place) × (G.kind (G.sort p)).V)) {s : G.Real} {L : G.Live}
    (h : s.runs i n = .live L) (nd : (l.map Sigma.fst).Nodup) (hl : ∀ y ∈ l, L.req.prog.target y.1 = some i ∧ L.got y.1 = none) :
    ∃ γ, (∀ y ∈ l, γ y.1 = some y.2) ∧ (∀ x ∉ l.map Sigma.fst, γ x = L.got x) ∧
      l.foldlM (fun s y => Prod.snd <$> engine X (.aside i n y.1 y.2) s) s =
        pure { s with runs := put s.runs i n (.live { L with got := γ }) } := by
  induction l generalizing s L with
  | nil =>
    refine ⟨L.got, nofun, fun _ _ => rfl, ?_⟩
    have : put s.runs i n (.live L) = s.runs := by rw [← h]; simp [put]
    show pure s = pure { s with runs := put s.runs i n (.live L) }
    rw [this]
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ne (y') (hy : y' ∈ l) : y'.1 ≠ y.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem hy)
    obtain ⟨γ, a, b, e⟩ := ih (s := { s with runs := put s.runs i n (.live { L with got := update L.got y.1 (some y.2) }) })
      (put_self ..) nd.2 fun y' hy => ⟨(hl y' (.tail _ hy)).1, (update_of_ne (ne y' hy) ..).trans (hl y' (.tail _ hy)).2⟩
    refine ⟨γ, fun y' hy => ?_, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [(b _ nd.1).trans (update_self _ _ L.got), a y' hy]
    · rw [List.map_cons, List.mem_cons, not_or] at hx
      exact (b x hx.2).trans (update_of_ne hx.1 ..)
    · simp only [List.foldlM_cons, engine, h, if_pos (hl y (.head _)), map_pure, pure_bind]
      simp only [engine, put_put] at e
      exact e

end SeedEngine.Specified.Witness
