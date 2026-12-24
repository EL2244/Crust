import ExactSeeds.SlotBatch.Proof.Joined.MissPrepBase
/-! # What the simulator of the preparation plays on its own page, and how it mends a page -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user put adversary)
open LowerBounds.Exact (law)
open Prep (preparing)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ : Low J h} {want : Option J.E.Dg}

/-- A program with no call leaves the state below it alone. -/
theorem mem_silent {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} (c : p.Calls (fun _ => true) 0)
    {P : α → Prop} (l : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) (g : (x : Q') → σ → PMF (R' x × σ)) (s : σ) :
    ∀ r ∈ (lawWith g (p.via k) s).support, r.2 = s ∧ P r.1 := by
  induction p with
  | ret a => intro r m; cases mem_lawWith_pure.1 m; exact ⟨rfl, l⟩
  | draw q f ih =>
    intro r m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    exact ih b (c b) (l b) r m
  | ask x f _ => exact absurd c.1 (by simp)

/-- The named replies and rounds of a record after the call `c`. -/
def namedAfter (c : J.E.Adv) (rid : J.E.Dg) (R : J.E.Record) : J.E.Replies × ℕ :=
  match c with
  | .name rid' e => if rid' = rid ∧ R.Joined ∧ R.stage < R.req.prog.span then
      (fun p => if R.req.prog.round p = R.stage + 1 ∧ R.req.prog.target p = none then e p else R.named p, R.stage + 1)
    else (R.named, R.stage)
  | _ => (R.named, R.stage)
/-- What the call `c` does to the record `R` of `rid`. -/
structure Changed (c : J.E.Adv) (rid : J.E.Dg) (R R' : J.E.Record) : Prop where
  req : R'.req = R.req
  priv : R'.priv = R.priv
  first : ∀ g, R.first.map Prod.fst = some g → R'.first.map Prod.fst = some g
  named : (R'.named, R'.stage) = namedAfter c rid R
/-- What the call `c` does to the state `m`. -/
structure Played (c : J.E.Adv) (m s : J.E.Func) : Prop where
  records : ∀ rid R, m.records rid = some R → ∃ R', s.records rid = some R' ∧ Changed c rid R R'
  passed : ∀ i n o out, c = .judge i n o → s.stand i n = .passed out → m.stand i n = .passed out ∨
    ∃ rid k g e got y R', m.stand i n = .going rid k ∧ o = some (g, e, got, y) ∧ s.records rid = some R' ∧
      R'.first.map Prod.fst = some g

theorem Played.note {c : J.E.Adv} {m s : J.E.Func} {rid R R'} (e : m.records rid = some R)
    (rec : s.records = (m.note rid R').records) (ch : Changed c rid R R') (other : ∀ r ≠ rid, ∀ B, namedAfter c r B = (B.named, B.stage)) :
    ∀ r B, m.records r = some B → ∃ B', s.records r = some B' ∧ Changed c r B B' := fun r B b => by
  by_cases n : r = rid
  · subst n; cases e.symm.trans b
    exact ⟨R', rec ▸ note_self .., ch⟩
  · exact ⟨B, rec ▸ (note_other m n _).trans b, rfl, rfl, fun _ t => t, (other r n B).symm⟩
theorem Played.keep {c : J.E.Adv} {m s : J.E.Func} (rec : s.records = m.records)
    (same : ∀ r B, m.records r = some B → namedAfter c r B = (B.named, B.stage)) :
    ∀ r B, m.records r = some B → ∃ B', s.records r = some B' ∧ Changed c r B B' := fun r B b =>
  ⟨B, rec ▸ b, rfl, rfl, fun _ t => t, (same r B b).symm⟩

/-- The calls that the simulator plays. -/
def Plays : J.E.Adv → Prop
  | .hash _ | .fix _ | .points | .go .. => False
  | _ => True

theorem played (M) (c : J.E.Adv) (p : Plays c) (m : J.E.Func) :
    (adversary M c m).Calls (fun _ => true) 0 ∧ Leaves (fun r => Played c m r.2) (adversary M c m) := by
  cases c with
  | hash | fix | points | go => exact p.elim
  | name rid e =>
    refine ⟨trivial, ?_, by simp⟩
    dsimp only
    split
    · rename_i B b
      split_ifs with j
      · exact Played.note b rfl ⟨rfl, rfl, fun _ t => t, by simp [namedAfter, j]⟩ fun r n B => by simp [namedAfter, n.symm]
      · refine Played.keep rfl fun r B' b' => ?_
        unfold namedAfter
        refine if_neg fun ⟨a, t⟩ => ?_
        subst a; cases b.symm.trans b'; exact j t
    · rename_i b
      refine Played.keep rfl fun r B' b' => ?_
      unfold namedAfter
      refine if_neg fun ⟨a, t⟩ => ?_
      subst a; cases b.symm.trans b'
  | «show» rid S => exact ⟨trivial, Played.keep rfl fun _ _ _ => rfl, by simp⟩
  | enter i n e off =>
    have still : Played (.enter i n e off) m m := ⟨Played.keep rfl fun _ _ _ => rfl, by simp⟩
    unfold adversary
    dsimp only
    split
    · split
      · rename_i B b
        split
        · split_ifs
          · exact ⟨fun _ => trivial, fun _ => ⟨Played.note b rfl ⟨rfl, rfl, fun _ t => t, rfl⟩ fun _ _ _ => rfl, by simp⟩⟩
          · exact ⟨trivial, still⟩
        · exact ⟨trivial, still⟩
      · exact ⟨trivial, still⟩
    · exact ⟨trivial, still⟩
  | spoil rid =>
    have still : Played (.spoil rid) m m := ⟨Played.keep rfl fun _ _ _ => rfl, by simp⟩
    refine ⟨trivial, ?_⟩
    show Played _ _ _
    dsimp only
    split
    · rename_i B b
      split_ifs
      · exact ⟨Played.note b rfl ⟨rfl, rfl, fun _ t => t, rfl⟩ fun _ _ _ => rfl, by simp⟩
      · exact still
    · exact still
  | judge i n o =>
    have fail : Played (.judge i n o) m { m with stand := put m.stand i n .over } :=
      ⟨Played.keep rfl fun _ _ _ => rfl, fun _ _ _ _ e t => by cases e; simp [put] at t⟩
    refine ⟨trivial, ?_⟩
    show Played _ _ _
    dsimp only
    split
    · rename_i rid k g e got y st
      split
      · rename_i B b
        split
        · split_ifs with c
          · refine ⟨Played.note b rfl ⟨rfl, rfl, fun g' t => ?_, rfl⟩ fun _ _ _ => rfl, fun _ _ _ _ e _ => ?_⟩
            · obtain ⟨a, f, rfl⟩ := Option.map_eq_some_iff.1 t
              have := c.2
              rw [f] at this
              exact congrArg some this.symm
            · cases e
              exact .inr ⟨rid, k, g, e, got, y, _, st, rfl, note_self m rid _, rfl⟩
          · exact fail
        · exact fail
      · exact fail
    · exact fail
    · exact fail
    · exact ⟨Played.keep rfl fun _ _ _ => rfl, fun _ _ _ _ e t => by cases e; exact .inl t⟩

variable {x : Pair J h}
/-- The batch is spoiled if it goes on in this step. The page keeps all but its stream, carried values and private values. -/
theorem mem_mends (ok : DeskOk x.1) {s rid B F} {y : Prep.Page (J.link h)} (b : x.1.state.1.records rid = some B) (j : B.Joined)
    (q : y.R.req = B.req) (j' : y.R.Joined) (u : Under x.1 rid F) :
    ∀ r ∈ (lawWith (bot l₀ want) (Prep.mends (J.link h) J.π.reading J.D.A s rid y) x).support,
      Step (some rid) x r.2 ∧ Under r.2.1 rid F ∧ r.1.o = y.o ∧ r.1.ε = y.ε ∧ r.1.R.req = y.R.req ∧ r.1.R.Joined ∧
        r.1.R.first = y.R.first ∧ r.1.R.named = y.R.named ∧ r.1.R.stage = y.R.stage := by
  intro r m
  unfold Prep.mends Prep.draws at m
  obtain ⟨r₁, m₁, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨r₂, m₂, m⟩ := mem_lawWith_seq.1 m
  rw [lawWith_call] at m₁ m₂
  obtain ⟨a₁, e₁, -⟩ := bot_draw ok m₁
  obtain ⟨a₂, sp, pr⟩ := bot_spoil a₁.ok m₂
  have b₁ : r₁.2.1.state.1.records rid = some B := e₁ ▸ b
  have u₂ : Under r₂.2.1 rid F := by
    by_cases v : x.1.state.2 rid = none
    · intro v₂
      refine .inl (sp B b₁ (by_contra fun f => ok.first rid B b f v) fun v₁ => v₂ (a₂.others rid (by simp) v₁))
    · refine a₂.under (by simp) fun _ => ?_
      rcases u v with t | ⟨g, e, w⟩
      exacts [.inl (a₁.spoiled t), .inr ⟨g, e, (a₁.kept rid v).2.trans w⟩]
  have st := a₁.trans (a₂.widen _)
  split at m
  · cases mem_lawWith_pure.1 m
    exact ⟨st, u₂, rfl, rfl, rfl, j', rfl, rfl, rfl⟩
  · rename_i e
    cases mem_lawWith_pure.1 m
    obtain ⟨B', b', p⟩ := pr _ e
    cases b₁.symm.trans b'
    dsimp only at p
    subst p
    exact ⟨st, u₂, rfl, rfl, rfl, joined_congr (B := B) q (fun _ t => t) j, rfl, rfl, rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss
