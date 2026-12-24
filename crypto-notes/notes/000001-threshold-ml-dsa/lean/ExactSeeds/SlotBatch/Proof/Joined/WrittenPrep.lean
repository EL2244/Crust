import ExactSeeds.SlotBatch.Proof.Joined.WrittenCare
import ExactSeeds.SlotBatch.Proof.Joined.SignsPageMid
import ExactSeeds.SlotBatch.Proof.Prep.Forward
/-! # The simulator of the preparation lets batches go on with openings that can occur -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (User Hash Adv user adversary put)
open Prep (preparing mends draws opens mix)
open Page (adversary_req handed)

theorem safe_of_leaves {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Safe (fun _ => True) P p := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩

variable {E : Setting} [E.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Batch.Dealing B}
/-- The input and the request of each name. -/
abbrev Heads (E : Setting) := E.Dg → Option (E.Name × E.Request)
omit [E.Chosen] in
def heads (s : E.Func) : Heads E := fun rid => (s.records rid).map fun R => (R.x, R.req)
omit [E.Chosen] in
theorem heads_note {s s' : E.Func} {rid R R'} (e : s.records rid = some R) (r : s'.records = update s.records rid (some R'))
    (x : R'.x = R.x) (q : R'.req = R.req) : heads s' = heads s := by
  funext y
  by_cases c : y = rid
  · subst c; simp [heads, r, e, x, q]
  · simp [heads, r, update_of_ne c]
theorem heads_bare (s : E.Func) : heads (Prep.bare s) = heads s := by
  funext y; simp only [heads, Prep.bare, Option.map_map]; rfl

variable (L : Prep.Reading E N) (k : Heads E)
variable (B) in
/-- The request is that of the name, and the openings can occur for it. -/
def Fair (rid : E.Dg) (r : BatchReq N) (o : Batch.Opened) : Prop :=
  ∃ p, k rid = some p ∧ r = L.req p.2.prog ∧ o ∈ (Batch.openings B r).support
def PageFair {K : Prep.Link E Δ} (rid : E.Dg) (y : Prep.Page K) : Prop :=
  ∃ p, k rid = some p ∧ y.R.req = p.2 ∧ y.o ∈ (Batch.openings B (L.req p.2.prog)).support
def PagesFair {K : Prep.Link E Δ} (book : E.Dg → Option (Prep.Page K)) : Prop := ∀ rid y, book rid = some y → PageFair L k rid y
def AskFair : Prep.Ask E Δ.rule → Prop
  | .draw rid z .. => Fair B L k rid z.1.r z.2
  | _ => True
variable {L k} {K : Prep.Link E Δ} {A : Mat}
theorem PageFair.note {rid} {y : Prep.Page K} (f : PageFair L k rid y) (P t ε e r o) (hP : P = y.R.req.prog) :
    Fair B L k rid (K.note L A P t ε e r o).r y.o := by
  obtain ⟨p, a, b, c⟩ := f
  exact ⟨p, a, by rw [hP, b]; rfl, by rw [hP, b]; exact c⟩
theorem PageFair.keep {rid} {y y' : Prep.Page K} (f : PageFair L k rid y) (o : y'.o = y.o) (q : y'.R.req = y.R.req) :
    PageFair L k rid y' := f.imp fun _ f => ⟨f.1, q.trans f.2.1, o ▸ f.2.2⟩
theorem opens_fair (sound : B.Sound) {s rid R} {y : Prep.Page K} (m : y ∈ (opens K L A s rid R).support) :
    y.R = R ∧ y.o ∈ (Batch.openings B (L.req R.req.prog)).support :=
  ⟨(Prep.Proof.opens_record m).1, by
    rw [← Prep.Proof.opens_law K L A s rid R sound]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, m, rfl⟩⟩
theorem fair_draws {s rid} {y : Prep.Page K} (f : PageFair L k rid y) : Safe (AskFair L k) (fun _ => True) (draws K L A s rid y) :=
  ⟨f.note _ _ _ _ _ _ rfl, fun _ => trivial⟩
theorem fair_mends {s rid} {y : Prep.Page K} (f : PageFair L k rid y) : Safe (AskFair L k) (PageFair L k rid) (mends K L A s rid y) := by
  refine ⟨f.note _ _ _ _ _ _ rfl, fun _ => ⟨trivial, fun r => ?_⟩⟩
  rcases r with _ | ⟨⟨_, ζ, _, _, ξ, κ⟩, car, priv⟩
  exacts [f, f.keep rfl rfl]
theorem fair_handed (c : E.Adv) (s s' : E.Func) {first : Prep.Acts (G := E) Δ Unit} (h : Safe (AskFair L k) (fun _ => True) first) :
    Safe (AskFair L k) (fun _ => True) (handed c s s' first) := by
  unfold handed
  split
  · exact Safe.ite (fun _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩
  · split
    exacts [h.seq fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  · trivial
theorem fair_simulator (sound : B.Sound) (M : E.Program → E.Matching) (x : E.Adv) {book : E.Dg → Option (Prep.Page K)} (ok : PagesFair L k book) :
    (∃ y, AskFair L k y ∧ ∃ f, Prep.simulator K L A M x book = .ask y f ∧ ∀ r, ∃ a, f r = .ret (a, book)) ∨
    ∃ f, Prep.simulator K L A M x book = .ask .look f ∧ ∀ s, heads s = k →
      Safe (AskFair L k) (fun r => PagesFair L k r.2) (f s) := by
  have play {P} (s : E.Func) (h : Leaves P (adversary M x s)) : Safe (AskFair (Δ := Δ) L k) P
      ((adversary M x s).via fun z => call (R := Prep.Ask.Ans) (.hash z)) :=
    (safe_of_leaves h).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  have main (s : E.Func) (hs : heads s = k) : Safe (AskFair L k) (fun r : Adv.Ans E x × _ => PagesFair L k r.2)
        (match (Prep.about s x).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
        | none => do
          let (a, s') ← (adversary M x (Prep.mix s book)).via fun z => call (R := Prep.Ask.Ans) (.hash z)
          handed x s s' (pure ()); pure (a, book)
        | some (rid, R) => do
          let y ← (book rid).elim (sample (Prep.opens K L A s rid R)) pure
          let y ← if x = .spoil rid ∧ y.R.first = none ∧ !y.mended then Prep.mends K L A s rid y else pure y
          let (a, s') ← (adversary M x (Prep.mix s (update book rid (some y)))).via fun z => call (R := Prep.Ask.Ans) (.hash z)
          let y := { y with R := (s'.records rid).getD y.R }
          handed x s s' (if y.drawn then pure () else Prep.draws K L A s rid y)
          let y := { y with drawn := y.drawn || y.R.first.isSome }
          let y ← if ¬ Prep.Ties (y.note K L A s rid) ∧ !y.mended then Prep.mends K L A s rid y else pure y
          pure (a, update book rid (some y))) := by
    split
    · exact (play _ (Guess.leaves_all (fun _ => trivial) _)).seq fun _ => (fair_handed _ _ _ (Safe.pure trivial)).seq fun _ => ok
    · rename_i rid R e
      obtain ⟨rid', -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨R', e₁, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      swap
      · cases e
      cases e
      have done (a : Adv.Ans E x) {y : Prep.Page K} (f : PageFair L k rid y) : PagesFair L k (a, update book rid (some y)).2 := by
        intro r y' q
        by_cases c : r = rid
        · subst c; cases (update_self r _ book).symm.trans q; exact f
        · exact ok r y' ((update_of_ne c _ book).symm.trans q)
      have join {α : Type} {t : Prop} [Decidable t] {y : Prep.Page K} {f : Prep.Page K → Prep.Acts (G := E) Δ α} {P}
          (g : PageFair L k rid y) (hf : ∀ y', PageFair L k rid y' → Safe (AskFair L k) P (f y')) :
          Safe (AskFair L k) P (if t then mends K L A s rid y >>= f else pure y >>= f) :=
        Safe.ite (fun _ => (fair_mends g).bind hf) fun _ => hf y g
      refine Safe.bind (mid := PageFair L k rid) ?_ fun y g => join g fun y₁ g₁ => ?_
      · cases b : book rid with
        | none => exact fun y m => ⟨(R.x, R.req), by rw [← hs, heads, e₁]; rfl, by rw [(opens_fair sound m).1],
          (opens_fair sound m).2⟩
        | some y => exact ok _ _ b
      have here : (mix s (update book rid (some y₁))).records rid = some y₁.R := by simp [mix]
      refine (play _ (adversary_req M x _ here)).bind fun ⟨a, s'⟩ ⟨B', hB', q, _⟩ => ?_
      dsimp only at hB'
      simp only [hB', Option.getD_some]
      have g₂ : PageFair L k rid { y₁ with R := B' } := g₁.keep rfl q
      exact (fair_handed _ _ _ (Safe.ite (fun _ => Safe.pure trivial) fun _ => fair_draws g₂)).seq fun _ =>
        join (g₂.keep rfl rfl) fun y₂ g₃ => done a g₃
  cases x with
  | hash z => exact Or.inl ⟨.hash z, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | fix t => exact Or.inl ⟨.fix t, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | points => exact Or.inl ⟨.points, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | go i n => exact Or.inl ⟨.go i n, trivial, _, rfl, fun r => ⟨r, rfl⟩⟩
  | name | «show» | spoil | enter | judge => exact Or.inr ⟨_, rfl, main⟩

/-! ## The preparation keeps inputs and requests -/

theorem heads_preparing {ρ : Rule} (M : E.Program → E.Matching) (c : Prep.Ask E ρ) (s : E.Func) (v) :
    Safe (fun _ => True) (fun y => heads y.2.1 = heads s) (preparing M L B A ρ c (s, v)) := by
  cases c with
  | hash z => exact ⟨trivial, fun _ => rfl⟩
  | fix | points | look => exact rfl
  | go i n | take i n =>
    refine Safe.pure ?_
    dsimp only
    repeat' first | rfl | split
  | draw rid z named gives =>
    simp only [preparing]
    split
    · exact Safe.ite (fun _ => Safe.map ((Safe.trivial _).weaken fun _ _ => rfl)) fun _ => rfl
    · exact rfl
  | spoil rid =>
    refine Safe.pure ?_
    split
    · have k := fun s' R' => heads_note (s' := s') (R' := R') ‹s.records _ = some _›
      split
      exacts [k _ _ rfl rfl rfl, rfl]
    · rfl
  | judge i n o =>
    refine Safe.pure ?_
    dsimp only
    split
    · split
      · have k := fun s' R' => heads_note (s' := s') (R' := R') ‹s.records _ = some _›
        split
        exacts [k _ _ rfl rfl rfl, rfl]
      · rfl
    all_goals rfl
theorem heads_user (X : E.Profile) (c : E.User) (s : E.Func) (n : ∀ i x p, c ≠ .start i x p) :
    Safe (fun _ => True) (fun y => heads y.2 = heads s) (user X c s) := by
  cases c with
  | start i x p => exact (n _ _ _ rfl).elim
  | draw i => exact Safe.ite (fun _ => fun _ _ => rfl) fun _ => rfl
  | _ => exact rfl
/-- A start keeps the names that are known, and a new one has the input of the start. -/
def Adds (X : E.Profile) (x : E.Name) (k k' : Heads E) : Prop :=
  (∀ rid p, k rid = some p → k' rid = some p) ∧ ∀ rid p, k' rid = some p → k rid = some p ∨ (p.1 = x ∧ X.parse x = some p.2)
theorem heads_start (X : E.Profile) (i x p) (s : E.Func) :
    Safe (fun _ => True) (fun y => Adds X x (heads s) (heads y.2)) (user X (.start i x p) s) := by
  have same : Adds X x (heads s) (heads s) := ⟨fun _ _ => id, fun _ _ => .inl⟩
  simp only [user]
  split
  · exact same
  rename_i y hy
  refine Safe.ite (fun _ => ⟨trivial, fun rid => Safe.pure ?_⟩) fun _ => same
  split
  swap
  · exact same
  cases e : s.records rid with
  | some R =>
    have k := fun s' R' => heads_note (s' := s') (R' := R') e
    refine Eq.mpr (congrArg (Adds X x _) ?_) same
    exact k _ _ rfl rfl rfl
  | none =>
    refine ⟨fun r q a => ?_, fun r q a => ?_⟩ <;> by_cases c : r = rid
    · subst c; simp [heads, e] at a
    · simpa [heads, SeedEngine.Setting.Func.note, update_of_ne c] using a
    · subst c
      simp only [heads, SeedEngine.Setting.Func.note, update_self, Option.getD_none, Option.map_some, Option.some.injEq] at a
      subst a; exact .inr ⟨rfl, hy⟩
    · exact .inl (by simpa [heads, SeedEngine.Setting.Func.note, update_of_ne c] using a)
end ExactSeeds.SlotBatch.Joined.Proof.Lined
