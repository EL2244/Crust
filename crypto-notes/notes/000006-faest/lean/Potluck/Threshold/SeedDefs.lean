import Potluck.Threshold.Defs
/-! Hop 2, preliminaries: expectations against `mid`, and the transitions of `outer`. -/
namespace Faest
open Prog hiding pure bind
namespace Thr.Seeds
open Group
variable {G : Group} {α β : Type}

structure Env (G : Group) where
  H : Query → G.C.Ans
  k : G.C.Key
  pk : PK G.C.P
  share : G.Party → G.Triple
  keys : G.PairKeys

variable (E : Env G)

/-- Expectation of a program run against `mid`. -/
def X (p : Prog G.MidApi α) (c : Mid G) (f : α → Mid G → Rat) : Rat :=
  ex E.H (p.simulate (mid G E.k E.pk) c) fun r => f r.1 r.2

theorem X_pure (a : α) (c f) : X E (.pure a) c f = f a c := rfl
theorem X_bind (p : Prog G.MidApi α) (g : α → Prog G.MidApi β) (c f) :
    X E (p.bind g) c f = X E p c fun a c => X E (g a) c f := by
  simp only [X, simulate_bind, ex_bind]
theorem X_ask (q : MidQ G) (c f) :
    X E (ask (S := G.MidApi) q) c f = ex E.H (mid G E.k E.pk q c) fun r => f r.1 r.2 := by
  unfold X; rw [simulate_ask]
theorem X_unif (n) (k : Fin (n + 1) → Prog G.MidApi α) (c f) :
    X E (.unif n k) c f = avg fun i => X E (k i) c f := by
  simp only [X, simulate_unif, ex_unif]
theorem X_samples [Enum α] {p : (S : Sig) → Prog S α} (h : Samples p) (c f) :
    X E (p G.MidApi) c f = avg fun a => f a c := by
  simp only [X, h.simulate, ex_bind, ex_pure, h.ex]
theorem X_seeds (n t : Nat) (c f) : X E (vec (bits n) t) c f = avg fun a => f a c :=
  X_samples E ((samples_bits n).vec t) c f

theorem all_under {m} (H : Query → BitVec m) {P : α → Prop} {p : Prog (RO m) α} (h : All P p) : All P (under H p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih (H q) (h _)

theorem X_mono_on {P : α → Prop} {p : Prog G.MidApi α} (hp : All P p) {c f g}
    (h : ∀ a c, P a → f a c ≤ g a c) : X E p c f ≤ X E p c g :=
  expect_mono_on (all_under E.H (hp.simulate _ _)) fun r hr => h r.1 r.2 hr
theorem X_mono {p : Prog G.MidApi α} {c f g} (h : ∀ a c, f a c ≤ g a c) : X E p c f ≤ X E p c g :=
  expect_mono _ fun r => h r.1 r.2
theorem X_const (p : Prog G.MidApi α) (c) (x : Rat) : X E p c (fun _ _ => x) = x := expect_const _ _
theorem X_add (p : Prog G.MidApi α) (c f g) : X E p c (fun a c => f a c + g a c) = X E p c f + X E p c g :=
  expect_add _ _ _
theorem X_lsum (p : Prog G.MidApi α) (c) (l : List β) (f : α → Mid G → β → Rat) :
    X E p c (fun a c => lsum l (f a c)) = lsum l fun b => X E p c fun a c => f a c b := expect_lsum _ _ _
theorem X_le_on {P : α → Prop} {p : Prog G.MidApi α} (hp : All P p) {c f} {x : Rat}
    (h : ∀ a c, P a → f a c ≤ x) : X E p c f ≤ x := by
  have := X_mono_on E hp (c := c) (g := fun _ _ => x) h
  rwa [X_const] at this
theorem le_X_on {P : α → Prop} {p : Prog G.MidApi α} (hp : All P p) {c f} {x : Rat}
    (h : ∀ a c, P a → x ≤ f a c) : x ≤ X E p c f := by
  have := X_mono_on E hp (c := c) (f := fun _ _ => x) h
  rwa [X_const] at this
theorem avg_X_le [Enum β] {p : Prog G.MidApi α} {c} {f : β → α → Mid G → Rat} {x : Rat}
    (h : ∀ a c, avg (fun b => f b a c) ≤ x) : avg (fun b => X E p c (f b)) ≤ x := by
  unfold X ex
  rw [← expect_avg_comm _ fun (r : α × Mid G) b => f b r.1 r.2]
  exact expect_le _ fun r => h r.1 r.2

/-- One coordinate of a uniform vector may be drawn again. -/
theorem avg_set [Enum α] [Nonempty α] {n : Nat} (p : Fin n) (F : Vector α n → Rat) :
    avg F = avg fun v : Vector α n => avg fun a => F (v.set p a) := by
  let e : Vector α n × α → Vector α n × α := fun x => (x.1.set p x.2, x.1[p])
  have he : ∀ x, e (e x) = x := fun x => by simp [e]
  have := avg_inj e (fun a b h => by rw [← he a, h, he]) fun x => F x.1
  rw [avg_prod, avg_prod] at this
  simp only [avg_const] at this
  exact this.symm

abbrev SeedList (G : Group) := List ((G.Sid × G.Party) × G.Seed)

abbrev honest (cor : List G.Party) (sid : G.Sid) : List G.Party := sid.signers.filter (· ∉ cor)

/-- `key` is the key of the pair `ij`. -/
abbrev IsKey (keys : G.PairKeys) (ij : G.Party × G.Party) (key : G.Seed) : Prop :=
  ij.1 ≤ ij.2 ∧ key = G.pairKey keys ij.1 ij.2

def drawn (cor : List G.Party) (sid : G.Sid) (κ : Vector G.Seed G.n) : SeedList G :=
  (honest cor sid).map fun p => ((sid, p), κ[p])

theorem mem_drawn {cor} {sid sid' : G.Sid} {κ p x} :
    ((sid', p), x) ∈ drawn cor sid κ ↔ sid' = sid ∧ p ∈ honest cor sid ∧ x = κ[p] := by
  simp only [drawn, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩; cases h; exact ⟨rfl, ha, rfl⟩
  · rintro ⟨rfl, h, rfl⟩; exact ⟨p, h, rfl⟩

/-- The state after a presigning call that passes the key check, and after one that fails it. -/
def passed (o : Outer G) (sid : G.Sid) (κ : Vector G.Seed G.n) : Outer G :=
  ⟨o.corrupt, o.table, o.maskTable, sid :: o.seen, drawn o.corrupt sid κ ++ o.seeds, sid :: o.live⟩
def failed (o : Outer G) (sid : G.Sid) (κ : Vector G.Seed G.n) (tb : G.Table) : Outer G :=
  ⟨o.corrupt, tb, o.maskTable, sid :: o.seen, drawn o.corrupt sid κ ++ o.seeds, o.live⟩

theorem outer_presign (sid shares coins) (o : Outer G) : G.outer E.share E.keys (.presign sid shares coins) o =
    if sid ∈ o.seen ∨ ¬ sid.wellFormed then .pure (.refused, o) else
    (vec (bits _) G.n).bind fun κ =>
      if G.sharesOk E.share sid o.corrupt shares then
        (ask (S := G.MidApi) (.base (.presign sid coins))).bind fun r => .pure (r, passed o sid κ)
      else (G.expandAll sid κ (honest o.corrupt sid) coins o.table).bind fun x =>
        GF.random.bind fun v => .pure (.badKey v, failed o sid κ x.2) := rfl

theorem outer_expand (sid p κ) (o : Outer G) : G.outer E.share E.keys (.expand sid p κ) o =
    if sid ∈ o.live ∧ p ∈ o.corrupt ∧ ((sid, p), κ) ∈ o.seeds then
      (ask (S := G.MidApi) (.base (.reveal sid p))).bind fun r => .pure (Option.getD r G.noCoins, o)
    else (lazily G.randomCoins (sid, p, κ) o.table).bind fun x => .pure (x.1, { o with table := x.2 }) := rfl

theorem outer_mask (r i j key) (o : Outer G) : G.outer E.share E.keys (.mask r (i, j) key) o =
    if i ≤ j ∧ key = G.pairKey E.keys i j ∧ (i ∈ o.corrupt ∨ j ∈ o.corrupt) then
      (ask (S := G.MidApi) (.mask r (if i ∈ o.corrupt then i else j) (if i ∈ o.corrupt then j else i))).bind
        fun w => .pure (w, o)
    else (lazily (vec GF.random _) (r, (i, j), key) o.maskTable).bind fun x => .pure (x.1, { o with maskTable := x.2 }) := rfl

theorem outer_corrupt (i) (o : Outer G) : G.outer E.share E.keys (.corrupt i) o =
    if i ∈ o.corrupt ∨ G.f ≤ o.corrupt.length then .pure (none, o) else
    (ask (S := G.MidApi) (.base (.corrupt i))).bind fun _ =>
      .pure (some ⟨E.share i, Vector.ofFn (G.pairKey E.keys i), o.seeds.filter fun e => e.1.2 = i⟩,
        { o with corrupt := i :: o.corrupt }) := rfl

theorem outer_ro (q) (o : Outer G) : G.outer E.share E.keys (.ro q) o =
    (ask (S := G.MidApi) (.base (.ro q))).bind fun r => .pure (r, o) := rfl
theorem outer_sign (m r) (o : Outer G) : G.outer E.share E.keys (.sign m r) o =
    (ask (S := G.MidApi) (.base (.sign m r))).bind fun r => .pure (r, o) := rfl
theorem outer_round1 (sid i Q m) (o : Outer G) : G.outer E.share E.keys (.round1 sid i Q m) o =
    (ask (S := G.MidApi) (.round1 sid i Q m)).bind fun r => .pure (r, o) := rfl
theorem outer_round2 (sid i msg a m) (o : Outer G) : G.outer E.share E.keys (.round2 sid i msg a m) o =
    (ask (S := G.MidApi) (.base (.round2 sid i msg a m))).bind fun r => .pure (r, o) := rfl

theorem pair_comm (i j : G.Party) : G.pair i j = G.pair j i := by
  simp only [pair, Fin.le_def]; split <;> split <;> first | rfl | (ext <;> dsimp only <;> omega)

theorem expandAll_cons {S} (sid κ p ps coins tb) : G.expandAll (S := S) sid κ (p :: ps) coins tb =
    (lazily G.randomCoins (sid, p, κ[p]) tb).bind fun x => G.expandAll sid κ ps (coins.set p x.1) x.2 := rfl

theorem all_any {S} {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h p)

theorem all_expand {S} [BEq α] {d : Prog S β} (y : α) (tb) :
    All (fun x => x.2 = tb ∨ x.2 = (y, x.1) :: tb) (lazily d y tb) := by
  unfold lazily; split
  · exact .inl rfl
  · exact all_any fun _ => .inr rfl

theorem all_expandAll {S} (sid κ ps coins) (tb : G.Table) :
    All (fun x => ∃ l : G.Table, x.2 = l ++ tb ∧ ∀ e ∈ l, e.1.1 = sid) (G.expandAll (S := S) sid κ ps coins tb) := by
  induction ps generalizing coins tb with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    rw [expandAll_cons]
    refine (all_expand _ tb).bind fun x hx => (ih _ _).mono ?_
    rintro z ⟨l, h1, h2⟩
    rcases hx with hx | hx
    · exact ⟨l, hx ▸ h1, h2⟩
    · refine ⟨l ++ [((sid, p, κ[p]), x.1)], by rw [h1, hx]; simp, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact h2 e he
      · rw [List.mem_singleton.1 he]

/-- The query starts the session `sid`. -/
def Starts (q : Call G) (o : Outer G) (sid : G.Sid) : Prop := ∃ shares coins, q = .presign sid shares coins ∧
  ¬ (sid ∈ o.seen ∨ ¬ sid.wellFormed) ∧ G.sharesOk E.share sid o.corrupt shares = true

inductive Step (q : Call G) (o : Outer G) : Outer G → Prop
  | same : Step q o o
  | expand (sid : G.Sid) (p : G.Party) (κ c) : q.isPrf = true →
    ¬ (sid ∈ o.live ∧ p ∈ o.corrupt ∧ ((sid, p), κ) ∈ o.seeds) →
    Step q o { o with table := ((sid, p, κ), c) :: o.table }
  | mask (r : Request G) (ij key w) : q.isPrf = true → (IsKey E.keys ij key → ¬ (ij.1 ∈ o.corrupt ∨ ij.2 ∈ o.corrupt)) →
    Step q o { o with maskTable := ((r, ij, key), w) :: o.maskTable }
  | corrupt (i) : Step q o { o with corrupt := i :: o.corrupt }
  | pass (sid κ) : sid ∉ o.seen → Starts E q o sid → Step q o (passed o sid κ)
  | fail (sid κ) (l : G.Table) : sid ∉ o.seen → (∀ e ∈ l, e.1.1 = sid) → Step q o (failed o sid κ (l ++ o.table))

theorem all_step (q : Call G) (o : Outer G) : All (fun r => Step E q o r.2) (G.outer E.share E.keys q o) := by
  cases q with
  | ro q => exact fun _ => Step.same
  | sign m r => exact fun _ => Step.same
  | expand sid p κ =>
    rw [outer_expand]; split
    · exact fun _ => Step.same
    · next h =>
      refine (all_expand _ _).bind fun x hx => all_pure.2 ?_
      rcases hx with hx | hx <;> rw [hx]
      · exact .same
      · exact .expand sid p κ _ rfl h
  | mask r ij key =>
    obtain ⟨i, j⟩ := ij
    rw [outer_mask]
    by_cases h : i ≤ j ∧ key = G.pairKey E.keys i j ∧ (i ∈ o.corrupt ∨ j ∈ o.corrupt)
    · rw [ite_eq_left h]; exact fun _ => Step.same
    · rw [ite_eq_right h]
      refine (all_expand _ _).bind fun x hx => all_pure.2 ?_
      rcases hx with hx | hx <;> rw [hx]
      · exact .same
      · exact .mask r (i, j) key _ rfl fun a b => h ⟨a.1, a.2, b⟩
  | corrupt i =>
    rw [outer_corrupt]; split
    · exact Step.same
    · exact fun _ => Step.corrupt i
  | presign sid shares coins =>
    rw [outer_presign]; split
    · exact Step.same
    · next h =>
      refine all_any fun κ => ?_
      split
      · next h2 => exact fun _ => Step.pass sid κ (fun x => h (.inl x)) ⟨_, _, rfl, h, h2⟩
      · refine (all_expandAll _ _ _ _ _).bind fun x ⟨l, h1, h2⟩ => all_any fun v => all_pure.2 ?_
        rw [h1]; exact .fail sid κ l (fun x => h (.inl x)) h2
  | round1 => exact fun _ => Step.same
  | round2 => exact fun _ => Step.same

theorem all_run {I : Outer G → Prop} (h : ∀ q o o', Step E q o o' → I o → I o') (A : Prog G.Api α) {o} (ho : I o) :
    All (fun r => I r.2) (A.simulate (G.outer E.share E.keys) o) :=
  all_simulate (fun q o ho => (all_step E q o).mono fun _ hs => h q o _ hs ho) A ho

structure WF (o : Outer G) : Prop where
  live : ∀ sid ∈ o.live, sid ∈ o.seen
  seeds : ∀ sid p κ, ((sid, p), κ) ∈ o.seeds → sid ∈ o.seen

theorem wf_init : WF ({} : Outer G) := ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

theorem WF.failed {o : Outer G} (h : WF o) (sid κ tb) : WF (failed o sid κ tb) :=
  ⟨fun x hx => List.mem_cons_of_mem _ (h.live x hx), fun _ _ _ hx =>
    List.mem_cons.2 ((List.mem_append.1 hx).imp (fun h => (mem_drawn.1 h).1) (h.seeds _ _ _))⟩

theorem WF.passed {o : Outer G} (h : WF o) (sid κ) : WF (passed o sid κ) :=
  ⟨fun x hx => List.mem_cons.2 ((List.mem_cons.1 hx).imp id (h.live x)),
    (h.failed sid κ []).seeds⟩

theorem Step.wf {E : Env G} {q o o'} (s : Step E q o o') (h : WF o) : WF o' := by
  cases s with
  | same => exact h
  | expand | mask => exact ⟨h.live, h.seeds⟩
  | corrupt => exact ⟨h.live, h.seeds⟩
  | pass => exact h.passed _ _
  | fail => exact h.failed _ _ _

/-- The adversary has expanded the seed of a live session without having been given it. -/
def Bad (o : Outer G) : Prop := ∃ e ∈ o.table, e.1.1 ∈ o.live ∧ ((e.1.1, e.1.2.1), e.1.2.2) ∈ o.seeds

theorem Step.bad {E : Env G} {q o o'} (s : Step E q o o') (h : Bad o) : Bad o' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  cases s with
  | same | mask => exact ⟨e, h1, h2, h3⟩
  | expand => exact ⟨e, List.mem_cons_of_mem _ h1, h2, h3⟩
  | corrupt => exact ⟨e, h1, h2, h3⟩
  | pass => exact ⟨e, h1, List.mem_cons_of_mem _ h2, List.mem_append_right _ h3⟩
  | fail => exact ⟨e, List.mem_append_right _ h1, h2, List.mem_append_right _ h3⟩

/-- The adversary has used a pair's key without having been given it. -/
def BadKey (o : Outer G) : Prop := ∃ e ∈ o.maskTable, IsKey E.keys e.1.2.1 e.1.2.2

theorem Step.badKey {E : Env G} {q o o'} (s : Step E q o o') (h : BadKey E o) : BadKey E o' := by
  cases s with
  | mask => exact h.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  | _ => exact h

end Thr.Seeds
end Faest
