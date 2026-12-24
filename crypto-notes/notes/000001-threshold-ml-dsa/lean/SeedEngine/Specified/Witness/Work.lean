import SeedEngine.Specified.Proof.WorkCountsReads
import SeedEngine.Witness.GameSmall
/-! # Controls for the counts of work

A test of Verdict does read a gap, the count of draws needs the bound on the depth of trees, and a read does take the streams of other steps. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Work
open Common Finset Function Classical Setting SeedEngine.Witness

section Tools
variable {Q Q' L α β : Type} {R : Q → Type} {R' : Q' → Type} {V : L → Type} {m n : ℕ}

/-- Programs that read no entry do not depend on the table. -/
theorem same_of_reads {p : ((l : L) → V l) → Prog Q R α} (h : Reads 0 p) (t t') : p t = p t' := by
  obtain ⟨a, c, e⟩ := h
  rw [e, e]
  clear e
  induction a using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample]; exact congrArg _ (funext fun b => ih b (c b))
  | hc x k ih =>
    cases x with
    | inl x => simp only [via_bind, via_call, Keyed.answering]; exact congrArg _ (funext fun b => ih b (c.2 b))
    | inr l => exact absurd c.1 (show ¬ 1 ≤ 0 by decide)

/-- On each path the program draws at least n times. -/
def Least : Prog Q R α → ℕ → Prop
  | .ret _, n => n = 0
  | .draw _ k, n => ∀ b, Least (k b) (n - 1)
  | .ask _ k, n => ∀ r, Least (k r) n

theorem least_mono {p : Prog Q R α} (h : Least p n) (l : m ≤ n) : Least p m := by
  induction p generalizing m n with
  | ret a => exact Nat.le_zero.1 (l.trans_eq h)
  | draw q k ih => exact fun b => ih b (h b) (Nat.sub_le_sub_right l _)
  | ask x k ih => exact fun r => ih r (h r) l

theorem least_zero (p : Prog Q R α) : Least p 0 := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih
  | ask x k ih => exact ih

theorem least_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Least p m) (k : ∀ a, Least (f a) n) : Least (p >>= f) (m + n) := by
  induction p generalizing m with
  | ret a => exact least_mono (k a) (by have : m = 0 := h; omega)
  | draw q g ih => exact fun b => least_mono (ih b (h b)) (by omega)
  | ask x g ih => exact fun r => ih r (h r)

theorem least_seq (p : Prog Q R α) {f : α → Prog Q R β} (k : ∀ a, Least (f a) n) : Least (p >>= f) n :=
  least_mono (least_bind (least_zero p) k) (zero_add n).ge

theorem least_pos {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c) (k : Least p n) : Least (if c then p else p') n := by
  rwa [if_pos h]

theorem least_sample (p : PMF α) : Least (sample p : Prog Q R α) 1 := fun _ => rfl

theorem least_via {p : Prog Q R α} (h : Least p n) (g : (x : Q) → Prog Q' R' (R x)) : Least (p.via g) n := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact least_seq (g x) fun r => ih r (h r)

theorem least_le (some : ∀ x, Nonempty (R x)) {p : Prog Q R α} (h : Least p m) (h' : Draws p n) : m ≤ n := by
  induction p generalizing m n with
  | ret a => exact h.le.trans n.zero_le
  | draw q k ih =>
    obtain ⟨b, -⟩ := q.support_nonempty
    have := ih b (h b) (h'.2 b)
    have := h'.1
    omega
  | ask x k ih => exact ih (some x).some (h _) (h' _)
end Tools

/-! ## A test of Verdict reads a gap -/

/-- The small setting with one tie. -/
@[reducible] def tied : Setting := { Small.G with Tie := fun _ => Unit, ties := fun _ => inferInstance }

instance : tied.Chosen := ⟨⟨{0}, rfl⟩⟩

/-- A program with no place, no round and no ring to test, in which holder 1 is a dealer. -/
@[reducible] def bare : tied.Program where
  preparers := ∅
  targets := ∅
  round _ := 0
  role _ := .idle
  mask _ t := t
  maskSlot _ := ()
  depth := 0
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ l := l.elim
  out _ _ := none
  early _ _ := ()
  late _ _ := ()
  dealers := {1}
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side _ := ⟨(), 0, fun _ _ _ => none, fun _ _ _ => none, 0, fun _ _ _ _ => trivial, fun _ => trivial⟩
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := ∅
  narrow := ∅
  into _ _ := none
  lines := []
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none
  rings := some ∅

/-- A track with nothing recorded. -/
def blank {G : Setting} (v : G.View) : G.Track := ⟨0, fun _ _ => none, fun _ => none, v, False, 0, 0, fun _ => none, none⟩

/-- The state in which each run is r and each name has the track of the view v. -/
def holding {G : Setting} (r : G.Mirror) (v : G.View) : G.Sim :=
  ⟨none, fun _ _ => r, fun _ => some (blank v), fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

theorem sound_bare (M : tied.Matching) (t : tied.Table) (sums) (y : tied.PerTie) (h : M.gap = fun _ _ _ _ => y) :
    (blank ⟨default, []⟩).Sound M bare t ⟨default, []⟩ sums ↔ y = 0 := by
  have linked : bare.Linked := ⟨1, mem_singleton_self _⟩
  have reply (x) : bare.reply (⟨default, []⟩ : tied.View).seen x = 0 := by
    simp [Program.reply, View.seen, Seen.step]
  have gaps : (blank ⟨default, []⟩).gaps M bare t ⟨default, []⟩ sums = y := by simp only [Track.gaps, blank, h]
  refine ⟨fun s => gaps ▸ (s.2.2.2 linked).1, fun e => ⟨id, fun x _ _ => (reply x).symm, fun c l => ?_,
    fun _ => ⟨gaps.trans e, funext fun k => k.2.elim0⟩⟩⟩
  cases l with
  | place p => simp [Track.rowValue, Program.Checked, Program.Opens]
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | coin b =>
    cases c <;> simp only [Track.rowValue]
    rw [reply, if_pos linked]
    exact sub_zero _
  | leaves j =>
    simp only [Track.rowValue, Option.map_some, Option.getD_some]
    split_ifs with a
    · obtain rfl := mem_singleton.1 a
      cases c <;> simp [Program.row, Program.linkRow, Row.value]
    · rfl

/-- With no ring, no private reply and no other preparer, a test of Verdict fails exactly if the view is not true. -/
theorem passes_iff {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (L : G.Copy) (i : G.H) (n : ℕ) (y : G.Ver)
    (len : L.view.len = L.req.prog.last) (got : ∀ p, L.req.prog.target p = none) (others : L.req.prog.preparers = ∅)
    (rings : X.rings L.req.prog = ∅) :
    let s := holding (.live L) L.view
    (front X M (.verdict i n y) s).Calls (fun | .inr (.judge _ _ none) => true | _ => false) 0 ↔
      (blank L.view).Sound (M L.req.prog) L.req.prog (s.table L.req.prog) L.view (s.sums L.req.prog (blank L.view) L.view) := by
  intro s
  have run : s.runs i n = .live L := rfl
  have track : s.tracks L.view.rid = some (blank L.view) := rfl
  simp only [front, Setting.simulator, run, track, acts, via_bind, via_call]
  refine ⟨fun h => by_contra fun c => ?_, fun h => ⟨le_rfl, fun las => ?_⟩⟩
  · have := h.2 0
    simp only [Prog.bind] at this
    rw [if_neg (by exact fun a => c a.2.2.2.1)] at this
    exact absurd this.1 (show ¬ 1 ≤ 0 by decide)
  · simp only [Prog.bind]
    rw [if_pos (by exact ⟨len, by simp [got], by simp [Others, others], h, by simp [rings]⟩)]
    exact ⟨le_rfl, fun _ => trivial⟩

/-- **A test of Verdict does read a gap.** The claim on gaps fails with no read in place of one. -/
theorem verdict_reads_gap : ¬ ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
    Reads (V := fun _ : G.Program × (G.Sets → Option G.Stream) × G.Vals × G.Replies × G.Replies => G.PerTie) 0 fun t =>
      front X (fun P => { M P with gap := fun a b c d => t (P, a, b, c, d) }) c s := fun h => by
  let L : tied.Copy := ⟨⟨bare, default, default⟩, ⟨default, []⟩, 0, fun _ => none⟩
  let X : tied.Profile := ⟨fun _ => none, fun _ _ _ => none, ∅, ∅, 0⟩
  have e := same_of_reads (h tied X (fun _ => ⟨0, 0, 0, 0⟩) (.verdict 1 0 0) (holding (.live L) L.view)) (fun _ => 0) fun _ => 1
  have last : bare.last = 0 := by simp [Program.last, Program.closing, Program.span, Program.height]
  have test (y : tied.PerTie) := (passes_iff X (fun _ => ⟨0, 0, 0, fun _ _ _ _ => y⟩) L 1 0 0 last.symm (fun _ => rfl) rfl rfl).trans
    (sound_bare _ _ _ y rfl)
  have pass := (test 0).2 rfl
  exact one_ne_zero (α := ZMod q) (congrFun ((test 1).1 (e ▸ pass :)) ⟨(), ()⟩)

/-! ## The count of draws needs the bound on depth -/

/-- A program in which holder 1 deals a tree of depth 3, where the setting allows none. -/
@[reducible] def deep : Small.G.Program :=
  { Small.prog ∅ .idle none fun _ => none with preparers := {1}, dealers := {1}, layers := fun _ => 3, depth := 5 }

theorem least_grow {G : Setting} {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (g : G.Dg) (j : G.H)
    {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, Least (part i z) 1) : ∀ n, Least (grow ask g j part n) n
  | 0 => rfl
  | n + 1 => least_bind (least_grow ask g j hp n) fun _ => least_bind (n := 0) (hp _ _) fun _ => least_zero _

theorem answers_exist {G : Setting} [G.Chosen] : ∀ c : G.Both, Nonempty (Both.Ans G c)
  | .inl c => by cases c <;> first | exact ⟨()⟩ | exact ⟨none⟩
  | .inr c => by
    cases c with
    | hash z => cases z <;> infer_instance
    | _ => first | exact ⟨()⟩ | exact ⟨none⟩ | exact ⟨0⟩

/-- A dealer outside the chosen set draws once for each part of its tree. -/
theorem deals_draws {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (L : G.Copy) (i : G.H) (n : ℕ) (entry)
    (targets : L.req.prog.targets = ∅) (early : L.view.len < L.req.prog.last) (prepares : i ∈ L.req.prog.preparers)
    (round : L.view.len + 1 = L.req.prog.tied + 4) (deals : i ∈ L.req.prog.dealers) (outside : i ∉ G.plus.1) :
    Least (front X M (.join i n 0 entry) (holding (.joining L) L.view)) (parts (L.req.prog.layers i)) := by
  refine least_seq _ fun _ => least_via ?_ _
  simp only [Setting.simulator, holding]
  refine least_pos ⟨by simp [Others, targets], by simp [targets]⟩ (least_seq _ fun _ => ?_)
  unfold sends
  dsimp only
  refine least_pos early (least_pos prepares (least_bind (n := 0) ?_ fun _ => rfl))
  unfold sendsRound
  iterate 5 refine least_seq _ fun _ => ?_
  refine least_bind (n := 0) (least_mono (least_grow _ _ _ (fun _ _ => ?_) _) ?_) fun _ => rfl
  · rw [if_neg outside]
    exact least_sample _
  · rw [if_pos ⟨round, deals⟩]
    exact le_rfl

/-- **The premise on depth is needed.** With a deeper tree a step draws more often than the claim allows. -/
theorem depth_needed : ¬ ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
    Draws (front X M c s) (4 + parts G.deep) := fun h => by
  let L : Small.G.Copy := ⟨⟨deep, default, default⟩, ⟨default, List.replicate 3 (⟨0, 0, 0, 0⟩, default)⟩, 0, fun _ => none⟩
  have last : deep.last = 5 := by simp [Program.last, Program.closing, Program.span, Program.height]
  have := least_le answers_exist (deals_draws (Small.profile fun _ => deep) Small.matching L 1 0 (fun _ => ()) rfl
    (last.symm ▸ (by decide : 3 < 5)) (mem_singleton_self _) rfl (mem_singleton_self _)
    (show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide)) (h ..)
  exact absurd (this : parts 3 ≤ 4 + parts 0) (by decide)

/-! ## A read takes the streams of other steps -/

/-- No keys. -/
def noKeys : Reach Unit := ⟨0, Fin.elim0, finZeroElim⟩

/-- A hash with no pages for the first coin. -/
def plainHash : Hashing Small.G :=
  { Page := Unit, No := Unit, first := noKeys, join := ⟨fun _ => (), fun _ => finZeroElim, fun _ => funext finZeroElim, fun _ => rfl⟩
    Fresh := Unit, Beside := Unit }

/-- Streams of one bit. -/
def bits : Streaming plainHash :=
  { Key := Unit, Other := Unit, reach := fun _ => noKeys, Plain := fun _ => Bool, read := fun _ _ _ => Classical.arbitrary _
    seeds := fun _ h => absurd rfl h }

/-- **The exception for reads is needed.** The answer to a read depends on the streams under labels of other steps. -/
theorem read_takes_streams : ¬ ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G)
    (C : Finset G.Sets) (F : S.short.Fn) (M : G.Program → G.Matching) (τ : Y.Book) (g : S.long.Streams) (c : S.Act) s g',
    (∀ u, g (.inl u) = g' (.inl u)) → simulator X I C F M τ g c s = simulator X I C F M τ g' c s := fun h => by
  let g (b : Bool) : bits.long.Streams
    | .inl _ => (finZeroElim, false)
    | .inr _ => (finZeroElim, b)
  have hidden : bits.short.keyOf (.inr (.inl Small.G.plus, ())) ∈ hiddenKeys {Small.G.plus} := by simp [Keying.keyOf, hiddenKeys]
  have e := h Small.G plainHash bits (Small.profile fun _ => deep) ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ {Small.G.plus}
    (fun _ l => (bits.short.some l).some) Small.matching (fun _ => ()) (g false) (.read (.inl Small.G.plus) ())
    ((⟨0, fun _ _ => none⟩, holding .unused ⟨default, []⟩), none) (g true) fun _ => rfl
  simp only [simulator, given, if_pos hidden] at e
  cases congrArg (·.1.2) (Prog.ret.inj e)

end SeedEngine.Specified.Witness.Work
