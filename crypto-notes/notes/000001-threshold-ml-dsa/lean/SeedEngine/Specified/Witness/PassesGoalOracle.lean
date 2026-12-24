import SeedEngine.Specified.Witness.PassesGoalDealt
import SeedEngine.Specified.Proof.WorkReads
/-! # The honest batch as an environment that calls the function under seeds

The coordinator runs the code of the corrupt targets, and so it needs few values of the function under their seeds and keys for covers. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Streaming Dealing
open Setup.Setting (Serves Look)
open Keyed.Proof
open Specified.Proof (reads_local reads_seq reads_bind reads_map reads_mono reads_const reads_congr reads_one reads_via)
open Proof.Join (overF_mono overF_const)
open scoped ENNReal

section Tools
variable {Q L L' α ι : Type} {R : Q → Type} {V : L → Type} {V' : L' → Type} {n : ℕ}

theorem reads_comp {q : ((l : L) → V l) → Prog Q R α} (h : Reads n q) {g : ((l : L') → V' l) → (l : L) → V l}
    (hg : ∀ l, Reads 1 fun t => (pure (g t l) : Prog Q R (V l))) : Reads n fun t => q (g t) := by
  obtain ⟨a, c, e⟩ := h
  choose b cb eb using hg
  let k : (x : Q ⊕ L) → Prog (Q ⊕ L') (Two R V') (Two R V x)
    | .inl x => call (R := Two R V') (.inl x)
    | .inr l => b l
  refine ⟨a.via k, (Prog.Calls.via (k := 1) (fun x => ?_) c).mono (one_mul n).le, fun t => ?_⟩
  · cases x
    exacts [.call _, cb _]
  · show q (g t) = _
    rw [e, via_via]
    congr 1
    funext x
    cases x with
    | inl x => simp only [k, Keyed.answering, via_call]
    | inr l => exact eb l t

theorem reads_each {m : ℕ} {f : Fin m → ((l : L) → V l) → Prog Q R α} (h : ∀ i, Reads n (f i)) : Reads (m * n) fun t => each m (f · t) := by
  choose a c e using h
  exact ⟨each m a, .each c, fun t => by simp only [via_each, e]⟩
end Tools

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {p : G.Plan} {wrap : G.H → ℕ → G.Msg → G.Str}

/-- The labels beside seeds that a party reads at a view. -/
def beside (v : G.View) : Finset G.Use :=
  univ.image (fun y : G.H × G.H => Use.join v.rid y.1 y.2) ∪ univ.image (fun y : G.H × Sym2 G.H => Use.verdict v.now y.1 y.2) ∪
    (univ.image (Use.pad (v.len + 1 : ℕ) v.now) ∪ G.family.image (Use.cover (v.len + 1 : ℕ) v.now))

omit [G.Chosen] in
theorem card_beside (v : G.View) : #(beside v) ≤ labels G 0 := by
  unfold beside labels
  rw [zero_add, one_mul, add_assoc (Fintype.card G.Sets), add_assoc (Fintype.card G.Sets)]
  refine le_add_left ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ((card_union_le _ _).trans ?_)))
  · exact card_image_le.trans (by simp [sq])
  · exact card_image_le.trans (by simp)
  · exact add_le_add card_image_le card_image_le

variable (p) in
/-- The plan on the values `s` of seeds and the answers `k` under other labels. -/
abbrev onTable (rid : G.Dg) (s : G.Sets → Use.Ans G (.seed rid G.plus)) (k : S.short.Streams) : G.Plan :=
  { p with known := Answers.table fun
    | .seed _ U => s U
    | u => S.read p.prog u (S.lengthened (Classical.arbitrary _) (.inl u) (k (.inl u))) }

section Rounds
variable (hP : p.prog.Shape X) {rid : G.Dg} {s : G.Sets → Use.Ans G (.seed rid G.plus)}

theorem table_near {v : G.View} {k k' : S.short.Streams} (e : ∀ u ∈ beside v, k (.inl u) = k' (.inl u)) (j : G.H) (ν) :
    AgreeOn j (fun u => (p.live ν j v).Wants u ∨ ∃ a b, u = .join v.rid a b) (onTable p rid s k).known (onTable p rid s k').known := by
  intro u has hu
  simp only [entries_table]
  have one (h : u ∈ beside v) := congrArg (fun a => S.read p.prog u (S.lengthened (Classical.arbitrary _) (.inl u) a)) (e u h)
  simp only [beside, mem_union, mem_image] at one
  cases u with
  | seed => rfl
  | join n a b =>
    obtain ⟨a', b', h⟩ := hu.resolve_left id
    exact one (.inl (.inl ⟨(a', b'), mem_univ _, h.symm⟩))
  | verdict g w a =>
    obtain ⟨-, rfl⟩ := hu.resolve_right nofun
    exact one (.inl (.inr ⟨(w, a), mem_univ _, rfl⟩))
  | pad r g a =>
    obtain ⟨-, rfl, rfl⟩ := hu.resolve_right nofun
    exact one (.inr (.inl ⟨a, mem_univ _, rfl⟩))
  | cover r g B =>
    obtain ⟨-, rfl, rfl⟩ := hu.resolve_right nofun
    exact one (.inr (.inr ⟨B, has.2, rfl⟩))

omit [G.Chosen] in
theorem near_reads {α : Type} (v : G.View) {q : S.short.Streams → Prog G.Call (Call.Ans G) α}
    (h : ∀ k k', (∀ u ∈ beside v, k (.inl u) = k' (.inl u)) → q k = q k') : Reads (labels G 0) q :=
  reads_mono (reads_local ((beside v).image .inl) fun k k' e => h k k' fun _ hu => e _ (mem_image_of_mem _ hu))
    (card_image_le.trans (card_beside v))

include hP

theorem sends_near {t t' : G.Table} {ν v f y} (e : ∀ j, AgreeOn j (p.live ν j v).Wants t t') :
    Plan.sends X { p with known := t } ν v f y = Plan.sends X { p with known := t' } ν v f y :=
  congrArg inTurn (funext fun j => if_congr Iff.rfl rfl (if_congr Iff.rfl
    (congrArg (fun q => Prod.fst <$> hashing q) (send_congr (L := p.live ν j v) hP (e j) _)) rfl))

theorem rounds_reads {ν} : ∀ n v o a, Reads (n * labels G 0) fun k : S.short.Streams => rounds X (onTable p rid s k) wrap ν n v o a
  | 0, _, _, a => reads_const _
  | n + 1, v, o, a => by
    refine reads_seq (hashing (advance call X p.prog p.lead v (o p.lead).msg
      (p.write (v.len + 1) (p.prog.keep (v.len + 1) (p.gather (p.prog.pub (p.prog.before (v.len + 1) a)) o))))) fun x => ?_
    let a' : G.Replies := fun x => if p.prog.round x = v.len + 1 then
      p.gather (p.prog.pub (p.prog.before (v.len + 1) a)) o (.prog x) else a x
    cases x with
    | none => exact reads_const (pure (a', none))
    | some v' =>
      exact reads_mono (reads_bind (near_reads v' fun k k' e => sends_near hP fun j => (table_near e j ν).mono fun _ => .inl)
        fun o' => rounds_reads n v' o' a') (by rw [add_one_mul, add_comm])

theorem finishing_reads {ν b} :
    Reads ((p.prog.last + 1) * labels G 0) fun k : S.short.Streams => finishing X (onTable p rid s k) wrap (ν, rid, b) := by
  refine reads_mono (reads_bind (near_reads ⟨rid, []⟩ fun k k' e => ?_) fun o => reads_bind (n := 0) (rounds_reads hP ..) fun y => ?_)
    (by rw [add_one_mul, add_comm, add_zero])
  · refine (sends_near hP fun j => (table_near e j ν).mono fun _ => .inl).trans (congrArg (Plan.sends X _ ν _ · _) (funext fun v => ?_))
    refine congrArg (β := Prog G.Call (Call.Ans G) G.Sent) (fun m : G.Mac => call (R := Call.Ans G) (Call.join v 1 m (p.first v)))
      (sum_congr rfl fun j hj => if_congr Iff.rfl rfl ?_)
    exact table_near (p := p) (s := s) e j ν (.join rid j v) (has_pair (ne_of_mem_erase hj).symm) (.inr ⟨j, v, rfl⟩)
  · rcases y with ⟨a, _ | y⟩
    exacts [reads_const _, reads_const (_ <$> closing p y.2)]

theorem batch_reads {Q : Type} {R : Q → Type} (run : (c : G.Call) → Prog Q R (Call.Ans G c)) (hash : (z : Y.Raw) → Prog Q R (Y.Ans z)) :
    Reads ((p.prog.last + 2) * labels G 0) fun k : S.short.Streams => batch X p wrap run hash k := by
  refine reads_seq _ fun ⟨ν, rid, b⟩ => ?_
  simp only [seen, inTurn, bind_map_left, Functor.map_map]
  refine reads_mono (reads_bind (reads_each (n := 1) fun i => ?_) fun s => reads_via (finishing_reads hP) run) ?_
  · split_ifs
    · exact reads_one (V := S.short.Ans) (.inl (.seed rid _)) fun a => S.read p.prog _ <$> (S.lengthen _ a).via hash
    · exact reads_const _
  · have : Fintype.card G.Sets ≤ labels G 0 := by unfold labels; omega
    rw [show p.prog.last + 2 = p.prog.last + 1 + 1 from rfl, add_one_mul (p.prog.last + 1)]
    omega
end Rounds

theorem batch_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (run hash) (k : S.short.Streams) :
    (batch X p wrap run hash k).via g = batch X p wrap (fun c => (run c).via g) (fun w => (hash w).via g) k := by
  simp only [batch, seen, inTurn, via_bind, via_map, via_each, via_ite, via_via, via_pure]
  refine bind_congr fun x => congrArg (· >>= _) (congrArg _ (congrArg _ (congrArg _ (funext fun i =>
    if_congr Iff.rfl (congrArg _ (via_via ..)) rfl))))

variable {P : Setup.Setting} {B β : Type} {RB : B → Type}

/-- The run is an environment that calls the function, if each answer that the corrupt holders read takes one value of it at most. -/
theorem jointRun_caller (hP : p.prog.Shape X) (pre : Prog B RB β) {known : (P.Dg → S.short.Fn) → β → S.short.Streams}
    (hk : ∀ b l, Reads (V := fun y : P.Dg × S.short.Key × S.short.Label => S.short.Ans y.2.2) 1 fun t =>
      (pure (known (fun n κ l => t (n, κ, l)) b l) : Prog (Top S P) Top.Ans _)) (run z) :
    ∃ A : Caller S P B RB (Outcome G), (∀ F, A.at F = jointRun X p wrap pre (known F) run z) ∧
      A.Calls Sum.isRight ((p.prog.last + 2) * labels G 0) ∧
      ∀ (o : B → Bool) n, pre.Calls o n → A.Calls (fun | .inl (.inl (.inl c)) => o c | _ => false) n := by
  let up : (c : G.Call) → Prog (Top S P) Top.Ans c.Ans
    | .draw i => call (R := Top.Ans) (.draw i (z i))
    | c => call (R := Top.Ans) (.run c)
  choose a c e using fun b => reads_comp (batch_reads (wrap := wrap) hP up fun w => call (R := Top.Ans) (.hash w)) (hk b)
  let k : (x : Top S P ⊕ P.Dg × S.short.Key × S.short.Label) → Caller S P B RB (Two Top.Ans (fun y => S.short.Ans y.2.2) x)
    | .inl c => .ask (.inl (.inr c)) .ret
    | .inr y => .ask (.inr y) .ret
  have adm {o} (h : ∀ j m, o (.inl (.inr (.admit j m))) = false) (l) :
      ((admitEach run l).via fun c => .ask (.inl c) .ret : Caller S P B RB Unit).Calls o 0 := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ⟨by simp [h], fun _ => ih.mono zero_le⟩
  refine ⟨(pre.via fun c => .ask (.inl (.inl (.inl c))) .ret) >>= fun b =>
    ((admitEach run (univ \ G.corrupt).toList).via fun c => .ask (.inl c) .ret) >>= fun _ => (a b).via k, fun F => ?_, ?_, fun o n h => ?_⟩
  · simp only [Caller.at, jointRun, via_bind, via_via]
    refine congrArg₂ bind rfl (funext fun b => congrArg₂ bind (via_self _) (funext fun _ => ?_))
    have := congrArg (fun q : Prog (Top S P) Top.Ans (Outcome G) => (q.via fun c => .ask (.inr c) .ret : Joint S P B RB _))
      (e b fun y => F y.1 y.2.1 y.2.2)
    dsimp only at this
    rw [batch_via, via_via] at this
    refine Eq.trans (congrArg (fun g => (a b).via g) (funext fun x => ?_)) (this.symm.trans ?_)
    · cases x <;> rfl
    · exact congrArg (batch X p wrap · _ _) (funext fun c => by cases c <;> rfl)
  · refine .bind_le (a := 0) (via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) (fun b => .bind (adm (fun _ _ => rfl) _) fun _ =>
      .via (k := 1) (fun x => ?_) (c b)) (by simp)
    cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
  · refine .bind_le (.via (k := 1) (fun c => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h) (fun b => .bind (adm (fun _ _ => rfl) _) fun _ =>
      via_none (fun x => ?_) _) (by simp)
    cases x <;> exact ⟨le_rfl, fun _ => trivial⟩

omit [G.Chosen] in
theorem at_map {α γ : Type} (f : α → γ) (A : Caller S P B RB α) (F) : Caller.at (f <$> A) F = f <$> A.at F := via_map ..

variable (T : Serves G S.short P) {I : Intake G} (D : Dealing P) {τ : P.Terms} {run : P.H → P.Id}

theorem shown_reads {Q : Type} {R : Q → Type} (b l) : Reads (V := fun y : P.Dg × S.short.Key × S.short.Label => S.short.Ans y.2.2) 1 fun t =>
    (pure (shownAnswers T (fun n κ l => t (n, κ, l)) D b l) : Prog Q R _) := by
  rcases b with _ | ⟨n, k⟩
  · exact reads_const (pure (Classical.arbitrary S.short.Streams l))
  simp only [shownAnswers, dealtAnswers, Option.elim]
  generalize S.short.keyOf l = a
  rcases a with U | a | U
  · exact reads_one (V := fun y : P.Dg × S.short.Key × S.short.Label => S.short.Ans y.2.2) (n, _, l) pure
  · dsimp only
    exact reads_const _
  · dsimp only
    split_ifs
    exacts [reads_one (V := fun y : P.Dg × S.short.Key × S.short.Label => S.short.Ans y.2.2) (n, _, l) pure, reads_const _]

/-- **The batch on dealt keys passes in the ideal world with the function as an oracle.** Some environment calls the function under seeds and keys for covers a
bounded number of times and is, for each function, the honest run from the dealer. It makes one deal and no call of the hashes of the dealer. In the mean
over a uniform function it passes in the ideal world but for `δ` and the price. -/
theorem dealt_oracle {M : G.Program → G.Matching} {C} {s : Sizes} (h : Premises S X M C s) (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) (z) {δ : ℝ}
    (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal δ) :
    ∃ A : Caller S P D.Post Post.Ans Prop, (∀ F, A.at F = Done p <$> dealtRun T X F p wrap D τ run z) ∧
      A.Calls Sum.isRight ((p.prog.last + 2) * labels G 0) ∧ A.Calls (fun | .inl (.inl (.inl c)) => c.deals | _ => false) 1 ∧
      A.Calls (fun | .inl (.inl (.inl c)) => c.hashes | _ => false) 0 ∧ ∀ N n m, (∀ F, Counted (A.at F) N n m) →
        1 - δ - price Y X s N n m ≤ overF S P fun F => goal T X I F Post.opens (dealtSimulator D) C M (A.at F) := by
  obtain ⟨A, e, c, d⟩ := jointRun_caller (wrap := wrap) (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1.shape (dealOut D τ run)
    (known := fun F => shownAnswers T F D) (shown_reads T D) (fun j => run (T.same j)) z
  have e' (F) : Caller.at (Done p <$> A) F = Done p <$> dealtRun T X F p wrap D τ run z := (at_map ..).trans (congrArg _ (e F))
  refine ⟨Done p <$> A, e', c.map, .map ((d _ _ (dealOut_calls D τ run (o := Post.deals) (fun _ _ _ => rfl) (fun _ => rfl) le_rfl)).of_le ?_),
    .map ((d _ _ (dealOut_calls D τ run (o := Post.hashes) (fun _ _ _ => rfl) (fun _ => rfl) le_rfl)).of_le ?_), fun N n m hN => ?_⟩
  · rintro (((_ | _) | _) | _) h <;> exact h
  · rintro (((_ | _) | _) | _) h <;> exact h
  · refine (overF_const (S := S) (P := P) _).ge.trans (overF_mono fun F => ?_)
    rw [e']
    exact (dealt_goal T F D h hC fits no hw fit inj z pos small).2 N n m (e' F ▸ hN F)

end SeedEngine.Specified.Witness
