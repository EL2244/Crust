import Freshet.Dealing.Witness.Run
import Common.Tools.Prog
/-! # False rows occur (proof of `FalseRowsOccur`)

The corrupt party 0 deals row points that lie on no line over the three honest parties. If the weights at its header are
zero, its zero scores pass at every party, the honest parties echo the deal, and party 0 is in the base. An adversary that
makes these moves for one fixed choice of the oracles' values reaches false rows whenever the oracles give those values,
which has positive chance. -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-! ## The run under fixed values -/
section
variable (g : Oracles tiny) (a : Rho × Mat)
/-- What the corrupt dealer deals to party `l`: zeros, but row points that are 1 at party 1 and 0 elsewhere. -/
def badHold (l : Party tiny) : Holding tiny := ⟨0, 0, 0, fun _ _ => if l = 1 then (1 : tiny.F) else 0, 0, []⟩
/-- Its submission, with true roots and zero scores. -/
def subB : Submission tiny := ⟨0, 0, 0, fun l => g (.root 0 0 l (g (.salt 0 0 l)) (badHold l) 0), badHold, 0, 0, []⟩
/-- Its header digest. -/
def hdB : Dig := g (.header 0 0 (subB g).cm (subB g).bodies ((subB g).listed, []) (subB g).roots)
/-- What party `l` takes from dealer `i`, with a pass. -/
def gotB (l i : Party tiny) : Option ((Dig × Scores tiny) × (Lot tiny → Dig) × Holding tiny × Bool) :=
  if i ∈ tiny.C then some ((hdB g, 0), (subB g).cm, badHold l, true) else gotAll g a l i
/-- The deal that counts all four dealers. -/
def dealB : Deal tiny :=
  ⟨univ, fun i => if i ∈ tiny.C then (hdB g, 0) else (hdOf g a i, scOf g a i),
    fun i => if i ∈ tiny.C then (subB g).cm else fun b => (sealedOf g a i b).1, fun _ _ => 0, fun _ _ => 1⟩
theorem dealB_ok : (dealB g a).Ok := dealOf_ok g a
/-- Zero weights pass the false points. -/
theorem passes_bad (l : Party tiny) : Passes (⟨0, 0⟩ : Weights tiny) 0 (badHold l) 0 l := by
  refine ⟨(passes_zero ⟨0, 0⟩ l).1, ?_⟩
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · show RangeKeys.Progress.score (0, 0) 0 _ = 0
    unfold RangeKeys.Progress.score; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  · show RangeKeys.Progress.score (0, 0) 0 _ = 0
    unfold RangeKeys.Progress.score; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
theorem giveB_step (hw : g (.weights 0 0 (hdB g)) = ⟨0, 0⟩) {s : State tiny} {l : Party tiny}
    (hs : s.sub 0 0 = some (subB g)) (hg : (s.proc 0 l).got 0 = none) :
    fixed g (act s 0 l a (.give 0)) =
      .pure (some (), s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotB g a l 0) }) := by
  have h0 : (0 : Party tiny) ∈ tiny.C := Finset.mem_singleton_self _
  have e : gotB g a l 0 = some ((hdB g, 0), (subB g).cm, badHold l, decide (g (.root 0 0 l (g (.salt 0 0 l)) (badHold l) 0) =
      (subB g).roots l ∧ Passes (g (.weights 0 0 (hdB g))) 0 (badHold l) 0 l)) := by
    rw [decide_eq_true ⟨rfl, by rw [hw]; exact passes_bad l⟩]; simp only [gotB, if_pos h0]
  rw [e]; simp only [act, hs]; rw [if_pos ⟨h0, hg⟩]; rfl
theorem submitB_step (s : State tiny) : fixed (answers g) (host a (.submit 0 0 (subB g)) s) =
    .pure (true, { s with sub := update s.sub 0 (update (s.sub 0) 0 (some (subB g))) }) := by
  simp only [host]; rw [if_pos (show (0 : Party tiny) ∈ tiny.C from Finset.mem_singleton_self _)]; rfl
theorem echoB_step {s : State tiny} {l : Party tiny} (hp : (s.proc 0 l).deal = none) (hg : (s.proc 0 l).got = gotB g a l) :
    fixed g (act s 0 l a (.echoDeal (dealB g a))) =
      .pure (some (), s.put 0 l { s.proc 0 l with deal := some (dealB g a) }) := by
  simp only [act]
  rw [if_pos ⟨hp, dealB_ok g a, fun i _ => ⟨if i ∈ tiny.C then badHold l else holdOf g i l, by
    rw [hg]; by_cases hi : i ∈ tiny.C <;> simp [gotB, gotAll, dealB, hi]⟩⟩]
  rfl
/-- The corrupt party's submission in the state. -/
def subAllB : Party tiny → Option (Submission tiny) := update (fun _ => none) 0 (some (subB g))
/-- Party `l` with the dealers that meet `T` taken. -/
def gotPB (l : Party tiny) (T : Party tiny → Prop) : Process tiny :=
  { Process.empty with got := fun i => if T i then gotB g a l i else none }
/-- After the takes. -/
def B1 (l : Party tiny) : Process tiny := { Process.empty with got := gotB g a l }
/-- After the echoes of the deal. -/
def B2 (l : Party tiny) : Process tiny := { B1 g a l with deal := some (dealB g a) }
theorem gotPB_update (done : Party tiny × Party tiny → Prop) (l i : Party tiny) :
    update (fun l' => gotPB g a l' fun i' => done (l', i')) l
      { gotPB g a l (fun i' => done (l, i')) with got := update (gotPB g a l fun i' => done (l, i')).got i (gotB g a l i) } =
    fun l' => gotPB g a l' fun i' => (l', i') = (l, i) ∨ done (l', i') := by
  funext l'
  by_cases e : l' = l
  · subst e; simp only [update_self, gotPB]
    congr 1; funext i'; by_cases e' : i' = i
    · subst e'; simp
    · simp [e']
  · rw [update_of_ne e]; simp only [gotPB]
    congr 1; funext i'; simp [e]
theorem gotB_phase (hw : g (.weights 0 0 (hdB g)) = ⟨0, 0⟩) {s : State tiny}
    (h : AtH dealtAll (subAllB g) (fun _ => .empty) s) :
    ∃ s', Runs g a (pairs.map gotMove) s s' ∧ AtH dealtAll (subAllB g) (B1 g a) s' := by
  obtain ⟨s', r, h'⟩ := phase (g := g) (a := a) gotMove
    (fun done s => AtH dealtAll (subAllB g) (fun l => gotPB g a l fun i => done (l, i)) s) pairs pairs_nodup
    (fun done x s hx hd hs => by
      obtain ⟨l, i⟩ := x
      have hl : l ∉ tiny.C := honest_of_pairs hx
      have e : s.proc 0 l = gotPB g a l fun i => done (l, i) := proc_at hs hl
      have hg : (s.proc 0 l).got i = none := by rw [e]; simp [gotPB, hd]
      by_cases hi : i ∈ tiny.C
      · obtain rfl : i = 0 := Finset.mem_singleton.1 (hi : i ∈ ({0} : Finset (Party tiny)))
        refine ⟨s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotB g a l 0) }, ?_, ?_⟩
        · have o := one_ask' g a hl ⟨_, giveB_step g a hw (by rw [hs.2.1]; rfl) hg⟩
          simp only [gotMove, if_pos hi]; exact o
        · refine (hs.put l { s.proc 0 l with got := update (s.proc 0 l).got 0 (gotB g a l 0) }).congr fun l' _ => ?_
          rw [e]; exact congrFun (gotPB_update g a done l 0) l'
      · have hd' : s.dealt 0 i := by rw [hs.1]; exact .inl (mem_honest.2 hi)
        have eb : gotAll g a l i = gotB g a l i := by simp only [gotB, if_neg hi]
        refine ⟨s.put 0 l { s.proc 0 l with got := update (s.proc 0 l).got i (gotB g a l i) }, ?_, ?_⟩
        · have o := one_ask' g a hl ⟨_, take_step g a hi hd' hg⟩
          rw [eb] at o
          simp only [gotMove, if_neg hi]; exact o
        · refine (hs.put l { s.proc 0 l with got := update (s.proc 0 l).got i (gotB g a l i) }).congr fun l' _ => ?_
          rw [e]; exact congrFun (gotPB_update g a done l i) l')
    (fun _ => False) (fun _ _ => id) s (h.congr fun l _ => by simp [gotPB, Process.empty])
  refine ⟨s', r, h'.congr fun l hl => ?_⟩
  simp only [gotPB, B1]; congr 1; funext i; simp [mem_pairs hl]
theorem echoB_phase {s : State tiny} (h : AtH dealtAll (subAllB g) (B1 g a) s) : ∃ s',
    Runs g a (honest.map fun l => .ask 0 l (.echoDeal (dealB g a))) s s' ∧ AtH dealtAll (subAllB g) (B2 g a) s' :=
  sweep _ (fun done l s hl hd hs => by
    have e : s.proc 0 l = B1 g a l := by rw [proc_at hs hl, if_neg hd]
    refine ⟨_, one_ask' g a hl ⟨_, echoB_step g a (by rw [e]; rfl) (by rw [e]; rfl)⟩, ?_⟩
    rw [e]; exact hs.put l (B2 g a l)) h
/-- The moves: deals, the false submission, takes, and echoes of the deal. -/
def movesB : List (Move tiny) :=
  honest.map (fun l => .ask 0 l .deal) ++ ([.submit 0 0 (subB g)] ++ (pairs.map gotMove ++
    honest.map fun l => .ask 0 l (.echoDeal (dealB g a))))
/-- With zero weights at the corrupt header, the moves reach false rows. -/
theorem false_rows_reached (hw : g (.weights 0 0 (hdB g)) = ⟨0, 0⟩) :
    ∃ s, Runs g a (movesB g a) .empty s ∧ ∀ pub F ok, Ending.FalseRows ⟨a, pub, F, ok, s⟩ := by
  obtain ⟨s1, r1, h1⟩ := deal_phase g a
  have h2 : AtH dealtAll (subAllB g) (fun _ => .empty) _ := h1.sub (subB g)
  have r2 := (show One g a (.submit 0 0 (subB g)) s1 _ from ⟨true, submitB_step g a s1, rfl⟩).runs
  obtain ⟨s3, r3, h3⟩ := gotB_phase g a hw h2
  obtain ⟨s4, r4, h4⟩ := echoB_phase g a h3
  have hd : ∀ j ∉ tiny.C, (s4.proc 0 j).deal = some (dealB g a) := fun j hj => by rw [proc_at h4 hj]; rfl
  refine ⟨s4, r1.append (r2.append (r3.append r4)), fun _ _ _ => ⟨0, 1, dealB g a, holdsDeal_of (by decide) hd, 0,
    by rw [base_of rfl]; decide, 0, 0, fun ⟨p, hp⟩ => ?_⟩⟩
  have h0 : (0 : Party tiny) ∈ tiny.C := Finset.mem_singleton_self _
  have pt : ∀ j ∉ tiny.C, (s4.proc 0 j).pt 0 0 0 = if j = 1 then (1 : tiny.F) else 0 := fun j hj => by
    rw [proc_at h4 hj]; simp [Process.pt, B2, B1, gotB, h0, badHold]
  have mem : ∀ j ∉ tiny.C, j ∈ State.echoers s4 0 (dealB g a) := fun j hj => by
    simp only [State.echoers, mem_filter, mem_univ, true_and]; exact ⟨hj, hd j hj⟩
  have e := evalRow_eq_of_agree tiny_valid ({2, 3} : Finset (Party tiny)) (by rw [tiny_f]; decide) p 0 (fun j hj => by
    have hj' : j ∉ tiny.C ∧ j ≠ 1 := by revert j; decide
    rw [← hp j (mem j hj'.1), pt j hj'.1, if_neg hj'.2]; simp [Locks.evalRow]) (tiny.x 1)
  have e1 := hp 1 (mem 1 (by decide))
  rw [pt 1 (by decide), if_pos rfl, e] at e1
  simp [Locks.evalRow] at e1
end

/-! ## From fixed values to the game -/
section
variable {G : Setting}
/-- A result that can occur under fixed values in the oracles' supports can occur under the random oracles. -/
theorem lazy_of_fixed {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z}
    (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (T : (z : Z) → Option (V z)) (hT : ∀ z v, T z = some v → v = g z) :
    ∀ x ∈ (fixed g p).support, x ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret a => exact fun _ h => h
  | draw d k ih =>
    intro x hx
    obtain ⟨b, hb, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b T hT x hx⟩
  | ask z k ih =>
    intro x hx
    simp only [lazy]
    split
    · rename_i v e; rw [hT z v e]; exact ih _ T hT x hx
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨g z, hg z, ih _ _ (fun z' v e => ?_) x hx⟩
      by_cases h : z' = z
      · subst h; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne h] at e; exact hT z' v e
/-- The adversary that makes the given moves, whatever the replies, and then outputs `F`. -/
def script (F : Forgery G) : List (Move G) → Prog (Move G) Move.Reply (Forgery G)
  | [] => .ret F
  | x :: xs => .ask x fun _ => script F xs
theorem script_calls (o : Move G → Bool) (F : Forgery G) (xs : List (Move G)) : (script F xs).Calls o (xs.countP o) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.countP_cons]
    cases h : o x
    · exact ⟨by simp [h], fun _ => by simpa [h] using ih⟩
    · exact ⟨by simp [h], fun _ => by simpa [h] using ih⟩
/-- A move that asks no signature. -/
def Unsigned : Move G → Prop | .ask .. | .submit .. => True | _ => False
theorem fixed_host (g : Oracles G) (a : Rho × Mat) (sk : Party G → G.Γ.SK) {x : Move G} (hx : Unsigned x) (s : State G) :
    fixed g ((host a x s).via (below sk)) = fixed (answers g) (host a x s) := by
  cases x with
  | call z => exact hx.elim
  | sign i m => exact hx.elim
  | submit κ i sub => rfl
  | ask κ l y =>
    by_cases hl : l ∈ G.C
    · simp only [host, if_pos hl]; rfl
    · rw [fixed_ask g a hl]
      simp only [host, if_neg hl]
      rw [via_via]
      exact fixed_via' g (fun _ => rfl) _
theorem fixed_script {g : Oracles G} {a : Rho × Mat} (sk : Party G → G.Γ.SK) (F : Forgery G) {xs : List (Move G)}
    {s s' : State G} (h : Runs g a xs s s') (hx : ∀ x ∈ xs, Unsigned x) :
    fixed g (((script F xs).serve (host a) s).via (below sk)) = .pure (F, s') := by
  induction h with
  | nil s => rfl
  | @cons x rest s s₁ s₂ r h1 _ _ ih =>
    show fixed g ((host a x s >>= fun r => (script F rest).serve (host a) r.2).via (below sk)) = _
    rw [via_bind, fixed_then ((fixed_host g a sk (hx x List.mem_cons_self) s).trans h1)]
    exact ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
/-- Moves that reach an event under fixed values give an adversary that reaches it with positive chance. -/
theorem chance_pos {g : Oracles G} (hg : ∀ z, g z ∈ (Point.law z).support) {a : Rho × Mat} (F : Forgery G)
    {xs : List (Move G)} {s : State G} (h : Runs g a xs .empty s) (hx : ∀ x ∈ xs, Unsigned x) {E : Ending G → Prop}
    (hE : ∀ pub ok, E ⟨a, pub, F, ok, s⟩) : 0 < chance (fun _ => script F xs) E := by
  have key : True ∈ (fixed g (E <$> game fun _ => script F xs)).support := by
    obtain ⟨k, hk⟩ := (fixed g (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x))).support_nonempty
    obtain ⟨ok, hok⟩ := (fixed g (passes a (fun i => (k i).1) F)).support_nonempty
    show True ∈ (fixed g (game (fun _ => script F xs) >>= fun e => pure (E e))).support
    rw [fixed_bind', PMF.mem_support_bind_iff]
    refine ⟨⟨a, fun i => (k i).1, F, ok, s⟩, ?_, by rw [eq_true (hE _ _)]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨a, PMF.mem_support_uniformOfFintype _, ?_⟩
    show _ ∈ (fixed g (play a fun _ => script F xs)).support
    unfold play
    rw [fixed_bind', PMF.mem_support_bind_iff]
    refine ⟨k, hk, ?_⟩
    dsimp only
    rw [fixed_then (fixed_script _ F h hx), fixed_bind', PMF.mem_support_bind_iff]
    exact ⟨ok, hok, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  exact ENNReal.toReal_pos (lazy_of_fixed hg _ _ (fun _ _ e => by simp at e) True key) (PMF.apply_ne_top _ _)
end

/-- Values of the oracles with zero weights. -/
def zeroWeights : Oracles tiny
  | .weights .. => ⟨0, 0⟩
  | z => z.law.support_nonempty.some
theorem zeroWeights_mem (z : Point tiny) : zeroWeights z ∈ z.law.support := by
  cases z with
  | weights s i hd =>
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  | _ => exact Set.Nonempty.some_mem _
theorem movesB_unsigned (g : Oracles tiny) (a : Rho × Mat) : ∀ x ∈ movesB g a, Unsigned x := by
  intro x hx
  simp only [movesB, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨l, -, rfl⟩ | rfl | ⟨y, -, rfl⟩ | ⟨l, -, rfl⟩
  · trivial
  · trivial
  · unfold gotMove; split <;> trivial
  · trivial
theorem movesB_count (g : Oracles tiny) (a : Rho × Mat) : (movesB g a).countP Move.isDealing = 3 := by
  have e : ∀ x : Party tiny × Party tiny, (gotMove x).isDealing = decide (x.2 ∈ tiny.C) := fun x => by
    unfold gotMove; split
    · rename_i h; rw [decide_eq_true h]; rfl
    · rename_i h; rw [decide_eq_false h]; rfl
  have e' : (pairs.map gotMove).countP Move.isDealing = 3 := by
    rw [List.countP_map, show Move.isDealing ∘ gotMove = fun x => decide (x.2 ∈ tiny.C) from funext e]; decide
  simp only [movesB, List.countP_append, e']
  rfl

/-- **Control: false rows occur.** -/
theorem false_rows_occur : FalseRowsOccur := by
  refine ⟨tiny_valid, fun g a hw => ⟨_, false_rows_reached g a (hw _)⟩, ?_⟩
  let a : Rho × Mat := Classical.arbitrary _
  let F : Forgery tiny := ⟨⟨0, 0, 0⟩, [], keyDealers, fun _ => (⟨[], 0, fun _ => false⟩ : Sig), [], 0, ⟨[], 0, fun _ => false⟩⟩
  obtain ⟨s, r, h⟩ := false_rows_reached zeroWeights a rfl
  exact ⟨fun _ => script F (movesB zeroWeights a), fun _ => movesB_count zeroWeights a ▸ script_calls _ F _,
    chance_pos zeroWeights_mem F r (movesB_unsigned _ _) fun pub ok => h pub F ok⟩

end Freshet.Dealing.Witness
