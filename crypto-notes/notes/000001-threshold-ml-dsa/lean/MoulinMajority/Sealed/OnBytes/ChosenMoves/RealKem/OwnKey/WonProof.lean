import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.WonSteps
/-! # A run that wins the goal: the table and the run, and what the goal excuses -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
section
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Function (update update_self update_of_ne)
open RealKem (Purse)
open MoulinMajority.OnBytes.Witness (tbWide)
open MoulinMajority.Sealed.OnBytes.Keys.Making.Seen (eval_mem eval_mapM total_zero)
variable {α β : Type} (g : Oracles) (T : Table Tri) (i : Sit)
def seatAt (a : ℕ) : Sit := ⟨(a - 1) % 3, Nat.mod_lt _ (by decide)⟩
def lab : Labels Tri → Sit × Sit | (.inl a, .inl b) => (seatAt a, seatAt b) | (.inr a, .inr b) => (a, b) | _ => (seatAt 0, seatAt 0)
def spotAt : (x : Spot Tri) → x.Ans
  | .streams _ n => T (lab n).1 (lab n).2
  | x => cutSpot x 0
def moreAt : (x : More Tri) → x.Ans
  | .pad _ _ n => T (lab n).1 (lab n).2 .online
  | .wide _ => fun _ => tbWide
  | x => cutMore x 0
def ω : (z : Oracle Tri) → Oracle.Ans Tri z | .inl (.inl z) => g z | .inl (.inr x) => spotAt T x | .inr x => moreAt T x
def low (κ : Ring Tri) : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z | .inl z => g z | .inr y => unspot i κ y (spotAt T (spot i κ y))
abbrev pk : Sit → Bytes := RealKem.publicKeys kem seed
def asks : (x : Wish Tri) → x.Ans
  | .old κ x => eval (low g T i κ) (x.real i 0 0)
  | .cts _ => 0
  | .send .. => 0
  | .flow j h rid out R => let x := if out then (i, j) else (j, i)
    update (T (lab (nums h R x.1 x.2)).1 (lab (nums h R x.1 x.2)).2) .online (T (lab (marks h R x.1 x.2)).1 (lab (marks h R x.1 x.2)).2 .online)
  | .wide .. => 0
  | .context .. => 0
  | .cohort .. => 0
def Good (b : Purse Tri) : Prop := b.pk = pk ∧ ∀ y ∈ b.made, y.2 = 0
def did (p : Real Tri α) (b : Purse Tri) : α × Purse Tri := eval (ω g T) (p.serve (RealKem.Purse.use kem i) b)
def Gives (p : Real Tri α) (a : α) : Prop := ∀ b, Good b → (did g T i p b).1 = a ∧ Good (did g T i p b).2
variable {g T i}
theorem did_bind (p : Real Tri α) (f : α → Real Tri β) (b) : did g T i (p >>= f) b = did g T i (f (did g T i p b).1) (did g T i p b).2 := by
  unfold did; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
theorem Gives.pure (a : α) : Gives g T i (pure a) a := fun _ h => ⟨rfl, h⟩
theorem Gives.bind {p : Real Tri α} {f : α → Real Tri β} {a b} (h : Gives g T i p a) (h' : Gives g T i (f a) b) : Gives g T i (p >>= f) b := fun z u => by
  rw [did_bind, (h z u).1]; exact h' _ (h z u).2
theorem Gives.bind' {p : Real Tri α} {f : α → Real Tri β} {b} (h : ∀ z, Good z → Good (did g T i p z).2) (h' : ∀ a, Gives g T i (f a) b) :
    Gives g T i (p >>= f) b := fun z u => by rw [did_bind]; exact h' _ _ (h z u)
theorem gives_point (x : Spot Tri) : Gives g T i (point x) (spotAt T x) := fun _ h => ⟨rfl, h⟩
theorem gives_more (x : More Tri) : Gives g T i (more x) (moreAt T x) := fun _ h => ⟨rfl, h⟩
theorem secret_good (j c z) (h : Good z) : Good (did g T i (ChosenMoves.kem (.secret j c)) z).2 := h
theorem encaps_zero (y : Bytes) : RealKem.encaps kem y 0 = (0, 0) := MoulinMajority.Sealed.OnBytes.Keys.Making.Seen.encaps_zero y
theorem gives_encaps (j) : Gives g T i (ChosenMoves.kem (.encaps j 0)) 0 := fun z h => by
  have : did g T i (ChosenMoves.kem (.encaps j 0)) z = (0, { z with made := z.made ++ [((j, 0), 0)] }) := by
    show ((RealKem.encaps kem (z.pk j) 0).1, { z with made := z.made ++ [((j, (RealKem.encaps kem (z.pk j) 0).1), (RealKem.encaps kem (z.pk j) 0).2)] }) = _
    rw [encaps_zero]
  rw [this]
  exact ⟨rfl, h.1, fun y u => (List.mem_append.1 u).elim (h.2 y) fun u => by rw [List.mem_singleton.1 u]⟩
theorem gives_lift (κ : Ring Tri) (f : (z : OnBytes.Oracle Tri) → Real Tri (OnBytes.Oracle.Ans Tri z)) (hf : ∀ z, Gives g T i (f z) (low g T i κ z))
    (p : Prog (OnBytes.Oracle Tri) (OnBytes.Oracle.Ans Tri) α) : Gives g T i (p.via f) (eval (low g T i κ) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (hf x).bind (ih _)
theorem gives_key (j h) : Gives g T i (keyOf i 0 j h) 0 := by
  cases h with
  | none => exact .pure _
  | some h =>
    rw [keyOf, if_neg (show j ∉ Tri.corrupt from notMem_empty j)]
    exact .bind' (secret_good _ _) fun k => (gives_more _).bind (.bind' (secret_good _ _) fun k' => (gives_more _).bind (.pure _))
theorem gives_keys (κ : Ring Tri) (l : List Sit) : Gives g T i (l.mapM fun j => (j, ·) <$> keyOf i 0 j (κ j)) (l.map (·, 0)) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => rw [List.mapM_cons]; exact Gives.bind (Gives.bind (gives_key j _) (.pure _)) (ih.bind (.pure _))
theorem gives_wish (x : Wish Tri) : Gives g T i (x.real i 0 0) (asks g T i x) := by
  cases x with
  | old κ x =>
    refine (gives_keys κ _).bind ?_
    have : (fun j => (((peers i x).map (·, (0 : Dig))).lookup j).getD 0) = 0 := funext fun j => by
      cases u : ((peers i x).map (·, (0 : Dig))).lookup j with
      | none => rfl
      | some c =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 u
        obtain ⟨_, -, e⟩ := List.mem_map.1 (show (j, c) ∈ (peers i x).map (·, (0 : Dig)) by rw [e]; simp); cases e; rfl
    rw [this]
    refine gives_lift κ _ (fun z => ?_) _
    cases z with
    | inl z => exact fun _ h => ⟨rfl, h⟩
    | inr y => exact fun _ h => ⟨rfl, h⟩
  | cts c => exact gives_point (.hash (.part c.bytes))
  | send s t j => exact Gives.bind ((gives_point _).bind (gives_point _)) ((gives_more _).bind (by rw [if_neg (show j ∉ Tri.corrupt from notMem_empty j)]; exact gives_encaps _))
  | flow j h rid out R => exact (gives_key j h).bind ((gives_point _).bind ((gives_point _).bind ((gives_more _).bind (.pure _))))
  | wide s th =>
    refine Gives.bind ((gives_point _).bind (gives_point _)) ((gives_point _).bind ((gives_more _).bind ((gives_more _).bind ?_)))
    exact fun _ h => ⟨MoulinMajority.Sealed.OnBytes.Keys.Making.Seen.wide_zero, h⟩
  | context p a b => exact gives_more (.context p a b)
  | cohort y ρ => exact gives_more (.cohort y ρ)
theorem gives_acts (p : Acts Tri α) : Gives g T i (p.via (Wish.real i 0 0)) (eval (asks g T i) p) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact ih _
  | ask x k ih => exact (gives_wish x).bind (ih _)
theorem seat_pt (a : Sit) : seatAt (Tri.point a) = a := by revert a; decide
theorem lab_nums (h) (a b : Sit) : lab (nums h ∅ a b) = (a, b) ∧ lab (marks h ∅ a b) = (a, b) := by
  unfold nums marks; split_ifs <;> simp_all [lab, number, seat_pt]
theorem quiet : Quiet g T i (asks g T i) where
  ora _ _ := rfl
  hash _ x := rfl
  cts _ := rfl
  nonce _ s := rfl
  due _ v s := by
    refine (eval_map ..).trans (decide_eq_true ?_)
    rw [eval_mapM]
    exact (total_zero _).symm
  check _ j v x := (eval_map ..).trans (decide_eq_true rfl)
  flow j h rid out := by
    cases out <;> simp only [asks, (lab_nums h _ _).1, (lab_nums h _ _).2, Function.update_eq_self, if_true, Bool.false_eq_true, if_false]
  wide _ _ := rfl
  cohort _ _ := rfl
theorem eval_linked (bad z) (p : Prog (Oracle Tri) (Oracle.Ans Tri) α) :
    eval (ω g T) ((onOracles p).serve ((RealKem.real kem W).link bad i) z) = (eval (ω g T) p, z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact ih _
theorem start_mem (p : Prog (Threshold.Move (RealKem.real kem W)) Threshold.Move.Reply α) :
    eval (ω g T) (p.serve rule.answer start) ∈ (fixed (ω g T) (rule.play Tri.corrupt fun _ => p)).support := by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem step_at (c : Board) (i : Sit) (b : Order Tri) (h : Clear c) : let y := eval (asks g T i) ((c.state i).1.2.step i W (.inr b))
    ∃ u, let c' : Board := ⟨c.log.add (.step i 0 (.inr b) y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
      eval (ω g T) (rule.answer (.step i 0 (.inr b)) c) = (some (y.1, []), c') ∧ Clear c' := by
  intro y
  obtain ⟨e, gd⟩ := gives_acts (g := g) (T := T) (i := i) ((c.state i).1.2.step i W (.inr b)) (c.state i).2 ⟨h.pk i, h.made i⟩
  refine ⟨(did g T i (((c.state i).1.2.step i W (.inr b)).via (Wish.real i 0 0)) (c.state i).2).2, ?_, fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, nofun⟩, eval_bind, eval_bind]
    have : eval (ω g T) (((RealKem.real kem W).step i 0 (.inr b) () (c.state i)).serve ((RealKem.real kem W).link c.log.Corrupt i) c.shared) =
        (((y.1, []), ((0, 0), y.2), (did g T i (((c.state i).1.2.step i W (.inr b)).via (Wish.real i 0 0)) (c.state i).2).2), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_map, h.zero i]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), ((0, 0), z.2), _)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j]
end
section
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteMove.Run (lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinMajority.Sealed.OnBytes.Keys.Making.Seen (eval_mem)
def sending : List (Sit × Order Tri) → Prog (Threshold.Move (RealKem.real kem W)) Threshold.Move.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 (.inr x.2)) fun _ => sending l
def after (o : (z : Oracle Tri) → Oracle.Ans Tri z) (l : List (Sit × Order Tri)) (c : Board) : Board := (eval o ((sending l).serve rule.answer c)).2
theorem after_cons (o x l) (c : Board) : after o (x :: l) c = after o l (eval o (rule.answer (.step x.1 0 (.inr x.2)) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 (.inr x.2)) c) fun r => (sending l).serve rule.answer r.2)
theorem after_snoc (o l x) (c : Board) : after o (l ++ [x]) c = (eval o (rule.answer (.step x.1 0 (.inr x.2)) (after o l c))).2 := by
  induction l generalizing c with
  | nil => exact after_cons ..
  | cons y l ih => rw [List.cons_append, after_cons, ih, after_cons]
abbrev seen (c : Board) : Log (layered W) := (RealKem.plain c).log
theorem seen_add (c : Board) (i b y st sh) : seen ⟨c.log.add (.step i 0 (.inr b) y []), st, sh⟩ = (seen c).add (.step i 0 (.inr b) y []) := rfl
def Plainly (x : Command (types Tri Unit) ⊕ Order Tri) : Prop := ∃ o, x = .inr o ∧ ∀ p z, o ≠ .give p z
structure Stands (S : Plot) (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j, Desked S (lvl n D j) j (c.state j).1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → Plainly x ∧ y.trusts = none ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0
  line : ∀ j, (ages (seen c) j 0).Nodup ∧ ∀ k ∈ ages (seen c) j 0, k + 1 < lvl n D j
  stored : (∃ j, lvl n D j = 28) → Stored (seen c) S.key
theorem ages_add (w : Log (layered W)) (i x) (y : Said Tri) (j) {k : Option ℕ} (h : y.mark = k.map (tK, 0, ·)) :
    ages (w.add (.step i 0 x y [])) j 0 = (if i = j then k.toList else []) ++ ages w j 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := y
  dsimp only at h; subst h
  cases k <;> by_cases u : i = j <;> simp [ages, Log.add, u]
theorem Stands.step {S : Plot} {n D c j} (h : Stands S n D c) (hj : j ∉ D) {b} (pl : Plainly (.inr b)) {y : Said Tri} {d u} (cl : Clear ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j (((0, 0), d), u), c.shared⟩)
    (d₁ : Desked S (n + 1) j d) (d₂ : y.mark = if n = 0 then none else some (tK, 0, n - 1)) (d₃ : n = 27 → y.stored = some S.key) (d₄ : y.trusts = none) :
    Stands S n (insert j D) ⟨c.log.add (.step j 0 (.inr b) y []), update c.state j (((0, 0), d), u), c.shared⟩ := by
  have ag (i) := ages_add (seen c) j (.inr b) y i (k := if n = 0 then none else some (n - 1)) (by rw [d₂]; split_ifs <;> rfl)
  refine ⟨cl, fun i => ?_, fun i run x y l v => ?_, fun i => ?_, fun ⟨i, v⟩ => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i
  · rcases List.mem_cons.1 v with v | v
    · cases v; refine ⟨pl, d₄, fun z w => ?_⟩
      rw [d₂] at w; split_ifs at w <;> cases w; exact ⟨rfl, rfl⟩
    · exact h.marks _ _ _ _ _ v
  · rw [seen_add, ag]
    obtain ⟨l₁, l₂⟩ := h.line i
    by_cases v : j = i
    · subst v
      rw [lvl_out hj] at l₂; rw [if_pos rfl, lvl_self]
      split_ifs with w
      · exact ⟨l₁, fun k x => by have := l₂ k x; omega⟩
      · exact ⟨List.nodup_cons.2 ⟨fun x => by have := l₂ _ x; omega, l₁⟩, fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₂ k x; omega⟩
    · rw [if_neg v, lvl_other (Ne.symm v)]; exact ⟨l₁, l₂⟩
  · by_cases w : i = j
    · subst w; rw [lvl_self] at v
      exact ⟨i, 0, _, _, [], .head _, d₃ (by omega)⟩
    · rw [lvl_other w] at v
      obtain ⟨k, run, x, y, l, t, t'⟩ := h.stored ⟨i, v⟩
      exact ⟨k, run, x, y, l, .tail _ t, t'⟩
theorem stands_start (S : Plot) : Stands S 0 ∅ start := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  refine ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h)⟩, fun j => ?_, fun _ _ _ _ _ h => (nomatch h),
    fun _ => ⟨List.nodup_nil, fun _ h => (nomatch h)⟩, fun ⟨j, h⟩ => by rw [lv] at h; cases h⟩
  rw [lv]; exact ⟨rfl, fun _ => rfl, fun _ h => by omega, fun h => by omega⟩
theorem Stands.ends {S : Plot} {c : Board} (h : Stands S 28 ∅ c) : Budget (seen c) ∧ Capped (seen c) ∧ Stored (seen c) S.key ∧ ¬ RealKem.Twice kem W c ∧ Forked (seen c) (fun _ => 0) := by
  let j₀ : Sit := ⟨0, by decide⟩
  have lv (j) : lvl 28 ∅ j = 28 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2.2 _ e
  refine ⟨fun t rid v => ?_, ⟨⟨?_, ?_⟩, fun _ _ _ _ _ _ v => ?_, fun l i run x y n l' e z hz => ?_⟩, h.stored ⟨j₀, lv _⟩, fun ⟨i, _, x, u, y, v, _, w⟩ => ?_, fun t rid v => ?_⟩
  · obtain ⟨rfl, rfl⟩ := ran v
    refine ⟨j₀, mem_union_left _ (by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ _), fun u => ?_, (h.line _).1⟩
    obtain ⟨e', u', w⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  · exact (Set.ncard_le_ncard (t := {0}) fun rid v => by obtain ⟨_, v⟩ := v; exact (ran v).2).trans (by rw [Set.ncard_singleton]; rfl)
  · exact (Set.ncard_le_ncard (t := ∅) fun rid v => by obtain ⟨_, _, _, v⟩ := v; exact nomatch (ran v).1).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
  · obtain ⟨o, e, n⟩ := (h.marks _ _ _ _ _ v).1; cases e; exact n _ _ rfl
  · have := (h.marks i run x y n (by rw [e]; simp)).2.1; rw [this] at hz; cases hz
  · exact w ((h.clear.made i x u).trans (h.clear.made i y v).symm)
  · obtain ⟨rfl, rfl⟩ := ran v
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; exact fun j _ u => u (h.line j).1
theorem quietPlot : ∃ S : Plot, S.Ok ∧ ∀ x, S.g (.h x) = 0 := by
  obtain ⟨g, T, B, key, v, ⟨κ, A, q, ⟨pl, -, p, e, p0, pd, pe⟩, -, -, ⟨l0, e', ll⟩, st⟩, hz⟩ := MoulinMajority.ByteMove.Run.keyRun_quiet
  refine ⟨⟨g, T, B, key, κ, A, q, p⟩, ⟨pl, p0, pd, fun n hn j => ?_, l0, fun n hn j => ?_, fun n hn j m k a => ?_, fun j => (st j).2.1.imp fun _ h => h.1⟩, hz⟩
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
    exact ⟨m, k, a, b, c, d.2.1, f⟩
  · rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
    · exact (st j).2.2
  · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
    cases a.symm.trans a'
    exact ⟨c.2.1, d⟩
/-- One path of the game meets the goal, with no ciphertext that has two secrets, and no fork. -/
theorem won : ∃ (o : _) (l : List (Sit × Order Tri)) (a : Claim), l.length = 84 ∧
    ∃ y ∈ (fixed o (rule.play Tri.corrupt fun _ => sending l)).support,
    ¬ RealKem.Twice kem W y.2 ∧ Forked (seen y.2) (fun _ => 0) ∧ eval o (forgedHere a (RealKem.plain y.2)) := by
  obtain ⟨S, ok, hz⟩ := quietPlot
  have all := all_rounds (N := 28) (X := fun n D => ∃ l, l.length = 3 * n + #D ∧ Stands S n D (after (ω S.g S.T) l start))
    (fun n hn D j hj ⟨l, len, h⟩ => ⟨l ++ [(j, bid S n j)], by rw [List.length_append, len, card_insert_of_notMem hj]; rfl, by
      rw [after_snoc]
      generalize after (ω S.g S.T) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := step_at (g := S.g) (T := S.T) c j (bid S n j) h.clear
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄⟩ := steps ok formPart (quiet (i := j)) hn dk
      dsimp only
      rw [e]
      exact h.step hj ⟨_, rfl, by unfold bid; split_ifs <;> nofun⟩ cl d₁ d₂ d₃ d₄⟩)
    (fun n _ ⟨l, len, h⟩ => ⟨l, by rw [len]; rfl, ⟨h.clear, fun j => lvl_next n j ▸ h.desk j, h.marks, fun j => lvl_next n j ▸ h.line j,
      fun ⟨j, v⟩ => h.stored ⟨j, lvl_next n j ▸ v⟩⟩⟩)
    ⟨[], rfl, stands_start S⟩ 28 le_rfl
  obtain ⟨l, len, h⟩ := all
  obtain ⟨bu, ca, st, tw, fk⟩ := h.ends
  refine ⟨ω S.g S.T, l, ⟨S.key, [], ⟨take 48 (0 : Common.Out), 0, fun _ => false⟩⟩, len, _, start_mem _, tw, fk, ?_⟩
  have no : ¬ ExcusedHere (seen (after (ω S.g S.T) l start)) S.key [] := by
    rintro ⟨k, s, ts, sk, -, -, sub, big, app⟩
    have three : 3 ≤ Tri.threshold k.committee := le_rfl
    obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, -, run, o, n, m⟩ := app j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
    obtain ⟨_, e, -⟩ := (h.marks _ _ _ _ _ m).1; cases e
  rw [forgedHere, eval_bind, eval_pure]
  refine ⟨?_, st, no, bu, ca⟩
  show eval _ (Prog.via _ _)
  rw [eval_via]
  have e : (fun z : Ora => eval (ω S.g S.T) (Prog.ask (Sum.inl (Sum.inl z)) Prog.ret : Prog (Oracle Tri) (Oracle.Ans Tri) _)) = S.g := funext fun _ => rfl
  erw [e]
  simp only [KeyOnly.accepts, verify, recompute, digest, eval_bind, eval_pure, eval_call]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : centred (0 : Vec 5 Fq) = fun _ => 0 := funext fun _ => by simp [centred]
    rw [this]; simp [size]
  · exact congrArg (take 48) (hz _).symm
  · simp [KeyOnly.weight]
theorem support' {G : Setup} (o : (z : Oracle G) → Oracle.Ans G z) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with (z | x) | x
  · exact OnBytes.octet_support (G := G) (fun | .inl z => o (.inl (.inl z)) | .inr (.inl f) => (Fun.law f).support_nonempty.some | .inr (.inr y) => (Point.law y).support_nonempty.some) (.inl z)
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- The goal has a chance above 0, with no credit for a ciphertext with two secrets. -/
theorem won_chance : ∃ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (A : Threshold.Adversary (RealKem.real K W) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
    0 < (Model.static fun c => c.T - 1 : Model (RealKem.real K W)).adv (.random (Oracle.law G)) G.corrupt (fun a g => forgedHere a (RealKem.plain g)) A := by
  obtain ⟨o, l, a, -, y, my, -, -, w⟩ := won
  refine ⟨Tri, kem, W, fun _ => (fun _ => a) <$> sending l, MoulinMajority.Witness.trio_ok 1,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), MoulinMajority.ByteMove.Wit.plain_fail, ?_⟩
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (support' o) (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Hop.fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, Hop.fixed_bind] at my ⊢
    obtain ⟨s, ms, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨s, ms, ?_⟩
    dsimp only at my ⊢
    rw [MoulinMajority.Threshold.serve_map', Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · have := eval_mem o (forgedHere a (RealKem.plain y.2))
    rwa [eq_true w] at this
end
section
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (holding types)
variable {G : Setup} {W : Wire G}
theorem level_four (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) (bad : ∀ j, w.Corrupt j ↔ j ∈ G.corrupt) (e : ExcusedHere w key msg) :
    ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4 := by
  obtain ⟨k, S, ts, s, -, p, a, b, c⟩ := e
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  refine ⟨k, s, p, ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
  refine b.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
  · have := a m; simp [Setup.members] at this; simp [holding, this]
  · by_cases x : j ∈ G.corrupt
    · exact .inr fun u => (hon _ j).1 u x
    · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
theorem no_sharing (k : KeyInfo) (r : ℕ) : holding G Unit (formOf W).level [k] k = holding G Unit (formOf W).level [{ k with runNo := r }] { k with runNo := r } := by
  simp [holding, formOf]
end
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
