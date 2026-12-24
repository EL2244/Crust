import LargeFew.Proof.Wire.Coins.Seal

/-! # Under a fixed function: the boards agree until a guess at a seed or a MAC holds -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer)

/-- The board of the translator, where a seed is read from its cell. If cut holds, the test of seeds is cut to ok. -/
def mid (cut : Prop) : (x : Post R) → Coins p → OnCells R (x.Reply × Coins p)
  | .list j l last, M => onCells do
    let b ← if last then M.barred Cs l j else pure none
    let e : Word ← look (.seed j (l.coin.1.salt j) l.coin.2)
    (fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e
  | .test j l own e ok, M => onCells ((fun t => (t.1 ∧ (cut → ok), t.2)) <$> M.test j l own e)
  | x, M => lean C Cs x M
/-- A hidden word. -/
inductive Key (p : Profile) | seed (j : p.Signer) (n i : ℕ) | mac (x : p.Req) (a : p.Helper) (j : p.Signer)
def Key.look : Key p → OnCells R Word | seed j n i => cell (.seed j n i) | mac x a j => cell (.mac x a j)
def Key.at (g : (z : Table R) → z.Val) : Key p → Word | seed j n i => g (.seed j n i) | mac x a j => g (.mac x a j)
abbrev Log (p : Profile) := List (Key p × Word)
/-- The guesses at seeds that a post holds. -/
def news (B : Rec p) : Post R → Log p
  | .hash j n i e => if B.left (j, n, i) = none then [(.seed j n i, e)] else []
  | .test _ l _ e _ => ({i ∈ l.signers | B.left (i, l.coin.1.salt i, l.coin.2) = none}.toList).map fun i => (.seed i (l.coin.1.salt i) l.coin.2, e i)
  | _ => []
/-- An honest helper whose MAC is unsent. -/
def unsent (B : Rec p) (j : p.Signer) (x : p.Req) : Option p.Helper := {a ∈ x.helpers \ C | p.self j ≠ some a ∧ (a, x) ∉ B.sent}.min
def along (x : Post R) (s : Rec p × Coins p × Log p) : OnCells R (x.Reply × Rec p × Coins p × Log p) :=
  (fun r => (r.1, s.1.after Cs x r.1, r.2, news s.1 x ++ s.2.2)) <$> mid C Cs False x s.2.1
/-- The board that notes guesses, and does not read an unsent MAC. -/
def probing : (x : Post R) → Rec p × Coins p × Log p → OnCells R (x.Reply × Rec p × Coins p × Log p)
  | .take j x mac ok, s => ((unsent C s.1 j x).filter fun _ => decide (¬ ok)).elim (along C Cs (.take j x mac ok) s) fun a₀ =>
      (fun g : p.Helper → Word => (False, s.1.after Cs (R := R) (.take j x mac ok) False, s.2.1, (.mac x a₀ j, mac - ∑ a, g a) :: s.2.2)) <$>
        each p.N fun a => if a ≠ a₀ ∧ a ∈ x.helpers \ C ∧ p.self j ≠ some a then cell (.mac x a j) else pure 0
  | x, s => along C Cs x s
def anyTrue : Log p → OnCells R Prop
  | [] => pure False
  | y :: L => do let v ← y.1.look; let b ← anyTrue L; pure (v = y.2 ∨ b)

variable (g : (z : Table R) → z.Val)
def Hit (L : Log p) : Prop := ∃ y ∈ L, y.1.at g = y.2
theorem det_anyTrue (L : Log p) : Det g (anyTrue L) (Hit g L) := by
  induction L with
  | nil => exact congrArg some (by simp [Hit])
  | cons y L ih =>
    have : Det g (y.1.look (R := R)) (y.1.at g) := by cases y.1 <;> rfl
    simp only [anyTrue, Det, ev_bind, this, ih, ev_pure, Option.bind_some]; simp [Hit]
theorem ev_mac (x a j) : ev (α := Word) g (onCells (look (.mac x a j))) = some (g (.mac x a j)) := rfl
theorem ev_seed (j n i) : ev (α := Word) g (onCells (look (.seed j n i))) = some (g (.seed j n i)) := rfl
theorem ev_seal (j n i) : ev (α := Digest) g (onCells (look (.seal j n i))) = some (g (.seal j n i)) := rfl
theorem ev_hc (j n i e) : ev (α := Digest) g (onCells (look (.hash (.commit j n i e)))) = some (g (hc j n i e)) := rfl
def macOf (x : p.Req) (j : p.Signer) (a : p.Helper) : Word := if a ∈ x.helpers \ C ∧ p.self j ≠ some a then g (.mac x a j) else 0
/-- The values of a post, from the answers ask, the commitments s, the cut of Take and the notes tie after List. -/
def eval (ask : p.Signer → ℕ → ℕ → Word → Digest) (s : p.Signer → ℕ → ℕ → Digest) (cut : Prop) (tie : p.Signer → ℕ → ℕ → Coins p → Coins p) :
    (x : Post R) → Coins p → x.Reply × Coins p
  | .other z, M => (g z, M)
  | .hash j n i e, M => (ask j n i e, M.hear j n i e (ask j n i e))
  | .draw j n coins, M => (fun i => if i.val < coins then s j n i else 0, M)
  | .macs a x, M => (fun j => if j ∈ x.signers \ Cs ∧ p.self j ≠ some a then g (.mac x a j) else 0, M)
  | .take j x mac ok, M => (mac = ∑ a, macOf C g x j a ∧ (cut → ok), M)
  | .list j l last, M => ((if last then barOf Cs M l j fun i => if i ∈ l.signers \ Cs then s i (l.coin.1.salt i) l.coin.2 else 0 else none,
      fun i => (M.found l i).getD 0, g (.seed j (l.coin.1.salt j) l.coin.2)), tie j (l.coin.1.salt j) l.coin.2 M)
  | .test j l own e _, M => let c i := if i ∈ l.signers then ask i (l.coin.1.salt i) l.coin.2 (e i) else 0; (Gives j l own e c, heard M l e c)
theorem det_board (h : (x : Op R) → OnCells R x.Val) {ask s} (h₁ : ∀ z, Det g (h (.cell z)) (g z)) (h₂ : ∀ j n i, Det g (h (.seal j n i)) (s j n i))
    (h₃ : ∀ j n i e, Det g (h (.ask j n i e)) (ask j n i e)) (x : Post R) (M : Coins p) :
    Det g ((board C Cs x M).via h) (eval C Cs g ask s False (fun _ _ _ M => M) x M) := by
  cases x <;> simp only [Det, board, op, via_map, via_bind, via_call, via_each, via_ite, via_pure, eval, h₁, h₂, h₃, ev_bind, ev_map, ev_each, ev_ite, ev_call, ev_pure, some_ite, each_some, Option.bind_some, Option.map_some]
  · simp only [IsEmpty.forall_iff, and_true]; rfl
  · split_ifs <;> rfl
theorem det_real (x : Post R) (M : Coins p) : Det g (real C Cs x M)
    (eval C Cs g (fun j n i e => g (hc j n i e)) (fun j n i => g (hc j n i (g (.seed j n i)))) False (fun _ _ _ M => M) x M) := by
  cases x <;> simp only [Det, real, barring, Toss.sealed, macs, macsHold, opening, onCells_pure, onCells_bind, onCells_map, onCells_each, onCells_ite, ev_mac, ev_seed, ev_seal, ev_hc, eval, ev_bind, ev_map, ev_each, ev_ite, ev_call, ev_pure, some_ite, each_some, Option.bind_some, Option.map_some]
  case take => simp only [IsEmpty.forall_iff, and_true]; rfl
  case list => rename_i last; by_cases h : last <;> simp only [h, if_true, if_false] <;> rfl
  all_goals rfl
theorem det_first (x : Post R) (M : Coins p) : Det g (onFirst C Cs x M)
    (eval C Cs g (fun j n i e => g (hc j n i e)) (fun j n i => g (hc j n i (g (.seed j n i)))) False (fun _ _ _ M => M) x M) :=
  det_board C Cs g _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => by simp only [first]; split_ifs <;> rfl) x M
/-- The answer on the second host. -/
def trueAsk (j : p.Signer) (n i : ℕ) (e : Word) : Digest := if j ∉ Cs ∧ e = g (.seed j n i) then g (.seal j n i) else g (hc j n i e)
theorem det_second (x : Post R) (M : Coins p) : Det g (onSecond C Cs x M)
    (eval C Cs g (trueAsk Cs g) (fun j n i => g (.seal j n i)) False (fun _ _ _ M => M) x M) :=
  det_board C Cs g _ (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [Det, second, trueAsk, cell, ev_bind, ev_map, ev_each, ev_ite, ev_call, ev_pure, some_ite, each_some, Option.bind_some, Option.map_some]; split_ifs <;> simp_all) x M
def setAsk (M : Coins p) (j : p.Signer) (n i : ℕ) (e : Word) : Digest := (M.set (j, n, i, e)).getD (g (hc j n i e))
def tied (j : p.Signer) (n i : ℕ) (M : Coins p) : Coins p := { M with set := update M.set (j, n, i, g (.seed j n i)) (some (g (.seal j n i))) }
theorem det_mid (x : Post R) (M : Coins p) : Det g (mid C Cs False x M) (eval C Cs g (setAsk g M) (fun j n i => g (.seal j n i)) True (tied g) x M) := by
  have s (j n i e) : ev g (onCells (M.read (R := R) j n i e)) = some (setAsk g M j n i e) := by
    unfold Coins.read setAsk; cases M.set (j, n, i, e) <;> rfl
  cases x <;> simp only [Det, mid, lean, Coins.barred, Coins.tie, Coins.test, macs, macsHold, opening, onCells_pure, onCells_bind, onCells_map, onCells_each, onCells_ite, ev_mac, ev_seed, ev_seal, ev_hc, eval, s, ev_bind, ev_map, ev_each, ev_ite, ev_call, ev_pure, some_ite, each_some, Option.bind_some, Option.map_some]
  case take => simp only [forall_const]; rfl
  case list => rename_i last; by_cases h : last <;> simp only [h, if_true, if_false] <;> rfl
  case test => simp only [IsEmpty.forall_iff, and_true]; rfl
  all_goals rfl

/-- Two boards with the same values under each function. -/
theorem win_same {σ : Type} {h h' : (x : Post R) → σ → OnCells R (x.Reply × σ)} (e : ∀ g x s, ∃ r, Det g (h x s) r ∧ Det g (h' x s) r) (s : σ)
    (D : Prog (Post R) Post.Reply Prop) : win h s D ≤ win h' s D := by
  have := KeyOnly.Whole.lift Table.law (D.serve h s >>= fun r => pure r.1) (D.serve h' s >>= fun r => pure r.1) (pure False) (pure False) 1 0 fun g => by
    rw [one_mul, add_zero, add_assoc]
    refine le_trans (le_of_eq ?_) le_self_add
    induction D generalizing s with
    | ret a => rfl
    | draw l k ih => simp only [fixed_draw, bind_true, ih]
    | ask x k ih => obtain ⟨r, a, b⟩ := e g x s; rw [fixed_ask a, fixed_ask b, ih]
  rwa [show lazy Table.law (pure False) _ True = 0 by simp [lazy, pure], add_zero, add_zero, add_zero, one_mul, ← win_lazy, ← win_lazy] at this
theorem real_le (D : Prog (Post R) Post.Reply Prop) : win (real C Cs) {} D ≤ win (onFirst C Cs) {} D :=
  win_same (fun g x s => ⟨_, det_real C Cs g x s, det_first C Cs g x s⟩) _ D

/-! ## Until a guess holds -/
/-- The values that were set are those of the seeds that have left. -/
structure Tied (B : Rec p) (M : Coins p) : Prop where
  set : ∀ j n i e c, M.set (j, n, i, e) = some c → j ∉ Cs ∧ e = g (.seed j n i) ∧ c = g (.seal j n i)
  left : ∀ j n i, B.left (j, n, i) ≠ none → M.set (j, n, i, g (.seed j n i)) ≠ none
variable {C Cs g} {B : Rec p} {M M' : Coins p}
theorem Tied.ask (h : Tied Cs g B M) {j n i e} (new : B.left (j, n, i) = none → g (.seed j n i) ≠ e) : trueAsk Cs g j n i e = setAsk g M j n i e := by
  unfold trueAsk setAsk
  rcases u : M.set (j, n, i, e) with _ | c
  · rw [if_neg]; · rfl
    rintro ⟨-, rfl⟩
    exact h.left j n i (fun w => new w rfl) u
  · obtain ⟨a, b, c⟩ := h.set _ _ _ _ _ u
    rw [if_pos ⟨a, b⟩, c]; rfl
theorem heard_set (M : Coins p) (l e c) : (heard M l e c).set = M.set := by
  unfold heard; induction l.signers.toList generalizing M with
  | nil => rfl
  | cons i L ih => exact ih _
theorem heard_log (h : M.log = M'.log) (l e c) : (heard M l e c).log = (heard M' l e c).log := by
  unfold heard; induction l.signers.toList generalizing M M' with
  | nil => exact h
  | cons i L ih => exact ih (by simp only [Coins.hear, h])
theorem left_after (x : Post R) (r) : (B.after Cs x r).left = B.left ∨ ∃ j l last, x = .list j l last := by
  cases x
  case list => exact .inr ⟨_, _, _, rfl⟩
  case test => left; simp only [Rec.after]; split_ifs <;> rfl
  all_goals exact .inl rfl
theorem Tied.next (h : Tied Cs g B M) {x : Post R} (a : B.Allows C Cs x) :
    let r := eval C Cs g (setAsk g M) (fun j n i => g (.seal j n i)) True (tied g) x M; Tied Cs g (B.after Cs x r.1) r.2 := by
  intro r
  have same (e : r.2.set = M.set) (n : ∀ j l last, x ≠ .list j l last) : Tied Cs g (B.after Cs x r.1) r.2 :=
    ⟨e ▸ h.set, by rw [e, (left_after x r.1).resolve_right fun ⟨_, _, _, w⟩ => n _ _ _ w]; exact h.left⟩
  cases x
  case list j l last =>
    refine ⟨fun j' n i e c u => ?_, fun j' n i u => ?_⟩
    · simp only [r, eval, tied, update_apply] at u
      split_ifs at u with w
      · cases w; cases u; exact ⟨(mem_sdiff.1 a.1).2, rfl, rfl⟩
      · exact h.set _ _ _ _ _ u
    · simp only [r, eval, tied, Rec.after, update_apply] at u ⊢
      split_ifs with w; · simp
      split_ifs at u with w'; · cases w'; exact (w rfl).elim
      exact h.left _ _ _ u
  case test => exact same (heard_set ..) nofun
  all_goals exact same rfl nofun
/-- The values on the probing board. -/
theorem det_probing (x : Post R) (B : Rec p) (M : Coins p) (L : Log p) : ∃ L', L ⊆ L' ∧ news B x ⊆ L' ∧
    (∀ j y mac ok, x = .take j y mac ok → ¬ ok → unsent C B j y ≠ none → mac = ∑ a, macOf C g y j a → Hit g L') ∧
    let r := eval C Cs g (setAsk g M) (fun j n i => g (.seal j n i)) True (tied g) x M; Det g (probing C Cs x (B, M, L)) (r.1, B.after Cs x r.1, r.2, L') := by
  have plain := (ev_map (fun r => (r.1, B.after Cs x r.1, r.2, news B x ++ L)) _).trans (congrArg _ (det_mid C Cs g x M))
  have base (h : ∀ j y mac ok, x ≠ .take j y mac ok) : ∀ j y mac ok, x = .take j y mac ok → ¬ ok → unsent C B j y ≠ none → mac = ∑ a, macOf C g y j a →
    Hit g (news B x ++ L) := fun _ _ _ _ e => (h _ _ _ _ e).elim
  cases x
  case take j y mac ok =>
    rcases u : (unsent C B j y).filter fun _ => decide (¬ ok) with _ | a₀
    · refine ⟨_, List.subset_append_right _ _, List.subset_append_left _ _, ?_, by simp only [probing, u]; exact plain⟩
      rintro _ _ _ _ ⟨⟩ n w
      obtain ⟨a, w⟩ := Option.ne_none_iff_exists'.1 w
      simp [w, n] at u
    · obtain ⟨w, n⟩ := Option.filter_eq_some_iff.1 u
      have m := mem_filter.1 (mem_of_min w)
      let f (a : p.Helper) : Word := if a ≠ a₀ ∧ a ∈ y.helpers \ C ∧ p.self j ≠ some a then g (.mac y a j) else 0
      refine ⟨(.mac y a₀ j, mac - ∑ a, f a) :: L, List.subset_cons_self _ _, nofun, ?_, ?_⟩
      · rintro _ _ _ _ ⟨⟩ - - e
        refine ⟨_, List.mem_cons_self, ?_⟩
        have : ∑ a, macOf C g y j a = g (.mac y a₀ j) + ∑ a, f a := by
          rw [← add_sum_erase _ _ (mem_univ a₀), ← add_sum_erase _ f (mem_univ a₀), macOf, if_pos ⟨m.1, m.2.1⟩, show f a₀ = 0 by simp [f], zero_add]
          exact congrArg _ (sum_congr rfl fun a ha => by simp only [macOf, f, ne_of_mem_erase ha, ne_eq, not_false_eq_true, true_and])
        simp only [Key.at, e, this, add_sub_cancel_right]
      · simp only [probing, u, Option.elim_some]
        simp only [Det, cell, ev_bind, ev_map, ev_each, ev_ite, ev_call, ev_pure, some_ite, each_some, Option.bind_some, Option.map_some]
        have : (mac = ∑ a, macOf C g y j a ∧ (True → ok)) = False := by simpa using fun _ => of_decide_eq_true n
        simp only [eval, this]; rfl
  all_goals exact ⟨_, List.subset_append_right _ _, List.subset_append_left _ _, base nofun, plain⟩
theorem log_stays (D : Prog (Post R) Post.Reply Prop) (B : Rec p) (M : Coins p) {L : Log p} (h : Hit g L) :
    fixed g (D.serve (probing C Cs) (B, M, L) >>= fun r => anyTrue r.2.2.2) True = 1 := by
  induction D generalizing B M L with
  | ret a => rw [Prog.serve, Prog.ret_seq, ← bind_pure (anyTrue _), fixed_det (det_anyTrue g L), eq_true h]; simp [fixed, pure]
  | draw l k ih => simp only [fixed_draw, bind_true, fun b => ih b B M h, mean_const]
  | ask x k ih =>
    obtain ⟨L', a, -, -, b⟩ := det_probing (C := C) (Cs := Cs) (g := g) x B M L
    rw [fixed_ask b]; exact ih _ _ _ (h.imp fun y w => ⟨a w.1, w.2⟩)
theorem until_hit {D : Prog (Post R) Post.Reply Prop} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D B) (h : Tied Cs g B M) (e : M'.log = M.log)
    (L : Log p) : fixed g (D.serve (onSecond C Cs) M' >>= fun r => pure r.1) True ≤ fixed g (D.serve (mid C Cs False) M >>= fun r => pure r.1) True +
      fixed g (D.serve (probing C Cs) (B, M, L) >>= fun r => anyTrue r.2.2.2) True := by
  induction D generalizing B M M' L with
  | ret a => exact le_self_add
  | draw l k ih => simp only [fixed_draw, bind_true, ← mean_add]; exact mean_mono _ fun b hb => ih b (f b hb) h e L
  | ask x k ih =>
    obtain ⟨L', -, a, b, c⟩ := det_probing (C := C) (Cs := Cs) (g := g) x B M L
    rw [fixed_ask c, fixed_ask (det_second C Cs g x M'), fixed_ask (det_mid C Cs g x M)]
    by_cases hit : Hit g L'
    · rw [log_stays _ _ _ hit]; exact (PMF.coe_le_one _ _).trans le_add_self
    have same : (eval C Cs g (trueAsk Cs g) (fun j n i => g (.seal j n i)) False (fun _ _ _ M => M) x M').1 =
          (eval C Cs g (setAsk g M) (fun j n i => g (.seal j n i)) True (tied g) x M).1 ∧
        (eval C Cs g (trueAsk Cs g) (fun j n i => g (.seal j n i)) False (fun _ _ _ M => M) x M').2.log =
          (eval C Cs g (setAsk g M) (fun j n i => g (.seal j n i)) True (tied g) x M).2.log := by
      cases x with
      | other | draw | macs => exact ⟨rfl, e⟩
      | hash j n i w =>
        have := h.ask (j := j) (n := n) (i := i) (e := w) fun u d => hit ⟨(.seed j n i, w), a (by simp [news, u]), d⟩
        simp only [eval, this, Coins.hear, e, and_self]
      | take j y mac ok =>
        refine ⟨propext ⟨fun u => ⟨u.1, fun _ => by_contra fun n => hit (b _ _ _ _ rfl n ?_ u.1)⟩, fun u => ⟨u.1, False.elim⟩⟩, e⟩
        obtain ⟨a, m, w⟩ := f.1.2 n
        exact fun d => by simpa [min_eq_top.1 d] using (mem_filter.2 ⟨m, w⟩ : a ∈ {a ∈ y.helpers \ C | p.self j ≠ some a ∧ (a, y) ∉ B.sent})
      | list =>
        have fe : M'.found = M.found := by funext l i; simp only [Coins.found, e]
        have be : barOf Cs M' = barOf Cs M := by funext l j c; unfold barOf; rw [fe]
        exact ⟨by simp only [eval, be, fe], e⟩
      | test j l own w ok =>
        have : (fun i => if i ∈ l.signers then trueAsk Cs g i (l.coin.1.salt i) l.coin.2 (w i) else 0) =
            fun i => if i ∈ l.signers then setAsk g M i (l.coin.1.salt i) l.coin.2 (w i) else 0 := funext fun i => by
          split_ifs with m; swap; · rfl
          exact h.ask fun u d => hit ⟨(.seed i _ _, w i), a (List.mem_map.2 ⟨i, by simp [m, u], rfl⟩), d⟩
        simp only [eval, this, true_and]; exact heard_log e ..
    rw [same.1]
    exact ih _ (f.2 _ trivial) (h.next f.1) same.2 L'
variable (C Cs) in
theorem second_le {D : Prog (Post R) Post.Reply Prop} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D {}) :
    win (onSecond C Cs) {} D ≤ win (mid C Cs False) {} D +
      lazy Table.law (D.serve (probing C Cs) ({}, {}, []) >>= fun r => anyTrue r.2.2.2) (fun _ => none) True := by
  have := KeyOnly.Whole.lift Table.law _ _ _ (pure False) 1 0 fun g => by
    rw [one_mul, add_zero]; exact (until_hit (g := g) f (M := {}) (M' := {}) ⟨nofun, fun _ _ _ e => (e rfl).elim⟩ rfl []).trans le_self_add
  rwa [show lazy Table.law (pure False) _ True = 0 by simp [lazy, pure], add_zero, add_zero, one_mul, ← win_lazy, ← win_lazy] at this

end LargeFew.Wire.Coins'
