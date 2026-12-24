import Seed.Proof.PhaseBad
import Seed.Proof.PhaseInv
import Seed.Proof.PhaseNoted
/-! # An unread entry of H(weigh; ·) can be drawn again -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

/-- The draws with the entry e set to g. -/
def setAt (z : w.Draws) (e : w.Entry) (g : G) : w.Draws :=
  { z with weigh := fun r κ i d => if (r, κ, i, d) = e then g else z.weigh r κ i d }
theorem weighAt_setAt (e : w.Entry) (g : G) : weighAt (setAt z e g) e = g := if_pos rfl
theorem setAt_weighAt (e : w.Entry) : setAt z e (weighAt z e) = z := by
  unfold setAt
  congr 1
  funext r κ i d
  split_ifs with h
  · subst h; rfl
  · rfl
theorem setAt_setAt (e : w.Entry) (g g' : G) : setAt (setAt z e g) e g' = setAt z e g' := by
  unfold setAt
  congr 1
  funext r κ i d
  split_ifs with h
  · rfl
  · exact if_neg h
theorem bad_setAt (e e' : w.Entry) (g : G) : bad (setAt z e g) e' = bad z e' := rfl

section Round
variable {e : w.Entry} {g : G}
theorem checked_setAt {r : w.τ.Run} {i : F} {d : Dealing F w.τ} (h : ∀ κ, (r, κ, i, d.1) ≠ e) :
    checked w.plan (raw (setAt z e g)) (w.frameR r) i d = checked w.plan (raw z) (w.frameR r) i d := by
  funext j s y
  have : ∀ κ, (raw (setAt z e g)).weigh ((w.frameR r).run w.plan) κ i d.1 =
      (raw z).weigh ((w.frameR r).run w.plan) κ i d.1 := fun κ => if_neg (h κ)
  simp only [checked, this]
  rfl
theorem dealing_setAt {r : w.τ.Run} {i : F} {s : A.Bs} (h : ∀ κ, (r, κ, i, (tdeal z r i s).1) ≠ e) :
    dealing w.plan (raw (setAt z e g)) (w.frameR r) i s = dealing w.plan (raw z) (w.frameR r) i s := by
  refine Prod.ext rfl (funext fun κ => funext fun x => ?_)
  have : (raw (setAt z e g)).weigh ((w.frameR r).run w.plan) κ i (tdeal z r i s).1 =
      (raw z).weigh ((w.frameR r).run w.plan) κ i (tdeal z r i s).1 := if_neg (h κ)
  exact congrArg (fun u => if x ∈ nodes w.plan (w.frameR r) κ i then
    (sharing w.plan (raw z) (w.frameR r) i s κ x).2 + w.plan.check (w.frameR r).active κ u
      (sharing w.plan (raw z) (w.frameR r) i s κ x).1 else 0) this
/-- The entry that a round of j on the state m may read for the sharing κ and the dealer i: for its own dealing, for a
dealing that it replays, or for one that it checks. -/
def entryOf (z : w.Draws) (j : F) (m : Member F w.τ) (x : Inbox F w.τ) (κ : Bool) (i : F) : w.Entry :=
  match m.last with
  | some .join => ((nameOf w.plan m, joinsIn w.plan m (view w.plan m x).1), κ, j,
      (tdeal z (nameOf w.plan m, joinsIn w.plan m (view w.plan m x).1) j (w.seed (nameOf w.plan m) j)).1)
  | some .reveal => (runOf w.plan (catchUp w.plan m x), κ, i, ((seedsIn w.plan m (view w.plan m x).1 i).map fun s =>
      (tdeal z (runOf w.plan (catchUp w.plan m x)) i s).1).getD fun _ => none)
  | _ => (runOf w.plan m, κ, i,
      match (view w.plan m x).1 .deal i with | some (.deal d, _) => d.1 | _ => fun _ => none)
theorem replay_setAt {m : Member F w.τ} {sd : F → Option A.Bs}
    (h0 : ∀ i s, sd i = some s → ∀ κ, (runOf w.plan m, κ, i, (tdeal z (runOf w.plan m) i s).1) ≠ e) :
    replay w.plan (raw (setAt z e g)) m sd = replay w.plan (raw z) m sd := by
  have h1 : trueDeal w.plan (raw (setAt z e g)) m sd = trueDeal w.plan (raw z) m sd := by
    funext i
    unfold trueDeal
    cases hs : sd i with
    | none => rfl
    | some s => exact congrArg some (dealing_setAt (z := z) (g := g) (r := runOf w.plan m) (h0 i s hs))
  have h2 : trueShare w.plan (raw (setAt z e g)) m sd = trueShare w.plan (raw z) m sd := by
    funext l i
    unfold trueShare
    refine Option.bind_congr fun si hs => Option.bind_congr fun sj _ => ?_
    rw [show dealing w.plan (raw (setAt z e g)) (frameOf w.plan m) i si =
        dealing w.plan (raw z) (frameOf w.plan m) i si from
          dealing_setAt (z := z) (g := g) (r := runOf w.plan m) (h0 i si hs),
      show checked w.plan (raw (setAt z e g)) (frameOf w.plan m) i (dealing w.plan (raw z) (frameOf w.plan m) i si) =
        checked w.plan (raw z) (frameOf w.plan m) i (dealing w.plan (raw z) (frameOf w.plan m) i si) from
          checked_setAt (z := z) (g := g) (r := runOf w.plan m) (h0 i si hs)]
    rfl
  have hk : keyPair w.plan (raw (setAt z e g)) = keyPair w.plan (raw z) := rfl
  funext two
  unfold replay statements results trueRead trueSlices trueId
  rw [hk, h1, h2]
theorem round_setAt {j : F} (hj : j ∈ w.base.committee) (tl : Option (Tl → F)) (m : Member F w.τ) (x : Inbox F w.τ)
    (h : ∀ κ, ∀ i ∈ w.base.committee, entryOf z j m x κ i ≠ e) :
    round w.plan (raw (setAt z e g)) ⟨j, (w.seed · j), tl⟩ m x = round w.plan (raw z) ⟨j, (w.seed · j), tl⟩ m x := by
  unfold round
  split
  · rfl
  rename_i s hl
  dsimp only
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [entryOf, hl] at h
  cases s <;> dsimp only at h ⊢
  · have := dealing_setAt (g := g) fun κ => h κ j hj
    unfold deal
    refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ?_
    exact congrArg (fun d => post w.plan _ .deal (.deal d) _) this
  · change state w.plan _ _ (note w.plan m x (context w.plan m .deal) .deal) _ =
      state w.plan _ _ (note w.plan m x (context w.plan m .deal) .deal) _
    have : receive w.plan (raw (setAt z e g)) ⟨j, (w.seed · j), tl⟩ (note w.plan m x (context w.plan m .deal) .deal)
        (view w.plan m x).1 = receive w.plan (raw z) ⟨j, (w.seed · j), tl⟩
          (note w.plan m x (context w.plan m .deal) .deal) (view w.plan m x).1 := by
      funext i
      unfold receive
      by_cases c : i ∈ active w.plan (note w.plan m x (context w.plan m .deal) .deal)
      · rw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
        split
        · rename_i d y a hd
          have := fun κ => h κ i (mem_sdiff.1 c).1
          simp only [hd] at this
          rw [show checked w.plan (raw (setAt z e g)) (frameOf w.plan (note w.plan m x (context w.plan m .deal) .deal))
            i d = checked w.plan (raw z) (frameOf w.plan (note w.plan m x (context w.plan m .deal) .deal)) i d from
              checked_setAt (z := z) (g := g) (r := runOf w.plan m) this]
          rfl
        · rfl
      · rw [if_pos c, if_pos c]
    simp only [state, this]
  · change blame w.plan _ m x = blame w.plan _ m x
    unfold blame
    dsimp only
    rw [replay_setAt (z := z) (g := g) (m := catchUp w.plan m x) (sd := seedsIn w.plan m (view w.plan m x).1)
      fun i s hs κ => by
        have hi : i ∈ w.base.committee := by
          unfold seedsIn at hs
          split_ifs at hs with c
          exact (mem_sdiff.1 c).1
        simpa only [hs, Option.map_some, Option.getD_some] using h κ i hi]
end Round

/-- The call x after the path xs reads the entry e. -/
def Reads (z : w.Draws) (xs : List w.Call) (e : w.Entry) : w.Call → Prop
  | .hashWeigh r κ i d => e = (r, κ, i, d)
  | .round j x => ∃ κ, ∃ i ∈ w.base.committee, e = entryOf z j ((after true z xs).mem j)
      (filtered (after true z xs) x) κ i
  | _ => False
def WasRead (z : w.Draws) (xs : List w.Call) (e : w.Entry) : Prop := ∃ x ys, x :: ys <:+ xs ∧ Reads z ys e x

/-- Only parties of the committee post. -/
theorem log_committee {u} (h : u ∈ (after true z xs).log) : u.1 ∈ w.base.committee := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [after_cons] at h
    cases x <;> simp only [step] at h <;> (try split_ifs at h) <;> try exact ih h
    rename_i j x
    obtain ⟨s, hs⟩ := before_real (z := z) (σ := after true z xs) j x
    rw [hs] at h
    unfold record at h
    split at h
    · exact ih h
    · rename_i m o ho
      rcases List.mem_append.1 h with a | a
      · cases o with
        | none => cases a
        | some o =>
          obtain rfl := List.mem_singleton.1 a
          exact (mem_sdiff.1 (Option.ite_none_right_eq_some.1 ho).1.1).1
      · exact ih a
theorem out_setAt {e : w.Entry} {g : G} {j : F} {x : Inbox F w.τ} (hs : σ.shift.poly = 0 ∧ σ.shift.tail = none)
    (h : ∀ κ, ∀ i ∈ w.base.committee, entryOf z j (σ.mem j) (filtered σ x) κ i ≠ e) :
    out (setAt z e g) σ j x = out z σ j x := by
  unfold out
  split_ifs with c
  · rw [tables_zero hs.1, tables_zero hs.1]
    exact round_setAt (mem_sdiff.1 c.1).1 _ _ _ h
  · rfl
theorem step_setAt (hw : w.Ok N B η) {e : w.Entry} {g : G} {x : w.Call}
    (h : ¬ Reads z xs e x) : step (setAt z e g) (after true z xs) true x = step z (after true z xs) true x ∧
      reply (setAt z e g) (after true z xs) true x = reply z (after true z xs) true x := by
  have hI := inv_after (z := z) (xs := xs) hw
  have hs := hI.shift
  cases x
  case round j x =>
    have h0 := out_setAt (g := g) (j := j) (x := x) hs
      fun κ i h1 h2 => h ⟨κ, i, h1, h2.symm⟩
    have h1 : before (setAt z e g) (after true z xs) true j x = before z (after true z xs) true j x := by
      unfold before
      rw [h0]
      split
      · unfold goOn
        rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
      · rfl
    obtain ⟨s, h2⟩ := before_real (z := z) (σ := after true z xs) j x
    have h3 : out (setAt z e g) (before z (after true z xs) true j x) j x =
        out z (before z (after true z xs) true j x) j x := by
      rw [h2]
      exact h0
    simp only [step, reply, record, h1, h3, and_self]
  case hashWeigh r κ i d => exact ⟨rfl, if_neg fun a => h a.symm⟩
  case hashStream => exact ⟨rfl, by simp only [reply, tables_zero hs.1]; rfl⟩
  case coins => exact ⟨rfl, by simp only [reply, tables_zero hs.1]; rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem after_setAt (hw : w.Ok N B η) {e : w.Entry} {g : G} (h : ¬ WasRead z xs e) :
    after true (setAt z e g) xs = after true z xs := by
  induction xs with
  | nil => simp only [after, List.foldr_nil]
  | cons x xs ih =>
    have h1 := ih fun ⟨y, ys, h1, h2⟩ => h ⟨y, ys, h1.trans (List.suffix_cons _ _), h2⟩
    exact (congrArg (fun σ => step (setAt z e g) σ true x) h1).trans
      (step_setAt hw fun a => h ⟨x, xs, List.suffix_rfl, a⟩).1
theorem WasRead.mono {e : w.Entry} (h : WasRead z ys e) (hs : ys <:+ xs) : WasRead z xs e :=
  let ⟨x, t, h1, h2⟩ := h; ⟨x, t, h1.trans hs, h2⟩
theorem unread_setAt (hw : w.Ok N B η) {e : w.Entry} {g : G} (h : ¬ WasRead z xs e) :
    ¬ WasRead (setAt z e g) xs e := fun ⟨x, ys, h1, h2⟩ => h ⟨x, ys, h1, by
  have := after_setAt (g := g) hw fun a => h (a.mono ((List.suffix_cons x ys).trans h1))
  cases x <;> simp only [Reads, this] at h2 ⊢ <;> exact h2⟩

/-! ## Before the secret is set, the two worlds are one -/
theorem secret_none (h : (after true z xs).secret = none) (hs : ys <:+ xs) : (after true z ys).secret = none := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => exact h
  | cons x t ih =>
    refine ih (by_contra fun a => a ?_)
    rw [← secret_step true x a]
    exact h
theorem before_none {j : F} {x : Inbox F w.τ} (real : Bool) (h : (before z σ true j x).secret = none) :
    before z σ real j x = before z σ true j x := by
  unfold before at h ⊢
  split at h
  · split_ifs at h ⊢
    · unfold goOn at h
      rw [if_pos (rfl : true = true)] at h
      split_ifs at h
    · rfl
  · rfl
theorem after_none (real : Bool) (h : (after true z xs).secret = none) : after real z xs = after true z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [after_cons, after_cons, ih (secret_none h (List.suffix_cons _ _))]
    cases x <;> try rfl
    rw [after_cons] at h
    simp only [step, secret_record] at h ⊢
    rw [before_none real h]
theorem rep_none (real : Bool) {x : w.Call} (h : (after true z (x :: xs)).secret = none) :
    rep real z xs x = rep true z xs x := by
  unfold rep
  rw [after_none real (secret_none h (List.suffix_cons _ _))]
  cases x <;> try rfl
  rw [after_cons] at h
  simp only [step, secret_record] at h
  simp only [reply, before_none real h]
theorem rep_setAt (hw : w.Ok N B η) (real : Bool) {e : w.Entry} {g : G}
    (h : ¬ WasRead z xs e) (hs : (after true z xs).secret = none) {x : w.Call} (hx : x :: ys <:+ xs) :
    rep real (setAt z e g) ys x = rep real z ys x := by
  have h1 := after_setAt (g := g) hw fun a => h (a.mono hx)
  have h2 := after_setAt (g := g) hw fun a => h (a.mono ((List.suffix_cons x ys).trans hx))
  have h3 := secret_none hs hx
  refine (rep_none real ((congrArg State.secret h1).trans h3)).trans (Eq.trans ?_ (rep_none real h3).symm)
  exact (congrArg (fun σ => reply (setAt z e g) σ true x) h2).trans (step_setAt hw fun a => h ⟨x, ys, hx, a⟩).2
end Seed.Phase.Game
