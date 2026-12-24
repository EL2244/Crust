import MoulinTables.Proof.Engine.Runs.Local
import MoulinCores.Proof.Engine.Runs.Entries

/-! # The functionality reads known streams only under the names and programs of its records -/
noncomputable section
namespace MoulinTables.Opened.Func
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Run.Enters (both)
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_true)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen]

/-- The known streams for each program. -/
abbrev Known (G : Setting) := G.Program → G.Dg → G.Sets → G.Stream
/-- The state with another table. -/
def swap (k : Option (Known G)) (f : G.Func) : G.Func := { f with known := k }
/-- A record or a run that has gone on holds the program and the name. -/
def Uses (f : G.Func) (P : G.Program) (rid : G.Dg) : Prop :=
  (∃ B, f.records rid = some B ∧ B.req.prog = P) ∨ ∃ i n, f.went i n = some (P, rid)
/-- The table `k` gives the streams of `f` at all pairs in use. -/
def Agree (k : Option (Known G)) (f : G.Func) : Prop :=
  k.isSome = f.known.isSome ∧ ∀ P rid, Uses f P rid → (swap k f).streams P rid = f.streams P rid
/-- Streams stay, and no pair is new. -/
def Kept (f f' : G.Func) : Prop := f'.hid = f.hid ∧ f'.known = f.known ∧ ∀ P rid, Uses f' P rid → Uses f P rid
/-- The call names streams. -/
def fixes : G.Both → Bool | .inr (.fix _) => true | _ => false
/-- The call is a start. -/
def starts : G.Both → Bool | .inl (.start ..) => true | _ => false

variable {f f' f'' : G.Func} {k : Option (Known G)}
theorem Kept.refl (f : G.Func) : Kept f f := ⟨rfl, rfl, fun _ _ => id⟩
theorem Kept.trans (a : Kept f f') (b : Kept f' f'') : Kept f f'' := ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun P rid h => a.2.2 P rid (b.2.2 P rid h)⟩
theorem Kept.note {rid B B'} (h : f.records rid = some B) (t : f'.records = update f.records rid (some B')) (e : B'.req = B.req)
    (w : f'.hid = f.hid ∧ f'.known = f.known ∧ f'.went = f.went) : Kept f f' := ⟨w.1, w.2.1, fun P r u => by
  rcases u with ⟨D, a, b⟩ | u
  · rw [t] at a
    by_cases d : r = rid
    · subst d
      obtain rfl : B' = D := by simpa using a
      exact .inl ⟨B, h, e ▸ b⟩
    · exact .inl ⟨D, by simpa [update_of_ne d] using a, b⟩
  · exact .inr (w.2.2 ▸ u)⟩
theorem Kept.went {rid B i n st} (h : f.records rid = some B) : Kept f { f with stand := st, went := put f.went i n (some (B.req.prog, rid)) } :=
  ⟨rfl, rfl, fun P r u => by
    rcases u with u | ⟨j, m, u⟩
    · exact .inl u
    · by_cases a : j = i
      · subst a
        by_cases b : m = n
        · subst b
          obtain ⟨rfl, rfl⟩ : B.req.prog = P ∧ rid = r := by simpa [put] using u
          exact .inl ⟨B, h, rfl⟩
        · exact .inr ⟨j, m, by simpa [put, update_of_ne b] using u⟩
      · exact .inr ⟨j, m, by simpa [put, update_of_ne a] using u⟩⟩
theorem Agree.kept (a : Agree k f) (b : Kept f f') : Agree k f' := ⟨b.2.1 ▸ a.1, fun P rid u => by
  have := a.2 P rid (b.2.2 P rid u)
  simp only [Func.streams, swap, b.1, b.2.1] at this ⊢; exact this⟩
theorem Agree.self (f : G.Func) : Agree f.known f := ⟨rfl, fun _ _ _ => rfl⟩
/-- Tables that agree off `C⁺` give the same streams. -/
theorem streams_eq {t t' : Known G} {P rid} (e : f.known = some t) (h : ∀ U, U ≠ G.plus → t' P rid U = t P rid U) :
    (swap (some t') f).streams P rid = f.streams P rid := by
  funext U
  simp only [Func.streams, swap, e, Option.getD, pick]
  split_ifs with a
  exacts [rfl, h U a]

variable (X : G.Profile) (M : G.Program → G.Matching)
theorem user_swap (o : Agree k f) (c : G.User) : user X c (swap k f) = (fun r => (r.1, swap k r.2)) <$> user X c f := by
  cases c with
  | peek i m l =>
    simp only [user, map_pure, show (swap k f).went = f.went from rfl, show (swap k f).records = f.records from rfl]
    congr 2
    cases h : f.went i m with
    | none => rfl
    | some y => simp only [Option.bind_some, o.2 y.1 y.2 (.inr ⟨i, m, h⟩)]
  | draw i =>
    simp only [user, show (swap k f).known.isSome = f.known.isSome from o.1]
    split_ifs
    exacts [by simp only [Functor.map_map]; rfl, rfl]
  | start i x priv =>
    simp only [user]
    split
    · rfl
    · split_ifs with a b b
      · simp only [_root_.map_bind, map_pure]
        refine congrArg _ (funext fun rid => congrArg _ ?_)
        split_ifs with c d d
        exacts [rfl, (d c).elim, (c d).elim, rfl]
      exacts [(b a).elim, (a b).elim, rfl]
  | _ => rfl
theorem adversary_swap (o : Agree k f) (z : G.Adv) (hz : fixes (.inr z) = false) :
    adversary M z (swap k f) = (fun r => (r.1, swap k r.2)) <$> adversary M z f := by
  have e (rid B) (h : f.records rid = some B) := o.2 _ rid (.inl ⟨B, h, rfl⟩)
  have r : (swap k f).records = f.records := rfl
  have st : (swap k f).stand = f.stand := rfl
  have en : (swap k f).entry = f.entry := rfl
  cases z with
  | fix k => cases hz
  | hash z => simp only [adversary, Functor.map_map]
  | points => rfl
  | go i m =>
    simp only [adversary, map_pure, r, st]; congr 2
    repeat' split
    all_goals rfl
  | name rid x =>
    simp only [adversary, map_pure, r]; congr 2
    repeat' split
    all_goals rfl
  | «show» rid places =>
    simp only [adversary, map_pure, r]; congr 2
    funext y
    split
    · rw [e _ _ ‹_›]
    · rfl
  | spoil rid =>
    simp only [adversary, map_pure, r]; congr 1
    split
    · rw [e _ _ ‹_›]; split_ifs <;> rfl
    · rfl
  | enter i m x o =>
    simp only [adversary, r, st, en]
    split
    · split
      · rw [e _ _ ‹_›]
        split
        · split_ifs
          · rw [Functor.map_map]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | judge i m o =>
    simp only [adversary, map_pure, r, st]; congr 2
    split
    · split
      · rw [e _ _ ‹_›]
        split
        · split_ifs with a b b
          exacts [rfl, (b a).elim, (a b).elim, rfl]
        · rfl
      · rfl
    all_goals rfl
/-- **A call other than the naming of streams reads the table at pairs in use alone.** -/
theorem both_swap (o : Agree k f) (c : G.Both) (hc : fixes c = false) : both X M c (swap k f) = (fun r => (r.1, swap k r.2)) <$> both X M c f := by
  rcases c with c | c
  exacts [user_swap X o c, adversary_swap M o c hc]

variable (f)
theorem user_kept (c : G.User) (hc : starts (.inl c) = false) : Leaves (fun r => Kept f r.2) (user X c f) := by
  cases c with
  | start i x y => cases hc
  | draw i => simp only [user]; split_ifs; exacts [leaves_map _ fun _ => Kept.refl f, Kept.refl f]
  | _ => exact Kept.refl f
theorem adversary_kept (z : G.Adv) (hz : fixes (.inr z) = false) : Leaves (fun r => Kept f r.2) (adversary M z f) := by
  cases z with
  | fix k => cases hz
  | hash z => exact leaves_map _ fun _ => Kept.refl f
  | points | «show» => exact Kept.refl f
  | go i m => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
              all_goals first | exact Kept.refl f | exact Kept.went ‹_›
  | name rid e => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
                  all_goals first | exact Kept.refl f | exact Kept.note ‹f.records _ = some _› rfl (by rfl) ⟨rfl, rfl, rfl⟩
  | spoil rid => show Kept f (Prod.snd _); repeat' split
                 all_goals first | exact Kept.refl f | exact Kept.note ‹f.records _ = some _› rfl (by rfl) ⟨rfl, rfl, rfl⟩
  | enter i m e o =>
    simp only [adversary]; repeat' split
    all_goals first | exact Kept.refl f | exact leaves_map _ fun _ => Kept.note ‹f.records _ = some _› rfl (by rfl) ⟨rfl, rfl, rfl⟩
  | judge i m o => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
                   all_goals first | exact Kept.refl f | exact Kept.note ‹f.records _ = some _› rfl (by rfl) ⟨rfl, rfl, rfl⟩
/-- **A call that is no start and names no stream keeps streams and brings no new pair.** -/
theorem both_kept (c : G.Both) (h : fixes c = false) (h' : starts c = false) : Leaves (fun r => Kept f r.2) (both X M c f) := by
  rcases c with c | c
  exacts [user_kept f X c h', adversary_kept f M c h]
/-- What a start leaves: the streams, and at most one new pair, which it shows. -/
def Begun (x : G.Name) (r : Option (G.Dg × ℕ) × G.Func) : Prop := r.2.hid = f.hid ∧ r.2.known = f.known ∧
  ∀ P rid, Uses r.2 P rid → Uses f P rid ∨ ∃ n y, r.1 = some (rid, n) ∧ X.parse x = some y ∧ y.prog = P
theorem start_kept (i x priv) : Leaves (Begun f X x) (user X (.start i x priv) f) := by
  simp only [user]
  split
  · exact ⟨rfl, rfl, fun _ _ => .inl⟩
  · rename_i y hy
    split_ifs
    · refine leaves_seq _ fun rid => ?_
      show Begun f X x _
      split_ifs
      · refine ⟨rfl, rfl, fun P r u => ?_⟩
        rcases u with ⟨D, a, b⟩ | u
        · by_cases d : r = rid
          · subst d
            cases h : f.records r with
            | none =>
              refine .inr ⟨_, y, rfl, hy, ?_⟩
              simp only [Func.note, update_self, h, Option.some.injEq] at a
              subst a; exact b
            | some B =>
              simp only [Func.note, update_self, h, Option.some.injEq] at a
              subst a; exact .inl (.inl ⟨B, h, b⟩)
          · exact .inl (.inl ⟨D, by simpa [Func.note, update_of_ne d] using a, b⟩)
        · exact .inl (.inr u)
      · exact ⟨rfl, rfl, fun _ _ => .inl⟩
    · exact ⟨rfl, rfl, fun _ _ => .inl⟩

end MoulinTables.Opened.Func
