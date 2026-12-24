import MoulinTables.Proof.Engine.Opened.Quiet

/-! # The code of the binder on its notes makes no call, and what the functionality does to salts -/
noncomputable section
namespace MoulinTables.Opened.Closed
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_bind leaves_true leaves_ite)
open Func (fixes starts)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α β σ : Type}
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_mono {J J' : α → Prop} {x : Prog Q R α} (h : Leaves J x) (i : ∀ a, J a → J' a) : Leaves J' x := by
  induction x with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_and {J J' : α → Prop} {x : Prog Q R α} (h : Leaves J x) (h' : Leaves J' x) : Leaves (fun a => J a ∧ J' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem leaves_serve {J : σ → Prop} {h : (c : Q) → σ → Prog Q' R' (R c × σ)} (e : ∀ c s, J s → Leaves (fun r => J r.2) (h c s)) (x : Prog Q R α)
    {s : σ} (j : J s) : Leaves (fun r => J r.2) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact j
  | draw _ _ ih => exact fun b => ih b j
  | ask c k ih => exact leaves_bind (e c s j) fun r hr => ih r.1 hr
theorem map_leaves {J : α → Prop} {x : Prog Q R α} {f g : α → β} (hx : Leaves J x) (h : ∀ a, J a → f a = g a) : f <$> x = g <$> x := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact Run.Local.bind_leaves hx fun a j => congrArg _ (h a j)
/-- A host does nothing for a program that makes no call. -/
theorem serve_silent {x : Prog Q R α} (hx : x.Calls (fun _ => true) 0) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (g : (c : Q) → Prog Q' R' (R c)) (s : σ) :
    x.serve h s = (·, s) <$> x.via g := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b))
  | ask c k ih => exact absurd hx.1 (by simp)

section Notes
variable (g : (c : Q) → Prog Q' R' (R c)) (n : Notes S P)
theorem fetch_via {L : Type} {W : L → Type} (ν : (l : L) → PMF (W l)) (l T) : (Keyed.fetch ν l T : Prog Q R _).via g = Keyed.fetch ν l T := by
  unfold Keyed.fetch; split <;> rfl
theorem cell_via (c) : (n.cell c : Prog Q R _).via g = n.cell c := by rw [Notes.cell, via_map, fetch_via]; rfl
theorem leaf_via (y) : (n.leaf y : Prog Q R _).via g = n.leaf y := by rw [Notes.leaf, via_map, fetch_via]; rfl
theorem lay_via (c v) : (n.lay c v : Prog Q R _).via g = n.lay c v := by
  unfold Notes.lay; split
  · rw [via_ite]; rfl
  · rfl
theorem stream_via (c) : (n.stream c : Prog Q R _).via g = n.stream c := by
  rw [Notes.stream, Notes.stream, via_bind, cell_via]
  refine congrArg _ (funext fun r => (via_serve ..).trans ?_)
  congr 1; funext z m
  rcases z with z | z
  · rfl
  · cases z <;> first | exact leaf_via .. | rfl
theorem gather_via (p rid t l) : (Notes.gather p rid t l n : Prog Q R _).via g = Notes.gather p rid t l n := by
  induction l generalizing n with
  | nil => rfl
  | cons U l ih =>
    simp only [Notes.gather, via_bind, via_map, lay_via, ih]
    exact congrArg _ (funext fun m => congrArg (· >>= _) (stream_via g m _))
/-- The marks that the code on answers keeps. -/
def Same (n n' : Notes S P) : Prop := n'.salted = n.salted ∧ n'.noted = n.noted ∧ n'.keys = n.keys
theorem Same.trans {n n' n'' : Notes S P} (a : Same n n') (b : Same n' n'') : Same n n'' := ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩
theorem cell_same (c) : Leaves (fun r => Same n r.2) (n.cell c : Prog Q R _) := leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
theorem leaf_same (y) : Leaves (fun r => Same n r.2) (n.leaf y : Prog Q R _) := leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
theorem lay_same (c v) : Leaves (Same n) (n.lay c v : Prog Q R _) := by
  unfold Notes.lay; split
  · exact leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem stream_same (c) : Leaves (fun r => Same n r.2) (n.stream c : Prog Q R _) := by
  refine leaves_bind (cell_same n c) fun r hr => leaves_serve (J := Same n) (fun z m j => ?_) _ hr
  rcases z with z | z
  · exact j
  · cases z <;> first | exact leaves_mono (leaf_same m _) fun _ => j.trans | exact j
theorem gather_same (p rid t l) : Leaves (fun r => Same n r.2 ∧ ∀ U ∈ l, (r.1 U).1 = t U) (Notes.gather p rid t l n : Prog Q R _) := by
  induction l generalizing n with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  | cons U l ih =>
    refine leaves_bind (lay_same n _ _) fun m a => leaves_bind (stream_same m _) fun r b => leaves_map' (ih r.2) fun w c => ⟨(a.trans b).trans c.1, fun V hV => ?_⟩
    by_cases e : V = U
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]; exact c.2 V ((List.mem_cons.1 hV).resolve_left e)
end Notes
/-- A family of programs, one for each type of calls, that maps of calls keep. A host does nothing for them. -/
theorem serve_closed {x : ∀ {Q : Type} {R : Q → Type}, Prog Q R α}
    (hx : ∀ {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (c : Q) → Prog Q' R' (R c)), (x : Prog Q R α).via g = x)
    (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) : (x : Prog Q R α).serve h s = (·, s) <$> (x : Prog Q' R' α) := by
  rw [← hx (Q := Empty) (R := Empty.elim) (Q' := Q) (fun c => c.elim), ← hx (Q := Empty) (R := Empty.elim) (Q' := Q') (fun c => c.elim),
    serve_via, ← serve_still]
  congr 1; funext c; exact c.elim

section Func
variable (X : G.Profile) (M : G.Program → G.Matching) (f : G.Func)
/-- The call draws a salt. -/
def draws : G.Both → Bool | .inl (.draw _) => true | _ => false
/-- The call is one of the hash. -/
def hashes : G.Both → Bool | .inr (.hash _) => true | _ => false
theorem both_salt (c : G.Both) (h : draws c = false) (h' : starts c = false) : Leaves (fun r => r.2.salt = f.salt) (MoulinCores.Run.Enters.both X M c f) := by
  rcases c with c | c
  · cases c with
    | draw => cases h
    | start => cases h'
    | _ => rfl
  · cases c with
    | hash z => exact leaves_map _ fun _ => rfl
    | fix | points | «show» => rfl
    | go | name | judge => show (Prod.snd (_, _) : G.Func).salt = _; dsimp only; repeat' split
                           all_goals rfl
    | spoil => show (Prod.snd (_ : _ × G.Func)).salt = _; repeat' split
               all_goals rfl
    | enter => simp only [MoulinCores.Run.Enters.both, adversary]; repeat' split
               all_goals first | rfl | exact leaves_map _ fun _ => rfl
theorem both_silent (c : G.Both) (h : hashes c = false) (h' : starts c = false) : (MoulinCores.Run.Enters.both X M c f).Calls (fun _ => true) 0 := by
  rcases c with c | c
  · cases c with
    | start => cases h'
    | draw => exact Calls.ite (Calls.sample _ 0).map trivial
    | _ => trivial
  · cases c with
    | hash z => cases h
    | enter => simp only [MoulinCores.Run.Enters.both, adversary]; repeat' split
               all_goals first | trivial | exact (Calls.sample _ 0).map
    | _ => trivial
theorem start_salt (i x priv) : Leaves (fun r => (r.1.isSome → f.salt i ≠ none) ∧ ∀ j, r.2.salt j ≠ none → f.salt j ≠ none)
    (user X (.start i x priv) f) := by
  have less (j) (h : update f.salt i none j ≠ none) : f.salt j ≠ none := by
    by_cases e : j = i
    · subst e; simp at h
    · rwa [update_of_ne e] at h
  simp only [user]
  split
  · exact ⟨nofun, fun _ => id⟩
  · split_ifs with a
    · refine leaves_seq _ fun rid => ?_
      show _ ∧ _
      split_ifs
      exacts [⟨fun _ => by rw [a.2.1]; nofun, less⟩, ⟨nofun, less⟩]
    · exact ⟨nofun, fun _ => id⟩
theorem start_calls (i x priv) {o : G.Hash → Bool} (h : o (.name x) = false) : (user X (.start i x priv) f).Calls o 0 := by
  simp only [user]
  split
  · trivial
  · exact Calls.ite (Quiet.zero_bind (Calls.call_zero h 0) fun _ => trivial) trivial
end Func

end MoulinTables.Opened.Closed
