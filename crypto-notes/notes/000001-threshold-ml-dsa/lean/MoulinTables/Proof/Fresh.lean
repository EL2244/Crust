import MoulinTables.Proof.Three
import Common.Tools.Calls
import Common.KeyOnly.Proof.Swap

/-! # The attempts fit, the steps are short, and bounds pass through the calls of the vault -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {N : Counts}

namespace Fresh
theorem pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem seq_eq {α β : Type} (u : PMF α) (f : α → PMF β) : u >>= f = u.bind f := rfl
theorem only_bind {Q α β : Type} {R : Q → Type} {P : Q → Prop} {u : Prog Q R α} {f : α → Prog Q R β} (hu : Only P u) (hf : ∀ a, Only P (f a)) :
    Only P (u >>= f) := by
  induction u with
  | ret a => exact hf a
  | draw q k ih => exact fun b hb => ih b (hu b hb)
  | ask x k ih => exact ⟨hu.1, fun r => ih r (hu.2 r)⟩
theorem only_map {Q α β : Type} {R : Q → Type} {P : Q → Prop} {u : Prog Q R α} {f : α → β} (hu : Only P u) : Only P (f <$> u) :=
  only_bind (f := fun a => pure (f a)) hu fun _ => trivial
theorem only_each {Q α : Type} {R : Q → Type} {P : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (hf 0) fun _ => only_bind (ih fun i => hf i.succ) fun _ => trivial
theorem leaves_bind {Q α β : Type} {R : Q → Type} {P : β → Prop} (u : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) :
    Leaves P (u >>= f) := by
  induction u with
  | ret a => exact hf a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h

/-- The draw of the candidates at one position meets the caps. -/
theorem allow (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (w : Moulin.Digits) {n : ℕ} (hn : n < 16 * N.calls) :
    N.caps.Allow n ((fun y : Plus => (List.ofFn (p.candidate A w y), y)) <$> unif Plus) := by
  refine ⟨hn, fun z hz => ?_, fun w₁ => ?_⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨List.nodup_ofFn.2 ((hA _).2.comp (ok _ _)), (List.length_ofFn ..).le⟩
  · rw [← mean_ind_true, mean_map, Common.mean_map']
    refine le_trans (mean_mono _ fun y _ => ind_mono fun h => ?_) ((mean_ind _ _).le.trans ((hA w).1 w₁))
    obtain ⟨j, e⟩ := (List.mem_ofFn ..).1 h
    exact ⟨_, e⟩
theorem only_open (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (l : Listing p) (xs : List Position) : Only N.caps.Fit (openSteps A l xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨fun n hn => allow ok hA _ hn, fun r => ?_⟩
    rcases r with _ | ⟨o, y⟩
    · trivial
    · show Only _ (each 16 _ >>= _)
      refine only_bind (only_each fun j => only_map ?_) fun _ => only_map ih
      exact And.intro trivial fun _ => trivial
theorem calls_open (A : Mat) (l : Listing p) (xs : List Position) : (openSteps A l xs).Calls (fun _ => true) (17 * xs.length) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine Prog.Calls.bind_le (a := 1) (b := 16 * 1 + 17 * xs.length) (Prog.Calls.call_one _) (fun r => ?_) (by simp only [List.length_cons]; omega)
    rcases r with _ | ⟨o, y⟩
    · trivial
    · show Prog.Calls _ (each 16 _ >>= _) _
      exact (Prog.Calls.each fun j => (Prog.Calls.call_one _).map).bind fun _ => ih.map
theorem ruled_complete (key : Key) (l : Listing p) (s : Seen₃ p × Vault p) : ruledStep N key (.complete l) (some s) =
    if GoodKey key ∧ s.1.Allows N (.complete l) then
      if s.1.Guessed (s.2.coins l.coin) l then pure (s.2.coins l.coin, none) else
        (fun o => (s.2.coins l.coin, o.map fun o => (s.1.note (.complete l) (s.2.coins l.coin) o, s.2))) <$> openSteps key.1.2 l l.positions
    else pure (Ask.refuse (.complete l), none) := rfl
theorem ruled_other (key : Key) {x : Ask p} (hx : ∀ l, x ≠ .complete l) (s : Seen₃ p × Vault p) : ruledStep N key x (some s) =
    if GoodKey key ∧ s.1.Allows N x.use then (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s) else pure (x.refuse, none) := by
  cases x with
  | complete l => exact absurd rfl (hx l)
  | _ => rfl
theorem complete_or (x : Ask p) : (∃ l, x = .complete l) ∨ ∀ l, x ≠ .complete l := by
  cases x with
  | complete l => exact .inl ⟨l, rfl⟩
  | _ => exact .inr nofun
end Fresh
open Fresh

theorem stepFresh : StepFresh := by
  intro p N ok
  refine ⟨fun key x s _ => ?_, fun key x s => ?_, fun k x s => ?_⟩
  · show Only _ (ruledStep N key x s)
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · exact only_map (only_open ok.ranks hx.1.2.1 _ _)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ _ => trivial
      · trivial
  · show (ruledStep N key x s).Calls _ 272
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · have : l.positions.length ≤ 16 := hx.2.1.2.2.1
        exact (calls_open _ _ _).map.mono (by omega)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ => trivial
      · trivial
  · show (simulate k x s).Calls _ 272 ∧ Leaves (·.1.2.length ≤ 272) (simulate k x s)
    cases x with
    | key | coin | verdict => exact ⟨trivial, Nat.zero_le _⟩
    | commit a C v =>
      rw [simulate]
      refine ⟨Prog.Calls.sample_bind fun o => ?_, ?_⟩
      swap
      · intro o
        simp only [bind_eq, Prog.bind]
        generalize each (M := Prog Seed fun _ => Out) 16 _ = u
        refine leaves_bind u fun c e z Ω => ?_
        exact Nat.zero_le _
      exact Prog.Calls.bind_le (a := 16 * 1) (b := 0) (Prog.Calls.each fun j => (Prog.Calls.call_one _).map) (fun _ =>
        Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _) (by norm_num)
    | complete l =>
      rw [simulate]
      exact ⟨Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _,
        leaves_bind _ fun _ => leaves_bind _ fun w => leaves_pure ((List.length_take_le 16 w.1).trans (by norm_num))⟩
    | _ => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩

/-- The caller with its calls turned into those of the late games. -/
theorem lawWith_through {τ α : Type} (h : (x : Use₃ p) → τ → PMF (x.Shown × τ)) (D : Prog (Ask p) Ask.Shown α) (s : τ) :
    lawWith (through h) D s = lawWith h (D.via fun x => .ask x.use fun r => .ret (x.down r.1, r.2)) s := by
  induction D generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [Prog.via, lawWith, ih]
  | ask x k ih =>
    simp only [Prog.via, Prog.bind, lawWith, through, ih]
    exact PMF.bind_map ..
theorem stepThrough : StepThrough := by
  intro p τ τ' h h' s s' E E' Φ b D
  have := b (D.via fun x => .ask x.use fun r => .ret (x.down r.1, r.2))
  simpa only [Run.odds, lawWith_through] using this

end MoulinTables
