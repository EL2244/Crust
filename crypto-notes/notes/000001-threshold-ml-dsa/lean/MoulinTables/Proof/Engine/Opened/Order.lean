import MoulinTables.Proof.Engine.Opened.Plan
import MoulinTables.Proof.Engine.Opened.Quiet

/-! # The program over the two hosts is orderly -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog
open Setup.Setting (Serves Gate Look Draw)
open Quiet
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α β σ τ : Type} {X : G.Profile}

variable (S P) in
abbrev Mixed := Prog (Core S P ⊕ Own Y P) (Two Core.Ans Own.Ans)
variable (X) in
/-- All calls are allowed, and each end meets `E`. -/
def Ends (E : α → Memo G → Prop) : Mixed S P α → Memo G → Prop
  | .ret a, m => E a m
  | .draw _ k, m => ∀ b, Ends E (k b) m
  | .ask (.inl c) k, m => m.Allows X c ∧ ∀ r, Ends E (k r) (m.after c r)
  | .ask (.inr _) k, m => ∀ r, Ends E (k r) m
namespace Ends
variable {E E' : α → Memo G → Prop} {D : β → Memo G → Prop} {m : Memo G}
theorem bind {x : Mixed S P α} {f : α → Mixed S P β} (h : Ends X E x m) (k : ∀ a m, E a m → Ends X D (f a) m) : Ends X D (x >>= f) m := by
  induction x generalizing m with
  | ret a => exact k a m h
  | draw l g ih => exact fun b => ih b (h b)
  | ask c g ih =>
    rcases c with c | z
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
theorem map {x : Mixed S P α} {f : α → β} (h : Ends X E x m) (k : ∀ a m, E a m → D (f a) m) : Ends X D (f <$> x) m := by
  rw [map_eq_pure_bind]; exact h.bind k
theorem mono {x : Mixed S P α} (h : Ends X E x m) (k : ∀ a m, E a m → E' a m) : Ends X E' x m := by
  simpa using h.map (f := id) k
theorem aside {x : Mixed S P α} (h : Ends X E x m) (T) : Orderly X (Prod.fst <$> x.serve (keeps Own.law) T) m := by
  induction x generalizing m T with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (h b) T
  | ask c g ih =>
    rcases c with c | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · show Orderly X (_ <$> (keeps Own.law (.inr z) T >>= fun r => (g r.1).serve (keeps Own.law) r.2)) m
      simp only [keeps]; split
      exacts [ih _ (h _) T, fun v => ih v (h v) _]
/-- A host that keeps an invariant on each call keeps it on each program. -/
theorem serve {Q : Type} {R : Q → Type} {k : (c : Q) → σ → Mixed S P (R c × σ)} {J : σ → Memo G → Prop}
    (h : ∀ c s m, J s m → Ends X (fun r m => J r.2 m) (k c s) m) (x : Prog Q R α) {s m} (j : J s m) :
    Ends X (fun r m => J r.2 m) (x.serve k s) m := by
  induction x generalizing s m with
  | ret a => exact j
  | draw l g ih => exact fun b => ih b j
  | ask c g ih => exact bind (h c s m j) fun r m j => ih r.1 j
/-- The same for the calls with no mark, with a fact on the result. -/
theorem quiet {Q : Type} {R : Q → Type} {k : (c : Q) → σ → Mixed S P (R c × σ)} {J : σ → Memo G → Prop} {o : Q → Bool} {L : α → Prop}
    (h : ∀ c s m, o c = false → J s m → Ends X (fun r m => J r.2 m) (k c s) m) {x : Prog Q R α} (hx : x.Calls o 0) (l : Leaves L x) {s m}
    (j : J s m) : Ends X (fun r m => L r.1 ∧ J r.2 m) (x.serve k s) m := by
  induction x generalizing s m with
  | ret a => exact ⟨l, j⟩
  | draw _ g ih => exact fun b => ih b (hx b) (l b) j
  | ask c g ih => exact bind (h c s m (by simpa using hx.1) j) fun r m j => ih r.1 (by simpa using hx.2 r.1) (l r.1) j
end Ends

/-- The later memo holds the earlier one, with the same mark. -/
def Memo.Grows (m m' : Memo G) : Prop := (m'.admitted ↔ m.admitted) ∧ m.salts ⊆ m'.salts ∧ m.names ⊆ m'.names
theorem Memo.Grows.refl (m : Memo G) : m.Grows m := ⟨Iff.rfl, subset_rfl, subset_rfl⟩
theorem Memo.Grows.trans {a b c : Memo G} (h : a.Grows b) (k : b.Grows c) : a.Grows c := ⟨k.1.trans h.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
/-- A call to a host. -/
def lift (l : Core S P) : Mixed S P l.Ans := call (R := Two Core.Ans Own.Ans) (.inl l)
theorem ends_hash {L : α → Prop} {x : Prog G.Hash (Hash.Ans G) α} (l : Leaves L x) (m : Memo G) :
    Ends X (fun a m' => L a ∧ m.Grows m') ((x.via fun z => core (S := S) (P := P) (.hash z)).via lift) m := by
  induction x generalizing m with
  | ret a => exact ⟨l, .refl m⟩
  | draw _ g ih => exact fun b => ih b (l b) m
  | ask z g ih =>
    refine ⟨by cases z <;> trivial, fun r => (ih r (l r) _).mono fun a m' h => ⟨h.1, .trans ?_ h.2⟩⟩
    cases z <;> first | exact .refl m | exact ⟨Iff.rfl, subset_rfl, Set.subset_insert ..⟩
/-- The state of the functionality fits the memo. -/
def Fit (f : G.Func) (m : Memo G) : Prop := (f.known.isSome → m.admitted) ∧ ∀ i a, f.salt i = some a → (i, a) ∈ m.salts
theorem Fit.grows {f f' : G.Func} {m m' : Memo G} (h : Fit f m) (g : m.Grows m') (k : f'.known.isSome = f.known.isSome)
    (s : ∀ i a, f'.salt i = some a → f.salt i = some a) : Fit f' m' :=
  ⟨fun e => g.1.2 (h.1 (k ▸ e)), fun i a e => g.2.1 (h.2 i a (s i a e))⟩
variable (X) (M : G.Program → G.Matching)
theorem adversary_same (z : G.Adv) (hz : ∀ k, z ≠ .fix k) (f : G.Func) :
    Leaves (fun r => r.2.known = f.known ∧ r.2.salt = f.salt) (adversary M z f) := by
  cases z
  case fix => exact absurd rfl (hz _)
  case hash => exact fun _ => ⟨rfl, rfl⟩
  case enter => simp only [adversary]; repeat' first | exact ⟨rfl, rfl⟩ | exact fun _ => ⟨rfl, rfl⟩ | split
  all_goals
    simp only [adversary]
    show _ ∧ _
    repeat' first | exact ⟨rfl, rfl⟩ | split
/-- The answers of the functionality to the clerk. -/
def serving : (c : Ask S P ⊕ Own Y P) → G.Func → Mixed S P (Two Ask.Ans Own.Ans c × G.Func)
  | .inl a, f => (office X M a f).via lift
  | .inr z, f => (·, f) <$> call (R := Two Core.Ans Own.Ans) (.inr z)
theorem serving_quiet (m₀ : Memo G) (c : Ask S P ⊕ Own Y P) (f : G.Func) (m : Memo G) (q : loud c = false) (j : Fit f m ∧ m₀.Grows m) :
    Ends X (fun r m => Fit r.2 m ∧ m₀.Grows m) (serving X M c f) m := by
  rcases c with ((u | z) | _ | _ | _ | _ | _) | z
  · cases u
    case start => cases q
    case draw i =>
      simp only [serving, office]
      split
      · rename_i h
        refine ⟨j.1.1 h.2, fun a => ⟨⟨j.1.1, fun l b e => ?_⟩, j.2.trans ⟨Iff.rfl, Set.subset_insert .., subset_rfl⟩⟩⟩
        by_cases d : l = i
        · subst d; exact .inl (by simpa using (show update f.salt l (some a) l = some b from e).symm)
        · exact .inr (j.1.2 l b ((update_of_ne d _ _).symm.trans e))
      · exact j
    all_goals exact j
  · exact (ends_hash (adversary_same M z (by rintro k rfl; cases q) f) m).mono fun r m' h =>
      ⟨j.1.grows h.2 (by rw [h.1.1]) (by rw [h.1.2]; exact fun _ _ => id), j.2.trans h.2⟩
  · cases q
  · exact ⟨trivial, fun _ => j⟩
  · exact ⟨trivial, fun _ => j⟩
  · cases q
  · exact ⟨trivial, fun _ => j⟩
  · exact fun _ => j
theorem serve_quiet {L : α → Prop} {x : Code S P α} (hx : x.Calls loud 0) (l : Leaves L x) {f m} (j : Fit f m) :
    Ends X (fun r m' => L r.1 ∧ Fit r.2 m' ∧ m.Grows m') (x.serve (serving X M) f) m :=
  Ends.quiet (J := fun f m' => Fit f m' ∧ m.Grows m') (serving_quiet X M m) hx l ⟨j, .refl m⟩
/-- A start that the party takes holds a salt that was drawn. -/
theorem serving_start (i x priv) {f m} (j : Fit f m) : Ends X (fun (r : Option (G.Dg × ℕ) × G.Func) m' => (Fit r.2 m' ∧ m.Grows m') ∧
      ∀ b ∈ r.1, ∀ y ∈ X.parse x, m'.Allows X (.values (S := S) (P := P) y.prog b.1))
    (serving (S := S) (P := P) X M (.inl (.func (.inl (.start i x priv)))) f) m := by
  simp only [serving, office, user]
  split
  · exact ⟨⟨j, .refl m⟩, nofun⟩
  · rename_i y hy
    split
    · rename_i fits
      refine ⟨trivial, fun rid => ?_⟩
      have g : m.Grows (m.after (.hash (.name x) : Core S P) rid) := ⟨Iff.rfl, subset_rfl, Set.subset_insert ..⟩
      have s (l a) (e : update f.salt i none l = some a) : f.salt l = some a := by
        by_cases d : l = i
        · subst d; simp at e
        · rwa [update_of_ne d] at e
      show (Fit (Prod.snd (ite _ _ _)) _ ∧ _) ∧ ∀ b ∈ Prod.fst (ite _ _ _), _
      split
      · refine ⟨⟨j.grows g rfl s, g⟩, ?_⟩
        rintro b ⟨⟩ y' hy'
        cases hy.symm.trans hy'
        exact ⟨x, y, i, .inl rfl, hy, rfl, j.2 _ _ fits.2.1⟩
      · exact ⟨⟨j.grows g rfl s, g⟩, nofun⟩
    · exact ⟨⟨j, .refl m⟩, nofun⟩
variable (I : Intake G)
theorem begins_ends (i x priv s) {f m} (j : Fit f m) :
    Ends X (fun r m' => Fit r.2 m' ∧ m.Grows m') ((begins (S := S) (P := P) X I M i x priv s).serve (serving X M) f) m := by
  unfold begins
  split
  · exact ⟨j, .refl m⟩
  rw [serve_seq]
  refine (serve_quiet X M (raw_quiet _) (Run.Local.leaves_true _) j).bind fun r m₁ ⟨_, j₁, g₁⟩ => ?_
  rw [serve_seq, inner_start, serve_seq, ask, serve_call]
  refine Ends.bind (E := fun (o : (Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim) × G.Func) m' => (Fit o.2 m' ∧ m.Grows m') ∧
    ∀ b ∈ o.1.1, ∀ y ∈ X.parse x, m'.Allows X (.values (S := S) (P := P) y.prog b.1)) ((serving_start X M i x priv j₁).bind ?_) ?_
  · rintro ⟨_ | b, f₂⟩ m₂ ⟨⟨j₂, g₂⟩, a⟩
    · exact ⟨⟨j₂, g₁.trans g₂⟩, nofun⟩
    · refine (serve_quiet X M (started_silent X M i x b s _) (started_shows X M i x b s) j₂).mono fun o m₃ ⟨e, j₃, g₃⟩ =>
        ⟨⟨j₃, (g₁.trans g₂).trans g₃⟩, fun b' hb y hy => ?_⟩
      obtain ⟨x', y', l, h₁, h₂, h₃, h₄⟩ := a b rfl y hy
      have : b'.1 = b.1 := by rw [show o.1.1 = some b' from hb] at e; exact Option.some.inj e
      exact ⟨x', y', l, this ▸ g₃.2.2 h₁, h₂, h₃, g₃.2.1 h₄⟩
  · rintro o m₂ ⟨⟨j₂, g₂⟩, a⟩
    split
    · rename_i b y hb hy
      exact ⟨a b hb y hy, fun v => ⟨j₂.grows (.refl _) (by simp) fun _ _ => id, g₂⟩⟩
    · exact ⟨j₂, g₂⟩
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (F : P.Dg → S.short.Fn) (g : S.long.Streams)
/-- The invariant. -/
def Held (s : Clerk S Z) (f : G.Func) (m : Memo G) : Prop := Fit f m ∧ (m.admitted → s.2.2.isSome)
theorem clerk_ends (c : (B ⊕ P.Look) ⊕ Down S P) (s : Clerk S Z) {f m} (j : Held Z s f m) :
    Ends X (fun r m' => Held Z r.1.2 r.2 m') ((clerk T X I M opens Z F g c s).serve (serving X M) f) m := by
  by_cases q : special c = false
  · exact (serve_quiet X M (clerk_quiet X I M T opens Z F g c s q) (clerk_named X I M T opens Z F g c s (by rintro x rfl; cases q)) j.1).mono
      fun r m' h => ⟨h.2.1, fun a => h.1 ▸ j.2 (h.2.2.1.1 a)⟩
  rcases c with c | (x | ⟨c, runs⟩ | _ | _ | _ | _) <;> try exact absurd rfl q
  · simp only [clerk]
    split
    · exact j
    · rename_i h
      exact fun hid => ⟨fun a => h (j.2 a), fun _ => ⟨⟨fun _ => trivial, j.1.2⟩, fun _ => rfl⟩⟩
  · cases c <;> try exact absurd rfl q
    rw [clerk_start, serve_map]
    exact (begins_ends X M I _ _ _ _ j.1).map fun r m' h => ⟨h.1, fun a => j.2 (h.2.1.1 a)⟩
theorem both_ends (c : Outer S P B) (s : (Gate G P × Clerk S Z) × G.Func) (m) (j : Held Z s.1.2 s.2 m) :
    Ends X (fun r m' => Held Z r.2.1.2 r.2.2 m') (both X M T I opens Z F g c s) m := by
  have e : both X M T I opens Z F g c s = (fun r => (r.1.1, r.1.2, r.2)) <$> (counter T X I M opens Z F g c s.1).serve (serving X M) s.2 := by
    unfold both; congr 2
  rw [e]
  refine Ends.map (E := fun r m' => Held Z r.1.2.2 r.2 m') ?_ fun _ _ => id
  rcases c with c | ⟨x, κ, (_ | _ | _ | _ | _) | l⟩
  · simp only [counter]
    rw [serve_map, serve_serve_pair]
    exact ((Ends.serve (J := fun (u : Clerk S Z × G.Func) m => Held Z u.1 u.2 m)
      (fun c u m j => (clerk_ends X M I T opens Z F g c u.1 j).map fun _ _ => id) _ (s := (s.1.2, s.2)) j).map
        (D := fun r m' => Held Z r.1.2 r.2 m') fun _ _ => id).map fun _ _ => id
  · exact ⟨trivial, fun _ => j⟩
  all_goals exact j

theorem inOrder : InOrder := fun _ _ _ _ _ T X M I _ _ opens Z _ A u t =>
  (Ends.serve (J := fun s m => Held Z s.1.2 s.2 m) (both_ends X M I T opens Z u.1 u.2.1) A (s := (u.2.2.1, opening t)) (m := {})
    ⟨⟨nofun, nofun⟩, nofun⟩ |>.map (f := Prod.fst) (D := fun _ _ => True) fun _ _ _ => trivial).aside _

end MoulinTables.Opened
