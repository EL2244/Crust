import SeedEngine.Specified.Proof.CipherHeeds
import SeedEngine.Specified.Proof.CipherNamesTools
/-! Each run has a name that goes with its program, and a step depends only on what this program reads. -/
noncomputable section
namespace SeedEngine.Specified.Proof.SizedHeeding
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks)
open Keyed.Proof (Going Stepped Wanted Ends.map Ends.map' Ends.via Ends.mono Ends.seq)
open Join JoinSets Heeding

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {K K' : E.Dg → E.Program → Prop}

/-- The name and the program of each run and of each join meet K. -/
def Tied (K : E.Dg → E.Program → Prop) (s : E.Real) : Prop :=
  (∀ i n L, Going (s.runs i n) L → K L.view.rid L.req.prog) ∧ ∀ i n y, s.joined i n = some y → K y.2 y.1

omit [E.Chosen] in
theorem Tied.mono {s : E.Real} (h : Tied K s) (e : ∀ r p, K r p → K' r p) : Tied K' s :=
  ⟨fun i n L g => e _ _ (h.1 i n L g), fun i n y g => e _ _ (h.2 i n y g)⟩

variable (X : E.Profile) (I : Intake E)

theorem tied_asks {s : E.Real} (hs : Tied K s) {c : E.Call} (hc : ∀ i x priv, c ≠ .start i x priv) :
    Common.Leaves (fun r => Tied K r.2) (asks X c s) :=
  Ends.mono (Keyed.Proof.stepped_asks c s) fun _ ⟨_, h⟩ => ⟨fun i n L e => by
    rcases h.runs i n L e with ⟨L₀, k, e₁, e₂⟩ | ⟨x, priv, rfl, -⟩
    · exact e₁ ▸ e₂ ▸ hs.1 i n L₀ k
    · exact absurd rfl (hc _ _ _), fun i n y e => by
    rcases h.joined i n y e with k | ⟨L, k, rfl⟩
    exacts [hs.2 i n y k, hs.1 i n L k]⟩

/-- A step reads a seed only under a name that goes with the program of the reader. -/
theorem asks_tied {s : E.Real} (hs : Tied K s) (c : E.Call) :
    (asks X c s).Calls (Sum.elim (fun _ => false) fun y => ∃ n U, y.2.2 = .seed n U ∧ ¬ K n y.2.1) 0 :=
  Keyed.Proof.asks_reads (fun _ => rfl) fun i p q h => Keyed.Proof.reading_zero fun u _ hu => by
    simp only [Sum.elim_inr, decide_eq_false_iff_not, not_exists, not_and, not_not]
    rintro n U rfl
    cases h with
    | start rid hy k => simp at hu
    | join k =>
      rcases hu with hu | ⟨_, hu⟩
      · exact (show n = _ from hu) ▸ hs.1 _ _ _ (.inl k)
      · cases hu
    | reply v k e => exact (show n = v.rid from hu) ▸ e ▸ hs.1 _ _ _ (.inr k)
    | verdict k => exact (show n = _ from hu) ▸ hs.1 _ _ _ (.inr k)
    | peek k => obtain ⟨_, hu⟩ := hu; cases hu; exact hs.2 _ _ _ k

/-- A start is refused, or it asks for the name first. -/
theorem start_tied (i x priv) {s : E.Real} (hs : Tied K s) : asks X (.start i x priv) s = pure (none, s) ∨
    ∃ q : E.Dg → E.Asking _, asks X (.start i x priv) s = .ask (.inl (.name x)) q ∧
      ∀ n, Common.Leaves (fun r => Tied (fun m p => K m p ∨ m = n ∧ ∃ y, X.parse x = some y ∧ y.prog = p) r.2) (q n) := by
  simp only [asks, Setting.engine]
  rcases X.parse x with _ | y
  · exact .inl rfl
  · dsimp only
    split_ifs
    · refine .inr ⟨_, rfl, fun n => Ends.seq (Setting.reading i y.prog fun u => ∃ v, u = .join n i v) fun t =>
        ⟨fun j k L h => ?_, fun j k z h => .inl (hs.2 j k z h)⟩⟩
      dsimp only at h
      rw [Keyed.Proof.put_apply] at h
      split_ifs at h
      · obtain rfl := Keyed.Proof.going_joining h
        exact .inr ⟨rfl, y, rfl, rfl⟩
      · exact .inl (hs.1 j k L h)
    · exact .inl rfl

theorem tied_code {c : Down S P} (hc : ∀ i x priv r, c ≠ .run (.start i x priv) r) {s : E.Real} (hs : Tied K s) :
    Common.Leaves (fun r => Tied K r.2) (code X I c s) := by
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · exact hs
  · by_cases v : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) v r s
      rw [e]; exact hs
    · rw [code_run X I v]
      exact Ends.via (taking_ind X I (J := Tied K) (M := fun _ p => Common.Leaves (fun r => Tied K r.2) p)
        (fun _ _ _ _ _ h => tied_asks X h nofun) hs (tied_asks X hs fun i x priv e => hc i x priv r (e ▸ rfl))
        fun i n _ e y _ _ h => tied_asks X (c := .reply i n e y) h nofun) _
  · simp only [code, salted]
    split_ifs
    · exact Ends.seq _ fun _ => Ends.seq _ fun _ => hs
    · exact hs
  all_goals exact Ends.map _ fun _ => hs

section Code
variable {Q : Type} {R : Q → Type} {same : (c : Q) → R c → R c → Prop} {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)}
  {rel : (l : S.short.Label) → S.short.Ans l → S.short.Ans l → Prop} (hh : ∀ z, Heeds same (hash z))
  (read : ∀ p u, (∀ n U, u = .seed n U → K n p) → ∀ a a', rel (.inl u) a a' → a.1 = a'.1 ∧
    ∀ w, S.read p u (w, a.2) = S.read p u (w, a'.2) ∧ S.shown p u (w, a.2) = S.shown p u (w, a'.2))
include hh read

theorem heeds_step {under : E.H → (l : S.short.Label) → Prog Q R (S.short.Ans l)}
    (hu : ∀ j l, Guards same (rel l) (fun _ => True) (under j l)) (c : E.Call) {s : E.Real} (hs : Tied K s) :
    Heeds same (step X I S hash under c s) := by
  refine Heeds.via ?_ (taking_ind X I (J := Tied K) (M := fun _ p => p.Calls _ 0) (fun _ _ _ _ _ h => tied_asks X h nofun) hs
    (asks_tied X hs c) fun _ _ _ _ _ _ _ h => asks_tied X h _)
  rintro (z | ⟨j, p, u⟩) e
  · exact heeds_code hh _
  · simp only [Sum.elim_inr, decide_eq_false_iff_not, not_exists, not_and, not_not] at e
    exact heeds_use hh (hu j _) _ fun a a' r => ⟨(read p u e a a' r).1, fun w => ((read p u e a a' r).2 w).1⟩

theorem heeds_parties {stored : E.H → P.Id → (l : S.short.Label) → Prog Q R (S.short.Ans l)}
    (hu : ∀ j m l, Guards same (rel l) (fun _ => True) (stored j m l))
    {c : Down S P} (hc : ∀ i m a x, c ≠ .stream i m a x) {s : E.Real} (hs : Tied K s) :
    Heeds same (parties X I hash stored c s) := by
  have from_runs (runs : E.H → Option P.Id) (j l) : Guards same (rel l) (fun _ => True)
      ((runs j).elim (pure (Classical.arbitrary _)) (stored j · l)) := by
    cases runs j
    exacts [Guards.of_heeds trivial trivial, hu j _ l]
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, n, u, r⟩
  · trivial
  · cases c <;> first | trivial | exact heeds_step X I hh read (from_runs r) _ hs
  · simp only [parties, salted]
    split_ifs
    · exact fun _ => (hh _).bind fun _ => trivial
    · trivial
  · exact absurd rfl (hc i m a x)
  · exact (hh z).map _
  · refine Heeds.map _ ?_
    rcases clocked_cases (S := S) (realStage s i n) i u with e | ⟨t, a, b, e⟩ <;> rw [e]
    · trivial
    · obtain ⟨L, g, rfl⟩ := realStage_some a
      have k : ∀ n' U, u = .seed n' U → K n' L.req.prog := by
        rintro n' U rfl
        exact (show n' = L.view.rid from b.2) ▸ hs.1 i n L g
      exact heeds_use hh (from_runs r i _) _ fun a a' q =>
        ⟨(read _ u k a a' q).1, fun w => congrArg some ((read _ u k a a' q).2 w).2⟩
end Code

end SeedEngine.Specified.Proof.SizedHeeding
