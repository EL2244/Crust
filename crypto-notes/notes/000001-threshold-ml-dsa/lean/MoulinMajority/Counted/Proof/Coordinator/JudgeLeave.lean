import MoulinMajority.Counted.Proof.Coordinator.JudgeBase
import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Proof.Selection.List
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ ψ i : ℕ} {z : ℕ → Search G}
variable {l : List (Finset (Party G))} {S U : Finset (Party G)}

theorem among_made : Made 500 fun g => ∀ (G : Setup) [Fair G] E (x : Cost.Held (Cost.both (duos (2 ^ 13)) seatSet : Cost.Rep (List (Finset (Party G)) × Finset (Party G)))),
    Ev E x.w (among x.a.1 x.a.2) (duos (2 ^ 13)) g (2 ^ 24) :=
  ⟨_, fun G _ E x => by
    have h : Ev E x.w x.a.2 asSet _ _ := (Ev.want : Ev E x.w (x.a.2.sort (· ≤ ·)) (many seat 256) _ _).members.as fun _ u j => by simpa using u j
    have g := (ev_pair (Ev.want : Ev E x.w x.a.1 (duos (2 ^ 13)) _ _) h).once (f := fun y => among y.1 y.2)
      fun y => (by unfold among; exact Ev.want : Ev E y.w (among y.a.1 y.a.2) (duos (2 ^ 13)) _ _)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Fair G] [h : Want E v (l, S) (Cost.both (duos (2 ^ 13)) seatSet) c m] :
    Ev E v (among l S) (duos (2 ^ 13)) (.comp among_made.code c) (m + 2 ^ 24 + 1) := h.out.once (f := fun y => among y.1 y.2) (among_made.spec G E)
theorem Duos.among (h : Duos ρ l) : Duos ρ (MoulinMajority.among l S) := h.mono (among_sublist l S).subset
theorem apart_made : Made 500 fun g => ∀ (G : Setup) [Fair G] E ρ (x : Cost.Held (duos (2 ^ 13) : Cost.Rep (List (Finset (Party G))))), Duos ρ x.a →
    Ev E x.w (apart x.a) (duos 64) g (2 ^ 31) :=
  ⟨_, fun G _ E ρ x e => by
    have h := fun (s : Cost.Held (duos 64 : Cost.Rep (List (Finset (Party G))))) (y : Cost.Held (few 2 : Cost.Rep (Finset (Party G)))) =>
      (inferInstance : Ev E (pair (pair x.w s.w) y.w) (if ∀ u ∈ s.a, Disjoint y.a u then s.a ++ [y.a] else s.a) _ _ _)
    have g := (ev_id x.ok).walk (E := E) (e := apart x.a) (s₁ := duos 64) (fun d => duos 64 (apart d)) (evNil (r := few 2) (k := 64))
      (fun _ => id) (fun d y t e' u s p p' => (h ⟨_, s, p'⟩ ⟨y, u, p⟩).as fun _ q => by
        have D : Duos ρ (apart (d ++ [y])) := e.mono (List.Subset.trans (apart_sublist _).subset (by simp [e']))
        have := D.apart (apart_pairwise _)
        rw [apart, List.foldl_append] at this ⊢
        refine many.le (k := max (64 + 1) 64) ?_ this
        convert q; simp only [List.foldl_cons, List.foldl_nil, apart]; congr) fun _ => id
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_apart [Fair G] (h : Ev E v l (duos (2 ^ 13)) c m) (e : Duos ρ l) :
    Ev E v (apart l) (duos 64) (.comp apart_made.code c) (m + 2 ^ 31 + 1) := h.comp fun u p => apart_made.spec G E ρ ⟨l, u, p⟩ e

abbrev spare : Cost.Rep ℤ := sized (2 ^ 17)
theorem code_duos [Fair G] (h : duos (2 ^ 13) l w) : w = code l ∧ (code l).size ≤ 2 ^ 23 := by
  obtain ⟨e, g⟩ := code_of_many (many_mono (r' := sized 517) Sub.out h h.1)
  have := h.1; exact ⟨e, by rw [← e]; omega⟩
section
variable [Fair G] [s : Searches E z b ψ]
theorem ev_cover {n : ℤ} (h : Ev E v (i, l, n) (Cost.both (sized b) (Cost.both (duos (2 ^ 13)) spare)) c m) (D : Duos ρ l) (hn : n ≤ #(G.members ρ) - G.threshold ρ) :
    Ev E v ((z i).cover l n) (maybe (few 128)) (.comp (.box 14) (.comp (.pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))) c)) (m + ψ + 11) :=
  ((h.comp (e' := ()) (r' := fun _ u => u = code (i, l, n)) (m' := 9) fun u p => ⟨_, _, rfl, by
    rw [p.1.1, (code_duos p.2.1).1, p.2.2.1]; rfl, le_rfl⟩).comp fun u p => by
      obtain ⟨_, _, _, q, _⟩ := h.out
      have := (code_duos q.2.1).2; have := q.2.2.1 ▸ q.2.2.2
      refine p ▸ (s.cover i l n (q.1.1 ▸ q.1.2) (by change (code l).size + (code n).size + 1 ≤ _; dsimp only at *; omega)
        ⟨ρ, fun e g => ⟨(D e g).1.le, (D e g).2⟩, hn⟩).as fun _ g => ?_
      have := card_on (G := G) ρ
      cases e : (z i).cover l n with
      | none => rw [g, e]; rfl
      | some U => have := (((z i).least l n).1 U e).2; rw [g, e]; exact ⟨rfl, rfl, by omega⟩).le (by omega)
theorem ev_pairs (h : Ev E v (i, U, l) (Cost.both (sized b) (Cost.both (few 128) (duos (2 ^ 13)))) c m) (D : Duos ρ l) (hU : IsLeastCover l.toFinset U) :
    Ev E v ((z i).pairs U l) (duos 64) (.comp (.box 15) (.comp (.pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))) c)) (m + ψ + 11) :=
  ((h.comp (e' := ()) (r' := fun _ u => u = code (i, U, l)) (m' := 9) fun u p => ⟨_, _, rfl, by
    rw [p.1.1, (code_duos p.2.2).1, p.2.1.1]; rfl, le_rfl⟩).comp fun u p => by
      obtain ⟨_, _, _, q, _⟩ := h.out
      have := (code_duos q.2.2).2; have := set_size U; have : #U ≤ 128 := q.2.1.2
      refine p ▸ (s.pairs i U l (q.1.1 ▸ q.1.2) (by change (code U).size + (code l).size + 1 ≤ _; dsimp only at *; omega) D.near).as fun _ g => ?_
      obtain ⟨h1, h2, -⟩ := (z i).holds l U (fun e u => (D e u).1) hU
      exact g ▸ (many_code fun e u => ⟨rfl, (D e (h1 u)).1.le⟩).le ((D.mono h1).apart h2)).le (by omega)
end

def leaveStep (P : List (Finset (Party G))) (y : Search G) (e : ℤ) (s : Bool × Finset (Party G)) (i : Party G) : Bool × Finset (Party G) :=
  if s.1 = true ∧ (y.cover (among P (insert i s.2)) (e - #(insert i s.2))).isSome = true then (true, insert i s.2) else (false, s.2)
theorem leave_stop {P y e} (out : Finset (Party G)) : ∀ l : List (Party G), l.foldl (leaveStep P y e) (false, out) = (false, out)
  | [] => rfl
  | i :: l => by rw [List.foldl_cons, leaveStep, if_neg (by simp), leave_stop out l]
theorem leave_eq (p : Selector G) (y e) : ∀ (l : List (Party G)) out, leave p y e l out = (l.foldl (leaveStep p.disputes y e) (true, out)).2
  | [], _ => rfl
  | i :: l, out => by
    rw [leave, List.foldl_cons, leaveStep]; simp only [true_and]
    split_ifs; exacts [leave_eq p y e l _, by rw [leave_stop]]
theorem leave_on {P y e} : ∀ (l : List (Party G)) (s : Bool × Finset (Party G)), (∀ j ∈ l, j ∈ G.members ρ) → s.2 ⊆ G.members ρ →
    (l.foldl (leaveStep P y e) s).2 ⊆ G.members ρ
  | [], _, _, g => g
  | i :: l, s, h, g => leave_on l _ (fun j u => h j (by simp [u])) (by
      unfold leaveStep; split_ifs; exacts [insert_subset (h i (by simp)) g, g])
abbrev scene (b : ℕ) : Cost.Rep (ℕ × List (Finset (Party G)) × ℤ) := Cost.both (sized b) (Cost.both (duos (2 ^ 13)) (sized (2 ^ 16 + 8)))
theorem leave_made : Made 3000 fun g => ∀ (G : Setup) [Fair G] E (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ
    (x : Cost.Held (Cost.both (scene (G := G) b) (Cost.both (many (seat (G := G)) 128) (seatSet (G := G))))), Duos ρ x.a.1.2.1 → x.a.1.2.2 ≤ #(G.members ρ) - G.threshold ρ → (∀ j ∈ x.a.2.1, j ∈ G.members ρ) →
    x.a.2.2 ⊆ G.members ρ → Ev E x.w (x.a.2.1.foldl (leaveStep x.a.1.2.1 (z x.a.1.1) x.a.1.2.2) (true, x.a.2.2)).2 seatSet g (2 ^ 32 + 128 * ψ) :=
  ⟨_, fun G _ E z b ψ _ ρ x e₁ e₂ e₃ e₄ => by
    have h := fun (s : Cost.Held (Cost.both (sized 2) seatSet : Cost.Rep (Bool × Finset (Party G)))) (y : Cost.Held (seat : Cost.Rep (Party G))) (e : insert y.a s.a.2 ⊆ G.members ρ) =>
      ((Ev.want : Ev E (pair (pair x.w s.w) y.w) s.a.2 seatSet _ _).insertParty Ev.wantCode ((on_card e).trans (by decide))).keep fun u p =>
        have : Has seatSet (insert y.a s.a.2) u := ⟨p⟩
        have := ev_cover (z := z) (Ev.into' (inferInstance : Ev E (pair (pair (pair x.w s.w) y.w) u)
          (x.a.1.1, among x.a.1.2.1 (insert y.a s.a.2), x.a.1.2.2 - #(insert y.a s.a.2)) _ _ _)) e₁.among (by omega)
        (by unfold leaveStep; exact Ev.into' inferInstance : Ev E (pair (pair (pair x.w s.w) y.w) u)
          (leaveStep x.a.1.2.1 (z x.a.1.1) x.a.1.2.2 s.a y.a) (Cost.both (sized 2) seatSet) _ _)
    have g := (Ev.want : Ev E x.w x.a.2.1 (many seat 128) _ _).walk (s₁ := Cost.both (sized 2) seatSet)
      (fun d => Cost.both (sized 2) seatSet (d.foldl (leaveStep x.a.1.2.1 (z x.a.1.1) x.a.1.2.2) (true, x.a.2.2)))
      (Ev.want : Ev E x.w (true, x.a.2.2) (Cost.both (sized 2) seatSet) _ _) (fun _ => id)
      (fun d y t e' u s p p' => (h ⟨_, s, p'⟩ ⟨y, u, p⟩ (insert_subset (e₃ y (by simp [e'])) (leave_on d _ (fun j q => e₃ j (by simp [e', q])) e₄))).as
        fun _ q => by rw [List.foldl_append]; exact q) fun _ => id
    exact Ev.le inferInstance (by simp only [wd_eq, show Nat.size 128 = 8 from rfl, show Nat.size 256 = 9 from rfl]; omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
