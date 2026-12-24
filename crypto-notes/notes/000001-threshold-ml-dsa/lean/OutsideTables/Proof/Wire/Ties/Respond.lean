import OutsideTables.Proof.Wire.Ties.Reads
import OutsideTables.Proof.Wire.Ties.Order

/-! # The last message of Respond -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps)
open MoulinTables (Name Item Fp)
open Screens (Done Next next_note)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B B' : Board R} {K K₁ : Coarse R} {S : Side R}
  {F : Cells R} {log : List (Guess R)} {j : p.Holder} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp}

/-- Code with no draw is pure on the table that it leaves. -/
theorem Until.ran {α β : Type} {q : Work R α} {q' : Code R β} {P : α → Coarse R → β → Cells R → Prop} (n : NoDraw q) (h : Until log q K q' F P) :
    Until log q K q' F fun a K₁ b F₁ => P a K₁ b F₁ ∧ left q K₁ = .pure (a, K₁) :=
  (coupled_supports h).mono (fun _ _ k => k.1.imp_right fun x => ⟨x, pure_of_run n k.2.1 (Grows.refl _)⟩) le_rfl le_rfl
theorem Until.of_left {α β : Type} {q q₂ : Work R α} {q' : Code R β} {P : α → Coarse R → β → Cells R → Prop} (e : left q K = left q₂ K)
    (h : Until log q₂ K q' F P) : Until log q K q' F P := by unfold Until at h ⊢; rwa [e]
theorem Rel.last_note (h : Rel C Cs cap B K B' S F) {L : Label R} (a : Last C Cs cap B j L) (m) : Rel C Cs cap (B.note j L m) K (B'.note j L m) S F :=
  h.frame (next_note a.2.1 m) (h.tidy.note a.1 m) (by rw [h.board]; rfl) rfl
/-- The first board reads hidden streams for `y`, and the middle board draws the sum. -/
theorem Rel.covered (h : Rel C Cs cap B K B' S F) {n : Name} (done : Responded Cs B n) (shut : ∀ a, .two n a true ∉ S.opened) (g : Grows K K₁)
    (off : ∀ c, K₁ c = K c ∨ ∃ a x x', c = gc (.cover n a x x') ∧ Real F (.cover n a x x')) {F₁ : Cells R} (g' : Grows F F₁)
    (same : ∀ c : Fine R, c ≠ .inr (.inr (.ahead n)) → F₁ c = F c) : Rel C Cs cap B K₁ B' S F₁ := by
  have key (c) : F₁ (.inl c) = F (.inl c) := same _ nofun
  have keep (c : Cell R) (e : ∀ z, c ≠ gc z) : K₁ c = K c := (off c).resolve_right fun ⟨_, _, _, k, _⟩ => e _ k
  refine ⟨h.board, h.tidy, fun z => ?_, fun b a j s => ?_, fun m => ?_, fun m => ?_, fun z q => ?_, fun z q => ?_, fun z q => ?_, fun c q => ?_,
    fun z r o q => ?_, fun m q => ?_, fun m x q => ?_⟩
  · exact (keep (.inr (.rows z)) nofun).trans ((h.rows z).trans (same (.inr (.inr (.rows z))) nofun).symm)
  · exact (keep (.inr (.mac b a j s)) nofun).trans ((h.macs ..).trans (same (.inr (.inr (.mac b a j s))) nofun).symm)
  · refine (h.attempt m).imp (·.grow g g') fun t => ?_
    simp only [key, keep (.inl (.inl (.tokens m))) nofun, keep (.inr (.gifts m)) nofun, same (.inr (.inr (.gifts m))) nofun]; exact t
  · refine (h.coin m).imp (·.grow g g') fun t => ?_
    simp only [key, keep (.inl (.inl (.seeds m))) nofun, same (.inr (.inr (.seals m))) nofun]; exact t
  · rw [real_congr key] at q
    rw [view, same (.inr (gc z)) nofun]
    refine ((off _).resolve_right ?_).trans (h.agree z q)
    rintro ⟨a, x, x', e, r⟩
    cases e; exact q.elim (· r) (shut a)
  · rw [real_congr key]; exact h.set z q
  · exact h.asked z (by rwa [same (.inr (gc z)) nofun] at q)
  · rw [key]; exact h.opened c q
  · rw [real_congr key] at r
    rcases off (gc z) with e | ⟨a, x, x', e, -⟩
    · exact h.hidden z r o (by rwa [e] at q)
    · cases e; exact done
  · by_cases e : m = n
    · exact .inr (e ▸ done)
    · exact h.ahead m (by rwa [same (.inr (.inr (.ahead m))) fun c => e (by cases c; rfl)] at q)
  · obtain ⟨l, i, π, v, y, T, a₁, a₂, a₃, a₄⟩ := h.released m x q
    exact ⟨l, i, π, v, y, T, a₁, a₂, g' _ _ a₃, fun B₂ K₂ n k => a₄ B₂ K₂ n (g.trans k)⟩

variable (C) in
/-- The end of `responded`, with the tokens `k` and the number `c` for all other terms. -/
def streamed (n : Name) (k : p.Helper → R.Tok × (Bool → R.K)) (c : Vec 5 Fq) : Work R (Vec 5 Fq) := do
  let V : p.Place → Vec 5 Fq ← each (p.h + 1) fun t => let a := p.keeper (.attempt n) t
    if a ∈ C then pure 0 else mine (.oracle (.cover n a (k a).1 ((k a).2 true)))
  pure (c - ∑ t, V t)
theorem left_responded {y y' κ} (d : Drawn B K F (l.at i).attempt y y' κ) : left (B.responded C l i π v) K =
    left (rest C B.desk (.respond l i π v) >>= fun r : Vec 5 Fq => streamed C (l.at i).attempt (κ + (B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt)
      (B.response (l.at i).attempt π.chal - r - ∑ a ∈ p.wide (l.at i).attempt \ C, (y a).1)) K := by
  have a : left (B.tokens (l.at i).attempt) K = .pure (κ + (B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt, K) := by
    rw [Board.tokens, left, lawWith_map, show lawWith _ (hidden (.tokens (l.at i).attempt)) K = _ from left_drawn d.2.2.1, PMF.pure_map]
  refine (lawWith_seq ..).trans ?_
  rw [show lawWith _ (B.tokens (l.at i).attempt) K = _ from a, PMF.pure_bind]
  refine (lawWith_seq ..).trans ?_
  rw [show lawWith _ (mine (.gifts (l.at i).attempt) : Work R _) K = _ from left_drawn d.2.1, PMF.pure_bind]; rfl
/-- With no release, the streams of the honest keepers are fresh, so the sum is uniform. -/
theorem streamed_fresh (G : Given C Cs) (h : Rel C Cs cap B K B' S F) (a : Last C Cs cap B j (.respond l i π v)) {y y' κ}
    (d : Drawn B K F (l.at i).attempt y y' κ) (shut : ∀ a, .two (l.at i).attempt a true ∉ S.opened) (c) :
    Until log (streamed C (l.at i).attempt (κ + (B.desk.naming (l.at i).attempt.unpair.1).token (l.at i).attempt) c) K
      (call (R := Fine.Val R) (.inr (.inr (.ahead (l.at i).attempt)))) F fun T K₁ T' F₁ =>
      T = T' ∧ ∀ m, Rel C Cs cap (B.note j (.respond l i π v) m) K₁ (B'.note j (.respond l i π v) m) S F₁ := by
  have no := (h.tidy.respond_last a).2.1
  have done (m) : Responded Cs (B.note j (.respond l i π v) m) (l.at i).attempt := ⟨l, i, π, v, rfl, a.done m⟩
  generalize (l.at i).attempt = n at *
  generalize hk : κ + (B.desk.naming n.unpair.1).token n = k
  let z (t : p.Place) : Oracle R := .cover n (p.keeper (.attempt n) t) (k (p.keeper (.attempt n) t)).1 ((k (p.keeper (.attempt n) t)).2 true)
  have real (t) : Real F (z t) := by subst hk; exact ⟨(d.2.2.2.2 _).2.2.1, ((d.2.2.2.2 _).2.2.2 true).1⟩
  have new : F (.inr (.inr (.ahead n))) = none := by_contra fun e => (h.ahead n e).elim (fun ⟨a, o⟩ => shut a o) no
  obtain ⟨fin, law, ends⟩ := each_fresh (ν := Cell.law R) (S := fun t => p.keeper (.attempt n) t ∉ C) (z := fun t => gc (z t)) (put := fun _ => id)
    (μ := fun _ => unif (Vec 5 Fq)) (d := 0) (T := K)
    (f := fun t => if p.keeper (.attempt n) t ∈ C then pure 0 else (mine (.oracle (z t)) : Work R (Vec 5 Fq)))
    (fun t s => by rw [if_neg s]; exact fills_call _) (fun t s => if_pos (not_not.1 s))
    (fun s t _ _ e => G.ok.keepers.1 (.attempt n) (Oracle.cover.inj (Own.oracle.inj (Sum.inr.inj e))).2.1)
    fun t _ => by_contra fun e => no (h.hidden _ (real t) (shut _) e)
  obtain ⟨t₀, h₀⟩ := G.keeper (.attempt n)
  obtain ⟨μ, law, u⟩ : ∃ μ : PMF (p.Place → Vec 5 Fq), _ = μ.map (fun v => (v, fin v)) ∧ μ.map (fun V => c - ∑ t, V t) = unif _ :=
    ⟨_, law, sub_sum_unif ⟨t₀, if_pos h₀⟩ c⟩
  obtain ⟨put, law', puts⟩ : ∃ put : Vec 5 Fq → Cells R, right (call (R := Fine.Val R) (.inr (.inr (.ahead n)))) F = (unif (Vec 5 Fq)).map (fun T => (T, put T)) ∧
      ∀ T, Grows F (put T) ∧ ∀ c : Fine R, c ≠ .inr (.inr (.ahead n)) → put T c = F c :=
    ⟨_, fills_call _ F new, fun T => ⟨Grows.fresh new _, fun c e => @update_of_ne _ _ (_) _ _ e _ _⟩⟩
  have law : left (streamed C n k c) K = μ.map fun V => (c - ∑ t, V t, fin V) :=
    (lawWith_seq ..).trans ((congrArg (PMF.bind · _) law).trans (by rw [PMF.bind_map]; rfl))
  unfold Until
  rw [law, law', ← u, PMF.map_comp]
  refine coupled_maps _ fun V _ => .inr ⟨rfl, fun m => (h.last_note a m).covered (done m) shut (fun x w e => ?_) (fun x => ?_) (puts _).1 (puts _).2⟩
  · exact ((ends V).2 x fun t s q => no (h.hidden (z t) (real t) (shut _) fun k => by subst q; cases k.symm.trans e)).trans e
  · by_cases q : ∃ t, p.keeper (.attempt n) t ∉ C ∧ gc (z t) = x
    · obtain ⟨t, -, rfl⟩ := q; exact .inr ⟨_, _, _, rfl, real t⟩
    · exact .inl ((ends V).2 x fun t s e => q ⟨t, s, e⟩)

theorem first_respond (a : Last C Cs cap B j (.respond l i π v)) : first C Cs cap (.send j (.respond l i π v)) B =
    touch B (.attempt (l.at i).attempt) >>= fun _ => sample (unif (Vec 5 Fq)) >>= fun _ => B.responded C l i π v >>= fun T =>
      let m : Vec 5 Fq := T - ∑ x ∈ (l.signers \ Cs).erase j, B.sent (.respond l i π v) x; pure (m, B.note j (.respond l i π v) m) := by
  have e : (l.signers \ Cs).erase j ⊆ B.who (.respond l i π v) := a.2.2
  simp only [first, if_pos a.1, touched, if_pos a, board, screenForm, sendBy, if_neg a.2.1, Label.listing, if_pos e, after, List.forM, naming,
    bind_assoc, pure_bind, map_eq_pure_bind]
theorem second_respond (a : Last C Cs cap B' j (.respond l i π v)) : second C Cs cap (.send j (.respond l i π v)) (B', S) =
    touch' (.attempt (l.at i).attempt) >>= fun _ => (up (rest C B'.desk (.respond l i π v)) >>= fun _ => sample (unif (Seeds p)) >>= fun _ =>
      sample (unif (Vec 5 Fq)) >>= fun _ => call (R := Fine.Val R) (.inr (.inr (.ahead (l.at i).attempt)))) >>= fun T : Vec 5 Fq =>
      let m : Vec 5 Fq := T - ∑ x ∈ (l.signers \ Cs).erase j, B'.sent (.respond l i π v) x; pure (m, B'.note j (.respond l i π v) m, S) := by
  have e : (l.signers \ Cs).erase j ⊆ B'.who (.respond l i π v) := a.2.2
  simp only [second, rowed, mid, plain, lock, if_pos a.1, touched, if_pos a, board, lockForm, fake, if_neg a.2.1, Label.listing, if_pos e, List.forM,
    bind_assoc, pure_bind, map_eq_pure_bind, up_bind, up_sample, up_pure, up_own, asked, List.foldl, reduceCtorEq, false_and, if_false]
  rfl

theorem swapRespond (touching : Touch) : SwapRespond := by
  rintro p R C Cs cap j (_ | _ | _ | _ | ⟨l, i, π, v⟩) G no B K B' S F h nb a
  iterate 4 exact no.elim
  have a' : Last C Cs cap B' j (.respond l i π v) := (last_strip ..).1 (h.board ▸ a)
  obtain ⟨st, -, one⟩ := h.tidy.respond_last a
  have desk : B'.desk = B.desk := by rw [h.board]; rfl
  have sent : B'.sent = B.sent := by rw [h.board]; rfl
  rw [first_respond a, second_respond a', desk, sent]
  refine (touching p R C Cs cap B K B' S F (.attempt (l.at i).attempt) h (stands_job st)).bind ?_
  rintro - K - F nb ⟨h, ⟨y, y', κ, d⟩, -⟩
  refine Until.draw_left _ fun _ => ?_
  have tail : Until S.log (B.responded C l i π v) K (up (rest C B.desk (.respond l i π v)) >>= fun _ => sample (unif (Seeds p)) >>= fun _ =>
      sample (unif (Vec 5 Fq)) >>= fun _ => call (R := Fine.Val R) (.inr (.inr (.ahead (l.at i).attempt)))) F fun T K₁ T' F₁ =>
      T = T' ∧ ∀ m, Rel C Cs cap (B.note j (.respond l i π v) m) K₁ (B'.note j (.respond l i π v) m) S F₁ := by
    refine Until.of_left (left_responded d) (((read_rest h nb B.desk (.respond l i π v)).ran (noDraw_rest _ _)).bind ?_)
    rintro r K₁ - F₁ nb ⟨⟨rfl, h, g, g', -⟩, ran⟩
    obtain ⟨y₁, y₁', κ₁, d₁⟩ : Touched B K₁ F₁ (.attempt (l.at i).attempt) := Touched.grow g g' ⟨y, y', κ, d⟩
    obtain rfl : y = y₁ := Option.some.inj ((g _ _ d.2.1).symm.trans d₁.2.1)
    obtain rfl : κ = κ₁ := Option.some.inj ((g _ _ d.2.2.1).symm.trans d₁.2.2.1)
    refine Until.draw_right _ fun _ => Until.draw_right _ fun _ => ?_
    by_cases o : ∃ a, Secret.two (l.at i).attempt a true ∈ S.opened
    · obtain ⟨x, o⟩ := o
      obtain ⟨l', i', π', v', e', T, k, done, ahead, pure'⟩ := h.released _ x o
      obtain ⟨rfl, rfl, rfl, rfl⟩ := one _ _ _ _ _ k done
      have e := pure' B K₁ (.refl B) (Grows.refl _)
      rw [left_responded d₁, left, lawWith_seq, show lawWith _ _ K₁ = _ from ran, PMF.pure_bind] at e
      unfold Until
      rw [show left _ K₁ = _ from e, right_drawn ahead]
      exact Coupled.pure (.inr ⟨rfl, h.last_note a⟩)
    · exact streamed_fresh G h a d₁ (fun x k => o ⟨x, k⟩) _
  refine tail.bind ?_
  rintro T K₁ _ F₁ - ⟨rfl, k⟩
  exact Until.pure ⟨rfl, rfl, k _⟩

end OutsideTables.Wire.Ties
