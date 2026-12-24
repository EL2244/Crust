import Graupel.Adaptive.Keygen.Proof.ManyRounds.GuessTied
/-! # Many key generations on real messages: each move keeps the two games tied -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Guessing
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links.Many (Only nameOf coupled_map coupled_bind)
open Graupel.Keygen.Whole (Names Held handed honest)
open Graupel.Keygen.Program (every)
open Net (Seat rivals)
open Rounds (Joint Nonces)
open _root_.Graupel.Adaptive.Keygen.One (fallen_corrupt mem_fallen)
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {Q g : ℕ} {h : Seat N}

variable (T J F) in
abbrev Left := Halls (N := N) (Stage T J F) × Big J.late
variable (T J F) in
abbrev Right := (Halls (N := N) (Option (Stage T J F)) × Kept J) × Low T J F
variable (Q g h) in
def Rel (a : Left T J F) (b : Right T J F) : Prop :=
  a.1.1 = b.1.1.1 ∧ a.1.2.1 = b.1.1.2.1 ∧ Tied Q g h a.1.2.1 a.1.2.2 b.1.1.2.2 b.2.1.1 b.2.1.2 a.2 b.1.2 b.2.2
variable (loads c Q g h) in
/-- One move in both games. -/
def Step (x : Among T J F ⊕ Names) (a : Left T J F) (b : Right T J F) : Prop :=
  Coupled (fun r r' => r.1.1 = r'.1.1 ∧ True ∧ Rel Q g h (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
    (lawWith oracles (every (after T J loads F c Q h) N (rivals N h) x a.1) a.2) (lawWith (game loads c h) (guessing T J loads F Q h g x b.1) b.2)
theorem coupled_of {α β : Type} {I : α → β → Prop} {p q : PMF α} {p' q' : PMF β} (e : p = q) (e' : p' = q') (c : Coupled I 1 0 q q') :
    Coupled I 1 0 p p' := e ▸ e' ▸ c
theorem only_mono {X α : Type} {R : X → Type} {ok ok' : X → Prop} {P : α → Prop} {p : Prog X R α} (a : Only ok P p) (i : ∀ x, ok x → ok' x) :
    Only ok' P p := by
  induction p with
  | ret _ => exact a
  | draw _ _ ih => exact fun x => ih x (a x)
  | ask _ _ ih => exact ⟨i _ a.1, fun r => ih r (a.2 r)⟩
theorem fallen_fresh (L : List Party) : fallen T N F (fresh T J F L).2.2.2.1 = L.toFinset := by
  ext j; simp [mem_fallen, fresh, Log.Corrupt]
theorem kind {n : Nonces N} {x : Wire.Call J.late T N F} (u : ¬ Shared x) (f : Fits n x) :
    (∃ y, x = .move y) ∨ ∃ i o, x = .order i o ∧ ∀ m a b c, o = .begin m a b c → m = n := by
  rcases x with y | _ | _ | ⟨i, o⟩ | _ | _ | _
  exacts [.inl ⟨y, rfl⟩, (u trivial).elim, (u trivial).elim, .inr ⟨i, o, rfl, by rintro _ _ _ _ rfl; exact f⟩, f.elim, (u trivial).elim, f.elim]
variable {a : Nonces N} {L : List Party} {l : List (Nonces N × Stage T J F)} {l' : List (Nonces N × Option (Stage T J F))} {b : Bool}
  {y : Stage T J F} {t t' : Big J.late} {s : Kept J} (e : Tied Q g h L l l' b y t s t')
include e
theorem step_name (n) : Step loads c Q g h (.inl (.name n)) ((a, L, l), t) (((a, L, l'), s), (b, y), t') := Coupled.pure ⟨rfl, trivial, rfl, rfl, e⟩
theorem step_within (n x) : Step loads c Q g h (.inl (.within n x)) ((a, L, l), t) (((a, L, l'), s), (b, y), t') := by
  simp only [Step, every, halls, guessing]
  by_cases u : Shared x
  · simp only [if_pos u, lawWith_map]
    have only : Only (Apart L (l'.map (·.1))[g]? (l'.map (·.1))) (fun _ => True) (Wire.answer J.late T N loads F (.inl x) (fresh T J F L)) := by
      rcases x with (_ | _ | _ | _) | _ | _ | _ | _ | z | _ <;> try exact u.elim
      · exact Only.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
      · exact ⟨trivial, fun _ => trivial⟩
      · exact ⟨trivial, fun _ => trivial⟩
      · exact Only.ite (fun q => ⟨.inl (fallen_fresh L ▸ q), fun _ => trivial⟩) fun _ => trivial
    exact coupled_map (apart_run e.fell only e.tabs) fun r r' ⟨p, _, q, k⟩ =>
      ⟨congrArg (fun r => some r.1) p, trivial, rfl, rfl, by dsimp only; rw [q]; exact { e with tabs := k }⟩
  simp only [if_neg u, e.look]
  by_cases f : Fits n x <;> rcases q : l'.lookup n with _ | _ | v <;> simp only [f, Option.map_some, Option.map_none, Option.filter_some,
    Option.filter_none, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, Option.elim_none, Option.elim_some, Option.getD_none,
    Option.getD_some, lawWith_map]
  rotate_left 3; iterate 4 exact Coupled.pure ⟨rfl, trivial, rfl, rfl, e⟩
  · have o := e.target.1 q
    have nf (i) : x ≠ .fall i := by rintro rfl; exact f
    have same : (Wire.cellHost J.late T N h.party loads F c).answer x y = Wire.answer J.late T N loads F (.inl x) y := by
      rcases kind u f with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ <;> rfl
    have run := (only_leaves (named_answer (loads := loads) x y (kind u f) (e.seated o)) (Rounds.answer_still nf y)).run (Tabs.target o) e.tabs
    rw [Rounds.answer_named x y.1 false y.2, lawWith_map, PMF.map_comp, lawWith_call, game_pass, same]
    refine coupled_of rfl (PMF.map_comp ..) (coupled_map run ?_)
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, ⟨⟨p₁, p₂⟩, p₃, p₄⟩, k⟩
    exact ⟨rfl, trivial, rfl, rfl, e.own (f := fun _ => (false, r.2.2)) o rfl p₁ (e.flag.trans ⟨p₄ _, p₂ _⟩) (p₃.trans e.fell) k⟩
  · have o : (l'.map (·.1))[g]? ≠ some n := fun k => by cases q.symm.trans (e.target.2 k)
    have mem : n ∈ l'.map (·.1) := List.mem_map_of_mem (lookup_mem q)
    have run := only_mono (ok' := Apart L (l'.map (·.1))[g]? (l'.map (·.1))) (named_answer (loads := loads) x v (kind u f)
      (e.seats (n, v) (lookup_mem (e.look.trans (congrArg (Option.map _) q))))) fun z k => by
        rcases z with _ | _ | z
        exacts [trivial, trivial, .inr ((show nameOf z = n from k).symm ▸ ⟨mem, o⟩)]
    refine coupled_map (apart_run e.fell run e.tabs) ?_
    rintro ⟨r, _⟩ ⟨⟨_, _⟩, _, _⟩ ⟨rfl, p, rfl, k⟩
    exact ⟨rfl, trivial, rfl, rfl, e.other (f := fun _ => r.2) (f' := fun _ => some r.2) o (fun _ => rfl) (fun _ _ => p.1) k⟩
theorem step_fall (i) : Step loads c Q g h (.inl (.fall i)) ((a, L, l), t) (((a, L, l'), s), (b, y), t') := by
  simp only [Step, every, halls, guessing, ne_eq, Option.some.injEq]
  split_ifs with q
  swap; · exact Coupled.pure ⟨rfl, trivial, rfl, rfl, e⟩
  obtain ⟨b', p, w, k, r⟩ := y
  have fell : fallen T N F k = L.toFinset := e.fell
  have ans : (Wire.cellHost J.late T N h.party loads F c).answer (.fall i) (b', p, w, k, r) =
      pure (some (p i, k.state i), b', p, w, { k with log := k.log.add (.corrupt i) }, r) :=
    (if_neg q.2).trans ((Rounds.answer_fall ..).trans (congrArg pure (if_pos ⟨q.1.1, by
      rw [fell]; exact (Nat.succ_le_succ (List.toFinset_card_le L)).trans_lt q.1.2.2, by rw [fell]; simpa using q.1.2.1⟩)))
  rw [lawWith_map, lawWith_call, game_pure _ _ _ _ ans, PMF.pure_map]
  have names : (l'.map fun u => (u.1, u.2.map (ManyRounds.fell i))).map (·.1) = l'.map (·.1) := List.map_map ..
  refine Coupled.pure ⟨congrArg some ?_, trivial, rfl, rfl, ?_, ?_, fun o => ?_, e.flag, ?_, fun m => ?_, ?_, by simpa using e.size, ?_⟩ <;> try dsimp only
  · rw [e.list]; exact (List.map_map ..).trans (List.map_congr_left fun ⟨_, z⟩ _ => by cases z <;> rfl)
  · rw [e.list, List.map_map, List.map_map]; exact List.map_congr_left fun ⟨_, z⟩ _ => by cases z <;> rfl
  · rw [names]; simp only [List.forall_mem_map, Option.map_eq_none_iff]; exact e.which
  · cases e.early (names ▸ o); rfl
  · rw [fallen_corrupt, fell, List.toFinset_cons]
  · exact (List.mem_cons.1 m).elim (fun u => q.2 u.symm) e.safe
  · simp only [List.forall_mem_map]; exact e.seats
  · rw [names, List.toFinset_cons]; exact e.tabs.more (subset_insert ..)
theorem step_seat (n j x) : Step loads c Q g h (.inl (.seat n j x)) ((a, L, l), t) (((a, L, l'), s), (b, y), t') := by
  simp only [Step, every, halls, guessing, Option.some.injEq, placed_eq, lookup_changed, Option.map_eq_some_iff, Option.map_eq_none_iff,
    exists_eq_right]
  have e := e.grow (n := n)
  generalize grown Q l n _ = l at e
  generalize grown Q l' n _ = l' at e
  by_cases o : (l'.map (·.1))[g]? = some n
  · obtain ⟨b', p, w, k, r⟩ := y
    have fell : fallen T N F k = L.toFinset := e.fell
    rw [if_pos (e.target.2 o), e.unchanged o, lawWith_map, lawWith_call, game_pure _ _ _ (.seat j x) rfl, PMF.pure_map]
    have same : (if j = h.party then id else seated L j x) (false, p, w, k, r) =
        ((false, Wire.seated N h.party false (fallen T N F k) p j x, w, k, r) : Stage T J F) := by
      unfold seated Wire.seated
      by_cases q : j = h.party
      · rw [if_pos q, if_neg fun u => u.2.2.1 q]; rfl
      · rw [if_neg q, fell]
        by_cases u : j ∈ honest N L.toFinset ∧ (p j).round = 21
        · rw [if_pos u, if_pos ⟨nofun, u.1, q, u.2⟩]
        · rw [if_neg u, if_neg fun v => u ⟨v.2.1, v.2.2.2⟩]
    refine Coupled.pure ⟨by trivial, trivial, rfl, rfl, e.own o same ?_ (e.flag.trans ?_) fell e.tabs⟩
    · show Seated (Λ := J.late) n ((false, Wire.seated N h.party false (fallen T N F k) p j x, w, k, r) : Stage T J F)
      rw [← same]; split_ifs; exacts [e.seated o, seated_seated (v := (false, p, w, k, r)) (e.seated o) _ _]
    · dsimp only; rw [Wire.Laying.seated_self]
  · rw [if_neg (mt e.target.1 o)]
    refine Coupled.pure ⟨by trivial, trivial, rfl, rfl, e.other o (fun _ => rfl) (fun v m => ?_) e.tabs⟩
    split_ifs; exacts [e.seats _ m, seated_seated (e.seats _ m) _ _]
theorem step_names (hN : N ≤ 128) (σ) : Step loads c Q g h (.inr σ) ((a, L, l), t) (((a, L, l'), s), (b, y), t') := by
  simp only [Step, every, guessing, placed_eq, lookup_changed, Option.map_eq_some_iff, Option.map_eq_none_iff, exists_eq_right,
    lawWith_sample_seq, pure_bind, lawWith_pure]
  have e := e.grow (n := a)
  generalize grown Q l a _ = l at e
  generalize grown Q l' a _ = l' at e
  by_cases o : (l'.map (·.1))[g]? = some a
  swap
  · simp only [if_neg (mt e.target.1 o)]
    refine coupled_bind (Coupled.refl _) ?_
    rintro d _ rfl
    exact Coupled.pure ⟨by trivial, trivial, rfl, rfl, e.other o (fun _ => rfl) (fun v m => seated_seated (e.seats _ m) _ _) e.tabs⟩
  simp only [if_pos (e.target.2 o), e.unchanged o, PMF.bind_const, lawWith_map, lawWith_call]
  have live : h.party ∈ honest N L.toFinset := Plays.mem_honest.2 ⟨(Net.party_val hN h).trans_lt h.2, by simpa using e.safe⟩
  cases b
  · have wait := e.flag.1 rfl
    rw [game_names, PMF.map_comp]
    refine coupled_bind (Coupled.refl _) ?_
    rintro d _ rfl
    have same : seated L h.party (handed N (rivals N h) σ d.whole h.party) (false, y.2) = ((false, update y.2.1 h.party { y.2.1 h.party with
      held := handed N (rivals N h) σ d.whole h.party, round := 22 }, y.2.2) : Stage T J F) := if_pos ⟨live, wait⟩
    refine Coupled.pure ⟨by trivial, trivial, rfl, rfl, e.own o same ?_ (by simp) e.fell e.tabs⟩
    have := seated_seated (L := L) (v := (false, y.2)) (e.seated o) h.party (handed N (rivals N h) σ d.whole h.party)
    rw [same] at this; exact this
  · have gone : ¬ (y.2.1 h.party).round = 21 := fun u => nomatch e.flag.2 u
    rw [game_named, PMF.pure_map]
    rw [← PMF.bind_const Keygen.Whole.Drawn.law (PMF.pure _)]
    refine coupled_bind (Coupled.refl _) fun d _ _ => Coupled.pure ⟨by trivial, trivial, rfl, rfl, e.own o (if_neg fun u => gone u.2) (e.seated o) e.flag e.fell e.tabs⟩
end Graupel.Adaptive.Keygen.ManyRounds.Guessing
