import Graupel.Adaptive.Keygen.Proof.Whole.KeyOrder
/-! # Many sessions under keys: the two games on one program -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Graupel.Keygen.Links.Tables (Clash)
open Keyed (Keeps keeps_all pairOf renamed halves law_left ro_right hits broken_le hits_le mean_at one_value card_Digest kept_eq)
open Net (Seat Base mean_draws)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ}
  (K : Keys m) (s : Crs (Base N))

/-! ## One move of ManyRounds -/
theorem inner_eq (x u) : SessionsKeyed.inner T J m loads F n Q s x u = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
    ((ManyRounds.ownMoves T _ F n s x u.1.1).serve (ManyRounds.below T _ loads F Q) u.1.2).serve pot u.2 := rfl
def Tidy (u : Book (N := N) m × SessionsKeyed.Stage T J m F) : Prop := Bound K u.1.fallen u.1 u.2.1.1 ∧ Ordered K u.1.fallen u.2.1.2
variable {K}
theorem stays_inner {x C} {u : SessionsKeyed.Stage T J m F} {P} (t : Ordered K C u.1.2)
    (h : Stays (Quiet K C) P (ManyRounds.ownMoves T (joint J m) F n s x u.1.1)) : Stays (fun z => Neat K (.inl z))
      (fun r => P (r.1, r.2.1.1) ∧ Ordered K C r.2.1.2) (SessionsKeyed.inner T J m loads F n Q s x u) := by
  rw [inner_eq]
  refine (stays_pot (h.serve (I := Ordered K C) (fun y v g t => ?_) t) _).map fun _ e => e
  rcases y with y | z | z
  exacts [stays_cells (keeps_halls y g t), ⟨g, fun _ => t⟩, ⟨trivial, fun _ => t⟩]
theorem inner_fall (j) (u : SessionsKeyed.Stage T J m F) : SessionsKeyed.inner T J m loads F n Q s (.fall j) u = pure
    (if Many.Falls T N u.1.2.2.1 j then (some (u.1.2.2.2.map fun y => ManyRounds.shown j y.2), ({ u.1.1 with fallen := insert j u.1.1.fallen },
      u.1.2.1, j :: u.1.2.2.1, u.1.2.2.2.map fun y => (y.1, ManyRounds.fell j y.2)), u.2) else (none, u)) := by
  obtain ⟨⟨d, a, L, l⟩, z⟩ := u
  simp only [inner_eq, ManyRounds.ownMoves, ManyRounds.moves, serve_map, serve_call, ManyRounds.below, ManyRounds.halls, ne_eq, reduceCtorEq,
    not_false_eq_true, and_true]
  split_ifs <;> rfl
theorem inner_look {z : Wire.Secret (joint J m).late} {u : SessionsKeyed.Stage T J m F} (e : Wire.Shown u.1.2.2.1.toFinset z) (a) :
    SessionsKeyed.inner T J m loads F n Q s (.within a (.look z)) u = .ask (.inl (.inr (.inr z))) fun y => .ret (some (some y), u) := by
  obtain ⟨⟨d, a, L, l⟩, z⟩ := u
  rw [← fallen_new (T := T) (J := J) (m := m) (F := F)] at e
  simp only [inner_eq, ManyRounds.ownMoves, ManyRounds.moves, serve_map, serve_call, ManyRounds.below, ManyRounds.halls, ManyRounds.Shared,
    cells_pot, Functor.map_map]
  erw [if_pos trivial, Wire.answer, if_pos e]
  rfl
theorem inner_tag {z : Rounds.Tag (joint J m)} (e : z.2.2.1 ≠ z.2.2.2.1) (u : SessionsKeyed.Stage T J m F) :
    SessionsKeyed.inner T J m loads F n Q s (.early (.look z)) u = .ask (.inr z) fun y => .ret (some (some y), u) := by
  simp only [inner_eq, ManyRounds.ownMoves, ManyRounds.moves, Rounds.moves, if_pos e]; rfl

/-! ## The program -/
variable (T J m F) in
abbrev Asks (Z : Type) (V : Z → Type) := Prog (ManyRounds.Move T (joint J m) F ⊕ Z) (Two (ManyRounds.Move.Ans T _ F) V)
section
variable {Z : Type} {V : Z → Type}
variable (loads n Q) in
def beside : (x : ManyRounds.Move T (joint J m) F ⊕ Z) → SessionsKeyed.Stage T J m F → Cells J m Z V (Two (ManyRounds.Move.Ans T _ F) V x × SessionsKeyed.Stage T J m F)
  | .inl x, u => up J m (SessionsKeyed.inner T J m loads F n Q s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)
variable (c) in
def ending (f : Rounds.Nonces N × Forgery types) (u : SessionsKeyed.Stage T J m F) : Prog (Inner J m) (Inner.Ans J m) Prop :=
  (ManyRounds.won T _ F c f u.1.2).via fun z => call (Sum.inl z)
theorem played_eq (X : Crs (Base N) → Asks T J m F Z V (Rounds.Nonces N × Forgery types)) : SessionsKeyed.played T J m loads F c n Q X = Moulin.Engine.draws Moulin.Engine.crs >>= fun s =>
    (X s).serve (beside loads n Q s) (.start T J m F) >>= fun r => up J m (ending c r.1 r.2) := rfl
variable (loads n Q) in
def layered (h : (x : SessionsKeyed.Call T J m F) → Book (N := N) m → Asks T J m F Z V (x.Ans × Book (N := N) m)) (x : SessionsKeyed.Call T J m F) (u : Book (N := N) m × SessionsKeyed.Stage T J m F) :
    Cells J m Z V (x.Ans × Book (N := N) m × SessionsKeyed.Stage T J m F) := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (beside loads n Q s) u.2
variable (loads c n Q) in
def body (h : (x : SessionsKeyed.Call T J m F) → Book (N := N) m → Asks T J m F Z V (x.Ans × Book (N := N) m)) (A : SessionsKeyed.Adversary T J m F) : Cells J m Z V Prop :=
  (A s).serve (layered loads n Q s h) (Book.start m, SessionsKeyed.Stage.start T J m F) >>= fun r => up J m (ending c r.1 r.2.2)
theorem played_body (h) (A : SessionsKeyed.Adversary T J m F) : SessionsKeyed.played T J m loads F c n Q (fun s => (Prod.fst <$> (A s).serve h (Book.start m) : Asks T J m F Z V _)) =
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => body loads c n Q s h A := by
  rw [played_eq]
  refine congrArg _ (funext fun s => ?_)
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
theorem serve_move (x u) : (call (Sum.inl x) : Asks T J m F Z V _).serve (beside loads n Q s) u = up J m (SessionsKeyed.inner T J m loads F n Q s x u) := serve_call ..
theorem serve_side (z : Z) (u) : (call (Sum.inr z) : Asks T J m F Z V _).serve (beside loads n Q s) u = (·, u) <$> call (Sum.inr z) := serve_call ..
end
variable (K)
def keyed : (x : SessionsKeyed.Call T J m F) → Book (N := N) m → Asks T J m F (Spot N) Spot.Ans (x.Ans × Book (N := N) m) :=
  SessionsKeyed.passing K (fun x => call (Sum.inl x))
  (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x))))) (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (label J m d).2)))))
  fun _ k y => call (Sum.inr (Sum.inr (k, hashed J y)))
def looks : (x : SessionsKeyed.Call T J m F) → Book (N := N) m → Asks T J m F Own (fun _ => Coins) (x.Ans × Book (N := N) m) :=
  SessionsKeyed.passing K (fun x => call (Sum.inl x))
  (fun C k x => (fun y : Option (Option Lines) => y.join.getD 0) <$>
    call (Sum.inl (ManyRounds.Move.within (J := joint J m) default (.look (pairCell K C k x)))))
  (fun C k d => if (label J m d).2.1 ∈ C ∧ K.2 (label J m d).2.1 (label J m d).1 = k then (fun y : Option (Option Coins) => y.join.getD 0) <$>
    call (Sum.inl (ManyRounds.Move.within (J := joint J m) default (.look (.inr d)))) else call (Sum.inr (k, (label J m d).2)))
  fun C k y => (fun y : Option (Option Key) => y.join.getD 0) <$> call (Sum.inl (ManyRounds.Move.early (J := joint J m) (.look (tagCell K C k y))))
theorem looking_eq (A : SessionsKeyed.Adversary T J m F) : SessionsKeyed.looking T J m F K A =
    fun s => Prod.fst <$> (A s).serve (looks K) (Book.start m) := rfl
def plain : SessionsKeyed.Call T J m F → Call T J m F
  | .pair k y => .pair k y | .own k d => .own k d | .tag k y => .tag k y | _ => .fall 0
variable {K}
/-- A call keeps the order, and it reads neat cells unless it hits a key. -/
theorem stays_looks (hN : N ≤ 128) (x : SessionsKeyed.Call T J m F) {u} (t : Tidy K u) :
    Stays (fun z => Hit K (plain x) u.1.fallen ∨ Neat K z) (fun r => Tidy K r.2) (layered loads n Q s (looks K) x u) := by
  obtain ⟨b, u⟩ := u
  obtain ⟨bound, ordered⟩ := t
  dsimp only at bound ordered
  have lift {α : Type} {P : α → Prop} {p} (h : Stays (fun z => Neat K (.inl z)) P p) :
      Stays (fun z => Hit K (plain x) b.fallen ∨ Neat K z) P (up (V := fun _ : Own => Coins) J m p) := h.via fun _ g => ⟨.inr g, fun _ => trivial⟩
  have go (y : ManyRounds.Move T (joint J m) F) (f : y.Ans → Book (N := N) m) (keep : ∀ r, (f r).fallen = b.fallen)
      (h : Stays (Quiet K b.fallen) (fun r => Bound K b.fallen (f r.1) r.2) (ManyRounds.ownMoves T (joint J m) F n s y u.1.1)) :
      Stays (fun z => Hit K (plain x) b.fallen ∨ Neat K z) (fun r => Tidy K (r.1.2, r.2))
        (((fun r => (r, f r)) <$> call (Sum.inl y) : Asks T J m F Own (fun _ => Coins) _).serve (beside loads n Q s) u) := by
    rw [serve_map, serve_move]
    exact (lift (stays_inner s ordered h)).map fun r e => ⟨(keep _).symm ▸ e.1, (keep _).symm ▸ e.2⟩
  have early (y) (e : Entire.Early y) (h : Stays (Calm K b.fallen) (fun r => Tied K b.fallen b r.2)
      (Rounds.moves n (Rounds.own T (joint J m) F s) b.fallen y u.1.1.front)) := go (.early y) (fun _ => b) (fun _ => rfl)
    ((quiet_early bound s e (fun _ => b) (fun _ => bound.gone) h).mono fun _ ⟨_, _, q⟩ => q)
  have still : Tidy K (b, u) := ⟨bound, ordered⟩
  have tied := bound.tied
  unfold layered looks
  refine Stays.map (P := fun r => Tidy K (r.1.2, r.2)) ?_ fun _ => id
  cases x with
  | move x =>
    rcases x with ⟨a, x | x | x | ⟨i, ⟨x, y, z, _⟩ | ⟨x, y, z⟩⟩ | x | x | ⟨j, x⟩⟩ | j | ⟨j, i, t⟩ |
      (x | j | ⟨j, i, ns⟩ | ⟨j, i, r, x, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩)
    · exact go (.within a (.move x)) (fun _ => b) (fun _ => rfl) ⟨fun _ => trivial, fun _ => bound⟩
    · exact go (.within a (.stream x)) (fun _ => b) (fun _ => rfl) ⟨fun _ => trivial, fun _ => bound⟩
    · exact go (.within a (.hash x)) (fun _ => b) (fun _ => rfl) ⟨fun _ => trivial, fun _ => bound⟩
    · exact go (.within a (.order i _)) (fun _ => b) (fun _ => rfl) (quiet_order bound s a i x y z)
    · exact go (.within a (.order i (.reply x y z))) (fun _ => b) (fun _ => rfl) ⟨fun _ => trivial, fun _ => bound⟩
    · exact go (.within a (.fall x)) (fun _ => b) (fun _ => rfl) ⟨fun q => absurd rfl (q x), fun _ => bound⟩
    · exact still
    · exact go (.within a (.seat j x)) (fun _ => b) (fun _ => rfl) ⟨fun _ => trivial, fun _ => bound⟩
    · exact still
    · exact go (.pass j i t) (fun _ => b) (fun _ => rfl) (quiet_pass bound s hN j i t)
    · exact go (.early (.late x)) (fun _ => b) (fun _ => rfl) bound
    · exact early (.start j) trivial (stays_start tied s j)
    · exact early (.begin j i ns) trivial (stays_begin tied s j i ns)
    · refine go (.early (.reply j i r x t _)) (fun y => if y.join.isSome ∧ b.named j i = none then { b with named := (update b.named j
        (update (b.named j) i (proper K b.fallen j.party names))) } else b) (fun _ => by split_ifs <;> rfl)
        ((quiet_early bound s (x := .reply j i r x t _) trivial (fun y => if y.isSome ∧ b.named j i = none then { b with named := (update b.named j
          (update (b.named j) i (proper K b.fallen j.party names))) } else b) (fun _ => ?_) (stays_reply tied s j i r x t (sound_proper _ _))).mono ?_)
      · split_ifs with q; exacts [bound.gone.named q.2 _, bound.gone]
      · rintro ⟨_, _⟩ ⟨y, rfl, q⟩; exact q
    · exact go (.early (.pass j i t)) (fun _ => b) (fun _ => rfl) bound
    · exact early (.hash x) trivial ⟨trivial, fun _ => tied⟩
    · exact still
    · exact early (.tape j) trivial tied
    · exact early (.opening x j) trivial (.ite (fun _ => ⟨trivial, fun _ => tied⟩) fun _ => tied)
  | fall j =>
    rw [SessionsKeyed.passing, serve_map, serve_move, inner_fall]
    split_ifs
    · exact ⟨⟨tied.mono (subset_insert ..) rfl rfl, bound.nonced, fun p a y e => ⟨(bound.gone p a y e).1.mono (subset_insert ..),
        (bound.gone p a y e).2⟩, congrArg (insert j) bound.fallen⟩, ordered_fall ordered⟩
    · exact still
  | pair k y =>
    rw [SessionsKeyed.passing, serve_map, serve_ite]
    split_ifs with ne
    · exact still
    erw [serve_map, serve_move, inner_look s (ordered.1 ▸ shown_pair ne)]
    refine ⟨or_iff_not_imp_left.2 fun no => ?_, fun _ => still⟩
    rcases name_cases (K := K) b.fallen (pairOf y) k with ⟨-, l⟩ | ⟨e, q⟩
    · exact .inl ⟨l, if_pos l⟩
    · exact .inr ⟨k, e, by rw [e]; rfl, fun a d => no ⟨fun l => q ⟨l, a, d⟩, a, d⟩⟩
  | own k d =>
    rw [SessionsKeyed.passing, serve_map, serve_ite]
    split_ifs with e
    · rw [serve_map, serve_move, inner_look s (ordered.1 ▸ shown_own e.1)]; exact ⟨.inr trivial, fun _ => still⟩
    · rw [serve_side]
      refine ⟨or_iff_not_imp_left.2 fun no d' => ?_, fun _ => still⟩
      rw [kind_label] at d'
      exact no ⟨fun l => e ⟨l, d'⟩, d'⟩
  | tag k y =>
    rw [SessionsKeyed.passing, serve_map, serve_ite]
    split_ifs with ne
    · exact still
    rw [serve_map, serve_move, inner_tag s ne]
    refine ⟨or_iff_not_imp_left.2 fun no => ⟨rfl, ?_⟩, fun _ => still⟩
    rcases name_cases (K := K) b.fallen (between y) k with ⟨-, l⟩ | ⟨e, q⟩
    exacts [.inl l, .inr ⟨k, e, fun a d => no ⟨fun l => q ⟨l, a, d⟩, a, d⟩⟩]
theorem tidy_start : Tidy K (Book.start m, SessionsKeyed.Stage.start T J m F) :=
  ⟨⟨⟨fun _ _ _ => .inl rfl, nofun, fun _ _ => .inl rfl, nofun, nofun⟩, ⟨nofun, nofun⟩, nofun, rfl⟩, rfl, nofun⟩
end Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
