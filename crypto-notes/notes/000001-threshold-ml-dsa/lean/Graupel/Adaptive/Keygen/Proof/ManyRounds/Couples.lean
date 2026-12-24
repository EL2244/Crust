import Graupel.Adaptive.Keygen.Proof.ManyRounds.All
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # Many key generations on real messages: on ideal tosses, the game for h is the static game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Moulin.Engine (Crs draws)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far string rivals mean_draws party_inj)
open Rounds (Joint Fronts cells tossed law_cells)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N} {s : Crs (Far N h)}

variable (loads c n Q s) in
/-- The records agree, h has not fallen, and the fronts and the hosts below are related. The runs that passed have gone on. -/
def Matched (u : Desk J) (u' : Desk J) (x : Left T J F h) (x' : Right T J loads F c Q h) : Prop :=
  u'.went = u.went ∧ u'.gone = u.gone ∧ u'.fallen = u.fallen ∧ h.party ∉ u.fallen ∧
    Held loads c n Q (fun ps => ∀ i ∈ ps, u.gone h i) s u.front u'.front x x'
/-- A fall of h is refused on both sides. -/
theorem fall_own {W b z} : Both loads c n Q (Link loads c n Q s W b z) (fun a a' x x' => (a = none ∧ a' = none) ∧ Link loads c n Q s W b z x x')
    (call (Sum.inl (Among.fall h.party))) (onward T J loads F c Q h (.fall h.party)) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have e : halls T J loads F Q h.party (.fall h.party) v = pure (none, v) := congrArg pure (if_neg fun q => q.2 rfl)
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((lawWith_call ..).trans ((congrArg (PMF.map _) (law_cells ..)).trans (PMF.map_comp ..)))
    ((lawWith_map ..).trans ((congrArg (PMF.map _) ((law_static ..).trans
      ((congrArg (PMF.map _) (remote_base ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))) ?_
  rw [e]
  exact Keygen.Whole.Mirror.map_same _ fun r m => by rw [mem_lawWith_pure.1 m]; exact ⟨⟨rfl, rfl⟩, _, _, _, rfl, rfl⟩
theorem matched_both (hN : N ≤ 128) (x : Move T J F) (u u' : Desk J) : Both loads c n Q (Matched loads c n Q s u u')
    (fun r r' x x' => r.1 = r'.1 ∧ Matched loads c n Q s r.2 r'.2 x x') (ownMoves T J F n (string s) x u) (farMoves T J loads F c n Q h (string s) x u') := by
  obtain ⟨f, went, gone, C⟩ := u
  obtain ⟨f', _, _, _⟩ := u'
  rintro y y' ⟨e₁, e₂, e₃, safe, τ, W, ps, b, z, e, new, link⟩
  dsimp only at e₁ e₂ e₃ safe e new
  subst e₁ e₂ e₃
  rename_i went gone C
  suffices all : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (fun r r' x x' => r.1 = r'.1 ∧ Matched loads c n Q s r.2 r'.2 x x')
    (ownMoves T J F n (string s) x ⟨f, went, gone, C⟩) (farMoves T J loads F c n Q h (string s) x ⟨f', went, gone, C⟩) from all y y' link
  clear link y y'
  have stay {α : Type} (a : α) : Both (T := T) (F := F) loads c n Q (Link loads c n Q s { W with passed := ps } b z)
      (fun r r' x x' => r.1 = r'.1 ∧ Matched loads c n Q s r.2 r'.2 x x') (pure (a, ⟨f, went, gone, C⟩)) (pure (a, ⟨f', went, gone, C⟩)) :=
    .pure fun _ _ k => ⟨rfl, rfl, rfl, rfl, safe, _, _, _, _, _, e, new, k⟩
  have later (a y) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z)
      (fun r r' x x' => r.1 = r'.1 ∧ Matched loads c n Q s r.2 r'.2 x x') ((·, (⟨f, went, gone, C⟩ : Desk J)) <$> call (Sum.inl (Among.within a y)))
      ((·, (⟨f', went, gone, C⟩ : Desk J)) <$> onward T J loads F c Q h (.within a y)) :=
    .map ((keeps_later (.within a y) nofun).mono (fun _ _ => id) fun _ _ _ _ k => ⟨k.1, rfl, rfl, rfl, safe, _, _, _, _, _, e, new, k.2⟩)
  have early (x : Rounds.Move T J F) (l : ∀ y, x ≠ .late y) (p : ∀ j i t, x ≠ .pass j i t) :
      Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (fun r r' x x' => r.1 = r'.1 ∧ Matched loads c n Q s r.2 r'.2 x x')
      ((fun r => (some r.1, (⟨r.2, went, gone, C⟩ : Desk J))) <$> Rounds.moves n (own T J F (string s)) C x f)
      ((fun r => (some r.1, (⟨r.2, went, gone, C⟩ : Desk J))) <$> Rounds.moves n (far T J loads F c Q h (string s)) C x f') :=
    .map ((moves_both (K := fun ps => ∀ i ∈ ps, gone h i) hN e new Net.transports safe x l p).mono (fun _ _ => id)
      fun _ _ _ _ k => ⟨congrArg some k.1, rfl, rfl, rfl, safe, k.2⟩)
  rcases x with ⟨a, x⟩ | i | ⟨j, i, t⟩ | x
  · rcases x with x | x | x | ⟨i, ⟨_, _, _, keys⟩ | ⟨p, y, t⟩⟩ | x | x | _
    rotate_left 3
    · simp only [ownMoves, farMoves, moves]
      generalize went i a = o
      rcases o with _ | o
      exacts [stay _, later a (.order i (.begin a o.2 o.1.names keys))]
    exacts [later a (.order i (.reply p y t)), later a (.fall x), later a (.look x), later a (.seat ..), later a (.move x), later a (.stream x),
      later a (.hash x)]
  · by_cases q : i = h.party
    · subst q
      refine .map (fall_own.mono (fun _ _ => id) ?_)
      rintro _ _ _ _ ⟨⟨rfl, rfl⟩, k⟩
      exact ⟨rfl, rfl, rfl, rfl, safe, _, _, _, _, _, e, new, k⟩
    refine .map ((keeps_later (.fall i) nofun).mono (fun _ _ => id) ?_)
    rintro (_ | r) _ _ _ ⟨rfl, k⟩
    · exact ⟨rfl, rfl, rfl, rfl, safe, _, _, _, _, _, e, new, k⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun m => (mem_insert.1 m).elim (q ·.symm) safe, _, _, _, _, _, e, new, k⟩
  · simp only [ownMoves, farMoves, moves, e.lines]
    by_cases q : j = h
    swap
    · rw [(e.net.others j q).1]
      generalize Option.bind _ _ = o
      rcases o with _ | ⟨a, k, ns⟩
      · exact stay _
      simp only [Option.elim_some]
      split_ifs
      · exact stay _
      refine (keeps_tested _ _ _ _ _ _ _).bind fun _ _ => .cases ?_
      rintro rfl
      split_ifs
      swap
      · exact stay _
      have ne : j.party ≠ h.party := fun f => q (party_inj hN f)
      exact .map ((keeps_later (.seat ..) fun _ y f => ne (Among.seat.inj f).2.1).mono (fun _ _ => id) fun _ _ _ _ k =>
        ⟨rfl, rfl, rfl, rfl, safe, _, _, _, _, _, e, fun i m => .inl (new i m), k.2⟩)
    subst q
    rcases run : (f.world.runs j)[i]? with _ | a
    · rw [List.getElem?_eq_none_iff.2 (e.net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
      exact stay _
    obtain ⟨a', p, run', -, twin⟩ := e.net.each i a run
    obtain ⟨same, tag⟩ := e.kept i a a' run run'
    simp only [run', Option.bind_some]
    rcases kept : a.kept with _ | k <;> rcases kept' : a'.kept with _ | k' <;> rw [kept, kept'] at same <;> cases same
    · exact stay _
    rcases (f.lines j i).nonces with _ | ns
    · exact stay _
    simp only [Option.bind_some, Option.map_some, Option.elim_some, twin.dg]
    by_cases l : j.party ∈ C ∨ gone j i
    · simp only [if_pos l]; exact stay _
    simp only [if_neg l]
    refine (keeps_tested _ _ _ _ _ _ _).bind fun ok _ => .cases ?_
    rintro rfl
    by_cases g : ¬ ok
    · simp only [if_pos g]; exact stay _
    simp only [if_neg g]
    exact .map ((pass_own (k' := k') hN e run kept (tag (by rw [kept]; rfl)) (fun m => l (.inr (new i m))) ns).mono (fun _ _ => id)
      fun _ _ _ _ k => ⟨rfl, rfl, rfl, rfl, safe, _, _, _, _, _, e,
        fun i' m => (List.mem_cons.1 m).elim (fun q => .inr ⟨rfl, q⟩) fun m => .inl (new i' m), k⟩)
  · cases x
    case late | pass => exact stay _
    all_goals exact early _ nofun nofun
variable (A : Adversary T J F)
theorem near_mean : win (Keygen.Links.both (Rounds.ground J) (tossed J h false)) (near T J loads F c n Q h A) (fun _ => none, .init _) =
    mean (stringP (Base N)) fun s => mean (lawWith (under (lower T J loads F c Q h) (ownMoves T J F n s)) (A s)
      (.start J, (default, [], []), fun _ => none, .init _)) fun r => win (Keygen.Links.both (Rounds.ground J) (tossed J h false))
        (cells J ((after T J loads F c Q h).last r.1 r.2.2.1)) r.2.2.2 := by
  refine (mean_draws ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => ?_)
  simp only [mean_lawWith_seq, mean_lawWith_serve]
  rfl
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_mean : .ofReal (((afterwards T J loads F c Q h).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n Q h A)) =
    mean (stringP (Far N h)) fun s => mean (lawWith (under (upper T J loads F c n Q h) (farMoves T J loads F c n Q h (string s))) (A (string s))
      (.start J, .init _, fun _ => none, state loads c n Q s ⟨[], [], [], []⟩ false (default, [], []) fun _ => none)) fun r =>
        win (ro (Wire.Cell.law J.late)) ((after T J loads F c Q h).last r.1 r.2.2.2.2.1.2.2.1) r.2.2.2.2.2 := by
  have e : ((afterwards T J loads F c Q h).real (rules N N (rivals N h) 0 n)).play (cell T J loads F c n Q h A) =
      (draws Moulin.Engine.crs >>= fun s => (cell T J loads F c n Q h A ((), s)).serve
        (stat T J loads F c n Q h) (state loads c n Q s ⟨[], [], [], []⟩ false (default, [], []) fun _ => none).1 >>= fun r =>
          (decide ·) <$> (after T J loads F c Q h).last r.1 r.2.2.2.1 : Wire.Code J.late Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    exact congrArg ((cell T J loads F c n Q h A ((), s)).serve (stat T J loads F c n Q h)
      (state loads c n Q s ⟨[], [], [], []⟩ false (default, [], []) fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((after T J loads F c Q h).last r.1 r.2.2.2.1 : Wire.Code J.late Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (mean_draws (ro (Wire.Cell.law J.late)) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_))
  simp only [cell, aside, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_)))
  simp
theorem couples : Couples := fun T N J loads E F c n Q A h _ hN => by
  rw [near_mean, chance_mean, ← Net.string_law (rivals N h) ∅, mean_map]
  refine mean_mono _ fun s _ => ?_
  have run := Keygen.Whole.Mirror.run (Lost := fun _ => False) (Rel := fun u u' => Matched loads c n Q s u.1 u'.1 u.2 u'.2) (fun _ _ => False.elim)
    (h := under (lower T J loads F c Q h) (ownMoves T J F n (string s))) (h' := under (upper T J loads F c n Q h) (farMoves T J loads F c n Q h (string s)))
    (fun x u u' e => Coupled.map ((matched_both hN x u.1 u'.1 u.2 u'.2 e).mono (fun _ _ k => .inr k) le_rfl le_rfl))
    (A (string s)) (s := (.start J, (default, [], []), fun _ => none, .init _))
    (t := (.start J, .init _, fun _ => none, state loads c n Q s ⟨[], [], [], []⟩ false (default, [], []) fun _ => none))
    ⟨rfl, rfl, rfl, notMem_empty _, fun _ => none, ⟨[], [], [], []⟩, [], false, .init _, ⟨rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun,
      nofun, nofun, nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩, nofun,
      ⟨nofun, fun _ q => absurd rfl q, nofun, nofun, nofun, nofun⟩, rfl⟩, nofun, _, _, _, by rw [merge_none], rfl⟩
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, u, y⟩ ⟨_, u', y'⟩ (⟨⟨⟩⟩ | ⟨rfl, -, -, -, -, τ, W, ps, b, z, -, -, v, t, g, rfl, rfl⟩)
  exact ((congrArg (mean · _) (law_cells ..)).trans (mean_map ..)).le
end Graupel.Adaptive.Keygen.ManyRounds
