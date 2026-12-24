import Refine.OgiveGame.Proof.Three.Pool
import Refine.OgiveGame.Proof.Game.Sim
import Refine.OgiveGame.Proof.Game.Tame
import Ogive.Proof.Adaptive.NoDraw
import Common.Tools.Ring
/-! # Each move of the game of three signers, at the host and behind the front -/
noncomputable section
namespace Refine.Ogive.Play.Three
open Classical Finset Function Common Common.Hop
open _root_.Ogive (Hash)
open _root_.Ogive.Three (State answer vector)
open _root_.Ogive.Three.Adaptive (nd_answer)
variable {Y : Setup}

/-! ## The front is tame -/
abbrev Asked' (m : Model Y) : Prop := Ogive.Three.Adaptive.Asks m
theorem tame_wire (i : Y.Party) : (wire i).Tame Asked' :=
  ⟨fun _ _ _ => .map _ (.send trivial), fun _ _ _ _ _ _ => .send trivial, fun _ _ _ _ => .send trivial,
    fun _ _ _ => Tame.bind (c := 0) (c' := 0) (m := 1) (m' := 1) (.send trivial) fun _ => .map _ (.send trivial)⟩
theorem tame_after (a t) (i : Y.Party) (N r) : Tame Asked' (after a t i N r) (2 ^ 13) 2 := by
  cases r <;> first | trivial | skip
  · refine .onPass fun N ⟨l, q, r⟩ _ => Tame.mono (c := 0 + (17 * 255 + 0)) (m := 1 + (0 + 0)) (Tame.onReply (.send trivial) fun _ =>
      Tame.bind (.found _ _ _ _ (num_lt _ _ 1)) ?_) (by omega) (by omega)
    exact fun _ => trivial
  · refine .onPass fun N ⟨l, q, n, told⟩ _ => Tame.mono (c := 0 + 0) (m := 1 + 0) (Tame.onReply (.send trivial) ?_) (by omega) (by omega)
    exact fun _ => trivial
  · refine .onPass fun N ⟨l, v⟩ _ => Tame.mono (c := 0 + 0) (m := 1 + 0) (Tame.onReply (.send trivial) ?_) (by omega) (by omega)
    exact fun _ => trivial
theorem tame_send (a : Rho × Mat) (t) (i : Y.Party) (N r) : Tame Asked' (shared (wire i) (.of a t) N (after a t i N) r) (2 ^ 13) 2 :=
  tame_shared (tame_wire i) _ _ (tame_after a t i N) r
theorem tame_front (a) (m : Move Y) (n) : Tame (fun _ => True) (front a (.inr m) n) (2 ^ 13) 2 := by
  have one (x : Model Y) : Tame (fun _ => True) (move x) (2 ^ 13) 2 := (Tame.send trivial).mono (by omega) (by omega)
  cases m <;> unfold front
  · exact (one _).map _
  · exact (one _).map _
  · exact (one _).map _
  · dsimp only
    cases keeping _ _ _ _ with
    | none => trivial
    | some P =>
      dsimp only [Option.elim_some]
      split
      exacts [(one _).map _, trivial]
  · dsimp only
    split
    exacts [trivial, (tame_send ..).any.map _]

/-! ## The moves -/
variable {K : Calls Y} {g : Y.Tables} {a : Rho × Mat} {x : Option Pair} {fit : Y.Fit} {drawn : Drawn g}
variable {s : Hosted Y} {n : Notes Y} {σ : State Y.Γ} (h : Rel K g a fit drawn s n σ)
local notation "Both" y => Coupled g (host K g a x) (front a) (handler a x) (Rel K g a fit drawn) y s n σ
theorem served_move {α : Type} (m : Model Y) (k : m.Reply → α) :
    fixed g ((k <$> move m).serve (handler a x) σ) = (fixed g (answer a x m σ)).map fun r => (k r.1, r.2) := by
  rw [served_map, fixed_map]; exact congrArg _ (congrArg _ (served_call ..))
include h
theorem both_oracle (z) : Both (.inl z) := by
  refine .pure (r := eval g z.answer) rfl ?_ h
  unfold front
  rw [served_map, served_call, fixed_map, handler, fixed_map, fixed_eval g (Ogive.noDraw_answer z), PMF.pure_map, PMF.pure_map]
theorem both_send (same : ∀ r, Same r) (i r) : Both (.inr (.send i r)) := by
  by_cases c : i = Y.u
  · exact .pure (by rw [host, if_pos c]) (by unfold front; dsimp only; rw [if_pos c]; rfl) h
  obtain ⟨e, k⟩ := same r Y K g a x fit drawn s n σ i h c
  have d := (tame_send a n.t i (n.keepers i) r).noDraw (h := handler a x) (fun z _ => noDraw_map _ (Ogive.noDraw_answer z))
    (fun m s k => nd_answer a x k s) σ
  refine .pure (by rw [host, if_neg c]) ?_ k
  unfold front; dsimp only
  rw [if_neg c, served_map, fixed_map, fixed_eval g d, PMF.pure_map, e]
theorem both_pool (S J J') : Both (.inr (.pool S J J')) := by
  have h₀ := h
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, early, sized, key, notes, tidy, holds, log⟩ := h
  by_cases c : σ.key.isSome ∧ Ogive.Three.Sized S J J'
  · refine .draw (unif Hash) some (fun pid => { s with σ := { s.σ with making := update s.σ.making pid (s.σ.making pid <|> some ⟨S, J, J', none⟩) } })
      (fun pid => { n with making := update n.making pid (n.making pid <|> some ⟨S, J, J', none⟩) })
      (fun pid => { σ with making := update σ.making pid (σ.making pid <|> some ⟨S, J, J', none⟩) }) ?_ ?_ fun pid _ =>
        ⟨⟨i1, i2, i3, by rw [i4], by rw [i5], i6⟩, ⟨early.1, fun e => by simp [show σ.key = none from e] at c⟩, fun p P m => ?_, key, notes, tidy,
          holds, log⟩
    · rw [host, answer, if_pos (i3 ▸ c), fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
    · refine (served_move _ _).trans ?_; rw [answer, if_pos c, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
    · by_cases e : p = pid
      · subst e
        simp only [update_self, Option.mem_def] at m
        cases z : σ.making p with
        | none => rw [z] at m; cases m; exact c.2
        | some Q => rw [z] at m; cases m; exact sized p _ z
      · exact sized p P (by simpa only [update_of_ne e] using m)
  · exact .pure (r := none) (s' := s) (by rw [host, answer, if_neg (i3 ▸ c)]; exact PMF.pure_map _ _)
      (by refine (served_move _ _).trans ?_; rw [answer, if_neg c]; exact PMF.pure_map _ _) h₀
theorem both_toss (pid x') : Both (.inr (.toss pid x')) := by
  have h₀ := h
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, early, sized, key, notes, tidy, holds, log⟩ := h
  cases c : (σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Y.Γ.Qa with
  | none =>
    exact .pure (r := none) (s' := s) (by rw [host, answer, i4, i6, c]; exact PMF.pure_map _ _)
      (by refine (served_move _ _).trans ?_; rw [answer, c]; exact PMF.pure_map _ _) h₀
  | some P =>
    have z := (Option.filter_eq_some_iff.1 c).1
    refine .draw (unif Hash) some
      (fun t => { s with σ := { s.σ with making := update σ.making pid (some { P with tossed := some (t, x') }), attempts := σ.attempts + P.J } })
      (fun t => { n with making := update n.making pid ((n.making pid).map ({ · with tossed := some (t, x') })) })
      (fun t => { σ with making := update σ.making pid (some { P with tossed := some (t, x') }), attempts := σ.attempts + P.J }) ?_ ?_ fun t _ =>
        ⟨⟨i1, i2, i3, rfl, by rw [i5, z]; rfl, rfl⟩, ⟨early.1, fun e => by simp [(early.2 e).1 pid] at z⟩, fun p Q m => ?_, key, notes, tidy,
          holds, log⟩
    · rw [host, answer, i4, i6, c, Option.elim_some, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
    · refine (served_move _ _).trans ?_; rw [answer, c, Option.elim_some, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
    · by_cases e : p = pid
      · subst e
        simp only [update_self, Option.mem_def, Option.some.injEq] at m
        exact m ▸ sized p P z
      · exact sized p Q (by simpa only [update_of_ne e] using m)
omit h in
theorem vector_update (rest : Y.Party → Pair) : (x.map (Common.image a.2)).getD 0 + vector a.2 (update rest Y.u 0) = vector a.2 (update rest Y.u (x.getD 0)) := by
  simp only [vector, sum_update_of_mem (mem_univ _), Common.image_add, Common.image_zero, zero_add]
  cases x <;> simp [Common.image_zero]
theorem both_deal (rest) : Both (.inr (.deal rest)) := by
  have h₀ := h
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, early, sized, key, notes, tidy, holds, log⟩ := h
  by_cases c : σ.dealt
  · exact .pure (r := none) (s' := s) (n' := n) (by rw [host, answer, if_pos (i1 ▸ c)]; exact (PMF.pure_map _ _).trans (by simp only [if_pos (i1 ▸ c)]))
      (by refine (served_move _ _).trans ?_; rw [answer, if_pos c]; exact (PMF.pure_map _ _).trans (by simp only [if_pos (i2 ▸ c)])) h₀
  have none := early.2 (early.1 c)
  refine .pure (by rw [host, answer, if_neg (i1 ▸ c)]; exact PMF.pure_map _ _)
    (by refine (served_move _ _).trans ?_; rw [answer, if_neg c]; exact PMF.pure_map _ _) ?_
  simp only [if_neg (i1 ▸ c), if_neg (i2 ▸ c), vector_update]
  refine ⟨⟨rfl, rfl, rfl, i4, i5, i6⟩, ⟨fun e => (e rfl).elim, fun _ => ⟨none.1, fun _ => ⟨rfl, rfl⟩⟩⟩, sized, fun all m => ?_, fun i => ?_,
    fun _ => .new _, fun i u => holds_new _ ((holds i u).unseen (none.2 i).2) (holds i u).seen.2, log⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 m).1
    exact ⟨rfl, fun _ => rfl⟩
  · simp [keepers, bare, Keeper.new, signer]
theorem both_keep (i pid) : Both (.inr (.keep i pid)) := by
  have h₀ := h
  obtain ⟨⟨i1, i2, i3, i4, i5, i6⟩, early, sized, key, notes, tidy, holds, log⟩ := h
  have still {make make'} (e : keeping σ.making i pid make = none) : keeping σ.making i pid make' = none := by
    unfold keeping at e ⊢
    split at e
    · split at e
      · cases e
      · rename_i c; exact dif_neg c
    · rfl
  cases e : keeping σ.making i pid fun _ _ _ _ _ _ => default with
  | none =>
    exact .pure (by rw [host, i4, still e]; rfl) (by unfold front; dsimp only; rw [i5, still e]; rfl) h₀
  | some P₀ =>
    unfold keeping at e
    split at e
    swap; · cases e
    rename_i S J J' toss x' z
    split at e
    swap; · cases e
    rename_i c
    obtain ⟨all, ek⟩ : ∃ all, σ.key = some all := Option.ne_none_iff_exists'.1 fun e => by simp [(early.2 e).1 pid] at z
    have here := c.2.choose_spec
    have is := pooled_is ⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩ (sized pid _ z) pid toss x' c.2.choose
    dsimp only at is
    rw [here, ek, Option.getD_some, ← (key all ek).2 i, ← show σ.key.getD 0 = all by rw [ek]; rfl] at is
    generalize hP : pooled pid toss S c.2.choose J _ _ _ _ = P at is
    have eb : pooled pid toss S c.2.choose J [] [] [] (.replicate J' default) = bareP P := by
      rw [← hP]; simp [pooled, bareP, upTo, Function.comp_def]
    have eh : host K g a x (.inr (.keep i pid)) s = .pure ((), { s with keepers := update s.keepers i ((s.keepers i).keep P).1 }) := by
      rw [host, i4, keeping, z]; dsimp only; rw [dif_pos c, hP]; rfl
    have ef : front a (.inr (.keep i pid)) n = if ((s.keepers i).keep P).2.isOk then
        (·, { n with keepers := update n.keepers i (bare ((s.keepers i).keep P).1) }) <$> move (.keep i pid) else pure ((), n) := by
      unfold front; dsimp only; rw [i5, keeping, z]; dsimp only; rw [dif_pos c, Option.elim_some, eb, notes, bare_keep]
    by_cases ok : ((s.keepers i).keep P).2.isOk
    swap
    · exact .pure (eh.trans (by rw [keep_not ok, update_eq_self])) (by rw [ef, if_neg ok]; rfl) h₀
    have em : fixed g ((front a (.inr (.keep i pid)) n).serve (handler a x) σ) =
        .pure (((), { n with keepers := update n.keepers i (bare ((s.keepers i).keep P).1) }),
          { σ with keepers := update σ.keepers i ((σ.keepers i).keep pid ⟨S, c.2.choose, toss, J, 0, J', 0, x'⟩) }) := by
      rw [ef, if_pos ok]; refine (served_move _ _).trans ?_; rw [answer, z]; dsimp only; rw [dif_pos c]; exact PMF.pure_map _ _
    refine .pure eh em
      ⟨⟨i1, i2, i3, i4, i5, i6⟩, ⟨early.1, fun e => by simp [show σ.key = none from e] at ek⟩, sized, fun all m => ⟨(key all m).1, fun j => ?_⟩,
        fun j => ?_, fun j => ?_, fun j u => ?_, log⟩
    all_goals
      dsimp only
      by_cases e : j = i
      swap; · simp only [update_of_ne e]; first | exact (key all m).2 j | exact notes j | exact tidy j | exact holds j u
      subst e
      simp only [update_self]
    · rw [(keep_ok ok).2]; exact (key all m).2 j
    · exact (tidy j).keep _ is.more.2.2.2.2.2.2
    · exact (holds j u).keep ok is
theorem both (same : ∀ r, Same r) (y) : Both y := by
  rcases y with z | rest | ⟨S, J, J'⟩ | ⟨pid, x'⟩ | ⟨i, pid⟩ | ⟨i, r⟩
  exacts [both_oracle h z, both_deal h rest, both_pool h S J J', both_toss h pid x', both_keep h i pid, both_send h same i r]
end Refine.Ogive.Play.Three
