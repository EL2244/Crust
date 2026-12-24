import Seed.Proof.SessionSignedPath
import Common.Tools.Calls
/-! # The simulator under the game with ideal signatures follows the game with real ones until a forgery -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]

variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (W : World w) (real : Bool) (z : Draws w Dg Y)
  (sd : Pr ⊕ P → Ss)
/-- The simulator's answers and state under the game, with the calls that it has made. -/
def joined : (x : SCall w Dg O Rn Sg) → (Pr → View w Dg) × List (KCall w Dg) →
    x.Reply Y Ss × (Pr → View w Dg) × List (KCall w Dg)
  | .kem y, (v, ks) => if y.Bare then (none, v, ks) else (some (answerOf W.fr real z ks y), v, y :: ks)
  | .round π y sg c, (v, ks) =>
    let y := verified sig (keysOf sig sd) (v π) (w.attempt π) y sg
    let o : Option (Post p (τ w Dg)) := answerOf W.fr real z ks (.game (.round π y))
    ((o, o.map fun a => signWith sig sd (toSign (keysOf sig sd) π a) c),
      (o.map fun a => Function.update v π (a.2.1 matches .join .., a.1,
        if a.2.1 matches .deal _ then joinList (w.attempt π) y else (v π).2.2)).getD v, .game (.round π y) :: ks)
  | .fix t sg, (v, ks) => ((), v, if Certified sig (keysOf sig sd) t (z.hash (.root t)) sg then
      .game (.fix t) :: .game (.hash (.root t)) :: ks else .game (.hash (.root t)) :: ks)
  | .verifyKey a, u => (keysOf sig sd a, u)
  | .signSeed a, (v, ks) =>
    (Option.map (fun _ => sd a) (answerOf W.fr real z ks (.keySeed a)), v, .keySeed a :: ks)
  | .sign a m c, u => (some (signWith sig sd (.inr a, .inr m) c), u)
  | .vouch .., u => (false, u)
def firstViews : Pr → View w Dg := fun π => (false, .sid (w.attempt π), fun _ => none)
abbrev joinedAfter (xs : List (SCall w Dg O Rn Sg)) := Tree.run (joined sig W real z sd) (firstViews, []) xs
/-- The answers of the game with real signatures. -/
def sRep (xs : List (SCall w Dg O Rn Sg)) (x : SCall w Dg O Rn Sg) : x.Reply Y Ss :=
  let σ := sAfter sig (keysOf sig sd) W z xs
  sReply sig (keysOf sig sd) W.fr real z σ sd (said xs)
    ((asked sig (keysOf sig sd) W.fr z σ x).map fun r => signWith sig sd r.1 r.2) x
/-- No two processes hold one key, and no call forges. -/
def Unforged (xs : List (SCall w Dg O Rn Sg)) : Prop := Function.Injective (fun π => keysOf sig sd (.inl π)) ∧
  ∀ x ys, x :: ys <:+ xs → ∀ a, ¬ Forged sig (keysOf sig sd) W z a ys x

variable {sig W real z sd} {xs : List (SCall w Dg O Rn Sg)} {x : SCall w Dg O Rn Sg}
theorem answer_at (ks : List (KCall w Dg)) (y : KCall w Dg) :
    answerOf W.fr real z ks y = answerAt W.fr real z (stateOf W.fr z ks) y := by
  cases y with
  | game u => cases u <;> rfl
  | _ => rfl
theorem stateOf_game (u : Call w Dg) (ks : List (KCall w Dg)) :
    stateOf W.fr z (.game u :: ks) = step (z.to W.fr) (stateOf W.fr z ks) Safe (u.to W.fr) := rfl
theorem list_eq (s : S) (u : Inbox p (τ w Dg)) : joinList s u = listIn (τ := τ w Dg) s u := by
  funext j
  unfold listIn joinList
  rcases u j with _ | ⟨b, r⟩
  · rfl
  · cases b <;> rfl
theorem out_eq (z : Draws w Dg Y) (σ : State w Dg) (π : Pr) (u : Inbox p (τ w Dg)) : out z σ π u =
    if p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
      round (plan z) (env z π (if (σ.mem π).last = some .join then listIn (τ := τ w Dg) (w.attempt π)
        (fun j => (u j).filter fun y => Counts z σ π j y.1 ∧ Parses z (w.attempt π) y.1) else (σ.mem π).joins))
        (σ.mem π) (fun j => (u j).filter fun y => Counts z σ π j y.1 ∧ Parses z (w.attempt π) y.1) else none := by
  unfold out
  dsimp only
  refine ite_congr rfl (fun _ => congrArg (fun J => round _ (env z π J) _ _) ?_) fun _ => rfl
  refine ite_congr rfl (fun _ => funext fun j => ?_) fun _ => rfl
  unfold listIn
  dsimp only
  generalize Option.filter _ (u j) = o
  rcases o with _ | ⟨b, r⟩
  · rfl
  · cases b <;> rfl
theorem list_filter (s : S) (u : Inbox p (τ w Dg)) (D : Body p (τ w Dg) → Prop) (h : ∀ ek v, D (.join ek v)) :
    listIn (τ := τ w Dg) s (fun j => (u j).filter fun y => D y.1) = joinList s u := by
  funext j
  unfold listIn joinList
  dsimp only
  rcases u j with _ | ⟨b, r⟩
  · rfl
  · by_cases e : D b
    · simp only [Option.filter_some, e, decide_true, if_true]
      cases b <;> rfl
    · simp only [Option.filter_some, e, decide_false, Bool.false_eq_true, if_false]
      cases b <;> first | rfl | exact absurd (h _ _) e
theorem out_verified {vk π u sg c} (hv : Function.Injective fun π => vk (.inl π))
    (hf : ∀ a, ¬ Forged sig vk W z a xs (.round π u sg c)) :
    out (w := W.fr) (z.to W.fr) (sAfter sig vk W z xs) π
      (verified (w := w) sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (w.attempt π) u sg) =
      sOut sig vk W.fr z (sAfter sig vk W z xs) π u sg := by
  have e : (fun j => (verified sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (w.attempt π) u sg j).filter fun y =>
      Counts (w := W.fr) (z.to W.fr) (sAfter sig vk W z xs) π j y.1 ∧
        Parses (w := W.fr) (z.to W.fr) (W.fr.attempt π) y.1) = fun j =>
      (verified sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (W.fr.attempt π) u sg j).filter fun y =>
        Parses (w := W.fr) (z.to W.fr) (W.fr.attempt π) y.1 := by
    funext j
    show _ = (verified sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (w.attempt π) u sg j).filter _
    rcases hy : verified sig vk (viewOf W.fr z (sAfter sig vk W z xs) π) (w.attempt π) u sg j with _ | y
    · rfl
    · simp only [Option.filter_some, counts_of hv hf hy, true_and]
  rw [out_eq, e]
  unfold sOut
  simp only [list_eq]

theorem joined_step (h : Unforged sig W z sd (x :: xs))
    (h1 : stateOf W.fr z (joinedAfter sig W real z sd xs).2 = sAfter sig (keysOf sig sd) W z xs)
    (h2 : (joinedAfter sig W real z sd xs).1 = viewOf W.fr z (sAfter sig (keysOf sig sd) W z xs)) :
    (joined sig W real z sd x (joinedAfter sig W real z sd xs)).1 = sRep sig W real z sd xs x ∧
    stateOf W.fr z (joinedAfter sig W real z sd (x :: xs)).2 = sAfter sig (keysOf sig sd) W z (x :: xs) ∧
    (joinedAfter sig W real z sd (x :: xs)).1 = viewOf W.fr z (sAfter sig (keysOf sig sd) W z (x :: xs)) := by
  have e : joinedAfter sig W real z sd (x :: xs) =
    (joined sig W real z sd x (joinedAfter sig W real z sd xs)).2 := rfl
  have hf := h.2 x xs List.suffix_rfl
  have keep : (∀ π u sg c, x ≠ .round π u sg c) → viewOf W.fr z (sAfter sig (keysOf sig sd) W z xs) =
      viewOf W.fr z (sAfter sig (keysOf sig sd) W z (x :: xs)) := fun hx => by
    funext π
    simp only [viewOf, sAfter_cons, (sStep_keeps (a := .inl π)).1 hx]
  rw [e]
  generalize joinedAfter sig W real z sd xs = u at h1 h2
  obtain ⟨v, ks⟩ := u
  dsimp only at h1 h2
  subst h2
  cases x with
  | kem y =>
    have k := keep nofun
    simp only [joined, sRep, sReply]
    split_ifs with hb
    · refine ⟨rfl, h1.trans ?_, k⟩
      cases y with
      | game u => exact (if_pos hb).symm
      | _ => rfl
    · refine ⟨by rw [answer_at, h1], ?_, k⟩
      cases y with
      | game u => exact (congrArg (step _ · Safe _) h1).trans (if_neg hb).symm
      | _ => exact h1
  | round π u sg c =>
    have o := out_verified h.1 hf
    have a : answerOf W.fr real z ks (.game (.round π (verified sig (keysOf sig sd)
        (viewOf W.fr z (sAfter sig (keysOf sig sd) W z xs) π) (w.attempt π) u sg))) =
        (sOut sig (keysOf sig sd) W.fr z (sAfter sig (keysOf sig sd) W z xs) π u sg).map (·.2) := by
      rw [← o, ← h1]; rfl
    simp only [joined, sRep, sReply, asked, a, Option.map_map]
    refine ⟨rfl, ?_, ?_⟩
    · rw [stateOf_game]
      simp only [h1, Call.to, step, o, sAfter_cons, sStep]
      rcases sOut sig (keysOf sig sd) W.fr z (sAfter sig (keysOf sig sd) W z xs) π u sg with _ | ⟨m, y⟩ <;> rfl
    · simp only [sAfter_cons, sStep]
      rcases ho : sOut sig (keysOf sig sd) W.fr z (sAfter sig (keysOf sig sd) W z xs) π u sg with _ | ⟨m, y⟩
      · rfl
      · obtain ⟨J, t⟩ := sOut_tells ho
        funext ρ
        by_cases e : ρ = π
        · subst e
          simp only [Option.map_some, Option.getD_some, Function.comp, Function.update_self, viewOf]
          refine Prod.ext (Eq.trans ?_ t.join) (Prod.ext (t.ctx.trans (context_env rfl)) (Eq.trans ?_ t.joins.symm))
          · cases y.2.1 <;> rfl
          · refine ite_congr (by cases y.2.1 <;> rfl) (fun _ => ?_) fun _ => rfl
            exact (list_filter (w := w) _ _ (Parses (w := W.fr) (z.to W.fr) (w.attempt ρ)) fun _ _ => trivial).symm
        · simp only [Option.map_some, Option.getD_some, Function.comp, Function.update_of_ne e, viewOf]
  | fix t sg =>
    refine ⟨rfl, ?_, keep nofun⟩
    simp only [joined, sAfter_cons, sStep]
    split_ifs with hc
    · rw [stateOf_game, show stateOf W.fr z (.game (.hash (.root t)) :: ks) = _ from h1]
      refine if_pos (hc.trans (card_le_card fun j hj => ?_))
      obtain ⟨hj, hs⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨hj, signed_of h.1 hj (hf _) nofun (List.mem_map.2 ⟨j, mem_toList.2 hj, rfl⟩) hs⟩
    · exact h1
  | signSeed a =>
    refine ⟨?_, h1, keep nofun⟩
    simp only [joined, sRep, sReply, answerOf, h1]
    split_ifs <;> rfl
  | vouch b o s =>
    refine ⟨(decide_eq_false fun c => hf (.inr b) ⟨c.2.2, _, List.mem_cons_self, rfl, c.1, fun d => ?_⟩).symm, h1,
      keep nofun⟩
    exact c.2.1 (signed_said d)
  | _ => exact ⟨rfl, h1, keep nofun⟩
theorem joined_follows (h : Unforged sig W z sd xs) :
    stateOf W.fr z (joinedAfter sig W real z sd xs).2 = sAfter sig (keysOf sig sd) W z xs ∧
    (joinedAfter sig W real z sd xs).1 = viewOf W.fr z (sAfter sig (keysOf sig sd) W z xs) := by
  induction xs with
  | nil => exact ⟨rfl, funext fun _ => rfl⟩
  | cons x xs ih =>
    have := ih ⟨h.1, fun y ys hy => h.2 y ys (hy.trans (List.suffix_cons _ _))⟩
    exact (joined_step h this.1 this.2).2

variable (sig real) (kem : Kem Sd Cn EK DK Ct K)
theorem sPlay_eq (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (E) : sPlay sig real kem 𝒜 E =
    (Tree.prob (fun y : SDraws w Dg Y Ss => sRep sig (RW kem y.1.1) real y.1.2 y.2) 𝒜 fun a y xs =>
      E a (RW kem y.1.1).fr (y.1.2.to _) (sAfter sig (keysOf sig y.2) (RW kem y.1.1) y.1.2 xs)).toReal :=
  Tree.chance_list _ _ _
theorem unsign_eq (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (E) : kPlay real kem (unsign sig 𝒜) E =
    (Tree.prob (fun (y : SDraws w Dg Y Ss) xs x => (joined sig (RW kem y.1.1) real y.1.2 y.2 x
      (joinedAfter sig (RW kem y.1.1) real y.1.2 y.2 xs)).1) 𝒜 fun a y xs => E a (RW kem y.1.1).fr (y.1.2.to _)
        (stateOf (RW kem y.1.1).fr y.1.2 (joinedAfter sig (RW kem y.1.1) real y.1.2 y.2 xs).2)).toReal := by
  refine Tree.chance_joined _ (fun (y : Secrets w × Draws w Dg Y) x xs =>
      (answerOf (RW kem y.1).fr real y.2 xs x, x :: xs)) [] (fun _ sd => strip sig sd) (fun _ => firstViews)
    (fun _ r => r.1)
    (fun y => joined sig (RW kem y.1.1) real y.1.2 y.2) (fun y x v ks => ?_) 𝒜 _ (fun _ => rfl) _
  cases x with
  | kem u =>
    simp only [joined, strip]
    split_ifs
    · rfl
    · rw [lawWith_map, askKem, lawWith_call, PMF.pure_map]
  | round π u sg c => rw [strip, lawWith_map, askKem, lawWith_call, PMF.pure_map]; rfl
  | fix t sg =>
    simp only [joined, strip, askKem]
    rw [lawWith_call_seq, PMF.pure_bind]
    show lawWith _ (if Certified sig (keysOf sig y.2) t (y.1.2.hash (.root t)) sg then _ else _) _ = _
    split_ifs
    · rw [lawWith_map, lawWith_call, PMF.pure_map]
    · rfl
  | signSeed a => rw [strip, lawWith_map, askKem, lawWith_call, PMF.pure_map]; rfl
  | _ => rfl
theorem close_unsign (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (E) :
    |sPlay sig real kem 𝒜 E - kPlay real kem (unsign sig 𝒜) E| ≤
      (Tree.prob (fun y : SDraws w Dg Y Ss => sRep sig (RW kem y.1.1) real y.1.2 y.2) 𝒜 fun _ y xs =>
        ¬ Unforged sig (RW kem y.1.1) y.1.2 y.2 xs).toReal := by
  rw [sPlay_eq, unsign_eq]
  refine Tree.close_along (fun xs y h x ys hx => ?_) (fun a xs y h => by rw [(joined_follows h).1]) 𝒜
  have h' : Unforged sig (RW kem y.1.1) y.1.2 y.2 (x :: ys) := ⟨h.1, fun u zs hu => h.2 u zs (hu.trans hx)⟩
  have := joined_follows (real := real) (xs := ys) ⟨h.1, fun u zs hu => h'.2 u zs (hu.trans (List.suffix_cons _ _))⟩
  exact (joined_step h' this.1 this.2).1

theorem unsign_calls {o : SCall w Dg O Rn Sg → Bool} {o' : KCall w Dg → Bool} {c n : ℕ}
    (h1 : ∀ y, ¬ y.Bare → (o' y).toNat ≤ c * (o (.kem y)).toNat)
    (h2 : ∀ π y y' sg r, (o' (.game (.round π y'))).toNat ≤ c * (o (.round π y sg r)).toNat)
    (h3 : ∀ t sg, (o' (.game (.hash (.root t)))).toNat + (o' (.game (.fix t))).toNat ≤ c * (o (.fix t sg)).toNat)
    (h4 : ∀ a, (o' (.keySeed a)).toNat ≤ c * (o (.signSeed a)).toNat)
    {𝒜 : SAdversary w Dg Y Ss O Rn Sg α} (hn : 𝒜.Calls o n) : (unsign sig 𝒜).Calls o' (c * n) := by
  unfold unsign
  refine Prog.Calls.sample_bind fun sd => Prog.Calls.bind_le (Prog.Calls.serve (k := c) (fun x v => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  cases x with
  | kem y =>
    simp only [strip]
    split_ifs with hb
    · exact Prog.Calls.pure _ _
    · exact ((Prog.Calls.call _).mono (h1 y hb)).map
  | round π y sg r => exact ((Prog.Calls.call _).mono (h2 ..)).map
  | fix t sg =>
    exact Prog.Calls.bind_le (Prog.Calls.call _) (fun _ => Prog.Calls.ite (Prog.Calls.call _).map
      (Prog.Calls.pure _ _)) (h3 t sg)
  | signSeed a => exact ((Prog.Calls.call _).mono (h4 a)).map
  | _ => exact Prog.Calls.pure _ _
end Seed.Session.Real
