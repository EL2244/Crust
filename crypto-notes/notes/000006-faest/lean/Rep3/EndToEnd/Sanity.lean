import Rep3.EndToEnd.SanityHonest
/-! The leaky protocol. The other propositions of `Rep3/Spec/RealSanity.lean` are proved in the other `Sanity` files. -/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open List (range finRange)
open Parse (At)
variable {D : Scenario} {κ : KeyFn D.C} {o : Owner D.C}

theorem leaky_status (expand fresh input i) : honestStatus leaky [] (sweep ++ sweep) expand fresh input i = .output (input i, []) := by
  let code (i : Party) := leaky.start expand (fresh i) i [] (input i)
  let N (l : Schedule) : Net Result := ⟨fun i => some (code i), fun i j =>
    [toBits (if j = i + 2 then (fresh i).1 else (fresh i).2), []].take (l.count (i, j))⟩
  have run (i) (a b : Seed) (p q) : (code i).run (toBits a :: p) (toBits b :: q) =
      let t := (Proc.round (some []) (some []) true true fun a b => if a ≠ [] ∨ b ≠ [] then .stop else .done (input i, ([] : Bits))).run p q
      ⟨toBits (fresh i).1 :: t.toPrev, toBits (fresh i).2 :: t.toNext, t.status⟩ := by
    rw [show code i = Proc.round _ _ _ _ _ from rfl, Proc.run]
    simp only [receive, toBits_length, ne_eq, not_true_eq_false, or_self, ite_false]; rfl
  let Can (l : Schedule) (c : Party × Party) : Prop :=
    (c.2 = c.1 + 2 ∨ c.2 = c.1 + 1) ∧ (l.count c = 0 ∨ l.count c = 1 ∧ 1 ≤ l.count (c.1 + 2, c.1) ∧ 1 ≤ l.count (c.1 + 1, c.1))
  have step (l c) (h : Can l c) : (N l).deliver c.1 c.2 = N (l ++ [c]) := by
    obtain ⟨i, j⟩ := c
    obtain ⟨hj, h⟩ := h
    dsimp only at hj h ⊢
    have push (m) (e : (N l).arrived i j ++ [m] = (N (l ++ [(i, j)])).arrived i j) : (N l).push i j m = N (l ++ [(i, j)]) :=
      congrArg (Net.mk _) (funext fun a => funext fun b => by
        split
        next x => rw [x.1, x.2]; exact e
        next x => rw [List.count_append, List.count_singleton, ite_eq_right (c := (_ == _) = true) fun y => x (Prod.mk.inj (eq_of_beq y).symm)]; rfl)
    have sent : (N l).sent i j = if j = i + 2 then ((N l).trace i).toPrev else ((N l).trace i).toNext := by
      unfold Net.sent; split; rfl; rw [ite_eq_left (hj.resolve_left ‹_›)]
    rw [Net.deliver, sent]
    rcases h with h | ⟨h, a, b⟩
    · rw [← push (toBits (if j = i + 2 then (fresh i).1 else (fresh i).2)) (by simp [N, h]), show ((N l).arrived i j).length = 0 by simp [N, h]]
      rw [show (N l).trace i = (Proc.round _ _ _ _ _).run _ _ from rfl, Proc.run]
      by_cases e : j = i + 2 <;> simp only [e, ite_true, ite_false] <;> rfl
    · obtain ⟨x, a⟩ := Nat.exists_eq_add_of_le' a
      obtain ⟨y, b⟩ := Nat.exists_eq_add_of_le' b
      rw [← push [] (by simp [N, h]), show ((N l).arrived i j).length = 1 by simp [N, h]]
      simp only [Net.trace, N, a, b, List.take_succ_cons, Option.elim_some, run]
      rw [Proc.run]
      by_cases e : j = i + 2
      · rw [ite_eq_left e]; rfl
      · rw [ite_eq_right e]; rfl
  have all (k) (hk : k ≤ 12) : ((sweep ++ sweep).take k).foldl (fun N c => N.deliver c.1 c.2) (N []) = N ((sweep ++ sweep).take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (l := sweep ++ sweep) hk, List.foldl_append, ih (by omega)]
      exact step _ _ ((by simp only [Can]; decide : ∀ k (h : k < (sweep ++ sweep).length), Can ((sweep ++ sweep).take k) (sweep ++ sweep)[k]) k hk)
  have start : netAfter none (fun i => leaky.start expand (fresh i) i) ((finRange 3).map fun i => .join i [] (input i)) = N [] :=
    congrArg (Net.mk · _) (funext fun | 0 => rfl | 1 => rfl | 2 => rfl)
  rw [honestStatus, netAfter, List.foldl_append, ← netAfter, start, List.foldl_map]
  refine (congrArg (fun N : Net Result => (N.view none).status i) (all 12 (Nat.le_refl _))).trans ?_
  have two := (by decide : ∀ i : Party, ((sweep ++ sweep).take 12).count (i + 2, i) = 2 ∧ ((sweep ++ sweep).take 12).count (i + 1, i) = 2) i
  simp only [Net.view, Net.trace, N, two, List.take_succ_cons, Option.elim_some, run]
  rfl

theorem leaked_key (hF : Fine D.C) (good : Good o) {u : View Result} {expand fresh} (hu : u.status =
    honestStatus leaky [] (sweep ++ sweep) expand fresh (D.honestInput κ o ⟨none, 1, false, false, false⟩ [])) :
    Checks.total [0, 1] (fun i => (trio D.C).weight [0, 1] i * (⟨slice (openedTo (shown u) i) 0 _⟩ : D.C.K)) = ⟨o.k⟩ := by
  obtain ⟨ξ, r, e⟩ := good.2
  refine (Checks.total_congr fun i hi => congrArg _ ?_).trans
    (hF.interp #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r [0, 1] (by decide : ([0, 1] : List Party).Nodup) (Nat.le_refl 2) 0 (by decide))
  rw [(of_output ((congrFun hu i).trans (leaky_status ..))).1, ← e, Scenario.honestInput, signerInput, ite_eq_left (by exact hi)]
  exact ((At.refl _).sliceK 0 (by simp; omega)).trans (by rw [List.getElem_append_left (by simp)]; simp)

theorem w_thief (hF : Fine D.C) (hc : D.corrupt = none) (hq : 1 ≤ D.qp) (hh : D.helper = none)
    (hl : ∀ job pk, D.protocol job pk = leaky) (good : Good o) (strong) :
    W D κ (some o) (thief D (D.told (some o))) {} (fun _ => {}) fun out s _ =>
      D.wins (some o) strong out s = (withHash D.H (D.C.sign' o.k o.pk [] 0)).isSome := by
  refine W.bind ((w_runJob hc (willing_presign (b := ⟨none, 1, false, false, false⟩) o [] (Nat.le_refl 1) hq hh) _ _
    ⟨⟨rfl, rfl⟩, hasKey_dealt hc, .inl rfl⟩ rfl).mono ?_)
  rintro _ s n ⟨⟨hq, hk, -⟩, -, fresh, u, hu, rfl, -⟩
  rw [hl] at hu
  have key := leaked_key hF good hu
  refine W.pure ?_
  simp only [key, Scenario.told, Option.map_some, Option.elim_some]
  cases h : withHash D.H (D.C.sign' o.k o.pk [] 0) with
  | none => simp [Scenario.wins]
  | some σ =>
    simp only [Ctx.sign', bind_eq, withHash_bind] at h
    exact wins_fresh hk hq.2 (by simp [hq.1]) (by simp [hq.1]) (hF.verify good.1 h)

theorem runJob_free (c : Call D.C → Bool) (h1 : ∀ a b d, c (.join a b d) = false) (h2 : ∀ a b d, c (.deliver a b d) = false)
    (h3 : ∀ a b d, c (.send a b d) = false) (job ident l) : (runJob D.C job ident l).AtMost c 0 := by
  have z {q} (h : c q = false) : (ask (S := Api D.C) q).AtMost c 0 := (atMost_ask (S := Api D.C) (p := c) q).mono (by simp [h])
  exact AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h1 ..)) fun _ =>
    AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h2 ..)) fun _ => z (h3 ..)

theorem leakyProtocolLoses : LeakyProtocolLoses := fun D hD hT hc hd hq hh hl => by
  refine ⟨fun start => ?_, fun strong => ?_⟩
  · unfold thief
    generalize sweep ++ sweep = l
    simp only [bind_eq, pure_eq]
    constructor <;> exact AtMost.map (runJob_free _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _) _
  rw [playIsTheGame]
  simp only [prob_eq, play, Scenario.drawOwner, hd, ite_true, Group.deal, bind_eq, pure_eq, expect_bind, expect_pure]
  have const {α} {x : Prog Sig.empty α} {f : α → Rat} {c : Rat} (h : All (fun a => f a = c) x) : x.expect f = c :=
    (expect_congr_on h (f := f) (g := fun _ => c) fun _ e => e).trans (expect_const _ _)
  refine expect_congr_on Ctx.keyGen_valid fun key h => const (all_of_forall (fun ξ => const (all_of_forall (fun r => const ?_) _)) _)
  exact (W.all fun κ => w_thief (o := ⟨key.1, key.2, _⟩) (fine hD hT) hc hq hh hl ⟨h, ξ, r, rfl⟩ strong).mono fun r e => by rw [← e]

end Faest.Rep3.E2E.Sanity
