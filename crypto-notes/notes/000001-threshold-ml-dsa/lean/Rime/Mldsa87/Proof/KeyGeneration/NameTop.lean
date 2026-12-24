import Rime.Mldsa87.Proof.KeyGeneration.NameEarly
import Rime.Mldsa87.Proof.KeyGeneration.PairGive
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {s : Box' T}
namespace Hid
def later : Under T (List (H G × Key)) := Hop.under (Below T) (lateHost Rest.Y may)
def list (o : Option Key) : List (H G × Key) := (o.map (star, ·)).toList
def seenLate (t o : Option Key) : Route T (Wide T) := fun z => Prod.fst <$> ((κ t).route z).serve later (list o)
theorem no_show (t : Option Key) (z : Ora T ⊕ Cell G) (h : H G) : (κ t z).1 ≠ .inl (.show h) := by
  rcases z with (x | _ | _ | _) | x
  · cases x with
    | coin p i c => simp only [κ]; split <;> exact nofun
    | _ => exact nofun
  · exact nofun
  · exact nofun
  · exact nofun
  cases x <;> cases t <;> exact nofun
theorem still (t o : Option Key) (z : Ora T ⊕ Cell G) :
    ((κ t).route z).serve later (list o) = (·, list o) <$> seenLate t o z := by
  have := no_show t z
  unfold seenLate Move.route; generalize κ t z = y at this ⊢
  obtain ⟨(⟨n, x⟩ | _ | h) | y, f⟩ := y
  · show Prog.bind (second (lateHost Rest.Y may (.ask n x) (list o))) _ =
      _ <$> _ <$> Prog.bind (second (lateHost Rest.Y may (.ask n x) (list o))) _
    simp only [lateHost]; cases List.find? _ (list o) <;> rfl
  · rfl
  · exact (this h rfl).elim
  · rfl
theorem ask_miss {o : Option Key} {n : Key} {x : Rest G} (h : ¬ (o = some n ∧ may star x)) :
    lateHost Rest.Y may (.ask n x) (list o) = .ask (.base n x) fun y => .ret (y, list o) := by
  cases o with
  | none => rfl
  | some k => simp only [lateHost, list, Option.map, Option.toList]; rw [List.find?_cons_of_neg (by simpa using h)]; rfl
theorem ask_hit {n : Key} {x : Rest G} (h : may star x) :
    lateHost Rest.Y may (.ask n x) (list (some n)) = .ask (.own star x) fun y => .ret (y, list (some n)) := by
  simp only [lateHost, list, Option.map, Option.toList]; rw [List.find?_cons_of_pos (by simpa using h)]; rfl
theorem seen_ask {t o : Option Key} {z : Ora T ⊕ Cell G} {n x f} (e : κ t z = ⟨.inl (.ask n x), f⟩) :
    seenLate t o z = Prod.fst <$> (second (lateHost Rest.Y may (.ask n x) (list o)) >>= fun r => pure (f r.1, r.2)) := by
  unfold seenLate; rw [route_eq e]; rfl
theorem late_base (t o : Option Key) (z : Ora T) (h₁ : ∀ p k, z = .h (.coin p G.W.h k) → o ≠ some k)
    (h₂ : ∀ V c, z = .h (.rho V c) → o ≠ some (c G.W.h)) : seenLate t o (.inl z) = five.route (.inl z) := by
  rcases z with x | _ | _ | _
  · cases x with
    | coin p i c =>
      by_cases e : i = G.W.h
      · subst e
        rw [seen_ask (z := .inl (.h (.coin ..))) (if_pos rfl), ask_miss fun h => h₁ _ _ rfl h.1, route_eq (m := five) (z := .inl (.h (.coin ..))) (if_pos rfl)]; rfl
      · unfold seenLate
        rw [route_eq (m := κ t) (z := .inl (.h (.coin p i c))) (if_neg e), route_eq (m := five) (z := .inl (.h (.coin p i c))) (if_neg e)]; rfl
    | rho V c => rw [seen_ask rfl, ask_miss fun h => h₂ _ _ rfl h.1]; rfl
    | rootKey | pair => rw [seen_ask rfl, ask_miss fun h => by exact h.2]; rfl
    | _ => rfl
  all_goals rfl
theorem late_same (hh : Honest G.W.h) (t o : Option Key) (z) (c : Common (T := T) z) : seenLate t o z = five.route z := by
  rcases z with z | z
  · exact late_base t o z (by rintro _ _ rfl; exact (c hh).elim) (by rintro _ _ rfl; exact c.elim)
  · cases z <;> first | rfl | exact c.elim
theorem late_pub (z : Ora T) : let o := s.toss.map (·.1)
    (ask C' ld 5 s z).via (seenLate o o) = (ask C' ld 5 s z).via five.route := by
  intro o
  by_cases hz : (∀ p i c, z ≠ .h (.coin p i c)) ∧ ∀ V c, z ≠ .h (.rho V c)
  · rw [ask_base (by decide) z (.inr hz), base, via_call, via_call]
    exact late_base _ _ z (fun _ _ e => (hz.1 _ _ _ e).elim) fun _ _ e => (hz.2 _ _ e).elim
  simp only [not_and_or, not_forall, not_not] at hz
  rcases hz with ⟨p, i, c, rfl⟩ | ⟨V, c, rfl⟩
  · simp only [ask, read]; split
    · obtain ⟨-, rfl, e⟩ := ‹_ ∧ _ ∧ _›
      rw [cell, via_call, via_call, show o = some c from e, seen_ask rfl, ask_hit (by trivial)]; rfl
    · rename_i e; rw [base, via_call, via_call]
      exact late_base _ _ _ (by rintro _ _ ⟨⟩ h; exact e ⟨le_rfl, rfl, h⟩) nofun
  · simp only [ask, read]; split
    · rename_i k _ _ _ e; have e' : o = some k := by simp only [o, e, Option.map]
      split
      · simp only [Nat.reduceLeDiff, false_and, if_false]
        rw [cell, via_call, via_call, e', seen_ask rfl, ask_hit (by trivial)]; rfl
      · rename_i n; rw [base, via_call, via_call]
        exact late_base _ _ _ nofun (by rintro _ _ ⟨⟩ h; exact n ⟨le_rfl, Option.some.inj (h.symm.trans e')⟩)
    · rename_i e; rw [base, via_call, via_call]
      exact late_base _ _ _ nofun (by rintro _ _ ⟨⟩ h; simp [o, e] at h)
theorem late (tl : Tools) (hh : Honest G.W.h) (c : Win) (B : Caller T) :
    (Keyed.late (N := Key) may Rest.law).chance ((layer C' ld c).run B) = (boxed C' ld 5 T c).chance B := by
  rw [late_eq, boxed_eq, ← on_move tl (ν' := wide T) five back
    (by rintro (z | x); exacts [(outer_ok z).1, by cases x <;> rfl]) (by rintro (z | x); exacts [(outer_ok z).2, by cases x <;> exact PMF.map_id _])]
  refine box_atop (fun s t => t = list (s.toss.map (·.1))) _ _ (fun _ => rfl) ?_ ?_ B <;> rintro x s _ rfl
  · show Prod.fst <$> (host C' ld x s).serve later _ = _ ∧ Leaves _ ((host C' ld x s).serve later _)
    by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [host_eq x h₂, serve_via, serve_still (still _ _)]
      refine ⟨(Functor.map_map ..).trans ((id_map _).trans ?_), leaves_fmap (leaves_via _ (answer_leaves C' ld 5 s
        (P := fun s' => list (s.toss.map (·.1)) = list (s'.toss.map (·.1))) x
        (leaves_mono (act_toss C' ld 5 s x h₂) fun o ho y hy => by simp only [show y.2.toss = s.toss from ho y hy]) rfl rfl))⟩
      by_cases h₁ : x = .coinDig
      · subst h₁; rw [if_pos rfl]; refine answer_via rfl ?_
        simp only [act, Nat.reduceLeDiff, if_true]
        exact eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_discard (eqv_got _)) fun _ => rfl
      · rw [if_neg h₁]
        refine low_via (by decide) (by decide) (by decide) (by decide) (late_same hh _ _)
          (fun x k => late_base _ _ _ (by rintro _ _ ⟨⟩; exact nomatch k) (by rintro _ _ ⟨⟩; exact nomatch k))
          late_pub (fun a => ?_) (fun s a j V i => ?_) x h₁ h₂
        · exact eqv_bind (eqv_discard (eqv_starOf ..)) fun _ => rfl
        · exact eqv_bind (eqv_got _) fun _ => rfl
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Prod.fst <$> (toss V cs ds s).serve later _ = (refuse C' ld 5 s (.toss V cs ds)).via _ ∧ Leaves _ ((toss V cs ds s).serve later _)
      unfold toss refuse; split; · exact ⟨rfl, rfl⟩
      simp only [act, must, Nat.reduceLeDiff, if_true]
      rcases e : s.toss with _ | _ <;> rcases s.mine with _ | _ <;> simp only [Option.isSome, and_true, and_false, if_true, if_false,
        reduceCtorEq, Bool.false_eq_true, false_and]
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
      all_goals exact ⟨rfl, rfl⟩
  · show Prod.fst <$> Prog.serve later _ _ = _ ∧ Leaves _ (Prog.serve later _ _)
    rw [serve_via, serve_still (still _ _)]
    exact ⟨(Functor.map_map ..).trans ((id_map _).trans (ending_via (fun _ => by rfl) ..)), leaves_map _ fun _ => trivial⟩
theorem asks_base (t : Option Key) (z : Ora T) (x) (e : (κ t (.inl z)).1 = .inl x) : ∃ n y, x = .ask n y := by
  rcases z with y | _ | _ | _
  · cases y with
    | coin p i c => simp only [κ] at e; split at e <;> cases e; exact ⟨_, _, rfl⟩
    | _ => cases e <;> exact ⟨_, _, rfl⟩
  all_goals cases e
end Hid
theorem _root_.Rime.Mldsa87.Keygen.names (tl : Tools) : Names := by
  intro G T c C' ld w B v M fit hv hM
  have : Nonempty (Hid.layer (T := T) C' ld c).σ := ⟨initial T 0⟩
  have := keyed_atop tl Hid.Rest.law G.n Hid.few (Hid.layer C' ld c)
    (atop_profile (lv := 5) (by decide) (by decide) (fun s => Hid.κ (s.toss.map (·.1)))
      (fun _ _ => (Hid.host_eq (.pub _) fun _ _ _ e => by cases e).trans (by rw [if_neg nofun]))
      (fun _ z x e => by obtain ⟨_, _, rfl⟩ := Hid.asks_base _ z x e; rfl)
      fun s k e => by rw [e]; exact ⟨fun _ _ e => by cases e; rfl, fun _ _ _ e => by cases e; rfl⟩)
    (atop_steps (w := work G w) (fun x s => ?_) fun a s => ending_calls c (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) a _) hv hM
  · rw [Hid.early tl, Hid.late tl fit.honest, card_bytes] at this
    have e : (Fintype.card (Hid.H G) : ℝ) = (G.n ^ 2 + G.n + 1 : ℕ) := by simp [sq]; ring
    rw [e] at this; exact this
  · by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [Hid.host_eq x h₂]; exact answer_move fit ..
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Law.Calls _ (Hid.toss ..) _; unfold Hid.toss; split; · trivial
      split
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · trivial
end Rime.Mldsa87.Keygen.NP
