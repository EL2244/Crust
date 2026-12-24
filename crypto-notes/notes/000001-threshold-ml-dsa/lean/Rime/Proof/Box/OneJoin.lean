import Rime.Proof.Box.OneJoinRel
open Common.Hop Rime.Core.Join
noncomputable section
namespace Rime.Core.Single
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Join
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {mark : Place → ℝ} {least : ℝ} {tries : ℕ} (G : Bytes → Out)
abbrev fr (W : World ℓ.n) (least : ℝ) (tries : ℕ) : Frame :=
  ⟨.carry ℓ.t, ℓ.hidden, W.qS * ℓ.K, tries, ℓ.dist, {V | ∃ j, (ℓ.place j).V = V}, least⟩
theorem steps (hl : ∀ j, least ≤ placeM (ℓ.place j)) (x : Tries.Call ℓ) (s : State ℓ) (u : Relay ℓ × Core.State) (F F') (h : Rel s u)
    (dead : ∀ r s', s'.lost = true → F (r, s') = 0) (le : ∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) :
    mean (fixed (V := fun _ => Out) G (answer W mark .ideal x s)) F ≤
      mean (joint (toIdeal ℓ W mark).host (Join.box (fr W least tries) G) x u) F' := by
  obtain ⟨k, t⟩ := u
  refine le_of_le_of_eq ?_ (mean_map (lawWith (ext (Join.box (fr W least tries) G)) ((toIdeal ℓ W mark).host x k) t) _ F').symm
  cases x with
  | f y =>
    simp only [toIdeal, answer, Join.lawWith_map, fixed_map, mean_map]
    rw [lawWith_call]
    have hg : t.g = some s.k.g := h.g
    have hs : t.set = s.set := h.set
    simp only [Join.box, Core.answer, fixed_map, mean_map, hg, hs]
    exact mean_mono _ fun r _ => le _ _ _ h
  | tries =>
    have ha : k.asked = s.asked := h.asked
    have hr : k.r = s.k.r := h.r
    simp only [toIdeal, answer, fixed_pure, lawWith_pure, mean_pure', ha, hr]
    refine le _ _ _ ?_; exact { h with asked := rfl, r := rfl }
  | deal rest =>
    have ha : k.asked = s.asked := h.asked
    have hd : t.dealt = _ := h.dealt
    have hs : t.star = _ := h.star
    simp only [toIdeal, answer, fixed_pure, mean_pure', ha]
    by_cases a : s.asked
    · rw [if_pos a, Join.lawWith_map, mean_map]
      rw [lawWith_call]
      rcases e : s.key with _ | key
      · simp only [Join.box, Core.answer, fixed_pure, mean_pure', hd, hs, e, a, Option.map_none, and_self, if_true]
        refine le _ _ _ ?_; exact { h with asked := rfl, star := rfl, dealt := rfl, dealt' := rfl, empty := nofun }
      · simp only [Join.box, Core.answer, fixed_pure, mean_pure', hd, e, Option.map_some, reduceCtorEq, and_false, if_false]
        refine le _ _ _ ?_; exact { h with asked := rfl, dealt' := by simp [e] }
    · rw [if_neg a, if_neg fun c => a c.1, lawWith_pure, mean_pure']; exact le _ _ _ h
  | load j e =>
    have hd : k.dealt = s.key.isSome := h.dealt'
    have hr : k.rows = s.rows := h.rows
    simp only [toIdeal, answer, fixed_pure, lawWith_pure, mean_pure', hd, hr]
    split_ifs with a c
    · refine le _ _ _ ?_; exact { h with dealt' := rfl, rows := rfl, empty := fun e => by simp_all }
    · exact (dead _ _ rfl).trans_le zero_le
    · exact le _ _ _ h
  | bind r mu pick off =>
    have hr : k.rows = s.rows := h.rows
    have hn : k.bound.length = s.bound.length := h.len
    simp only [toIdeal, answer, hr, hn]
    rcases e : s.rows[r]? with _ | ⟨j, e₀⟩
    · rcases s.key with _ | key <;> simp only [fixed_pure, lawWith_pure, mean_pure'] <;> exact le _ _ _ h
    rcases e' : s.key with _ | key
    · simp [h.empty e'] at e
    by_cases c : s.bound.length < W.qS
    · have hA : k.A = s.k.A := h.A'
      have hA' : t.A = s.k.A := h.A
      have hs : t.set = s.set := h.set
      simp only [h.live, c, Bool.false_eq_true, not_false_eq_true, and_self, if_true, or_true, draws, fixed_map, fixed_sample,
        mean_map, Join.lawWith_bind, mean_bind, lawWith_sample, lawWith_pure, mean_pure', image_add, hA]
      rw [draws_plain (F := fr W least tries) G _ (fun m => by exact ⟨⟨j, rfl⟩, le_rfl, hl j⟩) h.g (h.dealt.trans (by rw [e']; rfl))
        h.lost (by
          have : t.atts.length = _ := h.len'
          change t.atts.length + ℓ.K ≤ W.qS * ℓ.K
          rw [this, ← add_one_mul]; exact Nat.mul_le_mul_right _ c)]
      rw [mean_map, hA', hs, hA, mean_attempts (F := fr W least tries)]
      refine mean_mono _ fun d hd => mean_mono _ fun no _ => le _ _ _ ?_
      have b := h.bind mu d no (s.set.puts (fun m => points mu (cellsAt s.k.A (.carry ℓ.t) ℓ.hidden (off m) (d m).w)) fun m => (d m).o)
        fun m => ⟨(drawLaw_support (each_support hd m)).1, fun z => ((drawLaw_support (each_support hd m)).2.1 z).2⟩
      exact { b with
        live := rfl, A := rfl, A' := rfl, rows := rfl, empty := nofun, dealt := e' ▸ h.dealt, dealt' := e' ▸ h.dealt' }
    · simp only [c, and_false, if_false, fixed_pure, lawWith_pure, mean_pure']; exact le _ _ _ h
  | sign n =>
    simp only [toIdeal, answer, fixed_pure, mean_pure']
    rcases e : s.bound[n]? with _ | b
    · have : k.bound[n]? = none := by
        have hn : k.bound.length = _ := h.len
        rw [List.getElem?_eq_none_iff] at e ⊢; omega
      simp only [this, lawWith_pure, mean_pure']; exact le _ _ _ h
    obtain ⟨c, e', f⟩ := h.each n b e
    have e'' : k.bound[n]? = some (c, b.signed) := e'
    cases hb : b.signed
    · obtain ⟨l, p, hl, hl'⟩ := peeks_plain (F := fr W least tries) G (fun m : Fin ℓ.K => n * ℓ.K + m)
        (fun a b h => Fin.ext (by simpa using h)) 0 t
      simp only [e'', hb, Join.lawWith_bind, mean_bind, Bool.false_eq_true, if_false]
      rw [p]
      simp only [mean_pure', lawWith_pure]
      refine le_of_le_of_eq (le _ _ _ (h.sign e e' hl hl')) (congrArg F' (congrArg (fun r => (some r, _)) (funext fun m => ?_)))
      obtain ⟨a, g, g'⟩ := f m
      have g : t.atts[n * ℓ.K + m]? = some a := g
      rw [g]; exact (peeked_fits g').symm
    · simp only [e'', hb, lawWith_pure, mean_pure', if_true]; exact le _ _ _ h
theorem stays (x : Tries.Call ℓ) (s : State ℓ) (d : s.lost = true) :
    ∀ r ∈ (fixed (V := fun _ => Out) G (answer W mark .ideal x s)).support, r.2.lost = true := by
  intro r hr
  cases x <;> simp only [answer, d, not_true_eq_false, false_and, if_false] at hr
  case f y => rw [fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact d
  case bind => split at hr <;> (obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact d)
  all_goals obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  · rfl
  · split_ifs <;> first | rfl | exact d
  · split_ifs <;> first | rfl | exact d
  · split
    · split_ifs <;> first | rfl | exact d
    · exact d
theorem joins (T : Tools) : Joins := by
  intro ℓ W φ dither least mark B weak H
  refine ⟨fun tries => ?_, fun v hv => bounds (lf := (toIdeal ℓ W mark).first) (lh := (toIdeal ℓ W mark).host) T
    ⟨0, 0, false, false, [], []⟩ _ _ (fun x s hx => ?_) (fun i => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial)
    (fun x s hx => ?_) B v hv⟩
  · refine through (lf := (toIdeal ℓ W mark).first) (lh := (toIdeal ℓ W mark).host) T Rel (·.lost = true) (fun g a s d => ?_)
      (fun g => stays g) (fun g a s u h => ?_) (fun g => steps (tries := tries) g H.least.2) (fun g F F' dead le => ?_) B
    · rcases s.key with _ | t
      · exact PMF.pure_apply_of_ne _ _ nofun
      · rw [Option.elim_some, fixed_map]; exact map_none _ fun r => by simp [d]
    · have hd : u.2.dealt = _ := h.dealt
      simp only [ending, hd, h.g, h.set, h.rho, h.A]
      rcases s.key with _ | t
      · exact le_rfl
      · simp only [Option.elim_some, Option.map_some, fixed_map]
        refine map_le _ fun r => ?_
        simp only [decide_eq_true_eq, h.lost]
        exact fun ⟨_, x, a, b⟩ => ⟨nofun, x, a, h.wins b⟩
    · simp only [startLaw, toIdeal, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_bind', mean_pure', Join.lawWith_bind,
        lawWith_sample, lawWith_pure, mean_map, if_true, show decide (Stage.ideal ≠ Stage.early) = true from rfl]
      refine mean_mono _ fun a _ => (mean_comm ..).trans_le (mean_mono _ fun s _ => mean_mono _ fun r _ => ?_)
      cases e : true && decide ¬(φ.Good a.2.1 ∧ φ.Even a.2.2)
      · exact le _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, by simp, by simp⟩
      · exact (dead _ _ rfl).trans_le zero_le
  · cases x <;> simp only [Tries.Call.isOra, Bool.false_eq_true] at hx
    exact ⟨_, rfl, fun k => weigh_below rfl le_rfl⟩
  · cases x <;> simp only [toIdeal]
    case f => exact (hx rfl).elim
    case tries => trivial
    case load => trivial
    case deal => exact calls_ite (calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => trivial) trivial
    case bind =>
      split
      · exact calls_ite (calls_add (n := 0) (m := 0) (calls_each_zero fun _ => calls_call _ le_rfl) fun _ =>
          calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial) trivial
      · trivial
    case sign =>
      split
      · exact calls_add (n := 0) (m := 0) (calls_each_zero fun _ => calls_call _ le_rfl) fun _ => trivial
      · trivial
end Rime.Core.Single
