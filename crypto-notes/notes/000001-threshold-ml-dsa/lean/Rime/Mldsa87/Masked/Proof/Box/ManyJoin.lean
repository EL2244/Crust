import Rime.Mldsa87.Masked.Proof.Box.ManyJoinBind
open Common.Hop Rime.Mldsa87.MaskedForm.Core.Join
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Function Shared.Games Common Rime.Mldsa87.MaskedForm.Core.Join Finset
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {tries : ℕ} (G : Bytes → Out)
theorem Fits.see {c : Content ρ W} {e x a i} (f : Fits c e x a) (hi : i ∈ c.honest) (b : Bool) :
    Fits { c with signed := insert i c.signed, spoilt := b } e x (Join.see (c.rank i) a) := by
  obtain ⟨j, rfl⟩ := member_of c hi
  unfold Join.see
  split_ifs with z
  · refine { f with seen := fun hp => ?_ }
    rw [image_insert]; exact congrArg (insert (c.rank (c.member j))) (f.seen hp)
  · exact { f with seen := fun hp => (z ⟨hp, by rw [rank_member, f.len]; exact j.2⟩).elim }
theorem keeps_sign (m i c₀) : Keeps C' tries G (.sign m i c₀) := by
  intro s k t F F' h dead le
  simp only [toIdeal, staged]
  rcases e : s.contents[m]? with _ | c
  · have : k.contents[m]? = none := by
      have hn : k.contents.length = _ := h.len
      rw [List.getElem?_eq_none_iff] at e ⊢; omega
    simp only [this, fixed_pure, lawWith_pure, mean_pure']; exact le _ _ _ h
  obtain ⟨c', n, e', same, fits⟩ := h.each m c e
  have e'' : k.contents[m]? = some (c', n) := e'
  simp only [e'', same.bound, same.signed]
  rcases hw : c.w i with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, fixed_pure, lawWith_pure, mean_pure']; exact le _ _ _ h
  have hi : i ∈ c.honest := same.member i (by simp [hw])
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1
    (h.full (List.ne_nil_of_length_pos (by have := (List.getElem?_eq_some_iff.1 e).1; omega)) i (mem_sdiff.1 hi).2)
  have hE' : s.shares i = some (Join.fill C' s.k.s i E) := by rw [h.shares]; exact congrArg (Option.map _) hE
  by_cases z : i ∈ c.signed
  · simp only [hE', z, decide_true, not_true_eq_false, and_false, if_false, fixed_pure, lawWith_pure, mean_pure']; exact le _ _ _ h
  have none : c'.plan.isNone = c.plan.isNone := by rw [← Option.not_isSome, same.plan, Option.not_isSome]
  have same' : Same { c with signed := insert i c.signed, spoilt := c.plan.isNone }
      { c' with signed := insert i c.signed, spoilt := c'.plan.isNone } :=
    { same with spoilt := none, signed := rfl, signers := insert_subset hi same.signers, clean := fun a b => by simp_all }
  simp only [hE', z, decide_false, not_false_eq_true, Option.isSome_some, and_self, if_true, fixed_map, Join.lawWith_map, mean_map]
  have picks := same.picks
  rcases hp : c.plan with _ | p <;> rcases hp' : c'.plan with _ | p' <;> rw [hp, hp'] at picks same' <;> try cases picks
  · simp only [flag, reduceCtorEq, if_false, fixed_map, fixed_sample, Join.lawWith_map, lawWith_sample, mean_map]
    refine mean_mono _ fun f _ => le _ _ _ ?_
    have b := h.change (set := s.set) (n' := n) (l := t.atts) e e' same' (by simp) (by simp [hp]) (by simp) (fun _ _ _ => rfl) nofun
    exact { b with next := h.next, set := h.set }
  · obtain ⟨l, q, hl, hl'⟩ := peeks_plain (F := fr W tries) G (fun j : Fin ρ.K => n + j) (fun a b h => Fin.ext (by simpa using h))
      (c.rank i) t
    rw [Join.lawWith_map, same.rank, q]
    simp only [fixed_pure, mean_pure', mean_map]
    have b := h.change (set := s.set) (n' := n) (l := l) e e' same' (by simpa [hp] using hl) (by simp) (by simp [hp])
      (fun j _ a => by rw [hl', if_neg fun ⟨j', g⟩ => a (by simp [hp]) j' g]) fun p₀ hp₀ j => by
        obtain rfl := Option.some.inj hp₀
        obtain ⟨a, g, f⟩ := fits p hp j
        exact ⟨_, by rw [hl', if_pos ⟨j, rfl⟩]; exact congrArg (Option.map _) g, hp ▸ f.see hi _⟩
    refine le_of_le_of_eq (le _ _ _ ?_) (congrArg F' (congrArg (fun r => (some r, _)) (funext fun j => ?_)))
    · exact { b with next := h.next.trans hl.symm, set := h.set }
    obtain ⟨a, g, f⟩ := fits p hp j
    have g : t.atts[n + j]? = some a := g
    have f' := f.see hi false
    rw [g, show (p' j).1 = (p j).1 from congrFun (Option.some.inj picks) j, same.rest, f.flags, Option.bind_some, f.pick]
    rcases hy : a.pick with _ | y
    · simp [peeked, hy, f.out]
    · obtain ⟨r, rfl⟩ := member_of c hi
      have c₀ : a.pick.isSome ∧ c.rank (c.member r) < a.coins.length := ⟨by simp [hy], by rw [rank_member, f.len]; exact r.2⟩
      have sh := f'.shown (insert_subset hi same.signers) (by unfold see; split_ifs; exact c₀.1)
      simp only [peeked, if_pos c₀, Option.isSome_some, if_true, Option.map_some, Option.getD_some, Option.bind_some, sh,
        Content.Released, Option.mem_def, Option.some.injEq, exists_eq_left']
      split_ifs with x x' x'
      · rw [f.out, hy]; rfl
      · exact (x' x).elim
      · exact (x x').elim
      · rfl
theorem keeps_all (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) {φ : Figures} {y top} (H : φ.HoldsMasked ρ y top) (x) : Keeps C' tries G x := by
  cases x with
  | bind m i off => exact keeps_bind G ht hC H m i off
  | sign m i c => exact keeps_sign G m i c
  | f y =>
    intro s k t F F' h dead le
    have hg : t.g = some s.k.g := h.g
    have hs : t.set = s.set := h.set
    simp only [toIdeal, staged, Join.lawWith_map, fixed_map, mean_map]
    rw [lawWith_call]
    simp only [Join.box, Core.answer, fixed_map, mean_map, hg, hs]
    exact mean_mono _ fun r _ => le _ _ _ h
  | tries =>
    intro s k t F F' h dead le
    have ha : k.asked = s.asked := h.asked
    have hr : k.r = s.k.r := h.r
    simp only [toIdeal, staged, fixed_pure, lawWith_pure, mean_pure', ha, hr]
    refine le _ _ _ ?_; exact { h with asked := rfl, r := rfl }
  | deal img =>
    intro s k t F F' h dead le
    have ha : k.asked = s.asked := h.asked
    have hd : t.dealt = _ := h.dealt
    have hs : t.star = _ := h.star
    simp only [toIdeal, staged, deal, fixed_pure, mean_pure', ha]
    by_cases a : s.asked
    · rw [if_pos a, Join.lawWith_map, mean_map, lawWith_call]
      rcases e : s.img with _ | key
      · simp only [Join.box, Core.answer, fixed_pure, mean_pure', hd, hs, e, a, Option.map_none, and_self, if_true]
        refine le _ _ _ ?_
        refine { h with asked := rfl, star := rfl, dealt := ?_, dealt' := rfl, had := nofun }
        simp only [Option.map_some, sum_update_of_mem (mem_univ C'), sdiff_singleton_eq_erase]
      · simp only [Join.box, Core.answer, fixed_pure, mean_pure', hd, e, Option.map_some, reduceCtorEq, and_false, if_false]
        refine le _ _ _ ?_; exact { h with asked := rfl, dealt' := by simp [e] }
    · rw [if_neg a, if_neg fun c => a c.1, lawWith_pure, mean_pure']; exact le _ _ _ h
  | load i E =>
    intro s k t F F' h dead le
    have hd : k.dealt = s.img.isSome := h.dealt'
    have hs : s.shares i = none ↔ k.shares i = none := by rw [h.shares]; exact Option.map_eq_none_iff
    simp only [toIdeal, staged, load, fixed_pure, lawWith_pure, mean_pure', hd, hs]
    rcases e : s.img with _ | img
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false]; exact le _ _ _ h
    simp only [Option.isSome_some, true_and]
    by_cases a : i ∉ W.C ∧ k.shares i = none
    · rw [if_pos a, if_pos a]
      have z : s.contents = [] := by_contra fun z => by have := h.full z i a.1; rw [a.2] at this; cases this
      refine (ite_eq_or_eq _ _ _).elim (fun q => q.symm ▸ le _ _ _ ?_) fun q => q.symm ▸ (dead _ _ rfl).trans_le zero_le
      refine { h with
        dealt := e ▸ h.dealt, dealt' := rfl, shares := funext fun j => ?_, had := nofun, full := fun q => (q z).elim
        each := fun m c q => by simp [z] at q }
      by_cases q : j = i
      · subst q; simp [Join.fill]
      · simp [update_of_ne q, h.shares]
    · rw [if_neg a, if_neg a]; exact le _ _ _ h
  | start S mu =>
    intro s k t F F' h dead le
    have hn : k.contents.length = s.contents.length := h.len
    have hs (i) : (s.shares i).isSome = (k.shares i).isSome := by rw [h.shares]; exact Option.isSome_map
    simp only [toIdeal, staged, start, fixed_pure, lawWith_pure, mean_pure', hn, hs]
    split_ifs with a
    · exact le _ _ _ (h.start S mu a.1 a.2)
    · exact le _ _ _ h
theorem stays (x : Sums.Call ρ W) (s : State ρ W (Content ρ W)) (d : s.lost = true) :
    ∀ r ∈ (fixed (V := fun _ => Out) G (staged C' .peeled x s)).support, r.2.lost = true := by
  have still {β : Type} (a : β × State ρ W (Content ρ W)) (h : a.2.lost = true) :
      ∀ r ∈ (fixed (V := fun _ => Out) G (pure a)).support, r.2.lost = true := fun r hr =>
    (PMF.mem_support_pure_iff _ _).1 hr ▸ h
  have maps {β γ : Type} (p : P β) (f : β → γ) (s' : State ρ W (Content ρ W)) (h : s'.lost = true) :
      ∀ r ∈ (fixed (V := fun _ => Out) G ((fun b => (f b, s')) <$> p)).support, r.2.lost = true := fun r hr => by
    rw [fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
  cases x <;> simp only [staged, d, not_true_eq_false, false_and, if_false]
  case f => exact maps _ id _ d
  case tries => exact still _ rfl
  case deal => exact still _ (by unfold deal; split_ifs <;> exact d)
  case load => exact still _ (by unfold load; split <;> (try dsimp only) <;> (try split_ifs) <;> first | exact d | rfl)
  case start => exact still _ (by unfold start; split_ifs <;> exact d)
  case bind => split <;> exact still _ d
  case sign =>
    split
    · split
      · exact maps _ id _ rfl
      · exact still _ d
    · exact still _ d
theorem joins (T : Tools) : Joins := by
  intro ρ W C' φ y top B weak ht hC H
  refine ⟨fun tries => ?_, fun v hv => bounds (lf := (toIdeal C').first) (lh := (toIdeal C').host) T
    ⟨0, 0, false, false, fun _ => none, [], 0⟩ _ _ (fun x s hx => ?_)
    (fun i => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial) (fun x s hx => ?_) B v hv⟩
  · refine through (lf := (toIdeal C').first) (lh := (toIdeal C').host) T (Rel C') (·.lost = true) (fun g a s d => ?_)
      (fun g => stays g) (fun g a s u h => ?_) (fun g x s u F F' h a b => (keeps_all (tries := tries) g ht hC H x s u.1 u.2 F F' h a b).trans_eq
        (mean_map ..).symm) (fun g F F' dead le => ?_) B
    · unfold ending; rcases s.img with _ | t
      · exact PMF.pure_apply_of_ne _ _ nofun
      · rw [Option.elim_some, fixed_map]; exact map_none _ fun r => by simp [d]
    · have hd : u.2.dealt = _ := h.dealt
      simp only [ending, Core.ending, hd, h.g, h.set, h.rho, h.A]
      rcases s.img with _ | t
      · exact le_rfl
      · simp only [Option.elim_some, Option.map_some, fixed_map]
        refine map_le _ fun r => ?_
        simp only [decide_eq_true_eq, h.lost]
        exact fun ⟨_, x, a, b⟩ => ⟨nofun, x, a, h.wins b⟩
    · simp only [first, startLaw, toIdeal, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_bind', mean_pure', Join.lawWith_bind,
        lawWith_sample, lawWith_pure, mean_map, if_true]
      refine mean_mono _ fun a _ => (mean_comm ..).trans_le (mean_mono _ fun s _ => mean_mono _ fun r _ => ?_)
      cases e : true && decide ¬(φ.Good a.2.1 ∧ φ.Even a.2.2)
      · exact le _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun z => (z rfl).elim, rfl, rfl,
          Nat.zero_le _, rfl, by simp, by simp, by simp, by simp⟩
      · exact (dead _ _ rfl).trans_le zero_le
  · cases x <;> simp only [Sums.Call.isOra, Bool.false_eq_true] at hx
    exact ⟨_, rfl, fun k => weigh_below rfl le_rfl⟩
  · have map {β γ : Type} {p : Prog (Call ρ.t ⊕ Empty) (Two Call.Reply Nothing) β} (f : β → γ)
        (h : Law.Calls (onBelow Call.isOra) p 0) : Law.Calls (onBelow Call.isOra) (f <$> p) 0 :=
      calls_add (n := 0) (m := 0) h fun _ => trivial
    cases x <;> simp only [toIdeal]
    case f => exact (hx rfl).elim
    case tries => trivial
    case load => trivial
    case start => trivial
    case deal => exact calls_ite (map _ (calls_call _ le_rfl)) trivial
    case bind =>
      split
      · exact calls_ite (calls_ite (calls_add (n := 0) (m := 0) (calls_each_zero fun _ => calls_call _ le_rfl)
          fun _ => trivial) (map _ (calls_sample _))) trivial
      · trivial
    case sign =>
      split
      · refine calls_ite (map _ ?_) trivial
        split
        · exact map _ (calls_each_zero fun _ => calls_call _ le_rfl)
        · exact map _ (calls_sample _)
      · trivial
end Rime.Mldsa87.MaskedForm.Core.Many
