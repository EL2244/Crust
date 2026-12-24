import Flurry.Proof.KeepBudget
import Common.MLDSA
import Common.Basic
import Common.Prog
/-! # Keeping: the property `Sound` starts true, lasts and gives `Mem.Inv` -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Budget Flurry.Paths
variable {G : Setting} {s s' : Mem G}

theorem sound_empty : (Mem.empty : Mem G).Sound := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ => inv_start⟩ <;> simp [Mem.empty]
theorem Mem.Sound.whole (h : s.Sound) {κ k l} (hk : s.keys κ = some k) (c : k.checked) (r : 0 < k.budget l) :
    ∀ j ∈ k.D \ G.C, s.Opened k.kid j := (h.1.whole_iff hk).1 ((h.2.2 k.kid l).whole κ _ (Mem.proc_some hk) c r)
theorem Mem.Base.bound_mem (h : s.Base) {ct i kid l} (b : s.Bound ct i) (e : ct.kid = kid) : (i, ct) ∈ (s.proj kid l).bound := by
  obtain ⟨r, msg, x⟩ := b
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨x, decide_eq_true ((h.revealed.2 i r msg ct x).1.symm.trans e)⟩, rfl⟩
theorem Mem.Sound.inv (hC : #G.C < G.T) (h : s.Sound) : s.Inv := by
  refine ⟨h.1.offers, h.1.keys, h.1.tokens, h.1.opened, h.1.finished, h.1.vouched, h.1.revealed, h.1.answered, h.1.invited,
    fun κ k l hk => h.whole hk, h.2.1.sums, h.2.1.made, h.2.1.agreed, h.2.1.backed, h.2.1.charged, ?_⟩
  rintro (l | ⟨κ, k, hk, F, w, j, hF, hw, hc, lt⟩)
  · exact h.1.loose l
  · have := (h.2.2 k.kid j).bounded hC w ⟨hw, fun x m => by
        obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; exact hc y (List.mem_filter.1 u).1⟩ F fun ct m =>
      ⟨(hF ct m).2.1, fun i hi => h.1.bound_mem ((hF ct m).2.2 i hi) (hF ct m).1⟩
    have e : (s.board k.kid).B = k.row.B := congrArg (fun D => (G.row #D).B) (h.1.board_key hk)
    exact absurd (e ▸ this) (not_le.2 lt)
theorem Mem.Sound.move (hC : #G.C < G.T) (hP : 0 < G.P) (h : s.Sound) (m : Moves s s') : s'.Sound := by
  have b := h.1
  have c := h.2.1
  cases m with
  | same => exact h
  | name p => exact ⟨b.aside _ _ _, ⟨c.1, c.2, c.3, c.4, c.5⟩, h.2.2⟩
  | offer grp i sent hi =>
    refine ⟨b.grow (tok := s.tokens) (fun o a x => ?_) (fun _ _ => rfl) fun a x => by simp [b.fresh_tokens] at x,
      ⟨c.1, c.2, c.3, c.4, c.5⟩, h.2.2⟩
    rcases upd_some x with ⟨rfl, e⟩ | ⟨_, e⟩
    · cases e; exact .inr ⟨rfl, hi, b.fresh_tokens⟩
    · exact .inl e
  | commit κ k cm sw hk =>
    refine ⟨b.grow (off := s.offers) (fun o a x => .inl x) (fun n e => update_of_ne e ..) fun a x => ?_,
      ⟨c.1, c.2, c.3, c.4, c.5⟩, h.2.2⟩
    rw [update_self] at x; cases x; exact ⟨rfl, k, hk⟩
  | drop τ => exact ⟨b.drop τ, ⟨c.1, c.2, c.3, c.4, c.5⟩, h.2.2⟩
  | answer τ a ct k e ha hc hk =>
    obtain ⟨-, -, -, -, -, a6, -, a8⟩ := b.keys _ k hk
    obtain ⟨-, x, hx, t⟩ := b.tokens τ a ha
    rw [hk] at hx; cases hx
    obtain ⟨t1, -, -, -, -, t6, t7, -⟩ := t ct hc
    refine ⟨((b.answer ha hc hk).rekey hk k.done k.checked _ k.nu s.finished s.vouched s.given (fun _ x => x) a6 id a8
        b.finished b.vouched b.given).aside _ _ _,
      c.rekey hk rfl rfl rfl rfl id .inl (fun _ _ _ _ m => m) (congrArg (_ :: ·) c.charged), fun kid l =>
      sound_rekey hC hP h hk rfl rfl rfl rfl (fun kid n => ⟨rfl, rfl, ?_⟩) (.answer a.key ct (G.load e l))
        ⟨_, Mem.proc_some hk, b.bound_mem t6 t1, fun _ x m z => ?_⟩ ?_⟩
    · simp [Mem.proj, List.filter_cons_of_neg, t1, Ne.symm n]
    · obtain ⟨y, u, rfl⟩ := List.mem_map.1 m
      exact t7 (c.charged ▸ List.mem_map.2 ⟨y, (List.mem_filter.1 u).1, z⟩)
    · simp only [Budget.next, Mem.proc_some hk, Option.elim_some]; simp [Mem.proj, State.put, Key.proc, t1, cost, Mem.board]
  | agree κ k j hk hm =>
    obtain ⟨-, -, -, -, -, -, ⟨e, m, -⟩, -⟩ := b.keys κ k hk
    refine ⟨⟨b.offers, b.keys, b.tokens, b.opened, b.finished, b.vouched, b.revealed, b.answered, b.invited,
      List.forall_mem_cons.2 ⟨⟨_, e, m⟩, b.given⟩, b.loose⟩, ⟨c.1, c.2, fun _ _ _ _ x => ?_, c.4, c.5⟩, h.2.2⟩
    rcases List.mem_cons.1 x with z | x
    · cases z; exact ((c.made κ k hk).2 hm).1
    · exact c.agreed _ _ _ _ x
  | vouch κ k d hk hd hm hc =>
    refine ⟨⟨b.offers, b.keys, b.tokens, b.opened, b.finished, fun i r m => ?_, b.revealed, b.answered, b.invited, b.given,
      b.loose⟩, ⟨c.1, c.2, c.3, fun i r m => ?_, c.5⟩, h.2.2⟩ <;> rcases List.mem_cons.1 m with e | m
    · cases e; exact ⟨_, _, (b.keys κ k hk).2.2.2.2.2.2.2 d hd⟩
    · exact b.vouched i r m
    · cases e; exact ⟨k.sum, ((c.made κ k hk).2 hm).2 hc⟩
    · exact c.backed i r m
  | «open» o e a kid sum ha h1 h2 h3 h4 h5 g =>
    obtain ⟨a1, a2, a3, a4⟩ := b.offers o a ha
    have b' := (b.newKey
      (k := ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩)
      (off := update s.offers o none) (op := (a.i, kid, e) :: s.opened) a3 a4 le_rfl a1
      (fun p x y => by
        rcases upd_some y with ⟨_, z⟩ | ⟨n, z⟩
        exacts [(nomatch z), ⟨z, n⟩])
      (List.subset_cons_self ..)
      ⟨a2, h2, h3, by simp, ⟨e, List.mem_cons_self, ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩, by simp⟩
      ⟨h5, List.nodup_cons.2 ⟨fun m => by
          obtain ⟨x, y, z⟩ := List.mem_map.1 m
          exact (g x y (Prod.ext_iff.1 z).2).2 (Prod.ext_iff.1 z).1, b.opened.2.1⟩,
        fun x hx y hy z => by
          rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
          exacts [rfl, (g y hy z.symm).1.symm, (g x hx z).1, b.opened.2.2.1 x hx y hy z],
        List.forall_mem_cons.2 ⟨⟨a2, h2, h3⟩, b.opened.2.2.2⟩⟩ b.invited).aside s.named ((a.i, kid, sum) :: s.sums) s.charged
    refine ⟨b', ⟨congrArg (_ :: ·) c.sums, fun κ k x => ?_, fun _ _ _ _ x => List.mem_cons_of_mem _ (c.agreed _ _ _ _ x),
      fun i r x => (c.backed i r x).imp fun _ y j hj => List.mem_cons_of_mem _ (y j hj), c.charged⟩,
      sound_open hC hP h ha h2 g b' rfl rfl rfl rfl rfl rfl⟩
    rcases upd_some x with ⟨-, z⟩ | ⟨-, z⟩
    · cases z; exact ⟨fun _ => rfl, fun _ => ⟨List.mem_cons_self, fun n => nomatch n⟩⟩
    · exact (c.made κ k z).imp id fun y m => ⟨List.mem_cons_of_mem _ (y m).1, fun n j hj => List.mem_cons_of_mem _ ((y m).2 n j hj)⟩
  | enter grp i r ds v nu h1 h2 h3 h4 h5 =>
    obtain ⟨e, m, g⟩ := b.finished i grp r ds h4
    refine ⟨b.newKey (off := s.offers) (op := s.opened) b.fresh_keys b.fresh_tokens (Nat.le_succ _) (Nat.lt_succ_self _)
      (fun o a x => ⟨x, (b.offers o a x).1.ne⟩) (fun _ x => x) ⟨h1, h2, h3, by simp, ⟨e, m, g, by simp⟩, ?_⟩ b.opened
      (List.nodup_cons.2 ⟨h5, b.invited⟩), ⟨c.1, fun κ k x => ?_, c.3, c.4, c.5⟩,
      sound_enter hC hP h ⟨e, m⟩ h5 (fun _ => rfl) _⟩
    · rintro _ ⟨⟩; exact h4
    · rcases upd_some x with ⟨-, z⟩ | ⟨-, z⟩
      · cases z; exact ⟨fun n => (nomatch n), fun n => nomatch n⟩
      · exact c.made κ k z
  | finish κ k pk v hk hd =>
    obtain ⟨-, -, -, -, -, -, ⟨e, m, g, -⟩, -⟩ := b.keys κ k hk
    refine ⟨b.rekey hk _ k.checked k.budget k.nu _ s.vouched s.given (List.subset_cons_self ..) (by simp) (by simp) ?_
      (fun i grp r ds x => ?_) (fun i r x => let ⟨grp, ds, y⟩ := b.vouched i r x; ⟨grp, ds, List.mem_cons_of_mem _ y⟩) b.given,
      c.rekey hk rfl rfl rfl rfl (fun _ => hd) .inl (fun _ _ _ _ m => m) c.charged,
      fun kid l => inv_of (h.2.2 kid l) ?_ rfl rfl rfl rfl rfl⟩
    · rintro _ ⟨⟩; exact List.mem_cons_self
    · rcases List.mem_cons.1 x with z | x
      · cases z; exact ⟨e, m, g⟩
      · exact b.finished i grp r ds x
    · funext p
      by_cases z : p = κ
      · subst z; simp [Mem.proj, Mem.proc, hk, Key.proc]
      · simp [Mem.proj, Mem.proc, update_of_ne z]
  | check κ k d hk hd hm w =>
    have all (j) (hj : j ∈ k.D \ G.C) : (j, k.kid, k.sum) ∈ s.sums := by
      by_cases e : j = k.i
      · exact e ▸ ((c.made κ k hk).2 hm).1
      · exact c.agreed _ _ _ _ (w j (mem_erase.2 ⟨e, (mem_sdiff.1 hj).1⟩) (mem_sdiff.1 hj).2)
    exact ⟨b.rekey hk k.done true k.budget k.nu s.finished s.vouched s.given (fun _ x => x) (by simp [hd]) id
      (b.keys κ k hk).2.2.2.2.2.2.2 b.finished b.vouched b.given,
      c.rekey hk rfl rfl rfl rfl id (fun _ => .inr all) (fun _ _ _ _ m => m) c.charged, fun kid l =>
      sound_rekey hC hP h hk rfl rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (.check κ)
        ⟨_, Mem.proc_some hk, fun _ => (b.whole_iff hk).2 fun j hj => c.opened (all j hj)⟩
        (by simp only [Budget.next, Mem.proc_some hk, Option.elim_some]; rfl)⟩
  | give κ k j nu γ hk ck r =>
    obtain ⟨-, -, -, -, -, a6, ⟨e, m, -⟩, a8⟩ := b.keys κ k hk
    refine ⟨b.rekey hk k.done k.checked _ k.nu s.finished s.vouched _ (fun _ x => x) a6 id a8 b.finished b.vouched
      (List.forall_mem_cons.2 ⟨⟨_, e, m⟩, b.given⟩),
      c.rekey hk rfl rfl rfl rfl id .inl (fun _ _ _ _ m => by simpa using m) c.charged, fun kid l =>
      sound_rekey hC hP h hk rfl rfl rfl rfl (fun kid n => ⟨?_, rfl, rfl⟩) (.give κ j nu γ)
        ⟨_, Mem.proc_some hk, fun _ => ck, fun _ => r l⟩ ?_⟩
    · simp [Mem.proj, giftOf, Ne.symm n]
    · simp only [Budget.next, Mem.proc_some hk, Option.elim_some]; simp [Mem.proj, State.put, Key.proc, giftOf]
  | take κ k nu J γ hk hn g =>
    obtain ⟨-, -, -, -, -, a6, -, a8⟩ := b.keys κ k hk
    refine ⟨b.rekey hk k.done k.checked _ none s.finished s.vouched s.given (fun _ x => x) a6 id a8 b.finished b.vouched b.given,
      c.rekey hk rfl rfl rfl rfl id .inl (fun _ _ _ _ m => m) c.charged, fun kid l =>
      sound_rekey hC hP h hk rfl rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (.take κ J γ)
        ⟨_, Mem.proc_some hk, nu, hn, fun _ j hj => ?_⟩
        (by simp only [Budget.next, Mem.proc_some hk, Option.elim_some]; rfl)⟩
    exact List.mem_filterMap.2 ⟨_, g j hj, if_pos rfl⟩
  | reveal κ τ k d a msg ct hk hd ha h1 ck h2 h3 h4 h5 h6 h7 r g =>
    obtain ⟨-, -, -, -, -, a6, -, a8⟩ := b.keys κ k hk
    have w := h.whole hk ck ((charge_pos (peak_pos hP) _).trans_le (r 0))
    have b1 := b.bind (msg := msg) (l := s.loose ∨ ∃ j ∈ k.D \ G.C, ¬ s.Opened k.kid j) (h5 ▸ hk) hd ha h1 h2 h3 h4 h7 g w
      (by rintro (l | ⟨j, hj, n⟩); exacts [b.loose l, n (w j hj)])
    refine ⟨b1.rekey hk k.done k.checked _ k.nu s.finished s.vouched s.given (fun _ x => x) a6 id a8 b.finished b.vouched b.given,
      c.rekey hk rfl rfl rfl rfl id .inl (fun _ _ _ _ m => m) c.charged, fun kid l =>
      sound_rekey hC hP h hk rfl rfl rfl rfl (fun kid n => ⟨rfl, ?_, rfl⟩) (.reveal κ ct)
        ⟨_, Mem.proc_some hk, fun _ => ck, h2, fun _ => (b.board_key hk).symm ▸ h3, h4,
          fun _ => (cost_board ct).trans_le (r l)⟩ ?_⟩
    · simp [Mem.proj, List.filter_cons_of_neg, Key.vouch, Ne.symm n]
    · simp only [Budget.next, Mem.proc_some hk, Option.elim_some]; simp [Mem.proj, State.put, Key.proc, Key.vouch, cost, Mem.board]
theorem lasting (hC : #G.C < G.T) (hP : 0 < G.P) : Lasting (Mem.Sound (G := G)) :=
  ⟨sound_empty, fun _ _ _ c rho A x s h => leaves_mono (step_moves c rho A x s) fun _ m => h.move hC hP m,
    fun _ h => h.inv hC⟩
theorem keeping : Keeping := fun _ hC hP => ⟨_, lasting hC hP⟩
end Flurry
