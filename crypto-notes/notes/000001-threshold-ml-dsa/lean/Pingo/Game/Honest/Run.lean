import Pingo.Game.Honest.Block

/-! # Pingo, an honest run: all blocks, and the whole run -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {Y : Crew Γ} {w w' : World Γ} {x : Ready Γ} {z : Ideal Γ} {b : Serial} {s : Pair}

theorem called_none {u : Opened Γ} (h : u.called x b = none) (k : Serial) : ¬ u.Callable x b k := fun c => by
  obtain ⟨k', e⟩ := Finset.min_of_mem (s := {k | u.Callable x b k}) (a := k) (by simpa using c)
  have m : u.Callable x b k' := by simpa using Finset.mem_of_min e
  rw [Opened.called, e] at h
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 m.1
  replace h : (u.pick k').map (k', ·) = none := h
  rw [hc] at h; cases h
theorem called_some {u : Opened Γ} {y} (h : u.called x b = some y) : u.pick y.1 = some y.2 ∧ u.Callable x b y.1 := by
  obtain ⟨k, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hc, by simpa using Finset.mem_of_min e⟩
namespace Crew
theorem Store.sound (h : Y.Store w) (h' : Y.Store w') (q : (Y.E w s).Sound Y.J) : (Y.E w' s).Sound Y.J :=
  fun n => by simpa only [h.part, h'.part] using q n
theorem ends_move (f : Y.Fleet x z w) (f' : Y.Fleet x z w') (att : ∀ j, (Y.V w' j).att b = (Y.V w j).att b) {t : Tried Γ}
    (h : (Y.E w s).Ends Y.J x b t) : (Y.E w' s).Ends Y.J x b t := by
  have p n j : (Y.E w' s).part Y.J n j = (Y.E w s).part Y.J n j := by rw [f.store.part, f'.store.part]
  obtain ⟨st, z', bg⟩ := w'
  obtain rfl : z' = w.z := f'.z.trans f.z.symm
  have opens {k u a} (h : (Y.E w s).Opens Y.J x b k u a) : (Y.E ⟨st, w.z, bg⟩ s).Opens Y.J x b k u a :=
    ⟨fun i => (congrFun (att _) k).trans (h.kept i), fun i => by rw [p]; exact h.drawn i, h.sum, h.pick, h.choice, h.sent, h.window⟩
  cases t with
  | fault => exact h
  | missed u => exact fun k hk => ⟨(h k hk).1.imp fun _ => opens, (h k hk).2⟩
  | refused u k c π =>
    obtain ⟨c, a, o, n, e⟩ := h
    exact ⟨c, a, opens o, n, fun i q => by unfold End.Excused; rw [p]; exact e i q⟩
  | answered u k c v =>
    obtain ⟨c, a, o, e⟩ := h
    exact ⟨c, a, opens o, e.toTies, e.checks, e.keys, e.accepts⟩
variable (fit : Y.J.Fit Y.C) (key : Y.p.key.2 = image Y.p.key.1.2 s) (coins : x.coins = z.coins x.pid Y.J.L)
  (κ : ∀ j, (x.m j).kappa = (Y.X j).kappas z.tapes x.pid)
include fit key coins κ
theorem can_one (f : Y.Fleet x z w) (sound : (Y.E w s).Sound Y.J) (hb : b < Y.J.L.blocks) (fresh : Y.Fresh x z b w) {t : Tried Γ}
    (h : Can Y.rel (Y.J.block Y.p x b) w t w') : Y.Fleet x z w' ∧ Y.Frame b w w' ∧ (Y.E w' s).Ends Y.J x b t := by
  obtain ⟨o, w₁, c₁, c₂⟩ := can_bind.1 h
  obtain ⟨f₁, F₁, u, y, r, rfl, sc⟩ := can_opening fit.1.2.1 f hb fresh c₁
  rw [Option.elim_some] at c₂
  rcases e : u.called x b with _ | c <;> rw [e] at c₂
  · obtain ⟨rfl, rfl⟩ := can_pure.1 c₂
    exact ⟨f₁, F₁, fun k hk => ⟨let ⟨a, d, kept⟩ := sc.drawn hk; ⟨a, d.opens fit.1.2.1 f₁ hb hk coins kept⟩, called_none e k⟩⟩
  · obtain ⟨p, q⟩ := called_some e
    obtain ⟨f₂, F₂, n⟩ := can_closing fit f₁ key (f.store.sound f₁.store sound) hb coins κ sc
      ⟨by_contra fun n => by simp [sc.none _ n] at p, p, q⟩ c₂
    exact ⟨f₂, F₁.trans F₂, n⟩
theorem can_all {l : List Serial} (nd : l.Nodup) (f : Y.Fleet x z w) (sound : (Y.E w s).Sound Y.J)
    (fresh : ∀ b ∈ l, b < Y.J.L.blocks ∧ Y.Fresh x z b w) {r : List (Serial × Tried Γ)} (h : Can Y.rel (Y.J.blocks Y.p x l) w r w') :
    Y.Fleet x z w' ∧ (∀ b ∉ l, ∀ j, (Y.V w' j).att b = (Y.V w j).att b) ∧ (∀ t ∈ r, (Y.E w' s).Ends Y.J x t.1 t.2) ∧
      r.map (·.1) <+: l ∧ (r.map (·.1) = l ∨ ∃ t ∈ r, (Y.J.signature Y.p t.1 t.2).isSome) := by
  induction l generalizing w r with
  | nil => obtain ⟨rfl, rfl⟩ := can_pure.1 h; exact ⟨f, fun _ _ _ => rfl, by simp, by simp, .inl rfl⟩
  | cons b l ih =>
    obtain ⟨t, w₁, c₁, c₂⟩ := can_bind.1 h
    obtain ⟨hb, fr⟩ := fresh b List.mem_cons_self
    obtain ⟨f₁, F₁, n⟩ := can_one fit key coins κ f sound hb fr c₁
    have off b' (e : b' ∉ b :: l) : b' ≠ b := fun e' => e (e' ▸ List.mem_cons_self)
    split_ifs at c₂ with sg
    · obtain ⟨rfl, rfl⟩ := can_pure.1 c₂
      exact ⟨f₁, fun b' e j => (F₁ j).1 b' (off b' e), by simpa using n, by simp, .inr ⟨_, List.mem_singleton_self _, sg⟩⟩
    · obtain ⟨r', c₃, rfl⟩ := can_map.1 c₂
      obtain ⟨nb, nd⟩ := List.nodup_cons.1 nd
      obtain ⟨f₂, att, e, p, q⟩ := ih nd f₁ (f.store.sound f₁.store sound) (fun b' m => by
        have n' : b' ≠ b := fun e => nb (e ▸ m)
        obtain ⟨h₁, h₂⟩ := fresh b' (List.mem_cons_of_mem _ m)
        exact ⟨h₁, fun j => by rw [(F₁ j).2 b' n']; exact (h₂ j).off (F₁ j).1 n'⟩) c₃
      refine ⟨f₂, fun b' e j => (att b' (fun m => e (List.mem_cons_of_mem _ m)) j).trans ((F₁ j).1 b' (off b' e)),
        List.forall_mem_cons.2 ⟨ends_move f₁ f₂ (att b nb) n, e⟩, by simpa using p, q.imp (by simp) ?_⟩
      exact fun ⟨t, m, k⟩ => ⟨t, List.mem_cons_of_mem _ m, k⟩
omit coins κ
theorem can_coordinate (st : Y.Store w) (fresh : ∀ i n, ¬ w.begun i n) (none : ∀ p i, w.z.passed p Y.J.L i = none)
    (sound : (Y.E w s).Sound Y.J) {r : Report Γ} (h : Can Y.rel (Y.J.coordinate Y.p) w r w') : (Y.E w' s).Good Y.J r := by
  obtain ⟨made, w₁, c₁, c₂⟩ := can_bind.1 h
  obtain ⟨b₁, m⟩ := can_pool fit st fresh none c₁
  have s₁ := st.next c₁
  cases made with
  | fault => exact m.elim
  | unfit pid m' =>
    obtain ⟨rfl, rfl⟩ := can_pure.1 c₂
    exact ⟨⟨m.1, fun j e => let ⟨n, t, a, b, c⟩ := m.2 j e; ⟨n, t, a, b, by rw [s₁.part]; exact c⟩⟩, .inl rfl,
      fun _ e => by cases e⟩
  | ready x =>
    obtain ⟨_, w₂, r₂, c₃⟩ := can_bind.1 c₂
    obtain ⟨z₂, -, -, p₂⟩ := can_round injective_id (I := Eq) (fun _ => rfl) (fun _ _ _ => Eq.trans)
      (Step := fun j _ q _ => q.desk.pool = (w₁.st (Y.J.L.S j)).desk.pool ∧ q.vault = (w₁.st (Y.J.L.S j)).vault ∧
        q.desk.approved 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg)) (fun _ _ _ _ _ _ => id) (fun _ _ => b₁ _)
      (fun j z o q z' _ k => by
        rw [← (s₁ (Y.J.L.S j)).1] at k
        obtain ⟨a, -, -, b⟩ := can_approve fit.2.2.2.2.2 k
        exact ⟨a.symm, b⟩) r₂
    choose _ _ pool vault ok using p₂
    have B j : Y.B w₂ j = Y.B w₁ j := by simp only [Crew.B]; rw [show (w₂.st (Y.J.L.S j)).desk.pool = _ from pool j]
    have V j : Y.V w₂ j = Y.V w₁ j := congrFun (vault j) 0
    obtain ⟨r', c₄, rfl⟩ := can_map.1 c₃
    obtain ⟨f, -, e⟩ := can_all (z := w₁.z) fit key m.1 (fun j => (m.2 j).1)
      (List.nodup_ofFn.2 (Fin.castLE_injective _))
      ⟨z₂.symm, s₁.next r₂, ok, fun j => by rw [B]; exact (congrFun (pool j) 0).trans (m.2 j).2.1⟩
      (st.sound (s₁.next r₂) sound) (fun b hb => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb
        exact ⟨k.2, fun j => by rw [B, V]; exact (m.2 j).2.2 _ k.2⟩) c₄
    exact ⟨m.1.trans (by rw [← f.z]), .inr ⟨x, rfl⟩, fun _ e' => by cases e'; exact e⟩
end Crew

/-- A run is dealt, and it is good for each key with its public image that meets the premises. -/
theorem run_good {J : Job Γ} {C g} (fit : J.Fit C) {r} (hr : r ∈ (fixed g (J.run C)).support) :
    (∃ d ∈ Γ.deal.support, (End.of g r d.1).Dealt d) ∧ ∀ s : Pair, r.2.log.pub.key.2 = image r.2.log.pub.key.1.2 s →
      (End.of g r s).Sound J → (End.of g r s).Good J r.1.1 := by
  obtain ⟨a, d, hd, T, E, w, c, sh⟩ := can_world hr
  let Y : Crew Γ := ⟨g, C, J, ⟨(a, image a.2 d.1), d.2.1⟩, d.2.2⟩
  have st : Y.Store w := Crew.Store.next (fun _ => ⟨rfl, rfl⟩) c
  have p : r.2.log.pub = Y.p := sh.pub
  have e s : End.of g r s = Y.E w s := by
    rw [End.of, p, ← show w.z = r.2.shared from sh.z, ← show w.st = _ from funext sh.st]
  refine ⟨⟨d, hd, e _ ▸ ⟨rfl, rfl, rfl, fun i => (st i).2⟩⟩, fun s key => e s ▸ fun sound => ?_⟩
  exact Crew.can_coordinate (Y := Y) fit (p ▸ key) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => id) (fun _ _ => rfl)
    (st.sound (fun _ => ⟨rfl, rfl⟩) sound) c
theorem completes_proof : Completes := fun _ _ _ _ fit _ hr =>
  let ⟨⟨d, hd, e⟩, good⟩ := run_good fit hr
  ⟨d, hd, e, good _ e.2.1⟩
end Pingo.Honest
