import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyStale
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySound
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyAges
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyGood` at the constants of ML-DSA-87.
/-! # A pool that is ready and not sound needs a stale call, a hit or weak weights -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C} {Qr : ℕ} {x : Mid Γ} {s s₁ s' : St Γ} {g : Ghost Γ}

theorem gap_eq {P P' : Coins Γ} {q q' : Seat Γ} (l : Later P P') (dealt : P.shares ≠ none) (a : Ages q q') (st : 4 ≤ q.step) :
    gap P' q' = gap P q := by
  funext n; rw [gap, gap, l.total dealt, a.lam (by omega), a.links st]
theorem Common.later (hs : Seated C s) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') {T i id p} (hp : s.1.seats i id = some p)
    (st : 5 ≤ p.step) (k : Common C s g i id) : Common C s' (note C x s T g) i id := by
  obtain ⟨P, hP, all, zero⟩ := k
  obtain ⟨e₁, -, e₂, -⟩ := c.same
  obtain ⟨P', hP', l⟩ := h.grows.coins id P hP
  have D := hs.coins id P hP
  refine ⟨P', e₂ ▸ hP', fun m hm => ?_, fun q' hq' n hn => ?_⟩
  · obtain ⟨q, hq, a, b⟩ := all m (l.set ▸ hm)
    obtain ⟨q', hq', c⟩ := h.forth hs hq
    exact ⟨q', e₁ ▸ hq', a.trans c.step, by rw [(note_keeps g hq (by omega)).2.1, (note_keeps g hp (by omega)).2.1, b]⟩
  · obtain ⟨q, hq, a, -⟩ := all _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
    obtain ⟨q₁, hq₁, c⟩ := h.forth hs hq
    rw [e₁, l.last] at hq'
    cases hq₁.symm.trans hq'
    obtain ⟨P₁, hP₁, S⟩ := hs.seat _ id q hq
    cases hP.symm.trans hP₁
    rw [gap_eq l S.dealt c (by omega), l.last, (note_keeps g hq (by omega)).2.2]
    exact zero q hq n (c.size ▸ hn)
theorem Aims.later (hs : Seated C s) (h : Step C Qr x s s₁) {id τ} (k : Aims C s.1 s.2.1 id τ) : Aims C s₁.1 s₁.2.1 id τ := by
  obtain ⟨P, hP, q, hq, all, ex, e⟩ := k
  obtain ⟨P', hP', l⟩ := h.grows.coins id P hP
  have D := hs.coins id P hP
  obtain ⟨q₀, hq₀, st, -⟩ := all _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
  cases hq.symm.trans hq₀
  obtain ⟨q', hq', a⟩ := h.forth hs hq
  obtain ⟨P₁, hP₁, S⟩ := hs.seat _ id q hq
  cases hP.symm.trans hP₁
  refine ⟨P', hP', q', l.last ▸ hq', fun m hm => ?_, ?_⟩
  · obtain ⟨r, hr, b, c⟩ := all m (l.set ▸ hm)
    obtain ⟨r', hr', d⟩ := h.forth hs hr
    exact ⟨r', hr', b.trans d.step, by rw [d.own (by omega), a.lines (by omega), c]⟩
  · rw [gap_eq l S.dealt a st, a.size, a.seed (by omega), a.lines (by omega), l.set]; exact ⟨ex, e⟩
theorem Weak.later (hs : Seated C s) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') {K} (av : Avoids K s.2 s'.2) (k : Weak C s) :
    Weak C s' := by
  obtain ⟨id, τ, r, a, ⟨sd, seed, b₁, b₂, b₃⟩, z⟩ := k
  obtain ⟨e₁, -, e₂, -⟩ := c.same
  have gr := h.grows.trans c.grows
  refine ⟨id, τ, r, ?_, ⟨sd, seed, fun l hl => av.kept _ _ (b₁ l hl), gr.toss _ _ nofun b₂, gr.toss _ _ nofun b₃⟩, z⟩
  have := a.later hs h
  unfold Aims at this ⊢; rwa [e₁, e₂]
/-- A commitment in a list that all honest members hold gets no new preimage. -/
theorem Hold.early (hs : Seated C s) {t : LowSt Γ} (av : Avoids (Listed s.1) s.2 t) {id P L} (hP : s.2.1.coins id = some P)
    (k : Hold C s.1 id P.set L) {l a} (hl : l ∈ P.set) (e : t.sec.table ((0, id, l), 0, a) = some (L l).2.1) :
    s.2.sec.table ((0, id, l), 0, a) = some (L l).2.1 := by
  have D := hs.coins id P hP
  obtain ⟨q, hq, st, eq⟩ := k _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
  refine (av.table _ _ _ _ ⟨_, id, q, hq, l, .inl ⟨st, .inl (by rw [onSet_iff.1 eq l hl])⟩⟩ e).resolve_right fun ⟨n, m⟩ => ?_
  rcases hr : s.1.seats l id with _ | r
  · cases ((hs.empty l id hr).1 0).1.symm.trans m
  · obtain ⟨_, -, S⟩ := hs.seat l id r hr
    obtain ⟨r', hr', st', -⟩ := k l (mem_sdiff.2 ⟨hl, S.honest⟩)
    cases hr.symm.trans hr'
    exact absurd (S.names₀.1 n) (by omega)
theorem Opens.early {K} {t t' : LowSt Γ} (av : Avoids K t t') {h d y} (hd : d ∈ K) (k : Opens t'.sec h d y) : Opens t.sec h d y := by
  rcases k with k | ⟨a, k⟩
  · exact .inl (av.made _ _ _ hd k)
  · exact (av.table _ _ _ _ hd k).elim (fun e => .inr ⟨a, e⟩) fun e => .inl e.2
theorem Opens.value {t : LowSt Γ} (ap : Apart t) {h d y} (k : Opens t.sec h d y) : value t.sec h d = y := by
  unfold Links.value
  split
  · rename_i e
    obtain ⟨⟨y', d'⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [e']
    rcases k with k | ⟨a, k⟩
    · cases e'.symm.trans k; rfl
    · exact (ap.made _ _ _ _ _ e' k).1.symm
  · rename_i e
    rcases k with k | ⟨a, k⟩
    · exact absurd (by rw [k]; rfl) e
    · obtain ⟨a', k'⟩ := epsilon_spec (p := fun x => ∃ a, t.sec.table (h, x, a) = some d) ⟨y, a, k⟩
      exact (ap.table _ _ _ _ _ _ k' k).1
/-- No honest member has read the toss of a list that is completed now. -/
theorem Good.first (hs : Seated C s) (G : Good C s g) (h : Step C Qr x s s₁) (av : Avoids (Listed s.1) s.2 s₁.2) {id P L}
    {sd : Party Γ.ρ → B32} (hP : s₁.2.1.coins id = some P) (new : s₁.1.lists id = none) (k : Hold C s₁.1 id P.set L)
    (pre : ∀ l ∈ P.set, s₁.2.sec.table ((0, id, l), 0, sd l) = some (L l).2.1) : (∀ l, ∀ q ∈ s₁.1.seats l id, q.step < 3) ∧
      ∃ m ∈ P.set \ C, s₁.1.seats m id ≠ none ∧ ∃ tr id' lines, x = .pool m tr id (.pool2 id' lines) := by
  have hs₁ := hs.step h
  have D := hs₁.coins id P hP
  rcases h.held hs k with k₀ | ⟨m, hm, q, hq, st, q', hq', st', own, hx, rest⟩
  · obtain ⟨q, hq, -⟩ := k₀ _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
    obtain ⟨P₀, hP₀, -⟩ := hs.seat _ id q hq
    obtain ⟨P', hP', l⟩ := h.grows.coins id P₀ hP₀
    cases hP.symm.trans hP'
    rw [l.set] at k₀ pre
    exact absurd ⟨sd, fun m hm => k₀.early hs av hP₀ hm (pre m hm)⟩ (G.unmet id (h.same.1 ▸ new) P₀ hP₀ L k₀)
  refine ⟨fun l r hr => not_le.1 fun st₃ => ?_, m, hm, by simp [Option.mem_def.1 hq'], hx⟩
  have ne : l ≠ m := fun e => by subst e; cases hq'.symm.trans hr; omega
  obtain ⟨P₁, hP₁, S₁⟩ := hs₁.seat l id r hr
  obtain ⟨P₂, hP₂, S₂⟩ := hs₁.seat m id q' hq'
  cases hP.symm.trans hP₁; cases hP.symm.trans hP₂
  obtain ⟨r', hr', -, e₁⟩ := k l (mem_sdiff.2 ⟨S₁.mem, S₁.honest⟩)
  obtain ⟨r'', hr'', -, e₂⟩ := k m hm
  cases hr.symm.trans hr'; cases hq'.symm.trans hr''
  obtain ⟨sd', -, -, pre', -⟩ := G.tossed l id r (rest l ne ▸ hr) st₃
  obtain ⟨_, -, S⟩ := hs.seat m id q hq
  have a := pre' m (S₁.set ▸ S₂.mem)
  rw [onSet_iff.1 (e₁.trans e₂.symm) m S₂.mem, S₂.lines (by omega), own] at a
  cases (S.names₀.2 (by omega)).symm.trans (G.apart.made _ _ _ _ _ (S.made₀.trans (if_pos (by omega))) a).2
theorem Good.step (hs : Seated C s) (G : Good C s g) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') (ap : Apart s'.2)
    (av : Avoids (Listed s.1) s.2 s'.2) : Good C s' (note C x s s'.2.toss.table g) := by
  have hs₁ := hs.step h
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := c.same
  obtain ⟨f₁, f₂, f₃, f₄⟩ := h.same
  have gr := h.grows.trans c.grows
  have av₁ : Avoids (Listed s.1) s.2 s₁.2 :=
    ⟨e₄ ▸ av.kept, e₄ ▸ av.table, e₄ ▸ av.made, e₄ ▸ av.names, fun _ _ _ _ => f₄ _ _, e₄ ▸ av.tried⟩
  refine ⟨ap, fun i id p' hp' st => ?_, fun i id p' hp' st => ?_, fun id new P hP L k ex => ?_, fun id L hL => ?_,
    fun i id p' hp' st => ?_, fun un => ?_⟩
  · rw [e₁] at hp'
    obtain ⟨p, hp, a⟩ := h.back hs hp' (by omega)
    obtain ⟨sd, tr, b₁, b₂, b₃⟩ : ∃ (sd : Party Γ.ρ → B32) (tr : Bytes), s₁.1.tr = some tr ∧
        (∀ l ∈ p'.set, s₁.2.sec.table ((0, id, l), 0, sd l) = some (p'.lines l).2.1) ∧
        s₁.2.toss.table (.toss tr p'.order.sn id (onSet p'.set fun l => ((p'.lines l).1, (p'.lines l).2.1, sd l))) = some p'.seed := by
      by_cases o : 3 ≤ p.step
      · obtain ⟨sd, tr, b₁, b₂, b₃⟩ := G.tossed i id p hp o
        rw [a.set, a.order, a.lines (by omega), a.seed o]
        exact ⟨sd, tr, f₂ _ b₁, fun l hl => av₁.kept _ _ (b₂ l hl), f₄ _ _ b₃⟩
      · have := a.next (by omega); exact a.three (by omega) (by omega)
    refine ⟨sd, tr, e₂ ▸ b₁, e₄ ▸ b₂, ?_⟩
    cases c
    case met u t i' _ tr' id' _ _ p₀ tag T sd' hp₀ new k pre _ tab _ _ =>
      obtain ⟨P, hP, S⟩ := hs₁.seat _ _ _ hp₀
      have ne : id ≠ id' := fun e => by
        subst e
        exact absurd ((G.first hs h av₁ hP new (S.set ▸ k) (by rw [← hs₁.seen, ← S.set]; exact pre)).1 i p' hp') (by omega)
      exact (congrFun tab _).trans ((update_of_ne (by simp [ne]) ..).trans b₃)
    all_goals exact b₃
  · rw [e₁] at hp'
    obtain ⟨p, hp, a⟩ := h.back hs hp' (by omega)
    by_cases o : 5 ≤ p.step
    · obtain ⟨sd, b₁, b₂, b₃, b₄⟩ := G.viewed i id p hp o
      obtain ⟨n₁, n₂, n₃⟩ := note_keeps (C := C) (x := x) (T := s'.2.toss.table) g hp (by omega)
      rw [n₁, n₂, n₃, a.set, a.size, a.lines (by omega), a.seed (by omega), a.links (by omega)]
      exact ⟨sd, fun l hl => av.kept _ _ (b₁ l hl), gr.toss _ _ nofun b₂, fun n hn => gr.toss _ _ nofun (b₃ n hn), gr.toss _ _ nofun b₄⟩
    · have := a.next (by omega)
      have st₄ : p.step = 4 := by omega
      obtain ⟨tr, id', sd, seed, rfl, b₁, b₂, b₃, b₄⟩ := a.five st₄ (by omega)
      have b₂ := c.grows.toss _ _ (by nofun) b₂
      obtain ⟨v, b₄⟩ := Option.ne_none_iff_exists'.1 b₄
      have b₄ := c.grows.toss _ _ (by nofun) b₄
      obtain ⟨n₁, n₂, n₃⟩ := note_five (C := C) (tr := tr) (id' := id') g hp st₄ b₂
      rw [n₁, n₂, n₃, a.set, a.size, a.lines (by omega), a.seed (by omega), a.links (by omega)]
      refine ⟨sd, e₄ ▸ b₁, b₂, fun n hn => ?_, by rw [b₄]; rfl⟩
      obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (b₃ n hn)
      have := c.grows.toss _ _ (by nofun) e
      dsimp only; rw [this]; rfl
  · obtain ⟨sd, pre⟩ := ex
    have new₁ : s₁.1.lists id = none := by
      cases c
      case met u t i' _ tr' id' _ _ p₀ tag T sd' hp₀ _ _ _ _ _ _ _ =>
        by_cases e : id = id'
        · subst e; cases (update_self ..).symm.trans new
        · exact (update_of_ne e ..).symm.trans new
      all_goals exact new
    have k₁ : Hold C s₁.1 id P.set L := by unfold Hold at k ⊢; rwa [e₁] at k
    obtain ⟨-, m, hm, seat, tr, id', lines, rfl⟩ := G.first hs h av₁ (e₃ ▸ hP) new₁ k₁ (e₄ ▸ pre)
    clear new₁
    cases c
    case other o => exact seat (o _ _ _ _ _ rfl)
    case unmet p n hp =>
      obtain ⟨P', hP', S⟩ := hs₁.seat _ _ _ hp
      cases hP.symm.trans hP'
      obtain ⟨q, hq, -, e⟩ := k m hm
      cases hp.symm.trans hq
      refine n ⟨new, fun l hl => ?_, sd, fun l hl => ?_⟩
      · obtain ⟨r, hr, a, b⟩ := k l (S.set ▸ hl); exact ⟨r, hr, a, S.set ▸ b.trans e.symm⟩
      · rw [S.set] at hl; rw [onSet_iff.1 e l hl]; exact (congrFun hs₁.seen _).trans (pre l hl)
    case met => cases (update_self ..).symm.trans new
  · have old (hL : s₁.1.lists id = some L) : ∃ P ∈ s₁.2.1.coins id, Hold C s₁.1 id P.set L ∧
        ∃ (sd : Party Γ.ρ → B32) (tr : Bytes) (tag : Dig), s₁.1.tr = some tr ∧ s₁.2.toss.tags id = some tag ∧
          (∀ l ∈ P.set, s₁.2.sec.table ((0, id, l), 0, sd l) = some (L l).2.1) ∧
          s₁.2.toss.table (.toss tr P.order.sn id (onSet P.set fun l => ((L l).1, (L l).2.1, sd l))) = some tag := by
      obtain ⟨P, hP, k, sd, tr, tag, b₁, b₂, b₃, b₄⟩ := G.met id L (f₁ ▸ hL)
      obtain ⟨P', hP', l⟩ := h.grows.coins id P hP
      refine ⟨P', hP', ?_⟩
      rw [l.set, l.order]
      exact ⟨h.hold hs k, sd, tr, tag, f₂ _ b₁, f₃ ▸ b₂, fun l hl => av₁.kept _ _ (b₃ l hl), f₄ _ _ b₄⟩
    cases c
    case met u t i' _ tr' id' _ _ p₀ tag T sd' hp₀ new k pre htr tab tags _ =>
      by_cases e : id = id'
      · subst e
        cases (update_self ..).symm.trans hL
        obtain ⟨P, hP, S⟩ := hs₁.seat _ _ _ hp₀
        refine ⟨P, hP, ?_⟩
        rw [← S.set, ← S.order]
        exact ⟨k, sd', tr', tag, htr, (congrFun tags _).trans (update_self ..), fun l hl => (congrFun hs₁.seen _).symm.trans (pre l hl),
          (congrFun tab _).trans (update_self ..)⟩
      · obtain ⟨P, hP, k, sd, tr, tag, b₁, b₂, b₃, b₄⟩ := old ((update_of_ne e ..).symm.trans hL)
        exact ⟨P, hP, k, sd, tr, tag, b₁, (congrFun tags _).trans ((update_of_ne e ..).trans b₂), b₃,
          (congrFun tab _).trans ((update_of_ne (by simp [e]) ..).trans b₄)⟩
    all_goals exact old hL
  · rw [e₁] at hp'
    obtain ⟨p, hp, a⟩ := h.back hs hp' (by omega)
    by_cases o : 6 ≤ p.step
    · refine (G.opened i id p hp o).imp note_hit (.imp (.later hs h c hp (by omega)) fun k y hy => ?_)
      rw [a.set, a.commits o] at *
      exact k y fun l hl => (hy l hl).early av ⟨i, id, p, hp, l, .inr ⟨o, rfl⟩⟩
    · have := a.next (by omega)
      have st₅ : p.step = 5 := by omega
      obtain ⟨tr, id', b, rfl, own, e⟩ := a.six st₅ (by omega)
      by_cases k : Common C s g i id
      · exact .inr (.inl (k.later hs h c hp (by omega)))
      by_cases z : ∑ l ∈ p.set, value s.2.sec (2, id, l) (p'.commits l) = 0
      · exact .inl (.inr ⟨p, hp, st₅, own, k, z⟩)
      refine .inr (.inr fun y hy => ?_)
      rw [a.set] at *
      rw [← sum_congr rfl fun l hl => Opens.value G.apart (h := (2, id, l)) (d := p'.commits l) (y := y l) ?_]
      · exact z
      obtain ⟨_, -, S⟩ := hs.seat i id p hp
      have := hy l hl
      rw [e₄, e] at this
      rcases this with k | ⟨b', k⟩
      · exact .inl k
      by_cases n : ((2, id, l), y l, b') = (((2 : Fin 3), id, i), p.share, b)
      · simp only [Prod.mk.injEq, true_and] at n
        obtain ⟨rfl, n, -⟩ := n
        exact .inl (by rw [n, own]; exact S.made₂.trans (if_pos (by omega)))
      · exact .inr ⟨b', (update_of_ne n ..).symm.trans k⟩
  · rcases h.unready (e₅ un) with un | ⟨i, id, p, hp, st, n, o, pre, z⟩
    · exact (G.ready un).imp note_hit (.later hs h c av)
    rcases G.opened i id p hp (by omega) with k | k | k
    · exact .inl (note_hit k)
    · exact .inr (.later hs h c av (by_contra fun w => n (G.sound hs hp (by omega) k w)))
    · exact absurd z (k _ fun l hl => Opens.early av₁ ⟨i, id, p, hp, l, .inr ⟨by omega, rfl⟩⟩ (.inr ⟨(o l).2, pre l hl⟩))
theorem good_start (K : Party Γ.ρ → Party Γ.ρ → B32) : Good C (start K) {} :=
  ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun, nofun⟩
variable (C) in
theorem unready_cases (N : Γ.ρ.N ≤ 25) (Qa Qr : ℕ) (D : Prog (Mid Γ) Mid.Ans α) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    ∀ r ∈ (lawWith (full C Qa Qr) D ((start K, {}), False)).support, ¬ r.2.2 → r.2.1.1.2.toss.unready → r.2.1.2.hit ∨ Weak C r.2.1.1 := by
  intro r hr fresh
  refine ((lawWith_inv (Inv := fun s : (St Γ × Ghost Γ) × Prop => Seated C s.1.1 ∧ (¬ s.2 → Good C s.1.1 s.1.2))
    (fun x s ⟨hs, G⟩ r hr => ?_) D ⟨seated_start C K, fun _ => good_start K⟩ r hr).2 fresh).ready
  have m : (r.1, r.2.1) ∈ (noted C Qa Qr x s.1).support := full_noted C Qa Qr x s ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨s₁, a, b⟩ := step_of_mem C hs hy
  have e' := (Prod.ext_iff.1 e).2
  dsimp only at e'
  refine ⟨e' ▸ hs.late hy, fun fresh => ?_⟩
  obtain ⟨f, k⟩ := full_avoids C N hs hr fresh
  obtain ⟨ap, av⟩ := k (G f).apart
  rw [← e'] at ap av ⊢
  exact (G f).step hs a b ap av

end Glaze.Game.Hybrid.Links
