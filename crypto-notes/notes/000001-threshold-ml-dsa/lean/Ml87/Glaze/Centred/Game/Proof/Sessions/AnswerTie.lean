import Ml87.Glaze.Centred.Game.Proof.Sessions.AnswerSane
import Ml87.Glaze.Centred.Game.Proof.Sessions.AnswerShares
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
-- A copy of `Glaze.Centred.Game.Proof.Sessions.AnswerTie` at the constants of ML-DSA-87.
/-! # Sessions: Answer keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {i : Party Γ.ρ} {id : B32} {b : ℕ} {h : Held Γ}
  {q : Pool Γ} {ct : Dig} {n : ℕ} {ch : Chal} {os : Party Γ.ρ → Score}
  (ht : Tie U Z d a K K' L R) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1)
  (P : Proved g (keyOf d a).pub t R.1.1 R.2.1.1 i id b h q ct n ch os)
include ht
theorem Tie.shown (id x) : Shown L.1.1.1.pools id x ↔ Shown R.1.1.pools id x := by
  obtain ⟨e, o⟩ := ht.pools id
  rcases hp : L.1.1.1.pools id with _ | p
  · simp [Shown, hp, e.1 hp]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (e.not.1 (by simp [hp]))
    simpa [Shown, hp, hq] using ((o p hp q hq).proved x).2.not
theorem Tie.pair_hidden {i l} (hi : i ∉ U.1) (hl : l ∉ U.1) : (L.1.1.1.vault i).pair l = K' (min i l) (max i l) := by
  rw [(ht.keys i).2]; exact mixed_hidden K K' hi hl
theorem Tie.pair_open (i) {l} (hl : l ∈ U.1) (ct n) : K (min i l) (max i l) = (L.1.1.1.vault i).pair l ∧
    ¬ Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view (.mask ((L.1.1.1.vault i).pair l) ct n) := by
  refine ⟨by rw [(ht.keys i).2]; exact (mixed_open K K' i hl).symm, ?_⟩
  rintro ⟨i', l', a1, a2, a3, e⟩
  rw [(ht.keys i).2, (ht.keys i').2] at e
  rcases ht.lone.pair a3 a1 a2 e with ⟨-, rfl⟩ | ⟨rfl, -⟩
  exacts [a2 hl, a1 hl]
include H
/-- The nonce of a hidden member that opened is the nonce in the core. -/
theorem Tie.nonce (hq : R.1.1.pools id = some q) (tag : q.tag ≠ none) (lt : b < q.order.blocks) (hn : n < q.order.K) {l} (hl : l ∈ q.set \ U.1)
    (hv : R.1.1.view (id, b, l) ≠ none) : ∃ r ∈ (L.1.1.1.vault l).drawn (id, q.order.number b n),
      ∀ z ∈ slotAt R.1.1 R.2.1.1 id (q.order.number b n), (z.drawn l).elim 0 (·.2.2) = r.2 := by
  obtain ⟨e, o⟩ := ht.pools id
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (e.not.2 (by simp [hq]))
  have T := o p hp q hq
  have O := H.pools id q hq
  obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hv
  obtain ⟨-, x, -, a1, -⟩ := H.view id b l v hv'
  obtain ⟨e, -, -, -, -, a2⟩ := T.draws l (T.same.2.2.1 ▸ O.entries.1 l (O.entries.2 tag l (mem_sdiff.1 hl).1)) (mem_sdiff.1 hl).2 b
    (T.same.2.1 ▸ lt) n (T.same.2.1 ▸ hn)
  rw [T.same.2.1] at a2
  obtain ⟨ω, -, r, hr, -, a3⟩ := a2 _ a1
  obtain ⟨z, hz, a4⟩ := a3 hv
  exact ⟨r, hr, fun z' hz' => by rw [← Option.mem_unique hz hz', a4]; rfl⟩
include P
/-- The state after a response, whose part short of the open masks is `z`. -/
theorem Tie.responded {T T' : Table Γ} {z c'}
    (f : Widens (fun y => ∃ l ∈ q.set.erase i, y = .mask ((L.1.1.1.vault i).pair l) ct (q.order.number b n)) L.2 T)
    (read : ∀ l ∈ q.set.erase i, T (.mask ((L.1.1.1.vault i).pair l) ct (q.order.number b n)) ≠ none)
    (f' : Widens (fun y => ∃ key ct n, y = .mask key ct n) R.1.1.table T') (sh : Shows (Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view) T T')
    (hc : Grown R.2.1.1 c') (hz : z = modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) +
      timesShare (Γ := Γ) ch (d.share q.set i) + maskSum (L.1.1.1.vault i).pair ct (q.order.number b n) i ((q.set \ U.1).erase i) T) :
    Tie U Z d a K K' (L.1, T) (responded R T' ct (q.order.number b n) i z c') := by
  have e1 (id i b sd) : T' (.padCommit id i b sd) = R.1.1.table (.padCommit id i b sd) := f'.off nofun
  have e2 (id i b sd n) : T' (.cellPad id i b sd n) = R.1.1.table (.cellPad id i b sd n) := f'.off nofun
  have e3 (id tag b mu cms sums) : T' (.content id tag b mu cms sums) = R.1.1.table (.content id tag b mu cms sums) := f'.off nofun
  have e4 (id i b sd) : T (.padCommit id i b sd) = L.2 (.padCommit id i b sd) := f.off nofun
  have e5 (id i b sd n) : T (.cellPad id i b sd n) = L.2 (.cellPad id i b sd n) := f.off nofun
  have hi := (mem_sdiff.1 P.mem).2
  have grow {x l} (e : R.1.1.bare x l ≠ none) :
      update R.1.1.bare (ct, q.order.number b n) (update (R.1.1.bare (ct, q.order.number b n)) i (some z)) x l ≠ none := by
    by_cases c : x = (ct, q.order.number b n)
    · rw [c, update_self]; exact update_ne_none _ (c ▸ e)
    · rwa [update_of_ne c]
  refine ⟨ht.stop, ht.lone, ht.ghosts, sh, by simp only [Touched, e1, e2, e3]; exact ht.seen, ht.keys,
    fun id' => ⟨(ht.pools id').1, fun p hp p' hp' => ?_⟩, by simp only [Padded, e4, e5]; exact ht.pending,
    fun i' l' ct' n' lt a1 a2 e => ?_, fun ct' n' l y e id' ch' o q' hq' pr => ?_⟩
  · have O := (ht.pools id').2 p hp p' hp'
    exact ⟨O.same, O.entries, O.proved, fun m => (O.shares m).frame rfl rfl rfl rfl rfl rfl hc rfl rfl rfl,
      fun l hl hu b' hb m hm => (O.draws l hl hu b' hb m hm).frame rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl hc rfl rfl⟩
  · rcases f (.mask (K' i' l') ct' n') with c | ⟨-, l, -, c⟩
    · exact (ht.masks i' l' ct' n' lt a1 a2 (c ▸ e)).imp grow grow
    · injection c with c1 c2 c3
      subst c2 c3
      have c2 : mixed U K K' (min i' l') (max i' l') = mixed U K K' (min i l) (max i l) := by
        rw [mixed_hidden K K' a1 a2, min_eq_left lt.le, max_eq_right lt.le, c1, (ht.keys i).2]
      rcases ht.lone.pair lt.ne a1 a2 c2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact .inl (by simp)
      · exact .inr (by simp)
  · by_cases c : (ct', n') = (ct, q.order.number b n) ∧ l = i
    · obtain ⟨⟨⟩, rfl⟩ := c
      obtain ⟨rfl, rfl, -, ⟨v, hv⟩, -, y₁, a1, a2⟩ := P.here H hq' hi pr
      obtain ⟨-, y₂, a3, a4⟩ := P.sent
      obtain rfl : ch' = ch := Option.some.inj (a2.symm.trans (Option.mem_unique a1 a3 ▸ a4))
      obtain ⟨r, hr, -⟩ := ht.nonce H P.pool P.tag P.lt P.small P.mem (by simp [hv.1])
      obtain rfl : z = y := by simpa using e
      refine ⟨r, hr, fun l' => (T (.mask ((L.1.1.1.vault l).pair l') ct (q'.order.number b n))).getD 0, fun l' hl' => ?_, ?_⟩
      · have m := mem_sdiff.1 (mem_of_mem_erase hl')
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (read l' (mem_erase.2 ⟨ne_of_mem_erase hl', m.1⟩))
        rw [← ht.pair_hidden hi m.2]
        exact hw.trans (by simp only [hw, Option.getD_some])
      · rw [hz, show (L.1.1.1.vault l).drawn (id', q'.order.number b n) = some r from hr]; rfl
    · have old : R.1.1.bare (ct', n') l = some y := by
        by_cases c' : (ct', n') = (ct, q.order.number b n)
        · have c'' : l ≠ i := fun x => c ⟨c', x⟩
          simpa only [c', update_self, update_of_ne c''] using e
        · simpa only [update_of_ne c'] using e
      obtain ⟨r, hr, m, a1, a2⟩ := ht.bare ct' n' l y old id' ch' o q' hq' pr
      exact ⟨r, hr, m, fun l' hl' => (f.keep (by rw [a1 l' hl']; nofun)).trans (a1 l' hl'), a2⟩
/-- The last response completes the sum that the core releases. -/
theorem Tie.last (hρ : Γ.Δ.OnRows) (al : #(insert (id, b) (answers t.1)) ≤ N.s)
    (ok : ∀ l ∈ q.set.erase i, q.proved (q.order.number b n, l, ct, ch, os l) ≠ none)
    (all : ∀ l ∈ (q.set \ U.1).erase i, R.1.1.bare (ct, q.order.number b n) l ≠ none) :
    (∀ l ∈ (q.set \ U.1).erase i, L.2 (.mask ((L.1.1.1.vault i).pair l) ct (q.order.number b n)) ≠ none) ∧
    lastBare d R i q.set (q.order.number b n) ct ch
        (release N d R.2.1.1 (R.1.1.place id (q.order.number b n)) (proofOf R.1.1 id (q.order.number b n) ct ch os)).1 =
      modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) ch (d.share q.set i) +
        maskSum (L.1.1.1.vault i).pair ct (q.order.number b n) i ((q.set \ U.1).erase i) L.2 := by
  have hi := (mem_sdiff.1 P.mem).2
  have pr (l) (hl : l ∈ (q.set \ U.1).erase i) := ok l (mem_erase.2 ⟨ne_of_mem_erase hl, (mem_sdiff.1 (mem_of_mem_erase hl)).1⟩)
  let ν (l) : Common.Vec 7 ℤ := ((L.1.1.1.vault l).drawn (id, q.order.number b n)).elim 0 (·.2.1)
  let μ (l) := maskSum (fun l' => K' (min l l') (max l l')) ct (q.order.number b n) l ((q.set \ U.1).erase l) L.2
  have other (l) (hl : l ∈ (q.set \ U.1).erase i) : L.2 (.mask (K' (min l i) (max l i)) ct (q.order.number b n)) ≠ none ∧
      (R.1.1.bare (ct, q.order.number b n) l).getD 0 = modq (ν l) + timesShare (Γ := Γ) ch (d.share q.set l) + μ l := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (all l hl)
    obtain ⟨r, hr, m, a1, a2⟩ := ht.bare _ _ l y hy id ch (os l) q P.pool (pr l hl)
    refine ⟨by rw [a1 i (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, P.mem⟩)]; nofun, ?_⟩
    rw [hy, Option.getD_some, a2]
    simp only [ν, show (L.1.1.1.vault l).drawn (id, q.order.number b n) = some r from hr, Option.elim_some]
    exact congrArg _ (sum_congr rfl fun l' hl' => by rw [a1 l' hl']; rfl)
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [ht.pair_hidden hi (mem_sdiff.1 (mem_of_mem_erase hl)).2, min_comm, max_comm]; exact (other l hl).1
  obtain ⟨z, hz, a1, a2, a3⟩ := P.allows H hρ ok
  have nonce (l) (hl : l ∈ q.set \ U.1) : ((z.drawn l).elim 0 (·.2.2) : Pair).1 = ν l := by
    have hv : R.1.1.view (id, b, l) ≠ none := by
      by_cases c : l = i
      · obtain ⟨v, hv⟩ := P.bound; simp [c, hv.1]
      · obtain ⟨v, hv⟩ := (P.here H P.pool (mem_sdiff.1 hl).2 (pr l (mem_erase.2 ⟨c, hl⟩))).2.2.2.1; simp [hv.1]
    obtain ⟨r, hr, e⟩ := ht.nonce H P.pool P.tag P.lt P.small hl hv
    simp only [ν, e z hz, show (L.1.1.1.vault l).drawn (id, q.order.number b n) = some r from hr, Option.elim_some]
  have own : maskSum (L.1.1.1.vault i).pair ct (q.order.number b n) i ((q.set \ U.1).erase i) L.2 = μ i :=
    sum_congr rfl fun l hl => by rw [ht.pair_hidden hi (mem_sdiff.1 (mem_of_mem_erase hl)).2]
  have zero : μ i + ∑ l ∈ (q.set \ U.1).erase i, μ l = 0 := (add_sum_erase _ μ P.mem).trans (masks_cancel K' ct _ _ L.2)
  have sh := shares_sum (U := U) hρ Z d (H.pools id q P.pool).size.1 ch
  rw [release, show R.2.1.1.1.1 (R.1.1.place id (q.order.number b n)) = some z from hz, Option.elim_some, if_pos ⟨a3, P.room H al⟩, lastBare,
    sum_congr rfl fun l hl => (other l hl).2, own, eq_neg_of_add_eq_zero_left zero]
  simp only [a1, a2, Option.getD_some, Option.bind_some, Prod.fst_add, Prod.fst_sum, shifted, modq_add, modq_scale]
  rw [sum_congr rfl nonce, modq_sum, ← add_sum_erase _ _ P.mem, add_assoc, add_sub_assoc _ (scale _ _ + _), ← sh,
    ← add_sum_erase _ _ P.mem, sum_add_distrib, sum_add_distrib]
  abel
omit ht H P

theorem release_grown (c : Core U Z) (m π) : Grown c (release N d c m π).2 := by
  rcases release_cases (c := c) d m π with e | ⟨z, hz, e⟩ <;> rw [e]
  · exact .refl c
  · exact Grown.update _ _ fun z' e => by obtain rfl := Option.some.inj (hz.symm.trans e); exact ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem tieAt7 : TieAt 7 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, rfl⟩ : ∃ i run id b, x = .step i run (.inr (.answer id b)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi al H ht => ?_
  by_cases e : ∃ p ∈ (t.2 i).pools id, ∃ ct n ch os, p.stage b = .proved ct n ch os
  swap
  · rw [answer_refused _ _ _ _ _ fun p hp ct n ch os st => e ⟨p, hp, ct, n, ch, os, st⟩]
    exact Coupled.pure (.inr ⟨rfl, ht⟩)
  obtain ⟨h, hh, ct, n, ch, os, st⟩ := e
  obtain ⟨q, P⟩ := H.provedAt hh st
  rw [answer_run (fun id x => left_check U j g d a i id x L) _ _ _ _ _ hh st,
    answer_run (fun id x => now_check U Z j g N d a K i id x R) _ _ _ _ _ hh st]
  simp only [ht.shown]
  split_ifs with ok
  swap
  · exact Coupled.pure (.inr ⟨rfl, ht⟩)
  rw [P.set, P.order] at ok ⊢
  have ok' (l) (hl : l ∈ q.set.erase i) : q.proved (q.order.number b n, l, ct, ch, os l) ≠ none := by
    obtain ⟨p, hp, e⟩ := ok l hl; rwa [Option.mem_unique hp P.pool] at e
  have same (l) (hl : l ∈ U.1) := ht.pair_open i hl ct (q.order.number b n)
  have fin {r r' z c'} (hr : r ∈ (maskRun (L.1.1.1.vault i).pair ct (q.order.number b n) i q.set L.2).support)
      (hr' : r' ∈ (maskRun (fun l => K (min i l) (max i l)) ct (q.order.number b n) i (q.set ∩ U.1) R.1.1.table).support)
      (sh : Shows (Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view) r.2 r'.2) (hc : Grown R.2.1.1 c')
      (hz : z = modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) ch (d.share q.set i) +
        maskSum (L.1.1.1.vault i).pair ct (q.order.number b n) i ((q.set \ U.1).erase i) r.2) :
      modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) ch ((L.1.1.1.vault i).key.share q.set i) +
        r.1 = z + r'.1 ∧ Tie U Z d a K K' (L.1, r.2) (responded R r'.2 ct (q.order.number b n) i z c') := by
    obtain ⟨a1, a2, a3⟩ := mem_maskRun _ _ _ _ hr
    obtain ⟨b1, -, b3⟩ := mem_maskRun _ _ _ _ hr'
    refine ⟨?_, ht.responded H P a1 a2 (b1.mono fun _ ⟨_, _, e⟩ => ⟨_, _, _, e⟩) sh hc hz⟩
    rw [hz, a3, b3, (ht.keys i).1, share_heldBy, add_assoc (_ + _), maskSum, ← sum_inter_add_sum_sdiff _ U.1, add_comm (∑ _ ∈ _, _),
      erase_inter, erase_sdiff_comm]
    refine congrArg _ (congrArg _ (sum_congr rfl fun l hl => ?_))
    have hl := (mem_inter.1 (mem_of_mem_erase hl)).2
    have : r'.2 (.mask (K (min i l) (max i l)) ct (q.order.number b n)) = r.2 (.mask ((L.1.1.1.vault i).pair l) ct (q.order.number b n)) := by
      rw [(same l hl).1]; exact (sh _).trans (if_neg (same l hl).2)
    simp only [this]
  refine Coupled.map ?_
  rw [left_respond, now_respond]
  refine coupled_map_left ?_
  split_ifs with all
  · obtain ⟨read, val⟩ := ht.last H P hρ al ok' all
    refine coupled_map_right (f := fun r => _) ((coupled_left (coupled_right (masks_read ht.table same read) fun _ h => h)
      fun _ h => h).mono (fun r r' e => ?_) le_rfl le_rfl)
    have := fin e.2 e.1.2 e.1.1 (release_grown (N := N) (d := d) R.2.1.1 (R.1.1.place id (q.order.number b n)) (proofOf R.1.1 id (q.order.number b n) ct ch os))
      (val.trans (by rw [maskSum_widens _ _ _ _ (mem_maskRun _ _ _ _ e.2).1 read]))
    exact .inr ⟨by rw [this.1], this.2⟩
  · obtain ⟨l₀, h₀, e₀⟩ : ∃ l ∈ (q.set \ U.1).erase i, R.1.1.bare (ct, q.order.number b n) l = none := by
      by_contra! c; exact all c
    have hid {l} (hl : l ∈ (q.set \ U.1).erase i) : l ∉ U.1 := (mem_sdiff.1 (mem_of_mem_erase hl)).2
    have new : L.2 (.mask ((L.1.1.1.vault i).pair l₀) ct (q.order.number b n)) = none := by
      by_contra c
      rw [ht.pair_hidden hi (hid h₀)] at c
      rcases lt_or_gt_of_ne (ne_of_mem_erase h₀) with x | x
      · rw [min_eq_right x.le, max_eq_left x.le] at c
        exact (ht.masks _ _ _ _ x (hid h₀) hi c).elim (· e₀) (· (P.bare_none H))
      · rw [min_eq_left x.le, max_eq_right x.le] at c
        exact (ht.masks _ _ _ _ x hi (hid h₀) c).elim (· (P.bare_none H)) (· e₀)
    have cp := masks_fresh ht.table same (fun l hl => ⟨i, l, hi, hid hl, (ne_of_mem_erase hl).symm, rfl⟩) h₀ new (fun l hl e => by
      rw [(ht.keys i).2] at e
      rcases ht.lone.pair (ne_of_mem_erase hl).symm hi (hid hl) e with ⟨-, e⟩ | ⟨-, e⟩
      exacts [e, absurd e (ne_of_mem_erase hl)])
      (modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) ch (d.share q.set i))
    have := coupled_map_right (f := fun x : (Response × Table Γ) × Response =>
        (x.2 + x.1.1, responded R x.1.2 ct (q.order.number b n) i x.2 R.2.1.1))
      (Rel := fun r r' => modq (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) +
        timesShare (Γ := Γ) ch ((L.1.1.1.vault i).key.share q.set i) + r.1 = r'.1 ∧ Tie U Z d a K K' (L.1, r.2) r'.2)
      ((coupled_left (coupled_right cp fun _ h => h) fun _ h => h).mono (fun r r' e => by
        obtain ⟨y, hy, hy'⟩ := (PMF.mem_support_bind_iff ..).1 e.1.2
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
        exact fin e.2 hy e.1.1.1 (.refl _) e.1.1.2) le_rfl le_rfl)
    simp only [PMF.map_bind, PMF.map_comp] at this
    exact this.mono (fun r r' e => .inr ⟨by rw [e.1], e.2⟩) le_rfl le_rfl

end Glaze.Game.Sess
