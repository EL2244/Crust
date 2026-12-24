import Ml87.Glaze.Groups.Proof.Session.AnswerSane
-- A copy of `Ml87.Glaze.Joined.Proof.Session.AnswerTie` for keys on small groups.
/-! # Sessions: Answer keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {i : Party Γ.ρ} {id : Sid} {b : ℕ} {h : Held Γ}
  {q : Pool Γ} {ct lab : Dig} {n : ℕ} {x : Dig × Chal} {os : Party Γ.ρ → Score} {ls : Party Γ.ρ → Four}
  (ht : Tie U Z d a K K' L R) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (P : Answering (U := U) t R.1.1 i id b h q ct lab n x os ls)
include ht
theorem Tie.shown (id x) : Shown L.1.1.1.pools id x ↔ Shown R.1.1.pools id x := by
  obtain ⟨e, o⟩ := ht.pools id
  rcases hp : L.1.1.1.pools id with _ | p
  · simp [Shown, hp, e.1 hp]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (e.not.1 (by simp [hp]))
    simpa [Shown, hp, hq] using ((o p hp q hq).proved x).2.not
theorem Tie.linkIn (id n) : linkIn L.1.1.1.pools id n = linkIn R.1.1.pools id n := by
  obtain ⟨e, o⟩ := ht.pools id
  rcases hp : L.1.1.1.pools id with _ | p
  · simp only [Sess.linkIn, hp, e.1 hp]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (e.not.1 (by simp [hp]))
    obtain ⟨-, e1, e2, e3, -, e4⟩ := (o p hp q hq).same
    simp only [Sess.linkIn, hp, hq, Option.bind_some, Pool.link, e1, e2, e3, e4]
theorem Tie.label (i z) : Coupled (After U Z j d a K K') 1 0 (leftOp U j g d a i (.ora z) L) (nowOp U Z j g N d a K i (.ora z) R) :=
  left_label U j g d a i z L ▸ tie_ora ht z
theorem Tie.pair_open (i) {l} (hl : l ∈ U.1) (lab) : K (min i l) (max i l) = (L.1.1.1.vault i).pair l ∧
    ¬ Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view (.mask ((L.1.1.1.vault i).pair l) lab) := by
  refine ⟨by rw [(ht.keys i).2]; exact (mixed_open K K' i hl).symm, ?_⟩
  rintro ⟨i', l', a1, a2, a3, e⟩
  rw [(ht.keys i).2, (ht.keys i').2] at e
  rcases ht.lone.pair a3 a1 a2 e with ⟨-, rfl⟩ | ⟨rfl, -⟩
  exacts [a2 hl, a1 hl]
include H
/-- The nonce of a hidden member that proved is the nonce in the core. -/
theorem Tie.nonce (hq : R.1.1.pools id = some q) (hn : n < q.order.K) {l o ℓ} (hl : l ∉ U.1) (pr : q.proved ⟨q.order.number b n, l, ct, x, o, ℓ⟩ ≠ none) :
    ∃ r ∈ (L.1.1.1.vault l).drawn (id, q.order.number b n), ∀ y ∈ blockAt R.2.1.1 id b, ((y.2 n).drawn l).elim 0 (·.2.2) = r.2 := by
  obtain ⟨e, o⟩ := ht.pools id
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (e.not.2 (by simp [hq]))
  have T := o p hp q hq
  obtain ⟨-, v, hv, -⟩ := (H.pools id q hq).claim hn hl pr
  have hv := hv.1.trans_ne (Option.some_ne_none v)
  obtain ⟨-, -, a1, lt, -⟩ := H.made_tag (H.view_made hv) hq
  obtain ⟨e, -, -, -, -, a2⟩ := T.draws l (T.same.2.2.1 ▸ a1) hl b (T.same.2.1 ▸ lt) n (T.same.2.1 ▸ hn)
  rw [T.same.2.1] at a2
  obtain ⟨ω, -, r, hr, -, a3⟩ := a2 (H.view_made hv)
  obtain ⟨z, hz, a4⟩ := a3 hv
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [slotAt_number hn, show blockAt R.2.1.1 id b = some y from hy] at hz
  rw [show y.2 n = z from Option.some.inj hz, a4]; rfl
include P
/-- The state after a response, whose part short of the open masks is `z`. -/
theorem Tie.responded {T T' : Table Γ} {z c'} (f : Widens (fun y => ∃ l ∈ q.set.erase i, y = .mask ((L.1.1.1.vault i).pair l) lab) L.2 T)
    (read : ∀ l ∈ q.set.erase i, T (.mask ((L.1.1.1.vault i).pair l) lab) ≠ none)
    (f' : Widens (fun y => ∃ key lab, y = .mask key lab) R.1.1.table T') (sh : Shows (Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view) T T')
    (hc : Grown R.2.1.1 c') (hz : z = modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) +
      timesShare (Γ := Γ) x.2 (d.share q.set i) + maskSum (L.1.1.1.vault i).pair lab i ((q.set \ U.1).erase i) T) :
    Tie U Z d a K K' (L.1, T) (responded R T' lab i z c') := by
  have e1 (id i b sd) : T' (.padCommit id i b sd) = R.1.1.table (.padCommit id i b sd) := f'.off nofun
  have e2 (id i b sd n) : T' (.cellPad id i b sd n) = R.1.1.table (.cellPad id i b sd n) := f'.off nofun
  have e3 (ct m os ls) : T' (.label ct m os ls) = R.1.1.table (.label ct m os ls) := f'.off nofun
  have e4 (id i b sd) : T (.padCommit id i b sd) = L.2 (.padCommit id i b sd) := f.off nofun
  have e5 (id i b sd n) : T (.cellPad id i b sd n) = L.2 (.cellPad id i b sd n) := f.off nofun
  have hi := (mem_sdiff.1 P.mem).2
  have grow {x l} (e : R.1.1.bare x l ≠ none) : update R.1.1.bare lab (update (R.1.1.bare lab) i (some z)) x l ≠ none := by
    by_cases c : x = lab
    · rw [c, update_self]; exact update_ne_none _ (c ▸ e)
    · rwa [update_of_ne c]
  refine ⟨ht.stop, ht.lone, ht.ghosts, sh, ⟨fun y hy => (ht.seen.1 y hy).trans (f'.off fun ⟨_, _, c⟩ => by subst c; exact hy).symm,
      by simp only [Touched, e1, e2]; exact ht.seen.2⟩, ht.keys,
    fun id' => ⟨(ht.pools id').1, fun p hp p' hp' => ((ht.pools id').2 p hp p' hp').frame (fun _ _ => ⟨rfl, rfl⟩) rfl rfl rfl hc (fun _ _ => ⟨rfl, rfl⟩)
      fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, by simp only [Padded, e4, e5]; exact ht.pending, fun i' l' lab' lt a1 a2 e => ?_, fun lab' l y e => ?_⟩
  · rcases f (.mask (K' i' l') lab') with c | ⟨-, l, -, c⟩
    · exact (ht.masks i' l' lab' lt a1 a2 (c ▸ e)).imp grow grow
    · injection c with c1 c2
      subst c2
      have c2 : mixed U K K' (min i' l') (max i' l') = mixed U K K' (min i l) (max i l) := by
        rw [mixed_hidden K K' a1 a2, min_eq_left lt.le, max_eq_right lt.le, c1, (ht.keys i).2]
      rcases ht.lone.pair lt.ne a1 a2 c2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact .inl (by simp)
      · exact .inr (by simp)
  · by_cases c : lab' = lab ∧ l = i
    · obtain ⟨rfl, rfl⟩ := c
      have pr := P.checked l (mem_insert_self ..)
      obtain ⟨r, hr, -⟩ := ht.nonce H P.pool P.small hi pr
      obtain rfl : z = y := by simpa using e
      refine ⟨id, _, ct, x, _, _, _, _, q, P.pool, (e3 ..).trans (by rw [q.order.number_mod P.small]; exact P.label), pr, r, hr,
        fun l' => (T (.mask ((L.1.1.1.vault l).pair l') lab')).getD 0, fun l' hl' => ?_, ?_⟩
      · have m := mem_sdiff.1 (mem_of_mem_erase hl')
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (read l' (mem_erase.2 ⟨ne_of_mem_erase hl', m.1⟩))
        rw [← ht.hidden_key hi m.2]
        exact hw.trans (by simp only [hw, Option.getD_some])
      · rw [hz, show (L.1.1.1.vault l).drawn (id, q.order.number b n) = some r from hr]; rfl
    · have old : R.1.1.bare lab' l = some y := by
        by_cases c' : lab' = lab
        · have c'' : l ≠ i := fun x => c ⟨c', x⟩
          simpa only [c', update_self, update_of_ne c''] using e
        · simpa only [update_of_ne c'] using e
      obtain ⟨id', n', ct', x', o, ℓ, os', ls', q', hq', a1, a2, r, hr, m, a3, a4⟩ := ht.bare lab' l y old
      exact ⟨id', n', ct', x', o, ℓ, os', ls', q', hq', (e3 ..).trans a1, a2, r, hr, m, fun l' hl' => (f.keep (by rw [a3 l' hl']; nofun)).trans (a3 l' hl'), a4⟩
/-- The last response completes the sum that the core releases. -/
theorem Tie.last (hρ : Γ.OnLines) (al : #(insert (id, b) (answers t.1)) ≤ N.s) (all : ∀ l ∈ (q.set \ U.1).erase i, R.1.1.bare lab l ≠ none) :
    (∀ l ∈ (q.set \ U.1).erase i, L.2 (.mask ((L.1.1.1.vault i).pair l) lab) ≠ none) ∧
    lastBare d R i q.set lab x.2 (release N d R.2.1.1 (place id b) n (proofOf q (q.order.number b n) ct x os ls)).1 =
      modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (d.share q.set i) +
        maskSum (L.1.1.1.vault i).pair lab i ((q.set \ U.1).erase i) L.2 := by
  have hi := (mem_sdiff.1 P.mem).2
  let ν (l) : Common.Vec 7 ℤ := ((L.1.1.1.vault l).drawn (id, q.order.number b n)).elim 0 (·.2.1)
  let μ (l) := maskSum (fun l' => K' (min l l') (max l l')) lab l ((q.set \ U.1).erase l) L.2
  have other (l) (hl : l ∈ (q.set \ U.1).erase i) : L.2 (.mask (K' (min l i) (max l i)) lab) ≠ none ∧
      (R.1.1.bare lab l).getD 0 = modp (ν l) + timesShare (Γ := Γ) x.2 (d.share q.set l) + μ l := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (all l hl)
    obtain ⟨id', n', ct', x', o, ℓ, os', ls', q', hq', b1, b2, r, hr, m, a1, a2⟩ := ht.bare _ l y hy
    obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := P.same H hq' (mem_sdiff.1 (mem_of_mem_erase hl)).2 b1 b2
    refine ⟨by rw [a1 i (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, P.mem⟩)]; nofun, ?_⟩
    rw [hy, Option.getD_some, a2]
    simp only [ν, show (L.1.1.1.vault l).drawn (id', q'.order.number b n) = some r from hr, Option.elim_some]
    exact congrArg _ (sum_congr rfl fun l' hl' => by rw [a1 l' hl']; rfl)
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [ht.hidden_key hi (mem_sdiff.1 (mem_of_mem_erase hl)).2, min_comm, max_comm]; exact (other l hl).1
  obtain ⟨y, hy, a1, a0, a2, a3⟩ := P.allows H hρ all
  have nonce (l) (hl : l ∈ q.set \ U.1) : (((y.2 n).drawn l).elim 0 (·.2.2) : Pair).1 = ν l := by
    obtain ⟨r, hr, e⟩ := ht.nonce H P.pool P.small (mem_sdiff.1 hl).2 (P.proved H hρ all (mem_sdiff.1 hl).1)
    simp only [ν, e y hy, show (L.1.1.1.vault l).drawn (id, q.order.number b n) = some r from hr, Option.elim_some]
  have own : maskSum (L.1.1.1.vault i).pair lab i ((q.set \ U.1).erase i) L.2 = μ i :=
    sum_congr rfl fun l hl => by rw [ht.hidden_key hi (mem_sdiff.1 (mem_of_mem_erase hl)).2]
  have zero : μ i + ∑ l ∈ (q.set \ U.1).erase i, μ l = 0 := (add_sum_erase _ μ P.mem).trans (masks_cancel K' lab _ L.2)
  have sh := shares_sum (U := U) hρ Z d (H.pools id q P.pool).size.1 x.2
  rw [release, show R.2.1.1.1.blocks (place id b) = some y from hy, Option.elim_some, if_pos ⟨a0 ▸ P.small, a3, P.room H al⟩, lastBare,
    sum_congr rfl fun l hl => (other l hl).2, own, eq_neg_of_add_eq_zero_left zero]
  simp only [a1, a2, Option.getD_some, Option.bind_some, Prod.fst_add, Prod.fst_sum, shifted, modp_add, modp_scale]
  rw [sum_congr rfl nonce, modp_sum, ← add_sum_erase _ _ P.mem, add_assoc, add_sub_assoc _ (scale _ _ + _), ← sh,
    ← add_sum_erase _ _ P.mem, sum_add_distrib, sum_add_distrib]
  abel
omit ht H P in
theorem release_grown (c : Core U Z) (b m π) : Grown c (release N d c b m π).2 := by
  rcases release_cases (c := c) d b m π with e | ⟨y, hy, e⟩ <;> rw [e]
  · exact .refl c
  · exact Grown.acted _ hy ⟨fun _ _ h => h, fun _ _ h => h⟩
/-- The response under the two hosts. -/
theorem Tie.respond (hρ : Γ.OnLines) (al : #(insert (id, b) (answers t.1)) ≤ N.s) : Coupled (fun r r' => r.1 = r'.1 ∧ Tie U Z d a K K' r.2 r'.2) 1 0
    (leftOp U j g d a i (.respond id q.set (q.order.number b n) ct lab x os ls) L)
    (nowOp U Z j g N d a K i (.respond id q.set (q.order.number b n) ct lab x os ls) R) := by
  have hi := (mem_sdiff.1 P.mem).2
  have same (l) (hl : l ∈ U.1) := ht.pair_open i hl lab
  have fin {r r' z c'} (hr : r ∈ (maskRun (L.1.1.1.vault i).pair lab i q.set L.2).support)
      (hr' : r' ∈ (maskRun (fun l => K (min i l) (max i l)) lab i (q.set ∩ U.1) R.1.1.table).support)
      (sh : Shows (Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view) r.2 r'.2) (hc : Grown R.2.1.1 c')
      (hz : z = modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (d.share q.set i) +
        maskSum (L.1.1.1.vault i).pair lab i ((q.set \ U.1).erase i) r.2) :
      modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 ((L.1.1.1.vault i).key.share q.set i) +
        r.1 = z + r'.1 ∧ Tie U Z d a K K' (L.1, r.2) (Sess.responded R r'.2 lab i z c') := by
    obtain ⟨a1, a2, a3⟩ := mem_maskRun _ _ _ hr
    obtain ⟨b1, -, b3⟩ := mem_maskRun _ _ _ hr'
    refine ⟨?_, ht.responded H P a1 a2 (b1.mono fun _ ⟨_, _, e⟩ => ⟨_, _, e⟩) sh hc hz⟩
    rw [hz, a3, b3, (ht.keys i).1, share_heldBy, add_assoc (_ + _), maskSum, ← sum_inter_add_sum_sdiff _ U.1, add_comm (∑ _ ∈ _, _),
      erase_inter, erase_sdiff_comm]
    refine congrArg _ (congrArg _ (sum_congr rfl fun l hl => ?_))
    have hl := (mem_inter.1 (mem_of_mem_erase hl)).2
    have : r'.2 (.mask (K (min i l) (max i l)) lab) = r.2 (.mask ((L.1.1.1.vault i).pair l) lab) := by
      rw [(same l hl).1]; exact (sh _).trans (if_neg (same l hl).2)
    simp only [this]
  rw [left_respond, now_respond (hq := P.pool), q.order.number_div P.small, q.order.number_mod P.small]
  refine coupled_map_left ?_
  split_ifs with all
  · obtain ⟨read, val⟩ := ht.last H P hρ al all
    refine coupled_map_right (f := fun r => _) ((coupled_left (coupled_right (masks_read ht.table same read) fun _ h => h)
      fun _ h => h).mono (fun r r' e => ?_) le_rfl le_rfl)
    exact fin e.2 e.1.2 e.1.1 (release_grown _ _ _ _) (val.trans (by rw [maskSum_widens _ _ _ (mem_maskRun _ _ _ e.2).1 read]))
  · obtain ⟨l₀, h₀, e₀⟩ : ∃ l ∈ (q.set \ U.1).erase i, R.1.1.bare lab l = none := by
      by_contra! c; exact all c
    have hid {l} (hl : l ∈ (q.set \ U.1).erase i) : l ∉ U.1 := (mem_sdiff.1 (mem_of_mem_erase hl)).2
    have new : L.2 (.mask ((L.1.1.1.vault i).pair l₀) lab) = none := by
      by_contra c
      rw [ht.hidden_key hi (hid h₀)] at c
      rcases lt_or_gt_of_ne (ne_of_mem_erase h₀) with x | x
      · rw [min_eq_right x.le, max_eq_left x.le] at c
        exact (ht.masks _ _ _ x (hid h₀) hi c).elim (· e₀) (· (P.bare_none H))
      · rw [min_eq_left x.le, max_eq_right x.le] at c
        exact (ht.masks _ _ _ x hi (hid h₀) c).elim (· (P.bare_none H)) (· e₀)
    have cp := masks_fresh ht.table same (fun l hl => ⟨i, l, hi, hid hl, (ne_of_mem_erase hl).symm, rfl⟩) h₀ new (fun l hl e => by
      rw [(ht.keys i).2] at e
      rcases ht.lone.pair (ne_of_mem_erase hl).symm hi (hid hl) e with ⟨-, e⟩ | ⟨-, e⟩
      exacts [e, absurd e (ne_of_mem_erase hl)])
      (modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) x.2 (d.share q.set i))
    have := coupled_map_right (f := fun y : (Response × Table Γ) × Response => (y.2 + y.1.1, Sess.responded R y.1.2 lab i y.2 R.2.1.1))
      (Rel := fun r r' => modp (((L.1.1.1.vault i).drawn (id, q.order.number b n)).elim 0 (·.2.1)) +
        timesShare (Γ := Γ) x.2 ((L.1.1.1.vault i).key.share q.set i) + r.1 = r'.1 ∧ Tie U Z d a K K' (L.1, r.2) r'.2)
      ((coupled_left (coupled_right cp fun _ h => h) fun _ h => h).mono (fun r r' e => by
        obtain ⟨y, hy, hy'⟩ := (PMF.mem_support_bind_iff ..).1 e.1.2
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
        exact fin e.2 hy e.1.1.1 (.refl _) e.1.1.2) le_rfl le_rfl)
    simp only [PMF.map_bind, PMF.map_comp] at this
    exact this
omit ht H P

theorem tieAt7 : TieAt 7 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, ls, rfl⟩ : ∃ i run id b ls, x = .step i run (.inr (.answer id b ls)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi al H ht => ?_
  by_cases e : ∃ p ∈ (t.2 i).pools id, ∃ ct n x os ℓ, p.stage b = .proved ct n x os ℓ
  swap
  · rw [answer_refused _ _ _ _ _ _ fun p hp ct n x os ℓ st => e ⟨p, hp, ct, n, x, os, ℓ, st⟩]
    exact Coupled.pure (.inr ⟨rfl, ht⟩)
  obtain ⟨h, hh, ct, n, x, os, ℓ, st⟩ := e
  rw [answer_run (fun id n => left_linkIn U j g d a i id n L) (fun id x => left_check U j g d a i id x L) _ _ _ _ _ _ hh st,
    answer_run (fun id n => now_linkIn U Z j g N d a K i id n R) (fun id x => now_check U Z j g N d a K i id x R) _ _ _ _ _ _ hh st]
  simp only [ht.shown, ht.linkIn]
  split_ifs with ok
  swap
  · exact Coupled.pure (.inr ⟨rfl, ht⟩)
  have c := coupled_right (ht.label i (.label ct n (onSet h.set os) (onSet h.set ls))) (H.labelled (K := K) (rows_T hρ))
  refine coupled_bind c fun ⟨lab, L₁⟩ ⟨lab', R₁⟩ ⟨e, s⟩ => Coupled.map ?_
  rcases e with e | ⟨e, ht⟩
  · exact coupled_of_supports fun r hr r' hr' => .inl (halted_right U Z j g N d a K K' (.act i (.respond ..)) _ _
      (halted_left U Z j g d a K' (.act i (.respond ..)) _ _ e r hr) r' hr' :)
  obtain rfl : lab = lab' := e
  obtain ⟨H, lb, e⟩ := s.resolve_left ht.stop.2
  obtain ⟨q, e1, e2, P⟩ := H.answering hh st (e ▸ ok) lb
  rw [e1, e2]
  exact (ht.respond H P hρ al).mono (fun r r' e => .inr ⟨by rw [e.1], e.2⟩) le_rfl le_rfl

end Glaze.Game.Joined.Sess
