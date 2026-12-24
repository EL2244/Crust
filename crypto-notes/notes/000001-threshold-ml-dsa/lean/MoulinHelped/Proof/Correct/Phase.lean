import MoulinHelped.Proof.Correct.Arithmetic
import MoulinHelped.Proof.Correct.Log
import MoulinHelped.Proof.Simulation.All
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C : Crowd G} {v : Phase G} {j : Party G} {o : OutputShares}

theorem taken_congr {key d d'} (e : C.rep d 3 = C.rep d' 3) : C.taken g d key = C.taken g d' key := by
  rw [Crowd.taken, Crowd.live_congr g key e, Crowd.acc_congr g key e]; rfl
theorem sent_facts (T : s.Tidy g cs) (L : Logged g s cs) (hC : cs[v.no]? = some C) {S K} (ht : v.d.task = .batch S v.key K) (h : v.Sent s j o) :
    C.t = v.d.task ∧ C.Under v.d ∧ C.at v.d = 3 ∧ C.Tries v.d ∧ (∀ x, x ≠ .wideMask → x ≠ .part → o x = C.E j x) ∧
    v.lw j = cut (0, 1536 * (C.ts v.d).length) (signW (g (.a v.key.rho)) (C.ts v.d) o) ∧
    (j ∈ C.t.parties → v.lb j = accPoints C.t (C.live g v.d v.key) (gvOf (C.live g v.d v.key) (C.gv g v.d v.key)) o) ∧
    v.lz j = ofQ (byAttempt (C.taken g v.d v.key) 1280 fun τ => nth (signZ (C.c g v.d v.key) o τ)) := by
  obtain ⟨a, ha, rfl, own, w, t, past, b₁, b₂, b₃, b₄, b₅, b₆, lg, h2, h5, h6⟩ := h
  have hC' : cs[a.own.1]? = some C := by rw [own]; exact hC
  have F := fine_of T ha hC'
  have P := L a ha C hC' w
  have u := F.under.1
  have ct : C.t = .batch S v.key K := by rw [← u.t, t, ht]
  have len : a.log.length = 6 := by simpa using congrArg List.length lg
  have at' (n) (hn : n ≤ C.at a.transcript) : a.transcript.upto (a.transcript.past.length - (n + 0)) = a.transcript.upto (C.len + (C.at a.transcript - n)) := by
    rw [u.length]; congr 1; omega
  have Q (n) (hn : n < 6) : ∃ y, a.log[n]? = some y ∧ n ≤ C.at a.transcript ∧ y.2 = y.1.body o ∧
      ∃ k, (C.flow g a.party (a.transcript.upto (C.len + (C.at a.transcript - n)))).head g = .send y.1 k := by
    obtain ⟨h1, k, h2, h3⟩ := P n _ (List.getElem?_eq_getElem (by omega))
    exact ⟨_, List.getElem?_eq_getElem (by omega), h1, by rw [h3, own], k, at' n h1 ▸ h2⟩
  have eight : C.at a.transcript = 8 := by
    obtain ⟨_, -, h5, -⟩ := Q 5 (by omega)
    obtain ⟨_, -, -, -, k, h0⟩ := Q 0 (by omega)
    have := (batch_head ct h0).2.1
    rw [Crowd.at_upto (by omega)] at this
    by_contra ne
    obtain ⟨_, -, -, -, k, h0⟩ := Q (C.at a.transcript - 2) (by omega)
    have := (batch_head ct h0).1
    rw [Crowd.at_upto (by omega)] at this
    omega
  have d : v.d = a.transcript.upto (C.len + 3) := by
    show (⟨v.d.task, v.d.past⟩ : Transcript G) = ⟨_, _⟩
    rw [← t, ← past, u.length, eight]; congr 2; omega
  have rep (n) (hn : 3 ≤ n) : C.rep (a.transcript.upto (C.len + n)) 3 = C.rep v.d 3 := by
    rw [d, Crowd.rep, Crowd.rep, Transcript.reply_upto _ (by unfold Crowd.len; omega), Transcript.reply_upto _ (by unfold Crowd.len; omega)]
  have body (n : ℕ) (b) (hb : [b₆, b₅, b₄, b₃, b₂, b₁][n]? = some b) {y : Outgoing G OutputShares × Message G} (hy : a.log[n]? = some y) : b = y.2 := by
    rw [← lg, List.getElem?_map, hy] at hb; exact (Option.some.inj hb).symm
  have three : C.at v.d = 3 := by rw [d]; exact Crowd.at_upto (by omega)
  refine ⟨ct.trans ht.symm, d ▸ u.upto 3, three, fun _ => ?_, ?_, ?_, fun hj => ?_, ?_⟩
  · have e := Crowd.ts_congr (rep 8 (by omega))
    rw [← eight, Crowd.upto_at u] at e
    rw [← e]; exact F.under.2.2 ⟨by rw [ct], by omega⟩
  · obtain ⟨u, hu⟩ := F.own
    intro x h1 h2
    rw [show o = a.own.2 by rw [own], hu, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, Crowd.owns]
    split_ifs
    exacts [Function.update_of_ne h2 .., rfl]
  · obtain ⟨y, hy, -, e, k, hd⟩ := Q 4 (by omega)
    rw [eight] at hd
    obtain ⟨st, f⟩ := (batch_head ct hd).2.2.1 (Crowd.at_upto (by omega))
    rw [← h2, body 4 b₂ rfl hy, e, f, Crowd.ts_congr (rep _ (by omega))]; rfl
  · obtain ⟨y, hy, -, e, k, hd⟩ := Q 1 (by omega)
    rw [eight] at hd
    obtain ⟨st, f⟩ := (batch_head ct hd).2.2.2.1 (Crowd.at_upto (by omega))
    rw [← h5, body 1 b₅ rfl hy, e, f, Crowd.live_congr g _ (rep _ (by omega)), Crowd.gv_congr g _ (rep _ (by omega))]
    exact if_pos hj
  · obtain ⟨y, hy, -, e, k, hd⟩ := Q 0 (by omega)
    rw [eight] at hd
    have f := (batch_head ct hd).2.2.2.2 (Crowd.at_upto (by omega))
    rw [← h6, body 0 b₆ rfl hy, e, f, Crowd.zSent, taken_congr (rep _ (by omega)), Crowd.c_congr g _ (rep _ (by omega))]

theorem head_eq (un : C.Under v.d) (at3 : C.at v.d = 3) : v.d.past.head? = some (C.rep v.d 3) := by
  have l := un.length
  rw [at3] at l
  rw [Crowd.rep, ← l, Transcript.reply, List.getD_eq_getElem?_getD, List.getElem?_reverse (by unfold Crowd.len at l; omega),
    List.head?_eq_getElem?, show v.d.past.length - 1 - (v.d.past.length - 1) = 0 by omega, List.getElem?_eq_getElem (by unfold Crowd.len at l; omega)]
  rfl
theorem ts_eq (un : C.Under v.d) (at3 : C.at v.d = 3) : v.attempts = C.ts v.d := by rw [Phase.attempts, head_eq un at3]; rfl
def picksAt (g : Oracles) (v : Phase G) : ℕ → Option Pick := let A := g (.a v.key.rho)
  Ask.ans g (.offsets v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg) (v.digits A))
theorem fails_eq (held good) (z : GameState G) : let A := g (.a v.key.rho); fixed g (fails v held good z) = match picksAt g v v.τ, v.digits A v.τ with
    | some p, some wt => let σ := assemble (v.key.pk A) wt p (v.z (picksAt g v) p)
      fixed g (do let ok ← KeyOnly.accepts hash 55 (v.key.pk A) v.msg σ
                  pure (decide (v.τ ∈ v.taken (picksAt g v) ∧ ∃ a o, held z A (picksAt g v) a o ∧ ¬ good z A a o p σ ok)))
    | _, _ => PMF.pure false := by
  intro A
  have e : fixed g (each 32 fun τ : Fin 32 => (v.digits A τ).elim (pure none)
      (pickOffset v.d.task.row hash A (Up.Table.mu g (v.key.pk A) v.msg))) =
      PMF.pure fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases v.digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A
      (Up.Table.mu g (v.key.pk A) v.msg))) ⟨τ, h⟩ else none) = picksAt g v := funext fun τ => by
    simp only [picksAt, Ask.ans, dite_eq_ite, A]
  rw [fails, fixed_bind, show fixed g (call (Ora.a v.key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash (v.key.pk A) v.msg) = PMF.pure (Up.Table.mu g (v.key.pk A) v.msg) from rfl, PMF.pure_bind,
    fixed_bind, e, PMF.pure_bind]
  dsimp only
  rw [pk, congrFun pk v.τ]
  cases picksAt g v v.τ <;> cases v.digits A v.τ <;> rfl
theorem fails_spec {held good} {z : GameState G} (h : fixed g (fails v held good z) true ≠ 0) : let A := g (.a v.key.rho)
    ∃ p wt ok, picksAt g v v.τ = some p ∧ v.digits A v.τ = some wt ∧ v.τ ∈ v.taken (picksAt g v) ∧
      let σ := assemble (v.key.pk A) wt p (v.z (picksAt g v) p)
      (Accepted g (v.key.pk A) v.msg σ → ok) ∧ ∃ a o, held z A (picksAt g v) a o ∧ ¬ good z A a o p σ ok := by
  intro A
  rw [fails_eq] at h
  split at h
  · rename_i p wt hp hw
    dsimp only at h
    rw [fixed_bind, accepts_eq, PMF.pure_bind, fixed_pure, PMF.pure_apply] at h
    have h' := of_decide_eq_true (Eq.symm (by_contra fun n => h (if_neg n)))
    refine ⟨p, wt, _, hp, hw, h'.1, fun acc => ?_, h'.2⟩
    rw [Accepted, accepts_eq] at acc
    have := congrArg PMF.support acc
    simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at this
    exact of_eq_true this
  · exact absurd (by rw [PMF.pure_apply, if_neg nofun]) h

variable {w : World G} {ds : List (Due G)} {a : PrepRun G} {E : Party G → OutputShares} {A : Mat}
theorem held_due (hG : G.Ok) (W : Well w g s ds) (H : v.Ready (w, s) A a) : ∃ D κ, ds[v.no]? = some D ∧ a.result = some κ ∧
    D.told = v.told ∧ κ.revealed = v.told ∧ a.transcript.past.length = D.base.past.length + 1 ∧ a.transcript.upto D.base.past.length = D.base := by
  obtain ⟨ha, hI, hno, κ, hκ, told⟩ := H.passed
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hI
  obtain ⟨no, D, x, hD, hp, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes ha hκ hI
  have e : no = v.no := by
    have h1 : (w.committed.map (·.1))[no]? = some I := by rw [List.getElem?_map, hp]; rfl
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 W.sane.passed.1).1 (h1.trans (hI.symm.trans hno.symm))
  have t : κ.revealed = D.told := congrArg Entry.revealed en
  exact ⟨D, κ, e ▸ hD, hκ, t ▸ told, told, len, up⟩
structure Tied (w : World G) (ds : List (Due G)) (v : Phase G) (E : Party G → OutputShares) (D : Due G) : Prop where
  due : ds[v.no]? = some D
  task : D.base.afterCommit.task = v.d.task
  told : D.told = v.told
  under : (Up.crowdOf w v.no D).Under v.d
  three : (Up.crowdOf w v.no D).at v.d = 3
  tries : (Up.crowdOf w v.no D).Tries v.d
  own : ∀ j ∈ v.d.task.parties \ G.corrupt, ∀ x, x ≠ .wideMask → x ≠ .part → E j x = (Up.crowdOf w v.no D).E j x
theorem ready_due (hG : G.Ok) (W : Well w g s ds) (H : v.Ready (w, s) A a) : ∃ D, ds[v.no]? = some D ∧ D.base.afterCommit.task = v.d.task ∧ D.told = v.told ∧
    (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) ∧ v.d.task.Ok ∧ (v.d.task.parties \ G.corrupt).Nonempty := by
  obtain ⟨D, κ, hD, -, told, -, -, up⟩ := held_due hG W H
  obtain ⟨aft, S, K, ht⟩ := H.task
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, hD]; rfl
  have ct : D.base.afterCommit.task = v.d.task := by rw [Transcript.after_t, ← up, aft]; rfl
  have ok : v.d.task.Ok := ct ▸ W.tidy.ok hC
  exact ⟨D, hD, ct, told, hC, ok, card_pos.1 (by have := honest_more hG ok (by rw [ht]; rfl); omega)⟩
theorem held_tied (hG : G.Ok) (W : Well w g s ds) (L : Logged g s (w.crowds ds)) {pick} (H : v.Completed (w, s) A pick a E) : ∃ D, Tied w ds v E D := by
  obtain ⟨D, hD, ct, told, hC, -, j, hj⟩ := ready_due hG W H.toReady
  obtain ⟨-, S, K, ht⟩ := H.task
  obtain ⟨-, un, at3, tries, -⟩ := sent_facts W.tidy L hC ht (H.sent j hj)
  exact ⟨D, hD, ct, told, un, at3, tries, fun j hj => (sent_facts W.tidy L hC ht (H.sent j hj)).2.2.2.2.1⟩
section
variable {D : Due G} (hG : G.Ok) (W : Well w g s ds) (H : v.Ready (w, s) (g (.a v.key.rho)) a) (T : Tied w ds v E D)
include T
theorem Tied.tot {x : Output} (hx : x ≠ .wideMask) (hx' : x ≠ .part) : secretOf v.d.task.parties v.d.task.f E x = (Up.crowdOf w v.no D).tot x := by
  rw [Crowd.tot, show (Up.crowdOf w v.no D).t = v.d.task from T.task]
  exact total_congr fun j hj => T.own j hj x hx hx'
include W H
theorem Tied.digits (y : Vals) (e : v.cw 0 = y) :
    v.digits (g (.a v.key.rho)) = tildes ((Up.crowdOf w v.no D).pool g v.key) ((Up.crowdOf w v.no D).ts v.d) y := funext fun τ => by
  set C := Up.crowdOf w v.no D
  obtain ⟨-, S, K, ht⟩ := H.task
  have ct : C.t = v.d.task := T.task
  have cr := W.tidy.crowds.2 v.no C (by rw [Up.crowds_get, T.due]; rfl)
  rw [Phase.digits, tildes, ts_eq T.under T.three, e]
  by_cases hτ : τ ∈ C.ts v.d
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((T.tries ⟨by rw [ct, ht], T.three.ge⟩).2.2 τ hτ)
    have hx' : v.told τ = some x := by rw [← T.told]; exact hx
    have word : C.base.reply 4 = v.d.reply 4 := T.under.pre.reply (cr.2.2.2.1 (by rw [ct, ht]; rfl))
    have img : v.image (g (.a v.key.rho)) τ = (C.pool g v.key).on (C.ts v.d) τ := by
      have hC : C.told τ = some x := hx
      simp only [ReadyBatch.on, if_pos hτ, Crowd.pool, hC, Option.map_some, Option.getD_some, word, ct]
      funext k; simp only [Phase.image, hx', Option.getD_some]
    rw [img]
  · rw [List.idxOf?_eq_none_iff.2 hτ, Option.map_none, Option.map_none]
include hG
theorem Tied.key (one : ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y') (whole : ¬ s.BrokenAt g) :
    ∃ k c, s.Consistent (g (.a v.key.rho)) v.key k ∧ c 0 = keyAndGram (G.params v.key.committee).row k ∧
      ∀ j ∈ v.d.task.parties \ G.corrupt, E j .key = curve v.d.task.f c (G.point j) := by
  obtain ⟨-, S, K, ht⟩ := H.task
  obtain ⟨r, hr⟩ := H.reported
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ s.reports, x.2.keyNo = v.key.keyNo → s.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole ⟨_, e⟩
  obtain ⟨rng, pass, im, c, c0, tg, hc⟩ : s.Consistent (g (.a v.key.rho)) v.key k := hk _ hr rfl
  refine ⟨k, fun m => cutL (2944, 1280) (c m), ⟨rng, pass, im, c, c0, tg, hc⟩, c0, fun j hj => ?_⟩
  have ok : v.d.task.Ok := T.task ▸ W.tidy.ok (C := Up.crowdOf w v.no D) (by rw [Up.crowds_get, T.due]; rfl)
  have bt : D.base.afterCommit.task = .batch S v.key K := T.task.trans ht
  have m := Up.share_mem (.inl ⟨K, bt⟩) (by rw [T.task]; exact (mem_sdiff.1 hj).1) ((W.keys _ D T.due).1 j (by rw [T.task]; exact hj))
  have home : v.d.task.committee = v.key.committee := by rw [ht]; rfl
  rw [T.own j hj .key nofun nofun, Task.f, home, ← map_curve, ← one _ _ _ _ m (hc j (mem_sdiff.2 ⟨home ▸ ok.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩))]
  show fill D.base.afterCommit.task j _ _ .key = _
  rw [bt]; simp only [fill, Function.update_self]; rfl
end
theorem signs_at (H : v.Ready (w, s) (g (.a v.key.rho)) a) {k} (wh : s.Consistent (g (.a v.key.rho)) v.key k)
    (key : secretOf v.d.task.parties v.d.task.f E .key = keyAndGram (G.params v.key.committee).row k) {p wt} {ok : Prop} (hp : picksAt g v v.τ = some p)
    (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (mem : v.τ ∈ v.attempts)
    (cw : ∀ i : Fin (6 * 256), (v.cw 0 (1536 * v.attempts.idxOf v.τ + i)).2 = imageOf (g (.a v.key.rho)) (fun k => (secretOf v.d.task.parties v.d.task.f E (.nonce v.τ) k).2) i)
    (cz : ∀ i : Fin (5 * 256), (v.cz 0 (1280 * (v.taken (picksAt g v)).idxOf v.τ + i)).2 =
      (secretOf v.d.task.parties v.d.task.f E (.nonce v.τ) i).2 + scale p.c (fun k => (secretOf v.d.task.parties v.d.task.f E .key k).2) i)
    (acc : Accepted g (v.key.pk (g (.a v.key.rho))) v.msg (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) → ok) :
    v.Signs (w, s) (g (.a v.key.rho)) a E p (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) ok := by
  set A := g (.a v.key.rho) with hA
  have hz : v.z (picksAt g v) p = (v.y E).1 + offset p.k + scale p.c (modq k.1) := by
    have e : (fun i : Fin (5 * 256) => (secretOf v.d.task.parties v.d.task.f E .key i).2) = modq k.1 := funext fun i => by
      have := i.2
      simp [key, keyAndGram, cut, flat, nth, modq, show i.val < 1280 by omega, show i.val < 2816 by omega]
    funext i
    simp only [Phase.z, Phase.y, Pi.add_apply, cz, e, both, Prod.fst_add]
    ring
  refine ⟨k, wh, hz, fun sh => acc ?_⟩
  have hwt : wt = enc' 14 (A.app (v.y E).1 + (v.y E).2) := by
    rw [Phase.digits, (idxOf?_get mem).1, Option.map_some, Option.some.injEq] at hw
    rw [← hw, H.word]; refine congrArg (enc' 14) (funext fun i => ?_)
    simp only [cw, imageOf, Phase.y, Prod.fst_add, Prod.snd_add, app_add, Pi.add_apply]
    ring
  have pk : v.key.pk A = ⟨v.key.rho, A, high (Common.image A k)⟩ := by rw [wh.2.2.1]; rfl
  have := honest g v.d.task.row v.key.rho A k v.msg (v.y E) p
  rw [hz, hwt, pk] at sh ⊢
  refine this (picked_iff.2 ?_) sh
  have lt : v.τ < 32 := by by_contra n; simp [picksAt, Ask.ans, n] at hp
  simp only [picksAt, Ask.ans, if_pos lt, ← hA, hw, Option.bind_some, hwt, pk] at hp
  exact hp
theorem signs_of (hG : G.Ok) (W : Well w g s ds) (L : Logged g s (w.crowds ds))
    (one : ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y') (whole : ¬ s.BrokenAt g) {pick}
    (H : v.Completed (w, s) (g (.a v.key.rho)) pick a E) {p wt} {ok : Prop} (hp : picksAt g v v.τ = some p)
    (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (picksAt g v))
    (acc : Accepted g (v.key.pk (g (.a v.key.rho))) v.msg (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) → ok) :
    v.Signs (w, s) (g (.a v.key.rho)) a E p (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) ok := by
  obtain ⟨D, T⟩ := held_tied hG W L H
  obtain ⟨k, c, wh, c0, hc⟩ := T.key hG W H.toReady one whole
  obtain ⟨-, S, K, ht⟩ := H.task
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, T.due]; rfl
  have totx (τ) := T.tot (x := .nonce τ) nofun nofun
  have totc (τ) := T.tot (x := .noise τ) nofun nofun
  have dig := T.digits W H.toReady
  set C := Up.crowdOf w v.no D
  have ct : C.t = v.d.task := T.task
  have ok' : v.d.task.Ok := ct ▸ W.tidy.ok hC
  have F (j) (hj : j ∈ v.d.task.parties \ G.corrupt) := (sent_facts W.tidy L hC ht (H.sent j hj)).2.2.2.2.2
  have ts : v.attempts = C.ts v.d := ts_eq T.under T.three
  have msg : v.msg = C.msg v.d := by rw [Phase.msg, head_eq T.under T.three]; rfl
  have cw : v.cw 0 = C.w g v.d v.key := by
    rw [fit_total hG ok' (by rw [ht]; rfl) H.fits.1 ((lin_signW _ (C.ts v.d)).cut _) fun j hj => (F j hj).1, Crowd.w]
    simp only [signW, totx]
  have pk : picksAt g v = C.pick g v.d v.key := by
    unfold picksAt Crowd.pick Crowd.mu; dsimp only; rw [dig _ cw, msg, ct]
  have live : v.attempts.filter (picksAt g v · ≠ none) = C.live g v.d v.key := by
    rw [Crowd.live, ts, pk]; congr 1; funext τ; simp [Crowd.c]
  have cb : v.cb 0 = C.acc g v.d v.key := by
    rw [fit_total hG ok' (by rw [ht]; rfl) H.fits.2.1 (lin_accPoints C.t _ _) fun j hj => (F j hj).2.1 (ct ▸ (mem_sdiff.1 hj).1), Crowd.acc]
    simp only [accPoints, totc]
  have taken : v.taken (picksAt g v) = C.taken g v.d v.key := by rw [Phase.taken, live, cb, Crowd.taken]
  have cz : v.cz 0 = ofQ (byAttempt (C.taken g v.d v.key) 1280 fun τ => nth (signZ (C.c g v.d v.key) (secretOf v.d.task.parties v.d.task.f E) τ)) :=
    fit_total hG ok' (by rw [ht]; rfl) H.fits.2.2 (.ofQ fun k => .byTry _ _ (fun τ k => .nth (fun c => half_signZ _ τ c) k) k) fun j hj => (F j hj).2.2
  have hc' : C.c g v.d v.key v.τ = some p.c := by rw [Crowd.c, ← pk, hp]; rfl
  have mem : v.τ ∈ v.attempts := (List.mem_filter.1 (List.mem_filter.1 tk).1).1
  refine signs_at H.toReady wh ((curve_total hG ok' (by rw [ht]; rfl) (.name .key) hc).symm.trans c0) hp hw mem (fun i => ?_) (fun i => ?_) acc
  · rw [ts] at mem
    have lt : 1536 * (C.ts v.d).idxOf v.τ + i.val < 1536 * (C.ts v.d).length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [ts, cw, Crowd.w, cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin, totx]
  · simp only [cz, taken, ofQ, byTry_at _ (idxOf?_get (taken ▸ tk)).2 (show i.val < 1280 from i.2), nth_fin, signZ, hc', Option.getD_some]
end MoulinHelped.Correct
