import Glaze.Game.Quantum.Proof.Sessions.TiedStand
import Glaze.Game.Quantum.Proof.Sessions.TiedLight
/-! # Reveal on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_off update_on Widens)
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {i : Party Γ.ρ} {run : ℕ} {id : B32} {b : ℕ}
  {cms : Party Γ.ρ → Dig} {sums : Block Γ (Pad 10)}

theorem reveal_refused (k : Public) {l : Ledger Γ} (h : ∀ p, l.pools id = some p → l.approved run ≠ none → p.stage b ≠ .committed (cms i)) :
    control k i run (.inr (.reveal id b cms sums)) l = pure (.refused, l) := by
  simp only [control]
  split
  · exact if_neg (h _ ‹_› (by simp [*]))
  · rfl
/-- The commitments of the members. -/
abbrev among (S : Finset (Party Γ.ρ)) (c : Party Γ.ρ → Dig) (l : Party Γ.ρ) : Option Dig := if l ∈ S then some (c l) else none
theorem reveal_run (k : Public) {l : Ledger Γ} {p M} (hp : l.pools id = some p) (hM : l.approved run = some M)
    (hs : p.stage b = .committed (cms i)) : control k i run (.inr (.reveal id b cms sums)) l = (do
      let mu ← digest (fun x => op (.hash x)) k.pk M
      let ct ← op (.ora (.content id (p.tag.getD 0) b mu (among p.set cms) sums))
      pure (.seed (← op (.open id b ⟨M, cms, sums⟩)), l.staged id p b (.bound ⟨M, cms, sums⟩ ct))) := by
  simp only [control, hp, hM, if_pos hs]
theorem at_pure {α : Type} {p : PMF α} {a x} (e : p = .pure a) (h : x ∈ p.support) : x = a := (PMF.mem_support_pure_iff _ _).1 (e ▸ h)
theorem mu_ne_nil (g : Bytes → Out) (pk : PK) (m : Bytes) : muOf g pk m ≠ [] := fun e => by
  have := congrArg List.length e
  rw [muOf, take, List.length_take, List.length_ofFn] at this
  exact absurd this (by decide)
variable {D : Late Γ} {R : Sess.Real Γ} {S c} {w : RSt Γ}
theorem Mid.point (h : Mid F N D R i id b S cms sums univ c w) (tag mu) :
    moved F c.2.2.stand id tag b mu (among S cms) sums = .content id tag b mu (among S c.1) c.2.1 := by
  unfold moved
  congr 1
  · funext l; unfold among; split_ifs with k
    exacts [congrArg some (h.known l (by simpa using k)).2.symm, rfl]
  · rw [h.sums, inter_comm, ← sum_ite_mem]
    refine congrArg _ (sum_congr rfl fun l _ => ?_)
    unfold among; split_ifs <;> rfl
/-- A new pair of contents. -/
theorem Contents.bind {md st tw spare looked sn} (C : Contents F md st tw spare looked sn) {tag mu cms sums ct ct'} (hmu : mu ≠ [])
    (val : ct = F.M (.content id tag b mu cms sums)) (new : ¬ ∃ z ≠ Mine.content id tag b mu cms sums, (z, ct) ∈ looked)
    (seen : sn (moved F st id tag b mu cms sums) = some ct') (known : ∀ l c, cms l = some c → Known md st (id, b, l) c) :
    Contents F md st (update tw (id, b, i) (some (ct, ct'))) spare (insert (.content id tag b mu cms sums, ct) looked) sn := by
  refine ⟨fun id' b' i' a a' e => ?_, fun _ _ _ _ _ _ a e => e.elim (fun e => by cases e; exact val) (C.value _ _ _ _ _ _ a),
    fun z z' a e e' => ?_, C.right, C.spare⟩
  · by_cases k : (id', b', i') = (id, b, i)
    · cases k; rw [update_self] at e; cases e; exact ⟨tag, mu, cms, sums, hmu, .inl rfl, seen, known⟩
    · obtain ⟨tag, mu, cms, sums, h1, h2, h3⟩ := C.twin id' b' i' a a' ((update_of_ne k ..).symm.trans e)
      exact ⟨tag, mu, cms, sums, h1, .inr h2, h3⟩
  · rcases e with e | e <;> rcases e' with e' | e'
    · exact (Prod.mk.inj (e.trans e'.symm)).1
    · cases e; exact by_contra fun k => new ⟨z', Ne.symm k, e'⟩
    · cases e'; exact by_contra fun k => new ⟨z, k, e⟩
    · exact C.left z z' a e e'
/-- The desk and the right side after the step. -/
abbrev deskAfter (D : Late Γ) (id : B32) (b : ℕ) (i : Party Γ.ρ) (cms : Party Γ.ρ → Dig) (z : Ora Γ) (ct : z.Ans) : Late Γ :=
  openAt (listAll (D.looked z ct) id b cms) (id, b, i)
abbrev rightAfter (w : RSt Γ) (id : B32) (b : ℕ) (i : Party Γ.ρ) (x : View Γ) : RSt Γ := ((w.1.1, { w.1.2 with
    view := update w.1.2.view (id, b, i) (some x)
    seen := update w.1.2.seen (.padCommit id i b ((w.1.1.vault i).seed (id, b))) (w.1.2.cm (id, b, i)) }), w.2)
theorem Mid.close (H : Good F N led u v) {p stage M tag y r} (hp : (N.ledger i).pools id = some p)
    (hp' : (led i).pools id = some { p with stage := stage }) (free : N.twin (id, b, i) = none) (hy : u.2.sealed (id, b, i) = some y)
    (h : Mid F N u.2 v.1.1 i id b p.set cms sums univ c w) {ct} (val : ct = F.M (.content id tag b (muOf F.g F.k.pk M) (among p.set cms) sums))
    (hr : r ∈ (ro Ora.law (.content id tag b (muOf F.g F.k.pk M) (among p.set c.1) c.2.1) w.2).support)
    (calm : ¬ Stop (u.1, deskAfter u.2 id b i cms (.content id tag b (muOf F.g F.k.pk M) (among p.set cms) sums) ct)
      (asked F w (.content id tag b (muOf F.g F.k.pk M) (among p.set c.1) c.2.1) r)) :
    Good F { N with
        stand := c.2.2.stand, opened := update N.opened (id, b, i) (some y), twin := update N.twin (id, b, i) (some (ct, r.1))
        ledger := update N.ledger i ((N.ledger i).staged id p b (.bound ⟨M, cms, sums⟩ ct)) }
      (update led i ((led i).staged id { p with stage := stage } b (.bound ⟨M, c.1, c.2.1⟩ r.1)))
      (u.1, deskAfter u.2 id b i cms (.content id tag b (muOf F.g F.k.pk M) (among p.set cms) sums) ct)
      (rightAfter (asked F w (.content id tag b (muOf F.g F.k.pk M) (among p.set c.1) c.2.1) r) id b i ⟨M, c.1, c.2.1⟩) := by
  obtain ⟨⟨⟨R, w⟩, T⟩, rfl⟩ : ∃ w', w' = w := ⟨w, rfl⟩
  obtain rfl : R = v.1.1 := h.real
  obtain ⟨W, e⟩ := Sess.widens_ro _ hr
  have E : Ext N.made N.stand N.twin N.made c.2.2.stand (update N.twin (id, b, i) (some (ct, r.1))) :=
    ⟨h.ext.made, h.ext.stand, fun a t k => (update_off fun q => by rw [q, free] at k; cases k).trans k⟩
  have s1 := (h.seeds.widen (W.mono fun _ k => k ▸ trivial)).note e
  have k := s1.sealed _ y hy
  have cm : w.cm (id, b, i) = some y.2.1 := by rw [s1.watch, s1.made]; simp [hy]
  have c1 := h.contents.note (a := r.1) (fun a k => Option.some.inj (e.symm.trans ((W.keep ((h.seeds.seen _ a k).trans_ne (Option.some_ne_none _))).trans
    (h.seeds.seen _ a k)))) fun k _ _ => .inl ((asked_calm fun s => calm (.inr s)).2.2 k)
  have known (l) (hl : l ∈ p.set) := h.known l (by simpa using hl)
  refine ⟨H.key, H.pair, H.lone, H.keys, H.vault, fun j => ?_, H.backed.staged hp b _, E.proofs H.proofs, ?_, ?_,
    E.masks (h.masks.widen (W.mono fun _ k _ _ _ _ _ _ _ q => by rw [k] at q; cases q))⟩
  · by_cases q : j = i
    · subst q
      simpa only [update_self] using (H.ledger j).staged E (fun id' b' n k => (update_off fun q => n (by cases q; rfl)).trans k) hp hp'
        (.bound ⟨M, cms, sums⟩ ct ⟨M, c.1, c.2.1⟩ r.1 update_on rfl known (h.sums.trans (by rw [inter_univ])))
    · simpa only [update_of_ne q] using E.ledger (fun id' b' k => (update_off fun n => q (by cases n; rfl)).trans k) (H.ledger j)
  · have := ((s1.note k.2.2.1).shows hy ⟨M, c.1, c.2.1⟩).relist (tw' := update N.twin (id, b, i) (some (ct, r.1))) le_rfl fun a n => by
      by_cases q : a = (id, b, i)
      · rw [q, update_self]; exact Option.some_ne_none _
      · rwa [update_of_ne q] at n ⊢
    rw [← cm, ← k.2.1] at this; exact this
  · have := (c1.note (z := .padCommit id i b y.1) (a := y.2.1) (fun a q => Option.some.inj (k.2.2.1.symm.trans (s1.seen _ a q)))
      fun _ _ _ => .inr _root_.id).bind (i := i) (ct' := r.1) (mu_ne_nil F.g F.k.pk M) val (fun q => calm (.inl (.inl (.inr q))))
      ((sn_moved (h.point ..)).trans (by rw [update_of_ne (by simp), update_self]; rfl)) fun l a q => by
        unfold among at q; split_ifs at q with n; cases q; exact (known l n).1
    rw [← cm, ← k.2.1] at this; exact this

theorem stepOk_reveal (hN : Γ.ρ.N ≤ 256) (id b cms sums) : StepOk F (.reveal id b cms sums) := by
  intro N led u v i run H r hr
  by_cases g : ∃ p, (N.ledger i).pools id = some p ∧ p.stage b = .committed (cms i) ∧ (N.ledger i).approved run ≠ none
  swap
  · have e : N.before F.U.1 i run (.reveal id b cms sums) = pure (some (.reveal id b cms sums), N) := by
      rcases hp : (N.ledger i).pools id with _ | p <;> simp only [Notes.before, Notes.stage, hp, Option.map]
      exact if_neg fun k => g ⟨p, hp, k⟩
    rw [e] at hr; rw [mem_lawWith_pure.1 hr]
    refine .inr ⟨fun _ => H, fun _ => ?_⟩
    have e1 := reveal_refused (sums := sums) F.k fun p hp k s => g ⟨p, hp, s, k⟩
    have e2 := reveal_refused (l := led i) (run := run) (b := b) (cms := cms) (sums := sums) F.k fun p' hp' k s => by
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (mt ((H.ledger i).absent_iff id).2 (hp'.trans_ne (Option.some_ne_none _)))
      obtain ⟨stage, h1, h2⟩ := (H.ledger i).held id p hp
      obtain rfl := Option.some.inj (hp'.symm.trans h1)
      refine g ⟨p, hp, ?_, (H.ledger i).approved ▸ k⟩
      have := h2 b
      rw [show stage b = _ from s] at this
      generalize p.stage b = t at this; cases this; rfl
    rw [e1, e2]
    exact Coupled.pure (.inr (closes_pure rfl ⟨_, by rw [e1]; rfl⟩ (H.same i)))
  obtain ⟨p, hp, hs, hM⟩ := g
  obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.1 hM
  obtain ⟨stage, hp', rel⟩ := (H.ledger i).held id p hp
  have rel := rel b
  rw [hs] at rel
  obtain ⟨made, free, hs'⟩ : N.made (id, b, i) = some (cms i) ∧ N.twin (id, b, i) = none ∧ stage b = .committed (cms i) := by
    generalize stage b = t at rel; cases rel; exact ⟨‹_›, ‹_›, rfl⟩
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ((congrFun H.seeds.made _).symm.trans made)
  have e : N.before F.U.1 i run (.reveal id b cms sums) = (fun r => (some (.reveal id b r.1 r.2.1), r.2.2)) <$>
      (List.finRange Γ.ρ.N).foldlM (pass i id b p.set cms) (cms, sums, N) := by
    simp only [Notes.before, Notes.stage, hp, Option.map]; exact if_pos ⟨hs, by simp [hM]⟩
  rw [e] at hr
  obtain ⟨⟨c, w⟩, hc, rfl⟩ := mem_lawWith_map.1 hr
  refine (mem_passes hN H free _ hc).imp_right fun h => ⟨fun k => absurd (k.resolve_right nofun) (H.backed i id p hp).1, fun _ => ?_⟩
  dsimp only at h ⊢
  have own : c.1 i = cms i := by
    by_cases k : i ∈ p.set
    · rw [(h.known i (by simpa using k)).2, cmR, h.seeds.free made]; rfl
    · exact h.rest i (by simpa using k)
  rw [reveal_run F.k hp hM hs, reveal_run F.k hp' ((congrFun (H.ledger i).approved run).trans hM) (hs'.trans (by rw [own]))]
  simp only [lawWith_seq, left_digest, right_digest, PMF.pure_bind]
  simp only [lawWith_seq, PMF.pure_bind, op, lawWith_call, left_ora, right_ora, left_open, right_open,
    lawWith_pure, PMF.bind_map, comp_def]
  refine Sess.coupled_draw_right _ fun q hq => Coupled.pure (or_iff_not_imp_left.2 fun calm => ?_)
  have G := Mid.close H hp hp' free hy h rfl hq calm
  have k := G.seeds.sealed _ y hy
  have sd : (w.1.1.vault i).seed (id, b) = y.1 := k.2.1
  intro z hz
  rw [h.notes] at hz ⊢
  simp only [Notes.after, Notes.stage, hp, Option.map, hM, Option.getD_some, sd] at hz
  obtain ⟨x, hx, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨rfl, hT, G'⟩ := fetch_again k.2.2 G x hx
  have e' : x.2.2 (.content id (p.tag.getD 0) b (muOf F.g F.k.pk M) (among p.set c.1) c.2.1) = some q.1 := hT ▸ (Sess.widens_ro _ hq).2
  obtain ⟨_, h1, hz⟩ := mem_lawWith_seq.1 hz
  rw [H.key] at h1
  obtain rfl := at_pure (side_digest ..) h1
  obtain ⟨_, h2, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := at_pure (side_mine ..) h2
  obtain ⟨_, h3, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := at_pure (side_theirs_some F e') h3
  obtain rfl := mem_lawWith_pure.1 hz
  rcases G' with s | G'
  · have := lawWith_inv (Inv := fun v : RSt Γ => v.1.2.stop ≠ none) (stop_side F) _ s _ h3
    exact .inl this
  refine (G'.reread e').imp_right fun G'' => ⟨?_, ?_, G''⟩
  · exact congrArg Said.seed (congrArg (fun o : Option (Sown Γ) => o.elim 0 fun y => y.1) hy).symm
  · intro a ha
    rw [reveal_run F.k hp hM hs] at ha
    simp only [digest, fixed_bind, op, fixed_call, fixed_pure, PMF.pure_bind] at ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]; rfl

end Glaze.Game.Quantum.Sessions.Pairing
