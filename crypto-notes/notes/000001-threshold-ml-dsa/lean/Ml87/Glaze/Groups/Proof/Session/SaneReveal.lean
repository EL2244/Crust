import Ml87.Glaze.Groups.Proof.Session.SaneOpen
import Ml87.Glaze.Groups.Proof.Session.StepsLoop
import Ml87.Glaze.Groups.Proof.Session.StepsMasks
-- A copy of `Ml87.Glaze.Joined.Proof.Session.SaneReveal` for keys on small groups.
/-! # Sessions: Reveal keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32}

theorem table_on (T : Table Γ) (z x) : update T z x z = x := update_self ..
theorem table_off {T : Table Γ} {z z' x} (h : z' ≠ z) : update T z x z' = T z' := update_of_ne h ..
/-- The pads of the members of `S` are read from the table, or drawn into it. -/
theorem served_pads {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {S id b n} {seeds : Party Γ.ρ → B32} {u r}
    (hr : r ∈ (lawWith h ((forMembers (M := Prog (Ora Γ) Ora.Ans) S 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve Sim.ora s)
      u).support) : r.2 = u ∧ r.1.2 = { s with table := r.1.2.table } ∧ (∀ z x, s.table z = some x → r.1.2.table z = some x) ∧
      (∀ z, Digest z → r.1.2.table z = s.table z) ∧
      ∀ l ∈ S, r.1.2.table (.cellPad id l b (seeds l) n) = some (r.1.1 l) := by
  rw [lawWith_served] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have keep {z : Ora Γ} {v : Sim Γ × σ} {r} (hr : r ∈ (under h Sim.ora z v).support) : r.2.2 = v.2 ∧
      r.2.1 = { v.1 with table := r.2.1.table } ∧ (∀ z x, v.1.table z = some x → r.2.1.table z = some x) ∧
      (∀ z', z' ≠ z → r.2.1.table z' = v.1.table z') ∧ r.2.1.table z = some r.1 := by
    obtain ⟨w, hw, rfl⟩ := mem_under.1 hr
    obtain ⟨e, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := mem_ora hw <;> dsimp only <;> rw [e2]
    · exact ⟨e, rfl, fun _ _ h => h, fun _ _ => rfl, e1⟩
    · exact ⟨e, rfl, fun z' x h => (update_off (by rintro rfl; rw [e1] at h; cases h)).trans h, fun _ => table_off, table_on ..⟩
  have run : Runs (fun z : Ora Γ => ∃ id l b sd n, z = .cellPad id l b sd n) (fun _ => ∀ _ : Party Γ.ρ, True)
      (forMembers (M := Prog (Ora Γ) Ora.Ans) S 0 fun l => call (Ora.cellPad id l b (seeds l) n)) :=
    Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun _ => ⟨⟨_, _, _, _, _, rfl⟩, fun _ => trivial⟩) fun _ => trivial
  have one := (run.law (h := under h Sim.ora) (J := fun v : Sim Γ × σ => v.2 = u ∧
      v.1 = { s with table := v.1.table } ∧ (∀ z x, s.table z = some x → v.1.table z = some x) ∧
      ∀ z, Digest z → v.1.table z = s.table z) (fun z v ⟨_, _, _, _, _, hz⟩ hv r hr => by
        obtain ⟨e1, e2, e3, e4, -⟩ := keep hr
        exact ⟨e1.trans hv.1, by rw [e2, hv.2.1], fun z x h => e3 _ _ (hv.2.2.1 z x h),
          fun z' h => (e4 z' fun e => by rw [e, hz] at h; exact h).trans (hv.2.2.2 z' h)⟩) ⟨rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩ y hy).2
  refine ⟨one.1, one.2.1, one.2.2.1, one.2.2.2, fun l hl => ?_⟩
  refine each_kept (h := under h Sim.ora) _ (fun l x (v : Sim Γ × σ) => l ∈ S → v.1.table (.cellPad id l b (seeds l) n) = some x)
    (fun l x z v h r hr e => (keep hr).2.2.1 _ _ (h e)) (fun l v r hr e => ?_) _ y hy l hl
  rw [if_pos e, lawWith_call] at hr
  exact (keep hr).2.2.2.2

theorem Counted.update {x : (Γ.test U Z).Desk (Γ.test U Z).Slot} {a' p z l n w} (h : Counted (reslot x a' p z) l) (k : (z n).closed ≠ none → w.closed ≠ none) :
    Counted (reslot x a' p (update z n w)) l := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨F, h1, fun y hy => ?_⟩
  obtain ⟨v, hv, h3, h4⟩ := h2 y hy
  by_cases e : y.1 = a'
  · obtain rfl : (p, z) = v := Option.some.inj (reslot_on.symm.trans (e ▸ hv))
    refine ⟨(p, Function.update z n w), e ▸ reslot_on, h3, ?_⟩
    by_cases e' : y.2 = n
    · subst e'; simpa only [update_self] using k h4
    · simpa only [update_of_ne e'] using h4
  · exact ⟨v, (reslot_off e).trans ((reslot_off e).symm.trans hv), h3, h4⟩
theorem Counted.cons {x : (Γ.test U Z).Desk (Γ.test U Z).Slot} {a' p z l n w} (m) (h : Counted (reslot x a' p z) l) (hn : n < p.team.order.K) (k : (z n).closed = none)
    (k' : w.closed ≠ none) : Counted (reslot x a' p (Function.update z n w)) (m :: l) := by
  have out {F : Finset (ℕ × ℕ)} (h : ∀ a ∈ F, ∃ y ∈ (reslot x a' p z).blocks a.1, a.2 < y.1.team.order.K ∧ (y.2 a.2).closed ≠ none) : (a', n) ∉ F := fun c => by
    obtain ⟨v, hv, -, h4⟩ := h _ c
    obtain rfl : (p, z) = v := Option.some.inj (reslot_on.symm.trans hv); exact h4 k
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨insert (a', n) F, by rw [card_insert_of_notMem (out h2), List.length_cons, h1], forall_mem_insert .. |>.2 ⟨⟨_, reslot_on, hn, by simpa using k'⟩, fun y hy => ?_⟩⟩
  obtain ⟨v, hv, h5, h6⟩ := h2 y hy
  by_cases e : y.1 = a'
  · obtain rfl : (p, z) = v := Option.some.inj (reslot_on.symm.trans (e ▸ hv))
    refine ⟨(p, Function.update z n w), e ▸ reslot_on, h5, ?_⟩
    have : y.2 ≠ n := fun e' => h6 (e' ▸ k)
    simpa only [update_of_ne this] using h6
  · exact ⟨v, (reslot_off e).trans ((reslot_off e).symm.trans hv), h5, h6⟩
/-- There is room for the message of an attempt that is still open. -/
theorem Sane.counted_room (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {a' y z l n} (hy : c.1.blocks a' = some y)
    (h : Counted (reslot c.1 a' y.1 z) l) (hn : n < y.1.team.order.K) (o : (z n).closed = none) : l.length < N.a := by
  obtain ⟨F, h1, h2⟩ := h
  have out : (a', n) ∉ F := fun c => by
    obtain ⟨v, hv, -, h4⟩ := h2 _ c
    obtain rfl : (y.1, z) = v := Option.some.inj (reslot_on.symm.trans hv); exact h4 o
  have := H.room hT (insert (a', n) F) (forall_mem_insert .. |>.2 ⟨⟨y, hy, hn⟩, fun x hx => ?_⟩)
  · rw [card_insert_of_notMem out] at this; omega
  obtain ⟨v, hv, h3, -⟩ := h2 x hx
  by_cases e : x.1 = a'
  · obtain rfl : (y.1, z) = v := Option.some.inj (reslot_on.symm.trans (e ▸ hv)); exact ⟨y, e ▸ hy, h3⟩
  · exact ⟨v, (reslot_off e).symm.trans hv, h3⟩

/-- One pass of the loop that opens a block. -/
theorem opening_step (H : Sane U Z j g N (keyOf d a).pub t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {i id p b ω y sd padded last V}
    (hy : blockAt c id b = some y) (Y : BlockOk j (keyOf d a).pub t s id p b ω y) (hi : i ∈ p.set \ U.1) (hv : s.view (id, b, i) = none) (fresh : ¬ Touched s.table id i b sd)
    (hl : ∀ x ∈ last, (id, b) ∉ s.closed ∧ Approved (keyOf d a).pub t.1 x.1) (D n s') (u : LowSt U Z) (hn : n ∉ D)
    (I : s' = { s with table := s'.table, view := V } ∧ ∃ z' l, u.1.1 = (reslot c.1 (place id b) y.1 z', l) ∧
      Opening g (keyOf d a).pub t s c i id b p ω y sd last D s'.table z' l) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (midOpening U Z i id b p ω sd padded last s' n) u).support,
      r.1 = { s with table := r.1.table, view := V } ∧ ∃ z' l, r.2.1.1 = (reslot c.1 (place id b) y.1 z', l) ∧
        Opening g (keyOf d a).pub t s c i id b p ω y sd last (insert n D) r.1.table z' l := by
  intro r hr
  obtain ⟨es, z', l, eu, O⟩ := I
  have o := Y.slots n n.2
  have ne {m : Fin p.order.K} (e : m ∈ D) : (m : ℕ) ≠ n := fun e' => hn (Fin.ext e' ▸ e)
  have zn : z' n = y.2 n := O.rest n fun m hm => (ne hm).symm
  have hz' : u.1.1.1.blocks (place id b) = some (y.1, z') := by rw [eu]; exact reslot_on
  have lt : (n : ℕ) < y.1.team.order.K := by rw [Y.team.2.2]; exact n.2
  have crew : i ∈ (Γ.test U Z).crew y.1.team := by show i ∈ y.1.team.set \ U.1; rwa [Y.team.1]
  have im : (z' n).images i = none := by rw [zn]; by_contra e; exact (o.opened i).1 e hv
  have free : s.table (.cellPad id i b sd n) = none := by by_contra e; exact fresh (.inr ⟨n, e⟩)
  have next (T : Table Γ) (x : Pad 11) (w cl l') (h1 : Keeps s'.table T) (h2 : ∀ z, Digest z → T z = s'.table z)
      (h3 : (steering last n).elim (cl = (y.2 n).closed) fun v => ∃ pads : Party Γ.ρ → Pad 11, pads i = x ∧ Pads T id b (p.set.erase i) v.2.2 n pads ∧
        cl = some ((pickAt g p.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.1) (v.2.1 - ∑ l ∈ p.set, pads l)).map (ballOf g),
          (Γ.test U Z).Others y.1.team i ((y.2 n).images · ≠ none)))
      (h4 : (∀ m ∈ l', Approved (keyOf d a).pub t.1 m) ∧
        Counted (reslot c.1 (place id b) y.1 (update z' n { (y.2 n).opened a.2 i ((ω i).at n) w with closed := cl })) l') :
      Opening g (keyOf d a).pub t s c i id b p ω y sd last (insert n D) (update T (.cellPad id i b sd n) (some x))
        (update z' n { (y.2 n).opened a.2 i ((ω i).at n) w with closed := cl }) l' := by
    refine
      { grows := fun z x e => (update_off (by rintro rfl; rw [free] at e; cases e)).trans (h1 _ _ (O.grows z x e))
        other := fun z e => (update_off (by rintro rfl; exact e)).trans ((h2 z e).trans (O.other z e))
        rest := fun m e => (update_off (e n (.inl rfl))).trans (O.rest m fun m' hm => e m' (.inr hm))
        done := ?_, msgs := h4 }
    rintro m (rfl | hm)
    · refine ⟨w, cl, update_on, ?_⟩
      rcases hs : steering last m with _ | v <;> rw [hs] at h3
      · exact h3
      obtain ⟨pads, rfl, e1, e2⟩ := h3
      refine ⟨pads, fun l hl => ?_, e2⟩
      by_cases e : l = i
      · subst e; rw [update_self]; exact update_on (t := T) (i := .cellPad id l b sd m)
      · rw [update_of_ne e]; exact (update_off (by rintro ⟨⟩; exact e rfl)).trans (e1 l (mem_erase.2 ⟨e, hl⟩))
    · obtain ⟨w', cl', e1, e2⟩ := O.done m hm
      refine ⟨w', cl', (update_off (ne hm)).trans e1, ?_⟩
      rcases hs : steering last m with _ | v <;> rw [hs] at e2
      · exact e2
      obtain ⟨pads, e2, e3⟩ := e2
      exact ⟨pads, fun l hl => (update_off fun e => ne hm (by injection e)).trans (h1 _ _ (e2 l hl)), e3⟩
  simp only [midOpening] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  rcases hs : steering last n with _ | ⟨msg, sum, seeds⟩ <;> simp only [steering] at hs <;> simp only [hs, Option.elim_none, Option.elim_some] at hx
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
    rw [low, lawWith_call] at hw
    obtain ⟨v, e1, e2⟩ := mem_low_draw hz' lt ⟨crew, im⟩ w hw
    refine ⟨by rw [es], _, l, ?_, next _ _ v (y.2 n).closed l (.refl _) (fun _ _ => rfl) (by simp only [steering, hs, Option.elim_none]) ⟨O.msgs.1, O.msgs.2.update fun e => zn ▸ e⟩⟩
    dsimp only; rw [e2, eu, acted_reslot rfl, zn]; rfl
  · obtain ⟨w, hw, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨e1, e2, e3, e4, e5⟩ := served_pads hw
    obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨v, rfl, hv'⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨sum', -, e6⟩ := Option.map_eq_some_iff.1 hv'
    obtain rfl : v.1 = msg := (Prod.mk.inj e6).1
    have open' : (z' n).closed = none := by rw [zn]; by_contra e; exact (hl _ rfl).1 (o.closed e)
    have room : u.1.1.2.length < N.a := by rw [eu]; exact H.counted_room hT hy O.msgs.2 lt open'
    rw [low, lawWith_call, e1] at hw'
    obtain ⟨y', f1, f2⟩ := mem_low_last hz' lt ⟨crew, im, open'⟩ room w' hw'
    rw [eu, acted_reslot rfl, zn] at f2
    refine ⟨by rw [e2, es], _, _, f2, ?_⟩
    dsimp only; rw [f1]
    refine next _ _ y' _ _ e3 e4 ?_ ⟨List.forall_mem_cons.2 ⟨(hl v rfl).2, O.msgs.1⟩, O.msgs.2.cons _ lt open' nofun⟩
    simp only [steering, hs, Option.elim_some]
    refine ⟨update w.1.1 i (padded n - cells (image a.2 y'.2)), update_self .., fun l hl => ?_, ?_⟩
    · rw [update_of_ne (mem_erase.1 hl).1]; exact e5 l hl
    · have off (x : Pad 11) : ∑ l ∈ p.set.erase i, update w.1.1 i x l = ∑ l ∈ p.set.erase i, w.1.1 l :=
        sum_congr rfl fun l hl => by rw [update_of_ne (mem_erase.1 hl).1]
      rw [← add_sum_erase _ _ (mem_sdiff.1 hi).1, update_self, Y.team.2.2, off]
      congr 4; abel

/-- The operation that opens a seed. -/
theorem open_sane {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {i id h b msg e} {ct : Dig}
    (hh : (t.2 i).pools id = some h) (hst : h.stage b = .committed) (appr : Approved (keyOf d a).pub t.1 msg)
    (hct : R.1.1.table (.content id (h.tag.getD 0) b h.set (muOf g (keyOf d a).pub.pk msg) e) = some ct) :
    ∀ r ∈ (nowHost U Z g N d a j K (.act i (.open id b msg e)) R).support,
      Fine U Z j g N d a (restage t i id h b (.bound ⟨msg, muOf g (keyOf d a).pub.pk msg, e, ct, r.1⟩)) r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  obtain ⟨hi, p, hp, e1, -, e2, hst'⟩ := H.ledgers i id h hh
  have hp : R.1.1.pools id = some p := hp
  obtain ⟨hm, hv⟩ : StageOk g _ R.1.1 R.2.1.1 id p b i .committed := hst ▸ (hst' b).1
  obtain ⟨ht, -, joined, -, hω⟩ := H.made_tag hm hp
  obtain ⟨⟨cm, padded⟩, hm⟩ := Option.ne_none_iff_exists'.1 hm
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 hω
  have P := H.pools id p hp
  obtain ⟨y, hy, Y⟩ := P.blocks b ω hω
  have hS : i ∈ p.set \ U.1 := mem_sdiff.2 ⟨P.size.2.2 joined, hi⟩
  have tag : h.tag.getD 0 = p.tossed.elim 0 (·.tag) := by rw [e2 ((hst' b).2 (by rw [hst]; nofun)).1]; cases p.tossed <;> rfl
  rw [e1, tag] at hct
  obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
  rw [low, lawWith_call] at hx
  have still := low_still (fun _ _ _ e => by cases e) x hx
  simp only [hp, hm, hω] at hw
  obtain ⟨v, hv', hw⟩ := mem_lawWith_seq.1 hw
  rw [mem_lawWith_pure.1 hw]
  by_cases fresh : Touched R.1.1.table id i b x.1
  · exact .inl (.inr (.inl (.inr fresh)))
  have loop := foldlM_inv (opening_step (V := update R.1.1.view (id, b, i) (some (msg, e))) (padded := padded)
    (last := closing U j R.1.1.table (update R.1.1.view (id, b, i) (some (msg, e))) R.1.1.closed id b p.set p.order i cm)
    H hT hy Y hS hv fresh fun z hz => ?_) (List.nodup_finRange _) (D := ∅) (x := { R.1.1 with view := update R.1.1.view (id, b, i) (some (msg, e)) }) (fun _ _ h => h)
    ⟨rfl, y.2, R.2.1.1.2, by rw [still, reslot_same hy], .refl _, fun _ _ => rfl, fun _ _ => rfl, nofun, H.msgs.1, by rw [reslot_same hy]; exact H.msgs.2⟩ v hv'
  · obtain ⟨e', z', l, eu, O⟩ := loop
    rw [show (∅ ∪ {n | n ∈ List.finRange p.order.K} : Set _) = Set.univ by ext; simp] at O
    refine .inr ?_
    dsimp only; rw [e', eu]
    exact H.opened hh hp hst hω hy hm appr hct fresh rfl O
  · obtain ⟨e', _, _, _, e'', -⟩ := closing_some hz
    refine ⟨e', ?_⟩
    by_cases c : lead U p.set j = i
    · rw [c, update_self] at e''; exact (Prod.mk.inj (Option.some.inj e'')).1 ▸ appr
    · exact (H.view _ _ _ _ ((update_off (by simpa using c)).symm.trans e'')).1
theorem saneAt4 : SaneAt 4 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, e, rfl⟩ : ∃ i run id b e, x = .step i run (.inr (.reveal id b e)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> cases hx
    exact ⟨_, _, _, _, _, rfl⟩
  refine keepsSane_step fun t R H hi _ r hr => ?_
  have H' := H.logged (.step i run (.inr (.reveal id b e)) r.1.1 []) rfl
  have no (e' : r = ((.refused, t.2 i), R)) : Fine U Z j g N d a (t.1.add (.step i run (.inr (.reveal id b e)) r.1.1 []),
      update t.2 i r.1.2) r.2 := by subst e'; rw [update_eq_self]; exact .inr H'
  simp only [control] at hr
  split at hr
  · rename_i h M hh hM
    split_ifs at hr with hst
    · rw [lawWith_seq, lawWith_digest (now_act_hash g U Z j N d a K i · R), PMF.pure_bind] at hr
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [op, lawWith_call] at hx hy
      have er := mem_lawWith_pure.1 hr
      obtain ⟨⟨⟨ct, s'⟩, u⟩, hw, rfl⟩ := mem_nowHost.1 hx
      dsimp only at hw hy er
      have next (Hw : Sane U Z j g N (keyOf d a).pub (t.1.add (.step i run (.inr (.reveal id b e)) r.1.1 []), t.2) s' u.1.1)
          (e') := open_sane (R := ((s', _), u)) (ct := ct) Hw (rows_T hρ) hh hst (H'.approved i run M hM) e' y hy
      rw [show r.1.2 = _ from congrArg (·.1.2) er, show r.2 = _ from congrArg (·.2) er]
      obtain ⟨e₀, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := mem_ora hw <;> dsimp only at e₀ e1 e2 <;> subst e₀ e2
      · exact next H' e1
      by_cases cl : Clash R.1.1.table (commits R.1.1) (.content id (h.tag.getD 0) b h.set (muOf g (keyOf d a).pub.pk M) e) ct
      · exact .inl (marks_stay (y := .act i (.open id b M e)) (.inl (Or.inr ⟨e1, cl⟩)) y hy)
      · exact next (H'.ora (rows_T hρ) e1 cl) (table_on ..)
    · exact no (mem_lawWith_pure.1 hr)
  · exact no (mem_lawWith_pure.1 hr)

end Glaze.Game.Joined.Sess
