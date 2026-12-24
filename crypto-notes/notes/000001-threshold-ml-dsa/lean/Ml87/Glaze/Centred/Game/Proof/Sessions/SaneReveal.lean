import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneOpen
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoop
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsMasks
-- A copy of `Glaze.Centred.Game.Proof.Sessions.SaneReveal` at the constants of ML-DSA-87.
/-! # Sessions: Reveal keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32}

theorem table_on (T : Table Γ) (z x) : update T z x z = x := update_self ..
theorem table_off {T : Table Γ} {z z' x} (h : z' ≠ z) : update T z x z' = T z' := update_of_ne h ..
/-- A new content that meets no older one. -/
theorem Sane.content (H : Sane U Z j g N k t s c) {id tag b mu cms sums} {x : Dig} (e : s.table (.content id tag b mu cms sums) = none)
    (no : ¬ ∃ id tag b mu cms sums, s.table (.content id tag b mu cms sums) = some x) :
    Sane U Z j g N k t { s with table := update s.table (.content id tag b mu cms sums) (some x) } c := by
  set s' : Sim Γ := { s with table := update s.table (.content id tag b mu cms sums) (some x) }
  have grows (z y) (e' : s.table z = some y) : s'.table z = some y := (update_off (by rintro rfl; rw [e] at e'; cases e')).trans e'
  have pc {id i b sd} : s'.table (.padCommit id i b sd) = s.table (.padCommit id i b sd) := table_off (by rintro ⟨⟩)
  have old {id' tag' b' mu' cms' sums' y} (h : s'.table (.content id' tag' b' mu' cms' sums') = some y) :
      (Ora.content id' tag' b' mu' cms' sums' : Ora Γ) = .content id tag b mu cms sums ∧ y = x ∨
        s.table (.content id' tag' b' mu' cms' sums') = some y ∧ y ≠ x := by
    by_cases c : (Ora.content id' tag' b' mu' cms' sums' : Ora Γ) = .content id tag b mu cms sums
    · cases c; exact .inl ⟨rfl, Option.some.inj (h.symm.trans (update_on (t := s.table) (i := .content id tag b mu cms sums)))⟩
    · have := (update_off c).symm.trans h
      exact .inr ⟨this, by rintro rfl; exact no ⟨_, _, _, _, _, _, this⟩⟩
  exact { H with
    pools := fun id' p hp => have Q := H.pools id' p hp; { Q with
      slots := fun b n ω hn h => let ⟨z, hz, o⟩ := Q.slots b n ω hn h; ⟨z, hz, { o with }⟩
      provedHidden := fun n l ct ch o h1 h2 => let ⟨e1, b', m, w, e2, e3, e4⟩ := Q.provedHidden n l ct ch o h1 h2
        ⟨e1, b', m, w, e2, ⟨e3.1, grows _ _ e3.2⟩, e4⟩
      closes := fun b w hw hall => Q.closes b w hw fun l hl => (hall l hl).imp fun _ e => pc.symm.trans e
      closed := fun b e => let ⟨w, seeds, e1, e2, e3⟩ := Q.closed b e
        ⟨w, seeds, e1, fun l hl => grows _ _ (e2 l hl), fun n hn => let ⟨pads, e4, e5⟩ := e3 n hn
          ⟨pads, fun l hl => grows _ _ (e4 l hl), e5⟩⟩ }
    ledgers := fun i id' h hh => let ⟨hu, q, hq, f1, f2, f3, f4⟩ := H.ledgers i id' h hh
      ⟨hu, q, hq, f1, f2, f3, fun b => ⟨(f4 b).1.mono rfl rfl grows rfl fun _ _ _ h => h, (f4 b).2⟩⟩
    view := fun id' b i w hw => let ⟨e1, y, sd, e2, e3⟩ := H.view id' b i w hw; ⟨e1, y, sd, e2, grows _ _ e3⟩
    contents := fun _ _ _ _ _ _ _ _ _ _ _ _ _ e e' => by
      rcases old e with e | e <;> rcases old e' with e' | e'
      exacts [e.1.trans e'.1.symm, absurd e.2 e'.2, absurd e'.2 e.2, H.contents _ _ _ _ _ _ _ _ _ _ _ _ _ e.1 e'.1]
    commits := fun id' i b sd y e => let ⟨e1, e2⟩ := H.commits id' i b sd y (pc.symm.trans e)
      ⟨fun sd' e' => e1 sd' (pc.symm.trans e'), e2⟩ }
/-- The pads of the members of `S` are read from the table, or drawn into it. -/
theorem served_pads {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {S id b n} {seeds : Party Γ.ρ → B32} {u r}
    (hr : r ∈ (lawWith h ((forMembers (M := Prog (Ora Γ) Ora.Ans) S 0 fun l => call (Ora.cellPad id l b (seeds l) n)).serve Sim.ora s)
      u).support) : r.2 = u ∧ r.1.2 = { s with table := r.1.2.table } ∧ (∀ z x, s.table z = some x → r.1.2.table z = some x) ∧
      (∀ z, (∀ id l b sd n, z ≠ .cellPad id l b sd n) → r.1.2.table z = s.table z) ∧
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
      ∀ z, (∀ id l b sd n, z ≠ .cellPad id l b sd n) → v.1.table z = s.table z) (fun z v ⟨_, _, _, _, _, hz⟩ hv r hr => by
        obtain ⟨e1, e2, e3, e4, -⟩ := keep hr
        exact ⟨e1.trans hv.1, by rw [e2, hv.2.1], fun z x h => e3 _ _ (hv.2.2.1 z x h),
          fun z' h => (e4 z' fun e => h _ _ _ _ _ (e.trans hz)).trans (hv.2.2.2 z' h)⟩) ⟨rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩ y hy).2
  refine ⟨one.1, one.2.1, one.2.2.1, one.2.2.2, fun l hl => ?_⟩
  refine each_kept (h := under h Sim.ora) _ (fun l x (v : Sim Γ × σ) => l ∈ S → v.1.table (.cellPad id l b (seeds l) n) = some x)
    (fun l x z v h r hr e => (keep hr).2.2.1 _ _ (h e)) (fun l v r hr e => ?_) _ y hy l hl
  rw [if_pos e, lawWith_call] at hr
  exact (keep hr).2.2.2.2

/-- One pass of the loop that opens a block. -/
theorem opening_step (H : Sane U Z j g N (keyOf d a).pub t s c) {i id p b sd padded last V} (hp : s.pools id = some p)
    (hi : i ∈ p.set \ U.1) (hv : s.view (id, b, i) = none) (hm : s.made (id, b, i) ≠ none) (fresh : ¬ Touched s.table id i b sd)
    (hl : ∀ x ∈ last, (id, b) ∉ s.closed ∧ Approved (keyOf d a).pub t.1 x.1.msg) (D n s') (u : LowSt U Z) (hn : n ∉ D)
    (I : s' = { s with table := s'.table, view := V } ∧ Opening g (keyOf d a).pub t s c i id b p sd last D s'.table u.1.1) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (midOpening U Z i id b p sd padded last s' n) u).support,
      r.1 = { s with table := r.1.table, view := V } ∧
        Opening g (keyOf d a).pub t s c i id b p sd last (insert n D) r.1.table r.2.1.1 := by
  intro r hr
  obtain ⟨es, O⟩ := I
  obtain ⟨-, q, hq, tw⟩ := H.made id b i hm
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 (tw n n.2)
  obtain ⟨z, hz, o⟩ := (H.pools id p hp).slots b n ω n.2 hω
  have pl : s'.place id (p.order.number b n) = s.place id (p.order.number b n) := by rw [es]; rfl
  have ne {m : Fin p.order.K} (e : m ∈ D) : s.place id (p.order.number b m) ≠ s.place id (p.order.number b n) :=
    fun e' => hn (Fin.ext (number_right (Nat.add_left_cancel e')) ▸ e)
  have hz' : u.1.1.1.1 (s.place id (p.order.number b n)) = some z := (O.rest _ fun m hm => (ne hm).symm).trans hz
  have crew : i ∈ (Γ.test U Z).crew z.team := by show i ∈ z.team.set \ U.1; rwa [o.team.1]
  have im : z.images i = none := by by_contra e; exact (o.opened i).1 e hv
  have free : s.table (.cellPad id i b sd n) = none := by by_contra e; exact fresh (.inr ⟨n, e⟩)
  have next (T : Table Γ) (x : Pad 11) (y cl l) (h1 : ∀ z x, s'.table z = some x → T z = some x)
      (h2 : ∀ z, (∀ id l b sd n, z ≠ .cellPad id l b sd n) → T z = s'.table z)
      (h3 : last.elim (cl = z.closed) fun w => ∃ pads : Party Γ.ρ → Pad 11, pads i = x ∧
        (∀ l ∈ p.set.erase i, T (.cellPad id l b (w.2 l) n) = some (pads l)) ∧ cl = some (pickAt g p.order.rules (keyOf d a).pub
          (muOf g (keyOf d a).pub.pk w.1.msg) (w.1.sums n - ∑ l ∈ p.set, trim p.order.rules.ten (pads l)), z.Others i (z.images · ≠ none)))
      (h4 : l = u.1.1.2 ∨ ∃ w ∈ last, l = w.1.msg :: u.1.1.2) :
      Opening g (keyOf d a).pub t s c i id b p sd last (insert n D) (update T (.cellPad id i b sd n) (some x))
        ((update u.1.1.1.1 (s.place id (p.order.number b n)) (some { z.opened a.2 i (ω i) y with closed := cl }), u.1.1.1.2), l) := by
    refine
      { grows := fun z x e => (update_off (by rintro rfl; rw [free] at e; cases e)).trans (h1 _ _ (O.grows z x e))
        other := fun z e => (update_off (e _ _ _ _ _)).trans ((h2 z e).trans (O.other z e)), count := O.count
        rest := fun a e => (update_off (e n (.inl rfl))).trans (O.rest a fun m hm => e m (.inr hm))
        done := ?_, msgs := ?_ }
    · rintro m (rfl | hm)
      · refine ⟨ω, hω, z, hz, y, cl, update_on, ?_⟩
        rcases last with _ | w
        · exact h3
        obtain ⟨pads, rfl, e1, e2⟩ := h3
        refine ⟨pads, fun l hl => ?_, e2⟩
        by_cases e : l = i
        · subst e; rw [update_self]; exact update_on (t := T) (i := .cellPad id l b sd m)
        · rw [update_of_ne e]; exact (update_off (by rintro ⟨⟩; exact e rfl)).trans (e1 l (mem_erase.2 ⟨e, hl⟩))
      · obtain ⟨ω', hω', z', hz', y', cl', e1, e2⟩ := O.done m hm
        refine ⟨ω', hω', z', hz', y', cl', (update_off (ne hm)).trans e1, ?_⟩
        rcases last with _ | w
        · exact e2
        obtain ⟨pads, e2, e3⟩ := e2
        exact ⟨pads, fun l hl => (update_off fun e => hn (by injection e with _ _ _ _ e; exact Fin.ext e ▸ hm)).trans (h1 _ _ (e2 l hl)), e3⟩
    · obtain ⟨e1, F, e2, e3⟩ := O.msgs
      have old (a') (ha : a' ∈ F) : ∃ z' ∈ update u.1.1.1.1 (s.place id (p.order.number b n))
          (some { z.opened a.2 i (ω i) y with closed := cl }) a', z'.closed ≠ none := by
        by_cases e : a' = s.place id (p.order.number b n)
        · subst e
          obtain ⟨z', h5, h6⟩ := e3 _ ha
          obtain rfl : z = z' := Option.some.inj (hz'.symm.trans h5)
          refine ⟨_, update_on, ?_⟩
          rcases last with _ | w
          · exact fun e => h6 (h3.symm.trans e)
          · exact absurd (o.closed.1 h6) (hl w rfl).1
        · rw [update_of_ne e]; exact e3 a' ha
      rcases h4 with rfl | ⟨w, rfl, rfl⟩
      · exact ⟨e1, F, e2, old⟩
      have out : s.place id (p.order.number b n) ∉ F := fun e => by
        obtain ⟨z', h5, h6⟩ := e3 _ e
        obtain rfl : z = z' := Option.some.inj (hz'.symm.trans h5)
        exact (hl w rfl).1 (o.closed.1 h6)
      refine ⟨List.forall_mem_cons.2 ⟨(hl w rfl).2, e1⟩, insert (s.place id (p.order.number b n)) F, ?_, forall_mem_insert .. |>.2 ⟨?_, old⟩⟩
      · rw [card_insert_of_notMem out, ← e2]; rfl
      · obtain ⟨_, -, -, rfl⟩ := h3; exact ⟨_, update_on, nofun⟩
  simp only [midOpening, hω] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  rcases last with _ | ⟨v, seeds⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
    rw [low, lawWith_call, pl] at hw
    obtain ⟨y, e1, e2⟩ := mem_low_draw hz' ⟨crew, im⟩ w hw
    refine ⟨by rw [es], ?_⟩
    dsimp only; rw [e2]
    exact next _ _ y z.closed _ (fun _ _ h => h) (fun _ _ => rfl) rfl (.inl rfl)
  · obtain ⟨w, hw, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨e1, e2, e3, e4, e5⟩ := served_pads hw
    obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hx
    have open' : z.closed = none := by by_contra e; exact (hl _ rfl).1 (o.closed.1 e)
    have room : u.1.1.2.length < N.a := by
      obtain ⟨-, F, e2, e3⟩ := O.msgs
      have lt (a') (e : u.1.1.1.1 a' ≠ none) : a' < N.a := (H.places a' fun e' => by
        by_cases c : ∃ m ∈ D, a' = s.place id (p.order.number b m)
        · obtain ⟨m, hm, rfl⟩ := c
          obtain ⟨_, -, z', hz', -⟩ := O.done m hm
          rw [show c.1.1 _ = _ from hz'] at e'; cases e'
        · exact e ((O.rest a' fun m hm e => c ⟨m, hm, e⟩).trans e')).1
      have sub : F ⊆ (range N.a).erase (s.place id (p.order.number b n)) := fun a' ha => by
        obtain ⟨z', h5, h6⟩ := e3 a' ha
        refine mem_erase.2 ⟨?_, mem_range.2 (lt a' (by rw [h5]; nofun))⟩
        rintro rfl
        obtain rfl : z = z' := Option.some.inj (hz'.symm.trans h5)
        exact h6 open'
      have := card_le_card sub
      have l := lt _ (by rw [hz']; nofun)
      rw [card_erase_of_mem (mem_range.2 l), card_range] at this
      omega
    rw [low, lawWith_call, e1, show w.1.2.place id (p.order.number b n) = s.place id (p.order.number b n) by rw [e2]; exact pl] at hw'
    have tossed : z.tossed ≠ none := by rw [o.tossed]; nofun
    obtain ⟨y, f1, f2⟩ := mem_low_last hz' ⟨crew, im, tossed, open'⟩ room w' hw'
    refine ⟨by rw [e2, es], ?_⟩
    dsimp only; rw [f2, f1]
    refine next _ _ y _ _ e3 e4 ⟨update w.1.1 i (padded n - cellsAt p.order.rules.ten (image a.2 y.2)), update_self .., fun l hl => ?_, ?_⟩ (.inr ⟨_, rfl, rfl⟩)
    · rw [update_of_ne (mem_erase.1 hl).1]; exact e5 l hl
    · have off (x : Pad 11) : ∑ l ∈ p.set.erase i, trim p.order.rules.ten (update w.1.1 i x l) =
          ∑ l ∈ p.set.erase i, trim p.order.rules.ten (w.1.1 l) := sum_congr rfl fun l hl => by rw [update_of_ne (mem_erase.1 hl).1]
      rw [← add_sum_erase _ _ (mem_sdiff.1 hi).1, update_self, Proof.trim_sub_cellsAt, o.team.2.2, off]
      congr 3; abel

/-- The operation that opens a seed. -/
theorem open_sane {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {i id h b} {v : View Γ} {ct : Dig}
    (hh : (t.2 i).pools id = some h) (hst : h.stage b = .committed (v.cms i)) (appr : Approved (keyOf d a).pub t.1 v.msg)
    (hct : R.1.1.table (.content id (h.tag.getD 0) b (muOf g (keyOf d a).pub.pk v.msg)
      (fun l => if l ∈ h.set then some (v.cms l) else none) v.sums) = some ct) :
    ∀ r ∈ (nowHost U Z g N d a j K (.act i (.open id b v)) R).support, Fine U Z j g N d a (restage t i id h b (.bound v ct)) r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  obtain ⟨hi, p, hp, e1, -, e2, hst'⟩ := H.ledgers i id h hh
  have hp : R.1.1.pools id = some p := hp
  obtain ⟨⟨padded, hm⟩, hv⟩ : StageOk g _ R.1.1 R.2.1.1 id p b i (.committed (v.cms i)) := hst ▸ (hst' b).1
  have P := H.pools id p hp
  have hS : i ∈ p.set \ U.1 := mem_sdiff.2 ⟨P.size.2.2 ((P.hidden i hi).2.2 (by rw [hh]; nofun)), hi⟩
  rw [e1, e2 ((hst' b).2 (by rw [hst]; nofun)).1] at hct
  obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
  rw [low, lawWith_call] at hx
  have still := low_still (fun _ _ _ _ e => by cases e) x hx
  simp only [hp, hm] at hw
  obtain ⟨y, hy, hw⟩ := mem_lawWith_seq.1 hw
  rw [mem_lawWith_pure.1 hw]
  by_cases fresh : Touched R.1.1.table id i b x.1
  · exact .inr (.inl (.inr fresh))
  have loop := foldlM_inv (opening_step (V := update R.1.1.view (id, b, i) (some v)) (padded := padded)
    (last := closing U j R.1.1.table (update R.1.1.view (id, b, i) (some v)) R.1.1.closed id b p.set i (v.cms i))
    H hp hS hv (by rw [hm]; nofun) fresh fun z hz => ?_) (List.nodup_finRange _) (D := ∅) (fun _ _ h => h)
    ⟨rfl, by rw [still]; exact ⟨fun _ _ h => h, fun _ _ => rfl, rfl, fun _ _ => rfl, nofun, H.msgs⟩⟩ y hy
  · obtain ⟨e, O⟩ := loop
    rw [show (∅ ∪ {n | n ∈ List.finRange p.order.K} : Set _) = Set.univ by ext; simp] at O
    refine .inr (.inr ?_)
    dsimp only; rw [e]
    exact H.opened hT hh hp hst hm appr hct fresh rfl O
  · obtain ⟨e, e', -⟩ := closing_some hz
    refine ⟨e', ?_⟩
    by_cases c : lead U p.set j = i
    · rw [c, update_self] at e; exact Option.some.inj e ▸ appr
    · exact (H.view _ _ _ _ ((update_off (by simpa using c)).symm.trans e)).1
theorem saneAt4 : SaneAt 4 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, cms, sums, rfl⟩ : ∃ i run id b cms sums, x = .step i run (.inr (.reveal id b cms sums)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> cases hx
    exact ⟨_, _, _, _, _, _, rfl⟩
  refine keepsSane_step fun t R H hi _ r hr => ?_
  have H' := H.logged (.step i run (.inr (.reveal id b cms sums)) r.1.1 []) rfl
  have no (e : r = ((.refused, t.2 i), R)) : Fine U Z j g N d a (t.1.add (.step i run (.inr (.reveal id b cms sums)) r.1.1 []),
      update t.2 i r.1.2) r.2 := by subst e; rw [update_eq_self]; exact .inr (.inr H')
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
      have next (Hw : Sane U Z j g N (keyOf d a).pub (t.1.add (.step i run (.inr (.reveal id b cms sums)) r.1.1 []), t.2) s' u.1.1)
          (e) := open_sane (R := ((s', _), u)) (ct := ct) (v := ⟨M, cms, h.order.read sums⟩) Hw (rows_T hρ) hh hst (H'.approved i run M hM) e y hy
      rw [show r.1.2 = _ from congrArg (·.1.2) er, show r.2 = _ from congrArg (·.2) er]
      obtain ⟨e, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := mem_ora hw <;> dsimp only at e e1 e2 <;> subst e e2
      · exact next H' e1
      by_cases cl : ∃ id tag b mu cms sums, R.1.1.table (.content id tag b mu cms sums) = some ct
      · have := marks_stay (y := .act i (.open id b ⟨M, cms, h.order.read sums⟩)) ?_ y hy
        exacts [this.elim .inl fun h => .inr (.inl h), .inl (Or.inr ⟨e1, cl⟩)]
      · exact next (H'.content e1 cl) (table_on ..)
    · exact no (mem_lawWith_pure.1 hr)
  · exact no (mem_lawWith_pure.1 hr)

end Glaze.Game.Sess
