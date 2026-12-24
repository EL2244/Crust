import Ml87.Glaze.Joined.Proof.Session.StepsPool
-- A copy of `Glaze.Joined.Proof.Session.SaneOpen` at the constants of ML-DSA-87.
/-! # Sessions: the state after a hidden party has opened its seed -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z}

theorem closing_some {T : Table Γ} {view closed id b S B i cm x} (h : closing U j T view closed id b S B i cm = some x) :
    (id, b) ∉ closed ∧ ∃ e cms root, view (id, b, lead U S j) = some (x.1, e) ∧ Lists T e cms root ∧ cms i = some cm ∧
      Opens T id b (S.erase i) cms x.2.2 ∧ x.2.1 = sumAt T id B b root := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with e
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨cms, h1, h2, h3⟩ := behind_some (root := y.1) (seeds := y.2) hy
  exact ⟨e, v.2, cms, y.1, hv, h1, h2, h3, rfl⟩
theorem closing_isSome {T : Table Γ} (u : OneWay T) {view closed id b S B i v cm cms root seeds} (hv : view (id, b, lead U S j) = some v) (hc : (id, b) ∉ closed)
    (h : Lists T v.2 cms root) (hi : cms i = some cm) (o : Opens T id b (S.erase i) cms seeds) : (closing U j T view closed id b S B i cm).isSome := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (behind_ne u h hi o)
  simp only [closing, hv, Option.bind_some, hc, not_false_eq_true, if_true, hy, Option.map_some, Option.isSome_some]
theorem opened_off {T : Test} (A) (z : T.Slot) {i l} (w y) (e : l ≠ i) :
    (z.opened A i w y).images l = z.images l ∧ (z.opened A i w y).drawn l = z.drawn l := ⟨update_off e, update_off e⟩
/-- The core with new attempts for one block. -/
def reslot {T : Test} {σ : Type} (x : T.Desk σ) (a : ℕ) (p : T.Head) (z : ℕ → σ) : T.Desk σ := { x with blocks := update x.blocks a (some (p, z)) }
theorem reslot_same {T : Test} {σ : Type} {x : T.Desk σ} {a p z} (h : x.blocks a = some (p, z)) : reslot x a p z = x := by rw [reslot, ← h, update_eq_self]
theorem reslot_on {T : Test} {σ : Type} {x : T.Desk σ} {a p z} : (reslot x a p z).blocks a = some (p, z) := update_on
theorem reslot_off {T : Test} {σ : Type} {x : T.Desk σ} {a a' p z} (h : a' ≠ a) : (reslot x a p z).blocks a' = x.blocks a' := update_off h
theorem acted_reslot {T : Test} {σ : Type} {x : T.Desk σ} {a n p z y w} (h : y.isRelease = false) :
    acted (reslot x a p z) a n p z y w = reslot x a p (update z n w) := by
  simp only [acted, reslot, h, update_idem, Bool.false_eq_true, or_false, Bool.toNat_false, add_zero]
section
variable {T T' : Table Γ} (e : ∀ z, Digest z → (∀ id i b sd, z ≠ .padCommit id i b sd) → T' z = T z)
include e
theorem Lists.back {v cms root} (h : Lists T' v cms root) : Lists T v cms root :=
  let ⟨l, h1, h2⟩ := h; ⟨l, (e (.bound ..) trivial fun _ _ _ _ c => by cases c).symm.trans h1, (e (.padsListed _) trivial fun _ _ _ _ c => by cases c).symm.trans h2⟩
theorem Way.back {d p x leaf} (h : Way T' d p x leaf) : Way T d p x leaf := by
  induction d generalizing p x with
  | zero => exact h
  | succ d ih => obtain ⟨l, r, h1, h2⟩ := h; refine ⟨l, r, (e (.sumTree ..) trivial fun _ _ _ _ c => by cases c).symm.trans h1, ?_⟩; split_ifs at h2 ⊢ <;> exact ih h2
theorem Summed.back {id B b root n sum} (h : Summed T' id B b root n sum) : Summed T id B b root n sum :=
  let ⟨l, h1, h2⟩ := h; ⟨l, h1.back e, (e (.sumLeaf ..) trivial fun _ _ _ _ c => by cases c).symm.trans h2⟩
end
theorem StageOk.mono {s' : Sim Γ} {c' : Core U Z} {id p b i st} (h : StageOk g k s c id p b i st)
    (hm : s'.made (id, b, i) = s.made (id, b, i)) (hv : s'.view (id, b, i) = s.view (id, b, i)) (vm : s.view (id, b, i) ≠ none → s.made (id, b, i) ≠ none)
    (ht : Keeps s.table s'.table) (hs : ∀ n < p.order.K, s'.sent (id, p.order.number b n) i = s.sent (id, p.order.number b n) i)
    (hS : ∀ n < p.order.K, ∀ ch o, Sent s c id p.order (p.order.number b n) i ch o → Sent s' c' id p.order (p.order.number b n) i ch o) :
    StageOk g k s' c' id p b i st := by
  have hb (v) (h : Viewed g k s id p b i v) : Viewed g k s' id p b i v := by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (vm (by rw [h.1.1]; nofun))
    refine ⟨⟨hv.trans h.1.1, ht _ _ h.1.2⟩, h.2.1, ?_⟩
    have := h.2.2
    simp only [commits, hm, hx, Option.map_some] at this ⊢; exact ht _ _ this
  cases st with
  | fresh => exact hm.trans h
  | committed => exact ⟨hm ▸ h.1, hv.trans h.2⟩
  | bound v => exact ⟨hb _ h.1, fun n hn => (hs n hn).trans (h.2 n hn)⟩
  | scored v kept o =>
    refine ⟨hb _ h.1, fun n hn => ?_, h.2.2⟩
    have := h.2.1 n hn
    cases e : kept n <;> rw [e] at this
    exacts [(hs n hn).trans this, ⟨hS _ hn _ _ this.1, this.2⟩]
  | proved ct n x os l => exact h
  | used => exact fun e => h (hv.symm.trans e)

/-- What attempt `n` steers on. -/
abbrev steering (last : Option (Closing Γ)) (n : ℕ) : Option (Bytes × Pad 11 × (Party Γ.ρ → B32)) := last.bind fun x => (x.2.1 n).map (x.1, ·, x.2.2)
/-- The steered messages, counted by closed attempts. -/
def Counted (x : (Γ.test U Z).Desk (Γ.test U Z).Slot) (l : List Bytes) : Prop :=
  ∃ F : Finset (ℕ × ℕ), l.length = #F ∧ ∀ a ∈ F, ∃ y ∈ x.blocks a.1, a.2 < y.1.team.order.K ∧ (y.2 a.2).closed ≠ none
variable (g k t s c) in
/-- The table `T`, the attempts `z'` and the messages `l` after the attempts `D` of the block `y` were opened. -/
structure Opening (i : Party Γ.ρ) (id : Sid) (b : ℕ) (p : Pool Γ) (ω : Party Γ.ρ → Spin Γ.R) (y : (Γ.test U Z).Head × (ℕ → (Γ.test U Z).Slot)) (sd : B32)
    (last : Option (Closing Γ)) (D : Set (Fin p.order.K)) (T : Table Γ) (z' : ℕ → (Γ.test U Z).Slot) (l : List Bytes) : Prop where
  grows : Keeps s.table T
  other : ∀ z, Digest z → T z = s.table z
  rest : ∀ n : ℕ, (∀ m ∈ D, n ≠ m) → z' n = y.2 n
  done : ∀ n ∈ D, ∃ w cl, z' n = { (y.2 n).opened k.1.2 i ((ω i).at n) w with closed := cl } ∧ (steering last n).elim (cl = (y.2 n).closed) fun x =>
    ∃ pads, Pads T id b p.set (update x.2.2 i sd) n pads ∧ cl = some ((pickAt g p.order.rules k (muOf g k.pk x.1) (x.2.1 - ∑ l ∈ p.set, pads l)).map (ballOf g),
      (Γ.test U Z).Others y.1.team i ((y.2 n).images · ≠ none))
  msgs : (∀ m ∈ l, Approved k t.1 m) ∧ Counted (reslot c.1 (place id b) y.1 z') l
/-- The simulator's state after the opening. -/
abbrev openedSim (s : Sim Γ) (i : Party Γ.ρ) (id : Sid) (b : ℕ) (v : Bytes × Dig) (cm : Dig) (sd : B32) (T : Table Γ) (shut : Bool) : Sim Γ :=
  { s with table := update T (.padCommit id i b sd) (some cm), view := update s.view (id, b, i) (some v), closed := if shut then insert (id, b) s.closed else s.closed }

theorem Sane.opened (H : Sane U Z j g N k t s c) {i id h p b ω y msg e cm padded sd T z' l last} {ct : Dig}
    (hh : (t.2 i).pools id = some h) (hp : s.pools id = some p) (hst : h.stage b = .committed) (hω : p.spins b = some ω) (hy : blockAt c id b = some y)
    (hm : s.made (id, b, i) = some (cm, padded)) (appr : Approved k t.1 msg)
    (hct : s.table (.content id (p.tossed.elim 0 (·.tag)) b p.set (muOf g k.pk msg) e) = some ct) (fresh : ¬ Touched s.table id i b sd)
    (hl : last = closing U j s.table (update s.view (id, b, i) (some (msg, e))) s.closed id b p.set p.order i cm)
    (O : Opening g k t s c i id b p ω y sd last Set.univ T z' l) :
    Sane U Z j g N k (restage t i id h b (.bound ⟨msg, muOf g k.pk msg, e, ct, sd⟩)) (openedSim s i id b (msg, e) cm sd T last.isSome)
      (reslot c.1 (place id b) y.1 z', l) := by
  obtain ⟨hi, p₀, hp₀, -, -, -, hst'⟩ := H.ledgers i id h hh
  obtain rfl : p = p₀ := Option.some.inj (hp.symm.trans hp₀)
  have hv : s.view (id, b, i) = none := by have := (hst' b).1; rw [hst] at this; exact this.2
  have P := H.pools id p hp
  obtain ⟨y', hy', Y⟩ := P.blocks b ω hω
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  set s' := openedSim s i id b (msg, e) cm sd T last.isSome with hs'
  set c' : Core U Z := (reslot c.1 (place id b) y.1 z', l) with hc'
  have nu : h.stage b ≠ .used := by rw [hst]; nofun
  have cm0 : commits s (id, b, i) = some cm := by simp only [commits, hm, Option.map_some]
  have free : s.table (.padCommit id i b sd) = none := by by_contra e; exact fresh (.inl e)
  have grows : Keeps s.table s'.table := fun z x e => (update_off (by rintro rfl; rw [free] at e; cases e)).trans (O.grows z x e)
  have dig (z) (hz : Digest z) (e : z ≠ .padCommit id i b sd) : s'.table z = s.table z := (update_off e).trans (O.other _ hz)
  have back (z) (hz : Digest z) (e : ∀ id i b sd, z ≠ .padCommit id i b sd) : s'.table z = s.table z := dig z hz (e _ _ _ _)
  have pc {id' i' b' sd'} (e : (id', i', b', sd') ≠ (id, i, b, sd)) : s'.table (.padCommit id' i' b' sd') = s.table (.padCommit id' i' b' sd') :=
    dig (.padCommit ..) trivial (by rintro ⟨⟩; exact e rfl)
  have pcOn : s'.table (.padCommit id i b sd) = some cm := update_on (t := T) (i := .padCommit id i b sd)
  have old {z w v} (h : s'.table z = some w) (o : out z w = some v) : s.table z = some w ∨ z = .padCommit id i b sd ∧ v = cm := by
    by_cases e : z = .padCommit id i b sd
    · subst e; obtain rfl : cm = w := Option.some.inj (pcOn.symm.trans h); exact .inr ⟨rfl, (Option.some.inj o).symm⟩
    · exact .inl ((dig z (by cases z <;> first | trivial | cases o) e).symm.trans h)
  have none_cm {z w} (h : s.table z = some w) : out z w ≠ some cm := fun o => ((H.fresh _ _ cm0).2 z w h o).1 hv
  have vOff {x} (e : x ≠ (id, b, i)) : s'.view x = s.view x := update_off e
  have vOn : s'.view (id, b, i) = some (msg, e) := update_on
  have vSome {x w} (e : s.view x = some w) : s'.view x = some w := (vOff (by rintro rfl; rw [hv] at e; cases e)).trans e
  have vNe {x} (e : s.view x ≠ none) : s'.view x ≠ none := update_ne_none _ e
  have shut {x} : x ∈ s'.closed ↔ x ∈ s.closed ∨ x = (id, b) ∧ last.isSome := by
    show x ∈ (if last.isSome then insert (id, b) s.closed else s.closed) ↔ _
    split_ifs with e <;> simp [e, or_comm]
  have once (e : (id, b) ∈ s.closed) : last = none := by
    rcases last with _ | x
    · rfl
    · exact absurd e (closing_some hl.symm).1
  have each (n) : (z' n).scored = (y.2 n).scored ∧ ((y.2 n).closed ≠ none → (z' n).closed = (y.2 n).closed) := by
    by_cases hn : n < p.order.K
    · obtain ⟨w, cl, h1, h2⟩ := O.done ⟨n, hn⟩ trivial
      refine ⟨by rw [h1]; rfl, fun e => ?_⟩
      rw [once ((Y.slots n hn).closed e)] at h2; rw [h1]; exact h2
    · rw [O.rest n fun m _ e => hn (e ▸ m.2)]; exact ⟨rfl, fun _ => rfl⟩
  have keep {id' B n z} (e : z ∈ slotAt c id' B n) : ∃ z' ∈ slotAt c' id' B n, z'.scored = z.scored ∧ (z.closed ≠ none → z'.closed = z.closed) := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    by_cases e' : place id' (n / B.K) = place id b
    · obtain rfl : x = y := Option.some.inj (hx.symm.trans ((congrArg c.1.blocks e').trans hy))
      exact ⟨_, Option.map_eq_some_iff.2 ⟨_, (congrArg c'.1.blocks e').trans reslot_on, rfl⟩, each _⟩
    · exact ⟨_, Option.map_eq_some_iff.2 ⟨x, (reslot_off e').trans hx, rfl⟩, rfl, fun _ => rfl⟩
  have sent {id' B n l ch o} (e : Sent s c id' B n l ch o) : Sent s' c' id' B n l ch o :=
    let ⟨e1, z, hz, e2⟩ := e; let ⟨z', hz', e3, _⟩ := keep hz; ⟨e1, z', hz', e3 ▸ e2⟩
  have used {id' b' i'} := @used_restage Γ t i id h b (.bound ⟨msg, muOf g k.pk msg, e, ct, sd⟩) hh nu id' b' i'
  refine
    { pub := H.pub, pools := fun id' p' hp' => ?_, ledgers := fun i' id' h' hh' => ?_, cap := H.cap
      approved := fun i' run M e => H.approved i' run M (restage_approved (t := t) .. ▸ e)
      places := H.placedSame (fun _ q hq => ⟨q, hq, .refl q⟩) (fun _ _ q hq e => ⟨q, hq, e⟩) rfl fun a ha e => ?_
      count := let ⟨F, h1, h2, h3⟩ := H.count
        ⟨F, h1, h2, fun x hx => let ⟨q, hq, e⟩ := h3 x hx; ⟨q, hq, fun l hl => used (e l hl)⟩⟩
      msgs := O.msgs, made := fun id' b' i' e => ⟨?_, (H.made id' b' i' e).2⟩, view := fun id' b' i' w hw => ?_
      sent := fun id' n i' e => let ⟨q, hq, b', m, e1, e2⟩ := H.sent id' n i' e; ⟨q, hq, b', m, e1, vNe e2⟩
      closedPool := fun id' b' e => (shut.1 e).elim (H.closedPool id' b') fun e => by cases e.1; rw [show s'.pools id = _ from hp]; nofun
      bare := fun lab l e => let ⟨e1, id', b', m, ct, x, os, ls, q, hq, e2, e3, e4, e5⟩ := H.bare lab l e
        ⟨e1, id', b', m, ct, x, os, ls, q, hq, e2, grows _ _ e3, e4, used e5⟩
      unique := fun z w z' w' v h h' o o' => ?_, fresh := fun x v e => ⟨(H.fresh x v e).1, fun z w h o => ?_⟩ }
  · have Q := H.pools id' p' hp'
    refine
      { size := Q.size, entries := Q.entries, range := Q.range, even := Q.even, provedCorrupt := Q.provedCorrupt
        hidden := fun l hl => ⟨(Q.hidden l hl).1, (Q.hidden l hl).2.1.trans (restage_none hh ..).symm, (Q.hidden l hl).2.2⟩
        blocks := fun b' ω' hω' => ?_
        provedHidden := fun x h1 h2 => let ⟨e1, b', m, w, e2, e3, e4, ⟨e5, cms, root, seeds, sum, pads, f1, f2, f3, f4, f5⟩, e6⟩ := Q.provedHidden x h1 h2
          ⟨e1, b', m, w, e2, ⟨vSome e3.1, grows _ _ e3.2⟩, sent e4, ⟨e5, cms, root, seeds, sum, pads, f1.mono grows, f2.mono grows, f3.mono grows, f4.mono grows, f5⟩, e6⟩
        closes := fun b' w cms root seeds hw h1 h2 h3 => ?_, closed := fun b' e => ?_ }
    · obtain ⟨x, hx, o⟩ := Q.blocks b' ω' hω'
      by_cases e : (id', b') = (id, b)
      · cases e
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        obtain rfl : ω = ω' := Option.some.inj (hω.symm.trans hω')
        refine ⟨_, reslot_on, Y.team, Y.tossed, fun n hn => ?_, fun e l hl => used (Y.released e l hl)⟩
        obtain ⟨w, cl, h1, h2⟩ := O.done ⟨n, hn⟩ trivial
        have o := Y.slots n hn
        have ne {l} (e : (y.2 n).scored l ≠ none) : l ≠ i := by rintro rfl; exact (o.opened _).1 ((o.scored _).2.2 e).1 hv
        dsimp only at h1 h2 ⊢
        rw [h1]
        refine { o with
          opened := fun l => ?_, drawn := fun l => ?_, closed := fun e => ?_
          scored := fun l => ⟨(o.scored l).1, (o.scored l).2.1, fun e =>
            ⟨fun e' => ((o.scored l).2.2 e).1 ((opened_off k.1.2 _ ((ω i).at n) w (ne e)).1.symm.trans e'), ((o.scored l).2.2 e).2⟩⟩
          bit := fun l ch x y' e1 e2 e3 => o.bit l ch x y' e1 e2
            ((opened_off k.1.2 _ ((ω i).at n) w (ne (by rw [show (y.2 n).scored l = _ from e1]; nofun))).2.symm.trans e3) }
        · by_cases e : l = i
          · subst e; simp only [Test.Slot.opened, update_on, vOn]; simp
          · simp only [Test.Slot.opened, update_off e, vOff (x := (id, b, l)) (by simpa using e)]; exact o.opened l
        · by_cases e : l = i
          · subst e; simp only [Test.Slot.opened, update_on]; simp
          · simp only [Test.Slot.opened, update_off e]; exact o.drawn l
        · rcases last with _ | x
          · exact shut.2 (.inl (o.closed fun c => e (h2.trans c)))
          · exact shut.2 (.inr ⟨rfl, rfl⟩)
      · exact ⟨x, (reslot_off fun c => e (by obtain ⟨rfl, rfl⟩ := place_inj c; rfl)).trans hx, o.team, o.tossed, fun n hn => { o.slots n hn with
          opened := fun l => ((o.slots n hn).opened l).trans (by rw [vOff (by rintro ⟨⟩; exact e rfl)])
          closed := fun c => shut.2 (.inl ((o.slots n hn).closed c)) }, fun e l hl => used (o.released e l hl)⟩
    · have h1 := h1.back back
      by_cases e' : (id', b') = (id, b)
      · cases e'
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        by_contra no
        have no' : (id, b) ∉ s.closed := fun e => no (shut.2 (.inl e))
        have rest : Opens s.table id b (p.set.erase i) cms seeds := fun l hl =>
          ⟨(h2 l (mem_erase.1 hl).2).1, (pc (by simp [(mem_erase.1 hl).1])).symm.trans (h2 l (mem_erase.1 hl).2).2⟩
        have same : cms i = some cm := by
          by_cases e : lead U p.set j = i
          · rw [e] at h3; exact h3.trans cm0
          by_contra ne
          refine no' (P.closes b w cms root seeds ((vOff (by simpa using e)).symm.trans hw) h1 (fun l hl' => ?_) h3)
          by_cases e' : l = i
          · subst e'
            refine ⟨(h2 l hl').1, (pc ?_).symm.trans (h2 l hl').2⟩
            rintro e''; obtain e'' : seeds l = sd := by simpa using e''
            exact ne ((h2 l hl').2.symm.trans (e'' ▸ pcOn))
          · exact rest l (mem_erase.2 ⟨e', hl'⟩)
        exact no (shut.2 (.inr ⟨rfl, hl ▸ closing_isSome H.unique hw no' h1 same rest⟩))
      · exact shut.2 (.inl (Q.closes b' w cms root seeds ((vOff (by rintro ⟨⟩; exact e' rfl)).symm.trans hw) h1
          (fun l hl => ⟨(h2 l hl).1, (pc (by rintro ⟨⟩; exact e' rfl)).symm.trans (h2 l hl).2⟩) h3))
    · rcases shut.1 e with e | ⟨e, e'⟩
      · obtain ⟨w, cms, root, seeds, e1, e2, e3, e4⟩ := Q.closed b' e
        refine ⟨w, cms, root, seeds, vSome e1, e2.mono grows, e3.mono grows, fun n hn sum hs => ?_⟩
        obtain ⟨pads, e5, z, hz, f, e6, e7⟩ := e4 n hn sum (hs.back back)
        obtain ⟨z', hz', -, e8⟩ := keep hz
        exact ⟨pads, e5.mono grows, z', hz', f, (e8 (by rw [e6]; nofun)).trans e6, e7⟩
      · cases e
        obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
        obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 e'
        obtain ⟨-, e₁, cms, root, e1, e2, e3, e4, e5⟩ := closing_some hl.symm
        refine ⟨(x.1, e₁), cms, root, update x.2.2 i sd, e1, e2.mono grows, fun l hl => ?_, fun n hn sum hs => ?_⟩
        · by_cases e : l = i
          · subst e; rw [update_self, e3, pcOn]; exact ⟨nofun, rfl⟩
          · rw [update_of_ne e]; exact e4.mono grows l (mem_erase.2 ⟨e, hl⟩)
        obtain ⟨w, cl, h1, h2⟩ := O.done ⟨n, hn⟩ trivial
        simp only [steering, Option.bind_some, e5, (hs.back back).sumAt H.unique, Option.map_some, Option.elim_some] at h2
        obtain ⟨pads, h2, rfl⟩ := h2
        refine ⟨pads, fun l hl => (update_off (by rintro ⟨⟩)).trans (h2 l hl), z' n, (slotAt_number hn).trans (congrArg (Option.map _) reslot_on), _, by rw [h1], ?_⟩
        refine or_iff_not_imp_left.2 fun no => ?_
        simp only [Test.Others, not_forall, ne_eq, not_not] at no
        obtain ⟨l, hl, ne, no⟩ := no
        have hl : l ∈ p.set \ U.1 := Y.team.1 ▸ hl
        refine ⟨l, hl, fun c => ?_⟩
        obtain ⟨f1, f2⟩ := e4 l (mem_erase.2 ⟨ne, (mem_sdiff.1 hl).1⟩)
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 f1
        exact ((Y.slots n hn).opened l).2 ((H.fresh (id, b, l) v (c.symm.trans hv)).2 _ _ (f2.trans hv) rfl).1 no
  · obtain ⟨h₀, hh₀, e1, e2, e3, e4⟩ := restage_pools hh hh'
    obtain ⟨hu, q, hq, f1, f2, f3, f4⟩ := H.ledgers i' id' h₀ hh₀
    refine ⟨hu, q, hq, e1.trans f1, e2.trans f2, e3 ▸ f3, fun b' => ?_⟩
    rw [e4, e3]
    split_ifs with e
    · cases e
      obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans hh₀)
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      exact ⟨⟨⟨⟨vOn, grows _ _ hct⟩, by dsimp only, pcOn.trans cm0.symm⟩, fun n hn => by_contra fun e => H.sent_view hp hn e hv⟩, fun _ => (f4 b).2 (by rw [hst]; nofun)⟩
    · exact ⟨(f4 b').1.mono rfl (vOff e) H.view_made grows (fun _ _ => rfl) fun _ _ _ _ => sent, (f4 b').2⟩
  · by_cases e' : a = place id b
    · rw [e', show c.1.blocks _ = _ from hy] at e; cases e
    · exact ha ((reslot_off e').trans e)
  · rw [stageOf_restage hh]
    split_ifs
    · exact ⟨_, rfl, nofun⟩
    · exact (H.made id' b' i' e).1
  · by_cases e : (id', b', i') = (id, b, i)
    · cases e
      obtain rfl : (msg, e) = w := Option.some.inj (vOn.symm.trans hw)
      exact ⟨appr, hm.trans_ne (Option.some_ne_none _), ⟨sd, pcOn.trans cm0.symm⟩, p, hp, ct, vOn, grows _ _ hct⟩
    · obtain ⟨e1, e2, ⟨sd', e3⟩, q, hq, ct', e4⟩ := H.view id' b' i' w ((vOff e).symm.trans hw)
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 e2
      have e5 : commits s (id', b', i') = some x.1 := by simp only [commits, hx, Option.map_some]
      exact ⟨e1, e2, ⟨sd', (grows _ _ (e3.trans e5)).trans e5.symm⟩, q, hq, ct', hw, grows _ _ e4.2⟩
  · rcases old h o with h | h <;> rcases old h' o' with h' | h'
    exacts [H.unique _ _ _ _ v h h' o o', absurd (h'.2 ▸ o) (none_cm h), absurd (h.2 ▸ o') (none_cm h'), h.1.trans h'.1.symm]
  · rcases old h o with h | ⟨rfl, rfl⟩
    · exact ((H.fresh x v e).2 z w h o).imp_left vNe
    · obtain rfl := (H.fresh x _ e).1 _ cm0
      exact ⟨vOn.trans_ne (Option.some_ne_none _), sd, rfl⟩

end Glaze.Game.Joined.Sess
