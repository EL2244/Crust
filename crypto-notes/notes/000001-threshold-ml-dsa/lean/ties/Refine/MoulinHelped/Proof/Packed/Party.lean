import Refine.MoulinHelped.Proof.Packed.Lands
import Refine.MoulinHelped.Proof.Packed.Writes
open Common Refine.Moulin Moulin MoulinHelped
/-! # A party's relations in rounds 5 to 11 of a packed batch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (RelationsIs Writing Pending PsAre)
open Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}

/-- What a holder has on kept points once the relations of round n + 2 are written. -/
structure KeptAt (t : MoulinHelped.Task G) (γ : ℕ → Broadcast G) (v : Bool → ℕ → Fp) (n : ℕ) (q : packed.Packed) : Prop where
  given : 5 ≤ n → Fps q.given_kept.val (t.slots * Packed.polysPerVector t) fun e => v true ((Packed.count t true).1 + e)
  before : n ≤ 4 → q.nonces.val = [] ∧ RelationsIs q.second v [] [] false
  nonces : 5 ≤ n → Fps q.nonces.val (t.slots * Packed.polysPerVector t) fun e => Packed.nonceSlot t (γ 3) (e % Packed.polysPerVector t) (e / Packed.polysPerVector t) v
  waits : n = 5 → RelationsIs q.second v [] (waitKept t (γ 3)) false
  seen : 6 ≤ n → RelationsIs q.second v (Packed.spent t γ) [] false
  correlations : 6 ≤ n → Fps q.correlations.val (256 * t.attempts) fun e => Packed.keptValue t (2816 + e) v + ((γ 7).sum e).1
/-- The state q, from p, once the relations of round n + 2 are written. -/
structure Wrote (t : MoulinHelped.Task G) (i : Party G) (γ : ℕ → Broadcast G) (v : Bool → ℕ → Fp) (n : ℕ) (p q : packed.Packed) : Prop where
  same : q.l = p.l ∧ q.kept = p.kept ∧ q.kept_q = p.kept_q ∧ q.covers = p.covers ∧ q.tied = p.tied ∧ q.images = p.images ∧
    q.outputs = p.outputs ∧ q.parts = p.parts ∧ q.folded = p.folded
  plain : Fps q.work.plain.val (Packed.count t false).1 (v false)
  given : Fps q.given.val (Packed.place t false (n + 2) - (Packed.count t false).1) fun e => v false ((Packed.count t false).1 + e)
  next : n ≤ 8 → q.work.next.val = Packed.rest t false + Packed.start t (n + 3)
  waits : RelationsIs q.work.relations v (seenTo t γ (n + 1)) (waitAt t (γ 3) (n + 2)) false
  sums : n = 3 → Fps q.sums.val (3 * Packed.polysPerVector t) fun e => Packed.out t 4 e v
  unmixed : n ≤ 3 → q.mixed.val = []
  mixed : 4 ≤ n → Fps q.mixed.val (Packed.polysPerVector t) fun e => Packed.mixed t e v
  bits : n = 3 → CoinsIs (fun x : Affine => x v) q.coins (Packed.attemptGroups t) (coinBit t) [] 0 0
  coins : 4 ≤ n → n ≤ 8 → CoinsIs (fun x : Affine => x v) q.coins (Packed.attemptGroups t) (coinBit t) (coinsAt t (n - 4)).1 (coinsAt t (n - 4)).2 (2 * Packed.attemptGroups t)
  kept : i ∈ t.holders → KeptAt t γ v n q
  other : i ∉ t.holders → q.nonces = p.nonces ∧ q.second = p.second ∧ q.correlations = p.correlations

theorem leads_nil (t : MoulinHelped.Task G) (r : Broadcast G) {m : ℕ} (h : 7 ≤ m) : leads t r m = [] := by
  simp [leads, Packed.leading, Packed.ahead, show m ≠ 5 by omega, show m ≠ 6 by omega]
theorem leads_light (t : MoulinHelped.Task G) (r : Broadcast G) (m : ℕ) : Light (leads t r m) := fun x hx => by
  simp only [leads, Packed.leading, List.map_map, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  dsimp only [Function.comp]; split <;> simp [Packed.signs]
theorem heldOf_outs (t : MoulinHelped.Task G) (m : ℕ) {len j : ℕ} (h : j < len) : heldOf (outsAt t m len) j = Packed.out t m j := by
  simp [heldOf, outsAt, List.getD_eq_getElem?_getD, h]
/-- The sums of round 7 land on the correlations. -/
theorem land_kept {t : MoulinHelped.Task G} {v : Bool → ℕ → Fp} {r : relations.Relations} (hr : RelationsIs r v [] (waitKept t (γ 3)) true) (s : Slice U64)
    (hs : Fps s.val (256 * t.attempts) fun j => ((γ 7).sum j).1) : relations.Relations.land r s ⦃ z =>
      Fps (show alloc.vec.Vec U64 from z.1).val (256 * t.attempts) (fun e => Packed.keptValue t (2816 + e) v + ((γ 7).sum e).1) ∧
      RelationsIs z.2 v (Packed.spent t γ) [] false ⦄ := by
  have lw : (waitKept t (γ 3)).length = 256 * t.attempts := by simp [waitKept, Packed.crossRelations]
  refine spec_mono (Eng.land_spec hr s _ (psAre_of hs) (by simp [lw])) fun z ⟨h1, h2⟩ =>
    ⟨fps_of (Eq.subst (motive := PsAre _) ?_ h1), Eq.subst (motive := fun l => RelationsIs _ v l [] false) ?_ h2⟩
  · exact List.ext_getElem (by simp [lw]) fun j _ _ => by simp [waitKept]
  · exact List.ext_getElem (by simp [lw, Packed.spent, Packed.crossRelations]) fun j _ _ => by simp [waitKept, Packed.spent, Pending.shown, Packed.crossRelations]

theorem relations_spec (h3 : 3 ≤ n) (h9 : n ≤ 9) (R : Round X role n H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role n p)
    (hr : role ≠ .follower) (N : Usize) (hN : N.val = n + 2) :
    packed.Packed.relations p e d N ⦃ Wrote H'.l.task H'.l.party γ (Packed.vals H'.l.task H'.l.party o) n p ⦄ := by
  have P := S.plain hr; have h := S.all.layout; have ok := h.ok
  have Sh := Packed.shaped ok γ (R.goes 3 h3)
  obtain ⟨t0, t16, c0, c1, b1, k32, k63, mx⟩ := sizes h
  have E := evals_at (Packed.vals H'.l.task H'.l.party o)
  have ro := roomy_seen ok Sh (show n + 1 ≤ 11 by omega)
  have zs := h.small.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1)
  have ah : Packed.ahead H'.l.task (n + 1) ≤ Packed.polysPerVector H'.l.task := by unfold Packed.ahead; split <;> omega
  have eqN (k : Usize) : N = k ↔ n + 2 = k.val := ⟨fun e => e ▸ hN.symm, fun e => UScalar.eq_of_val_eq (hN.trans e)⟩
  have testVal : Packed.gives H'.l.task false (n + 1) = Packed.zeroed H'.l.task (n + 1) + if n + 1 = 5 then Packed.polysPerVector H'.l.task else 0 := by
    rw [Packed.gives_false, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  unfold packed.Packed.relations
  step as ⟨i, ei⟩
  refine spec_bind (R.gift_spec hr (by omega) h9 h i (by omega) (P.given (by omega))) ?_
  rintro ⟨given, _⟩ ⟨hg, g, rfl, hg'⟩
  dsimp only at hg ⊢
  step as ⟨i1, e1⟩
  refine spec_bind (h.ahead_spec i1) fun lead el => spec_bind (zeros_p lead) fun z hz => ?_
  rw [show i1.val = n + 1 by omega] at el
  simp only [Moulin.secret_new, Moulin.secret_deref, bind_tc_ok]
  have idx (st : Usize) (hs : st.val = if n + 1 = 5 then Packed.polysPerVector H'.l.task else 0) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) given ⟨st⟩ ⦃ s => Fps (z.val ++ s.val)
        (Packed.ahead H'.l.task (n + 1) + Packed.zeroed H'.l.task (n + 1)) (backAt H'.l.task (Packed.vals H'.l.task H'.l.party o) (n + 1)) ⦄ := by
    have lg := hg.1
    step as ⟨s, es, _⟩
    rw [es]
    refine (hz.cast el |>.congr fun j hj => (if_pos hj).symm).append (((hg.drop st.val).cast (by omega)).congr fun j _ => ?_)
    show _ = backAt _ _ _ (_ + j)
    rw [backAt, if_neg (by omega), Nat.add_sub_cancel_left, hs]; rfl
  by_cases c6 : N = 6#usize
  case' pos =>
    rw [if_pos c6]; rw [eqN] at c6
    refine spec_bind (idx lead (by rw [el, Packed.ahead, if_pos (by left; simpa using c6), if_pos (by simpa using c6)])) fun s hs => ?_
  case' neg =>
    rw [if_neg c6]; rw [eqN] at c6
    refine spec_bind (idx 0#usize (by rw [if_neg (by simpa using c6)]; rfl)) fun s hs => ?_
  all_goals
    refine spec_bind (secret_extend _ (fun _ => rfl) z s (by have := hs.1; rw [List.length_append] at this; omega)) fun back eb => ?_
    refine spec_bind (land_round Sh (m := n + 1) (by omega) (by omega) (P.waits h3 (by omega)) _ (by rw [deref_val, eb]; exact hs)) ?_
    rintro ⟨out, r0⟩ ⟨ho, h0⟩
    dsimp only at ho h0 ⊢
    refine spec_bind (Pₘ := fun q => ∃ r s c, q = { p with given := g, work := { p.work with relations := r }, sums := s, coins := c } ∧
      RelationsIs r (Packed.vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (if n = 3 then leads H'.l.task (γ 3) 5 else []) false ∧
      (n = 3 → Fps (show alloc.vec.Vec U64 from s).val (3 * Packed.polysPerVector H'.l.task) (fun e => Packed.out H'.l.task 4 e (Packed.vals H'.l.task H'.l.party o)) ∧
        CoinsIs (fun x : Affine => x (Packed.vals H'.l.task H'.l.party o)) c (Packed.attemptGroups H'.l.task) (coinBit H'.l.task) [] 0 0) ∧
      (n ≠ 3 → s = p.sums ∧ CoinsIs (fun x : Affine => x (Packed.vals H'.l.task H'.l.party o)) c (Packed.attemptGroups H'.l.task) (coinBit H'.l.task)
        (coinsAt H'.l.task (n - 4)).1 (coinsAt H'.l.task (n - 4)).2 (2 * Packed.attemptGroups H'.l.task))) ?_ ?_
    · by_cases c5 : n = 3
      · subst c5
        rw [if_pos ((eqN _).2 rfl)]
        refine spec_mono (unmixed_spec (p := { p with given := g, work := { p.work with relations := r0 } })
          ⟨h, P.plain (by omega) (by omega), _, by simp [Packed.roots]; omega, hg'⟩ (γ 3) _ (by rw [deref_val]; exact ho.cast (by simp [Packed.ahead, Packed.zeroed])) h0 ro)
          fun q ⟨r, s, c, eq, a1, a2, a3⟩ => ⟨r, s, c, eq, a3, fun _ => ⟨a1, a2⟩, fun c => absurd rfl c⟩
      · rw [if_neg (mt (eqN _).1 (by simpa using c5)), if_neg c5]
        step as ⟨i2, e2⟩
        have lo := ho.1
        step as ⟨s2, es2, _⟩
        have hs2 : Fps s2.val (Packed.zeroed H'.l.task (n + 1)) fun j => Packed.out H'.l.task (n + 1) j (Packed.vals H'.l.task H'.l.party o) := by
          rw [es2, el]; exact ((ho.drop _).cast (by omega)).congr fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
        refine spec_bind (Pₘ := fun c => CoinsIs (fun x : Affine => x (Packed.vals H'.l.task H'.l.party o)) c (Packed.attemptGroups H'.l.task) (coinBit H'.l.task)
          (coinsAt H'.l.task (n - 4)).1 (coinsAt H'.l.task (n - 4)).2 (2 * Packed.attemptGroups H'.l.task)) ?_ fun c hc =>
          (spec_ok _).2 ⟨r0, _, c, rfl, h0, fun c => absurd c c5, fun _ => ⟨rfl, hc⟩⟩
        by_cases c4 : n = 4
        · subst c4
          rw [show i2 = 0#usize from UScalar.eq_of_val_eq (show i2.val = 0 by omega)]
          refine coins_land_first E _ (P.bits rfl) s2 ((hs2.cast (by simp [Packed.zeroed])).congr fun j hj => ?_)
          rw [pairsOf, if_pos (by omega), heldOf_piece _ _ _ _ (by omega), heldOf_outs _ _ (by omega), Nat.div_add_mod]
        · have len := claims_length Sh (n := n + 1) (by omega) (by omega)
          rw [show n + 1 = n - 5 + 6 by omega, claims_mid t0 (by omega)] at len
          have := coins_land_mid E (P.coins (by omega) h9) i2 (by omega) s2 (outsAt H'.l.task (n - 5 + 6) (Packed.zeroed H'.l.task (n - 5 + 6)))
            (by rw [show i2.val = n - 5 + 1 by omega, len]; simp [outsAt])
            (by rw [show n - 5 + 6 = n + 1 by omega]; exact (hs2.cast (by simp [outsAt])).congr fun j hj => by rw [heldOf_outs _ _ (by simpa [outsAt] using hj)])
          rw [show i2.val = n - 5 + 1 by omega, ← len] at this
          rw [show n - 4 = n - 5 + 1 by omega]; exact this
    rintro _ ⟨r1, s1, c1', rfl, h1, a1, a2⟩
    refine spec_bind (Pₘ := fun q => ∃ r s mx gk nn sec cor, q = { p with given := g, work := { p.work with relations := r }, sums := s, coins := c1', mixed := mx, given_kept := gk, nonces := nn, second := sec, correlations := cor } ∧
      RelationsIs r (Packed.vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (leads H'.l.task (γ 3) (n + 2)) false ∧ (n = 3 → s = s1) ∧
      (n ≤ 3 → (show alloc.vec.Vec U64 from mx).val = []) ∧
      (4 ≤ n → Fps (show alloc.vec.Vec U64 from mx).val (Packed.polysPerVector H'.l.task) fun e => Packed.mixed H'.l.task e (Packed.vals H'.l.task H'.l.party o)) ∧
      (H'.l.party ∈ H'.l.task.holders → KeptAt H'.l.task γ (Packed.vals H'.l.task H'.l.party o) n q) ∧
      (H'.l.party ∉ H'.l.task.holders → nn = p.nonces ∧ sec = p.second ∧ cor = p.correlations)) ?_ ?_
    · have hd : p.kept.val ≠ [] ↔ H'.l.party ∈ H'.l.task.holders := ⟨fun a => by_contra fun b => a (S.helper b).kept, fun a =>
        List.ne_nil_of_length_pos (by rw [((S.held hr a).kept (by omega)).1]; exact kept_pos _)⟩
      have early (q : packed.Packed) (a : n ≤ 4) (b : q.nonces = p.nonces) (c : q.second = p.second) (m) : KeptAt H'.l.task γ (Packed.vals H'.l.task H'.l.party o) n q :=
        ⟨by omega, fun _ => b ▸ c ▸ (S.held hr m).before (by omega), by omega, by omega, by omega, by omega⟩
      by_cases c4 : n = 4
      · subst c4
        rw [if_pos ((eqN _).2 rfl)]
        refine spec_mono (nonces_spec (p := { p with given := g, work := { p.work with relations := r1 }, sums := s1, coins := c1' }) h (γ 3) _
          (n := Packed.gives H'.l.task false 5) (by rw [testVal]; simp) (by rw [deref_val]; exact hg) (P.plain (by omega) (by omega)) (P.unmixed le_rfl)
          ((a2 (by omega)).1 ▸ P.sums rfl) h1 ro) ?_
        rintro _ ⟨r, s, m, rfl, b1, b2⟩
        exact ⟨r, s, m, _, _, _, _, rfl, b2, by omega, by omega, fun _ => b1, early _ le_rfl rfl rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      have keep (hk : H'.l.party ∈ H'.l.task.holders → n ≠ 5 ∧ n ≠ 6) : ∃ r s mx gk nn sec cor,
          ({ p with given := g, work := { p.work with relations := r1 }, sums := s1, coins := c1' } : packed.Packed) = { p with given := g, work := { p.work with relations := r }, sums := s, coins := c1', mixed := mx, given_kept := gk, nonces := nn, second := sec, correlations := cor } ∧
          RelationsIs r (Packed.vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (leads H'.l.task (γ 3) (n + 2)) false ∧ (n = 3 → s = s1) ∧
          (n ≤ 3 → (show alloc.vec.Vec U64 from mx).val = []) ∧
          (4 ≤ n → Fps (show alloc.vec.Vec U64 from mx).val (Packed.polysPerVector H'.l.task) fun e => Packed.mixed H'.l.task e (Packed.vals H'.l.task H'.l.party o)) ∧
          (H'.l.party ∈ H'.l.task.holders → KeptAt H'.l.task γ (Packed.vals H'.l.task H'.l.party o) n { p with given := g, work := { p.work with relations := r1 }, sums := s1, coins := c1' }) ∧
          (H'.l.party ∉ H'.l.task.holders → nn = p.nonces ∧ sec = p.second ∧ cor = p.correlations) := by
        refine ⟨r1, s1, _, _, _, _, _, rfl, ?_, fun _ => rfl, fun a => P.unmixed (by omega), fun a => P.mixed (by omega) (by omega), fun m => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
        · by_cases c : n = 3
          · subst c; exact h1
          · rw [if_neg c] at h1; rw [leads_nil _ _ (by omega)]; exact h1
        · have K := S.held hr m; have := hk m
          by_cases c : n ≤ 4
          · exact early _ c rfl rfl m
          · exact ⟨fun _ => K.given (by omega) (by omega), by omega, fun _ => K.nonces (by omega) (by omega), by omega,
              fun _ => K.seen (by omega) (by omega), fun _ => K.correlations (by omega) (by omega)⟩
      rw [if_neg (mt (eqN _).1 (by simpa using c4))]
      have mixed := fun a : 5 ≤ n => P.mixed a (by omega)
      simp only [holds_eq, bind_tc_ok, hd, eqN, decide_eq_true_eq]
      by_cases c5 : n = 5
      · subst c5
        rw [if_pos (show 5 + 2 = (7#usize : Usize).val from rfl)]
        split
        · rename_i m
          have K := S.held hr m
          refine spec_mono (correlate_spec (p := { p with given := g, work := { p.work with relations := r1 }, sums := s1, coins := c1' }) h e d
            R.early.task.attempts R.early.params (R.lives ok (by omega)) (K.kept (by omega)) (K.before le_rfl).1 (K.before le_rfl).2
            fun s hs => R.take_kept hr rfl m h s hs) ?_
          rintro _ ⟨gk, nn, sec, rfl, b1, b2, b3⟩
          exact ⟨r1, s1, _, gk, nn, sec, _, rfl, leads_nil _ _ le_rfl ▸ h1, by omega, by omega, fun _ => mixed le_rfl,
            fun _ => ⟨fun _ => b1, by omega, fun _ => b2, fun _ => b3, by omega, by omega⟩, fun c => absurd m c⟩
        · rename_i m
          rw [if_neg (by decide)]; exact (spec_ok _).2 (keep fun c => absurd c m)
      rw [if_neg (by simpa using c5)]
      by_cases c7 : n = 6
      · subst c7
        rw [if_pos (show 6 + 2 = (8#usize : Usize).val from rfl)]
        split
        · rename_i m
          have K := S.held hr m
          refine spec_bind (R.landed.values_sum side_p (n := 0#usize) (v := 0#usize) (by rw [R.fields, rounds_eq ok.packed]; rfl) rfl
            (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun w hw => ?_
          refine spec_bind (land_kept (K.waits rfl) _ (by
            rw [deref_val, R.reply]; exact (holdsIn_p.1 hw).fps.congr fun j _ => by simp [MoulinMajority.skip, Form.span, Here.landingAt])) ?_
          rintro ⟨cor, sec⟩ ⟨b1, b2⟩
          exact (spec_ok _).2 ⟨r1, s1, _, _, _, sec, cor, rfl, leads_nil _ _ (show 7 ≤ 6 + 2 by omega) ▸ h1, by omega, by omega, fun _ => mixed (by omega),
            fun _ => ⟨fun _ => K.given le_rfl (by omega), by omega, fun _ => K.nonces le_rfl (by omega), by omega, fun _ => b2, fun _ => b1⟩,
            fun c => absurd m c⟩
        · rename_i m
          exact (spec_ok _).2 (keep fun c => absurd c m)
      rw [if_neg (by simpa using c7)]
      exact (spec_ok _).2 (keep fun _ => ⟨c5, c7⟩)
    rintro _ ⟨r2, s2, mx, gk, nn, sec, cor, rfl, h2, b1, b2, b3, b4, b5⟩
    by_cases last : n = 9
    · subst last
      rw [if_neg (by scalar_tac)]
      refine spec_mono (results_spec (p := { p with given := g, work := { p.work with relations := r2 }, sums := s2, coins := c1', mixed := mx, given_kept := gk, nonces := nn, second := sec, correlations := cor })
        h (a2 (by omega)).2 (leads_nil _ _ (show 7 ≤ 9 + 2 by omega) ▸ h2) ro) ?_
      rintro _ ⟨r, c, rfl, hw⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, P.plain (by omega) (by omega), hg', by omega, hw, by omega, b2, b3, by omega, by omega,
        fun m => let K := b4 m; ⟨K.given, K.before, K.nonces, K.waits, K.seen, K.correlations⟩, b5⟩
    rw [if_pos (by scalar_tac)]
    step as ⟨i2, e2⟩
    have len := claims_length Sh (n := n + 2) (by omega) (by omega)
    have z2 := h.small.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 2)
    have st := Packed.start_succ (t := H'.l.task) (show 3 ≤ n + 2 by omega)
    have la : (leads H'.l.task (γ 3) (n + 2)).length ≤ 2 ^ 17 := by rw [leads, List.length_map, leading_length, Packed.ahead]; split <;> omega
    have room := ro.room (leads_light H'.l.task (γ 3) (n + 2)) (by omega) (cur := []) (by simp)
    have T := timing (v := Packed.vals H'.l.task H'.l.party o) (seen := seenTo H'.l.task γ (n + 1)) ok (lead := leads H'.l.task (γ 3) (n + 2))
      (first := Packed.start H'.l.task (n + 2)) (cap := Packed.zeroed H'.l.task (n + 2))
      (st ▸ sum_le_sum_of_subset (Ico_subset_Ico_right (by omega))) (by
        have : ((leads H'.l.task (γ 3) (n + 2)).flatMap (·.pairs)).length ≤ (leads H'.l.task (γ 3) (n + 2)).length * 16 := by
          rw [List.length_flatMap]; simpa using List.sum_le_card_nsmul ((leads H'.l.task (γ 3) (n + 2)).map (·.pairs.length)) 16 (by simpa [Light] using leads_light H'.l.task (γ 3) (n + 2))
        unfold Roomy at ro; simp only [Eng.pairsOf, List.length_append]; omega)
    have W : WorkAt H'.l.task (Packed.vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (leads H'.l.task (γ 3) (n + 2)) (Packed.start H'.l.task (n + 2))
        { p.work with relations := r2 } [] := ⟨P.plain (by omega) (by omega), P.next h3 h9, by simpa [masked] using h2, by simp⟩
    refine spec_bind (Pₘ := fun w => WorkAt H'.l.task (Packed.vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (leads H'.l.task (γ 3) (n + 2))
      (Packed.start H'.l.task (n + 2)) w (Packed.claimsAt H'.l.task (n + 2))) ?_ fun w hw => (spec_ok _).2
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hw.plain, hg', fun _ => by rw [hw.next, len, st], by rw [waitAt, if_pos (by omega)]; exact hw.relations,
        fun c => b1 c ▸ (a1 c).1, b2, b3, fun c => (a1 c).2, fun c _ => (a2 (by omega)).2,
        fun m => let K := b4 m; ⟨K.given, K.before, K.nonces, K.waits, K.seen, K.correlations⟩, b5⟩
    by_cases c : n = 3
    · subst c
      rw [show i2 = 0#usize from UScalar.eq_of_val_eq (show i2.val = 0 by omega), claims_five t0]
      exact coins_open_first T (a1 rfl).2 W (by rw [← len, claims_five t0, coinPairClaims_length]; simp)
    · have em := claims_mid t0 (s := n - 4) (by omega)
      rw [show n - 4 + 6 = n + 2 by omega, show n - 4 + 1 = i2.val by omega] at em
      rw [em] at len ⊢
      exact coins_open_mid T (a2 c).2 i2 (by omega) W (by simp [len])
end Refine.Helped.Packed
