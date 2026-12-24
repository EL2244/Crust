import Ml87.Nilas.Proof.UHandsOffKeep
-- A copy of `Nilas.Proof.UHandsOffLive` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D, moves off run `u`: the two fields that read the signers -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {g : Table P I}
  {n u : ℕ} {dL dR : Desk P I U} {tL tR : Signers P} {α : Type}

/-- The targets hold their signers' keys. -/
def Targets (u : ℕ) (d : Desk P I U) (t : Signers P) : Prop := ∀ ℓ, u < ℓ →
  (∀ p tt ss, t.2.slots ℓ = some (.sim p tt ss) → ∀ key, d.keys ℓ = some key → tt.map (·.1) = some key) ∧
  ∀ r key, d.InGroup ℓ → d.s.2.runs ℓ = some r → r.key = some key → d.keys ℓ = some key ∧ r.opened ≠ none
/-- Run `u` stays live. -/
def Lives (γ : (z : All P I) → All.Ans P I z) (u : ℕ) (dL dR : Desk P I U) (tL : Signers P) (b : Box P U) (t : Signers P) : Prop :=
  ∀ r st D, dL.s.2.runs u = some r → LiveU (tableOf γ tL.2.table) u dL.s.1.1 r dL.b (dR.keys u) (dR.slots u) (dR.mus u) st D →
    LiveU (tableOf γ t.2.table) u dL.s.1.1 r b (dR.keys u) (dR.slots u) (dR.mus u) st D
theorem Same.targetsL (R : Same n u γ dL dR tL tR) : Targets u dL tL := fun ℓ l => by
  obtain ⟨-, a2, a3⟩ := R.targets ℓ l
  rw [R.keys ℓ l.ne', R.many.2.2 ℓ l]
  exact ⟨a2, fun r key ⟨q, hq, gq⟩ hr => a3 r key ⟨q, R.runs ℓ l.ne' ▸ hq, R.grp ▸ gq⟩ (R.runs ℓ l.ne' ▸ hr)⟩
theorem no_finish (p ℓ) : ¬ finishes (Nilas.Move.corrupt (P := P) (I := I) p) ℓ := fun ⟨_, c⟩ => nomatch c
theorem fair_lost {d : Desk P I U} {c : Prop} (h : (d.raise c .lost).flag = .fair) : d.flag = .fair ∧ ¬ c :=
  fair_raise (f := .lost) nofun h
theorem fair_record {d : Desk P I U} {c : Prop} {ℓ j k} (h : (d.record c ℓ j k).flag = .fair) (hc : c) : d.flag = .fair ∧
    ¬ ∃ ℓ' k', ℓ' ≠ ℓ ∧ d.InGroup ℓ' ∧ ((((d.s.2.runs ℓ).bind (·.nonces j)).bind (·.bound)).map (·.mu)).isSome ∧
      d.mus ℓ' k' = (((d.s.2.runs ℓ).bind (·.nonces j)).bind (·.bound)).map (·.mu) :=
  (fair_raise (f := .clash) nofun h).imp_right fun z q => z ⟨hc, q⟩
theorem fair_after {d : Desk P I U} {s b} (h : (d.after s b).flag = .fair) : ¬ b.lost := fun l =>
  (fair_lost h).2 (.inl l)
/-- A step that changes the runs as `Keep` says, and neither keys nor signers, keeps the targets' keys if each new key was tested. -/
theorem Targets.keep (h : Targets u dL tL) {x : Move P I} {d : Desk P I U} {t : Signers P} (k : Keep U x dL.s.2 d.s.2)
    (grp : d.grp = dL.grp) (keys : d.keys = dL.keys) (slots : ∀ ℓ p tt ss, t.2.slots ℓ = some (.sim p tt ss) →
      ∃ ss', tL.2.slots ℓ = some (.sim p tt ss'))
    (test : ∀ ℓ r r' key, u < ℓ → finishes x ℓ → dL.InGroup ℓ → dL.s.2.runs ℓ = some r → d.s.2.runs ℓ = some r' → r.key = none →
      r'.key = some key → dL.keys ℓ = some key ∧ r.opened ≠ none) : Targets u d t := fun ℓ l => by
  rw [keys]
  refine ⟨fun p tt ss e => let ⟨ss', e'⟩ := slots ℓ p tt ss e; (h ℓ l).1 p tt ss' e', fun r' key ⟨q, hq, gq⟩ hr hk => ?_⟩
  obtain rfl : r' = q := Option.some.inj (hr.symm.trans hq)
  cases e : dL.s.2.runs ℓ with
  | none => rw [(k.new ℓ _ hq e).2.2.2] at hk; cases hk
  | some r =>
    obtain ⟨q', hq', m⟩ := k.old ℓ r e
    obtain rfl : q' = r' := Option.some.inj (hq'.symm.trans hq)
    have inG : dL.InGroup ℓ := ⟨r, e, by rw [← grp, gq, m.1, m.2.1]⟩
    have stays (c : r.opened ≠ none) : q'.opened ≠ none := by rwa [not_not.1 fun z => c (m.2.2.1 z).2]
    by_cases c : q'.key = r.key
    · exact ((h ℓ l).2 r key inG e (c ▸ hk)).imp_right stays
    · exact (test ℓ r q' key l (m.2.2.2 c).1 inG e hq (m.2.2.2 c).2 hk).imp_right stays
theorem finish_opened (ℓ ops) (s : Held P I) : Leaves (fun y => ∀ r r', s.2.runs ℓ = some r → y.2.2.runs ℓ = some r' →
    r'.key ≠ r.key → r.opened ≠ none) (boxHost P I U (.finish ℓ ops) s) := by
  have run (r : Run I.PK P.b) : Leaves (fun x => x.2.key ≠ r.key → r.opened ≠ none) (finish P s.1.1 ops r) := by
    unfold finish; split
    next o ho _ => exact Leaves.of_forall (fun _ _ c => by rw [ho] at c; cases c) _
    · exact fun c => (c rfl).elim
  refine leaves_via (Leaves.map _ (leaves_via ?_ _)) _
  refine Leaves.bind (P := fun y => ∀ r r', s.2.runs ℓ = some r → y.2.runs ℓ = some r' → r'.key ≠ r.key → r.opened ≠ none)
    ((leaves_onRun (X := fun r x => x.2.key ≠ r.key → r.opened ≠ none) ℓ s.2 run).mono fun y hy r r' e e' => ?_) fun y hy => ?_
  · rcases hy with rfl | ⟨q, q', c, -, k, c'⟩
    · cases e.symm.trans e'; exact fun c => (c rfl).elim
    · rw [c'] at e'; cases put_some e'; cases c.symm.trans e; exact k
  · split
    · exact leaves_seq _ fun _ => hy
    · exact hy
variable (R : Same n u γ dL dR tL tR)
include R
/-- A move by the game's own code. -/
theorem off_plain {x : Move P I} (off : Off u x dL) {J} (hJ : J = ofRun P U u ∨ J = Set.univ ∧ ((∃ p L i, x = .offer p L i) ∨ ∃ ℓ, x = .commit ℓ)) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (plain P I J x dL) tL).support, y.2 = tL ∧ Keep U x dL.s.2 y.1.2.s.2 ∧ y.1.2.grp = dL.grp ∧
      y.1.2.keys = dL.keys ∧ (y.1.2.flag = .fair → Lives γ u dL dR tL y.1.2.b tL) ∧
      ∀ ℓ ops, x = .finish ℓ ops → ∀ r r', dL.s.2.runs ℓ = some r → y.1.2.s.2.runs ℓ = some r' → r'.key ≠ r.key → r.opened ≠ none := by
  intro y hy
  rw [runAt_plain _ (manyHost_hash _)] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have es := (holds_after dL z.1.2 z.2).2
  refine ⟨rfl, es.symm ▸ leaves_fixed _ (leaves_out (keep_boxHost x dL.s R.fresh) _ _) z hz, (holds_after ..).1.1, keys_raise ..,
    fun f r st D hr lv => ?_, fun ℓ ops e => ?_⟩
  · rw [show (dL.after z.1.2 z.2).b = z.2 by unfold Desk.after Desk.raise; split_ifs <;> rfl]
    refine lv.grow ?_ (fair_after f)
    rcases hJ with rfl | ⟨rfl, c⟩
    · exact (grows_leftAt _ _ _ (ok_boxHost x off) _ (madeOff R hr) z hz).1
    · exact grows_univ x off c z hz
  · subst e; exact es.symm ▸ leaves_fixed _ (leaves_out (finish_opened ℓ ops dL.s) _ _) z hz
omit R in
theorem grows_shown {away : Label → Prop} {b : Box P U} {L N ℓ k x dg pd op} (l : ¬ L → ¬ b.lost) (n : ∀ p ∈ b.noted, p ∈ N) (ne : ℓ ≠ u)
    (aw : ¬ away x) : Grows away u b ⟨b.used, (handle P U ℓ k).elim b.made fun h => update b.made h none, ⟨x, dg, pd⟩ :: b.known, N,
      update b.cells (x, op) (some (dg, pd)), L⟩ := by
  refine ⟨fun _ m => m, fun _ m => .tail _ m, n, not_imp_not.1 l, fun h c => ?_, fun _ y d a _ no p m =>
    (List.mem_cons.1 m).elim (fun e => aw ((show y = x from congrArg Sigma.fst e) ▸ a)) (no p)⟩
  cases e : handle P U ℓ k with
  | none => rfl
  | some h' => exact update_of_ne (fun q : h = h' => ne ((handle_eq.1 e).1.symm.trans (q ▸ c))) ..
omit R in
theorem grows_flag {away : Label → Prop} {b : Box P U} {L} (l : ¬ L → ¬ b.lost) : Grows away u b { b with lost := L } :=
  ⟨fun _ m => m, fun _ m => m, fun _ m => m, not_imp_not.1 l, fun _ _ => rfl, fun _ _ _ _ _ c => c⟩
/-- A step of a target that its tests refuse. -/
theorem off_refused {ℓ r L} (e : dL.s.2.runs ℓ = some r) (l : ¬ L → ¬ dL.b.lost) (f : (dL.after (dL.s.put ℓ r) { dL.b with lost := L }).flag = .fair) :
    Targets u (dL.after (dL.s.put ℓ r) { dL.b with lost := L }) tL ∧ Lives γ u dL dR tL (dL.after (dL.s.put ℓ r) { dL.b with lost := L }).b tL := by
  rw [show dL.after (dL.s.put ℓ r) { dL.b with lost := L } = { dL with s := dL.s.put ℓ r, b := { dL.b with lost := L } } from
    raise_not (fair_lost f).2 _]
  exact ⟨R.targetsL.keep (x := .corrupt 0) (Keep.put e (.refl ..) _) rfl rfl (fun _ _ _ ss c => ⟨ss, c⟩) fun _ _ _ _ _ c =>
    (no_finish _ _ c).elim, fun _ _ _ _ lv => lv.grow (grows_flag l) (fair_after f)⟩
theorem off_open {ℓ r} (l : u < ℓ) (e : dL.s.2.runs ℓ = some r) (inG : dL.InGroup ℓ) (S ds salt sum terms) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (openTarget P I ℓ S ds salt sum terms r dL) tL).support, y.1.2.flag = .fair →
      Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2 := by
  obtain ⟨L, el, cl⟩ := left_eval (tableOf γ tL.2.table) u (noDraw_open S ds salt sum terms r) dL.b
  have gq : dL.grp = some (r.p, rank r.L r.i) := by obtain ⟨q, hq, c⟩ := inG; cases e.symm.trans hq; exact c
  intro y hy f
  rw [openTarget, runAt_bind, runAt_boxed γ (manyHost_hash _), leftAt_code (u := u), el, PMF.pure_map, PMF.pure_bind] at hy
  rcases eval_open (seen (tableOf γ tL.2.table) dL.b.cells) S ds salt sum terms r with ⟨_, he⟩ | ⟨ho, -, -, -, he⟩ <;> rw [he] at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact off_refused R e (fun c => (cl c).1) f
  obtain ⟨N, en, n1, -⟩ := left_notes (tableOf γ tL.2.table) u (.share r.h) S ds { dL.b with lost := L }
  simp only [runAt_bind, runAt_map, runAt_boxed γ (manyHost_hash _), leftAt_notes ∅ u, en, PMF.pure_map, PMF.pure_bind,
    runAt_othersShare _ tL.2.table, showAs, runAt_sample, runAt_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨z, hz, _, ⟨_, ⟨op, -, rfl⟩, rfl⟩, rfl⟩ := hy
  have sig : z.2.2.table = tL.2.table ∧ (∀ m, m ≠ ℓ → z.2.2.slots m = tL.2.slots m) ∧
      ∀ p tt ss, z.2.2.slots ℓ = some (.sim p tt ss) → ∀ key, z.1 = some key → tt.map (·.1) = some key := by
    rw [runAt_many] at hz
    refine leaves_fixed _ (X := fun z : Option (Vec 8 Fq) × Signers P => z.2.2.table = tL.2.table ∧ (∀ m, m ≠ ℓ → z.2.2.slots m =
      tL.2.slots m) ∧ ∀ p tt ss, z.2.2.slots ℓ = some (.sim p tt ss) → ∀ key, z.1 = some key → tt.map (·.1) = some key) (Leaves.map _ ?_) z hz
    simp only [Many.simHost]
    split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ c => update_of_ne c .., fun _ _ _ c => by cases put_some c⟩) _)
    next p t ss _ =>
      cases t <;> exact ⟨rfl, fun _ c => update_of_ne c .., fun _ _ _ c _ k => by cases put_some c; first | exact k | cases k⟩
    next c => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ k => by cases c.symm.trans k⟩) _)
  have nk : r.key = none := Option.eq_none_iff_forall_ne_some.2 fun key c => ((R.targetsL ℓ l).2 r key inG e c).2 ho
  dsimp only at f ⊢
  rw [Desk.after, raise_not (fair_lost f).2]
  refine ⟨fun m lm => ?_, fun q st D hq lv => sig.1 ▸ lv.grow (grows_shown (fun c => (cl c).1) n1 l.ne' (not_away R hq e gq).1) (fair_after f)⟩
  by_cases c : m = ℓ
  · subst c
    refine ⟨fun p tt ss k key hk => sig.2.2 p tt ss k key ((update_self m z.1 dL.keys).symm.trans hk), fun q key _ hq hk => ?_⟩
    cases put_some hq; cases nk.symm.trans hk
  · dsimp only
    rw [update_of_ne c, sig.2.1 m c]
    exact ⟨(R.targetsL m lm).1, fun q key ⟨q', hq', gq'⟩ hq => (R.targetsL m lm).2 q key
      ⟨q', (update_of_ne c ..).symm.trans hq', gq'⟩ ((update_of_ne c ..).symm.trans hq)⟩
theorem off_reveal {ℓ r} (l : u < ℓ) (e : dL.s.2.runs ℓ = some r) (inG : dL.InGroup ℓ) (k salt ds sum ctx M) {c : Prop} (hc : c) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (revealTarget P I ℓ k salt ds sum ctx M r dL) tL).support,
      (if y.1.1.isOk then y.1.2.record c ℓ k r.count else y.1.2).flag = .fair →
      Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2 := by
  obtain ⟨L, el, cl⟩ := left_eval (tableOf γ tL.2.table) u (noDraw_reveal (a := dL.s.1.1) k salt ds sum ctx M r) dL.b
  have gq : dL.grp = some (r.p, rank r.L r.i) := by obtain ⟨q, hq, c⟩ := inG; cases e.symm.trans hq; exact c
  intro y hy f
  rw [revealTarget, runAt_bind, runAt_boxed γ (manyHost_hash _), leftAt_code (u := u), el, PMF.pure_map, PMF.pure_bind] at hy
  rcases eval_reveal (a := dL.s.1.1) (seen (tableOf γ tL.2.table) dL.b.cells) k salt ds sum ctx M r with ⟨_, he⟩ |
    ⟨o, t, en, ho, ht, -, -, -, -, -, he⟩ <;> rw [he] at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact off_refused R e (fun c => (cl c).1) f
  obtain ⟨N, eN, n1, -⟩ := left_notes (tableOf γ tL.2.table) u (.nonce o.kid) o.S ds { dL.b with lost := L }
  simp only [ho, update_self, runAt_bind, runAt_map, runAt_boxed γ (manyHost_hash _), leftAt_notes ∅ u, eN, PMF.pure_map, PMF.pure_bind,
    runAt_othersNonce _ tL.2.table, showAs, runAt_sample, runAt_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨z, hz, _, ⟨_, ⟨op, -, rfl⟩, rfl⟩, rfl⟩ := hy
  simp only [Except.isOk, Except.toBool, if_true] at f
  obtain ⟨f1, f2⟩ := fair_record f hc
  obtain ⟨f3, f4⟩ := fair_lost f1
  have sig : (∀ m p tt ss, z.2.2.slots m = some (.sim p tt ss) → ∃ ss', tL.2.slots m = some (.sim p tt ss')) ∧ ∃ w v, z.2.2.table =
      update tL.2.table (muAt (bare (tableOf γ tL.2.table)) (PK.of dL.s.1.1 t) (formatted ctx M) ++ w1Encode w) v := by
    rw [runAt_many] at hz
    cases sl : tL.2.slots ℓ with
    | none =>
      simp only [manyHost, Many.simHost, sl, Many.refuse, map_pure, fixed_pure, PMF.mem_support_pure_iff] at hz
      exact (f4 (by rw [hz])).elim
    | some x =>
      rcases x with st | ⟨p, tt, ss⟩
      · exact ((R.targets ℓ l).1 st (R.many.2.2 ℓ l ▸ sl)).elim
      have kt := (R.targetsL ℓ l).1 p tt ss sl t ((R.targetsL ℓ l).2 r t inG e ht).1
      obtain ⟨⟨_, t'⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 kt
      simp only [manyHost, Many.simHost, sl, simStep] at hz
      split at hz
      · split_ifs at hz
        · simp only [digest, fixed_map, fixed_bind, fixed_lookAt, fixed_pure, PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hz
          subst hz
          rename_i tt _ _ _ q _ _
          cases q
          refine ⟨fun m p' tt ss' c => ?_, _, _, by rw [R.matrix.1]; rfl⟩
          by_cases cm : m = ℓ
          · subst cm; cases put_some c; exact ⟨_, sl⟩
          · exact ⟨ss', (update_of_ne cm ..).symm.trans c⟩
        · simp only [map_pure, fixed_pure, PMF.mem_support_pure_iff] at hz
          exact (f4 (by rw [hz])).elim
      · simp only [map_pure, fixed_pure, PMF.mem_support_pure_iff] at hz
        exact (f4 (by rw [hz])).elim
  obtain ⟨s1, w, v, s2⟩ := sig
  dsimp only at f2 f3 ⊢
  rw [raise_not f4, Desk.after, raise_not (fair_lost f3).2] at f2 ⊢
  refine ⟨R.targetsL.keep (x := .corrupt 0) (Keep.put e (by exact ⟨rfl, rfl, fun c => (c ho.symm).elim, fun c => (c rfl).elim⟩) _) rfl rfl s1
    fun _ _ _ _ _ c => (no_finish _ _ c).elim, fun q st D hq lv => s2 ▸ (lv.grow (grows_shown (fun c => (cl c).1) n1 l.ne'
      ((not_away R hq e gq).2 o ho)) (fair_after f3)).set (fun j c => f2 ⟨u, j, l.ne, ?_, ?_, ?_⟩) w v⟩
  · obtain ⟨-, q', hq', eq⟩ := R.group _ gq
    exact ⟨q', (update_of_ne l.ne ..).trans hq', gq.trans (congrArg some eq)⟩
  · simp only [Held.put, update_self, Option.bind_some, Option.map_some, Option.isSome_some]
  · simp only [Held.put, update_self, Option.bind_some, Option.map_some, R.mus, c, mu_bare]

/-- **A move off run `u`** keeps both, on the left outputs. -/
theorem off_signers {x : Move P I} (off : Off u x dL) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (host P I (ofRun P U u) u (u + 1) x dL) tL).support, y.1.2.flag = .fair →
      Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2 := by
  have easy {J} (hJ) (nf : ∀ ℓ, ¬ finishes x ℓ) : ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (plain P I J x dL) tL).support,
      y.1.2.flag = .fair → Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2 := fun y hy f => by
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := off_plain R off hJ y hy
    rw [a1]
    exact ⟨R.targetsL.keep a2 a3 a4 (fun _ _ _ ss c => ⟨ss, c⟩) fun ℓ _ _ _ _ c => (nf ℓ c).elim, a5 f⟩
  have post {ρ : Type} {p : Low P I (ρ × Desk P I U)} {φ : ρ × Desk P I U → Desk P I U}
      (hφ : ∀ z, (φ z).s = z.2.s ∧ (φ z).b = z.2.b ∧ (φ z).keys = z.2.keys ∧ ((φ z).flag = .fair → (φ z).grp = z.2.grp))
      (h : ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ p tL).support, (φ y.1).flag = .fair → Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2) :
      ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ ((fun z => (z.1, φ z)) <$> p) tL).support, y.1.2.flag = .fair →
        Targets u y.1.2 y.2 ∧ Lives γ u dL dR tL y.1.2.b y.2 := fun y hy f => by
    rw [runAt_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨b1, b2, b3, b4⟩ := hφ z.1
    have := h z hz f
    unfold Targets Desk.InGroup at this ⊢
    dsimp only
    rwa [b1, b2, b3, b4 f]
  have raised (d : Desk P I U) (c f) : (d.raise c f).s = d.s ∧ (d.raise c f).b = d.b ∧ (d.raise c f).keys = d.keys ∧
      ((d.raise c f).flag = .fair → (d.raise c f).grp = d.grp) := by unfold Desk.raise; split_ifs <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  cases x with
  | point x =>
    intro y hy _
    simp only [host, runAt_map, runAt_boxed γ (manyHost_hash _), PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact ⟨R.targetsL, fun _ _ _ _ lv => lv⟩
  | offer p L i =>
    intro y hy f
    simp only [host, if_neg fun c : dL.grp = none ∧ dL.s.2.next = u => off c.2, runAt_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hJ : (if u + 1 ≤ dL.s.2.next ∧ dL.grp = some (p, rank L i) then Set.univ else ofRun P U u) = ofRun P U u ∨
        (if u + 1 ≤ dL.s.2.next ∧ dL.grp = some (p, rank L i) then Set.univ else ofRun P U u) = Set.univ ∧
        ((∃ p' L' i', Move.offer (P := P) p L i = .offer p' L' i') ∨ ∃ ℓ, Move.offer (P := P) p L i = .commit ℓ) := by
      split_ifs
      exacts [.inr ⟨rfl, .inl ⟨p, L, i, rfl⟩⟩, .inl rfl]
    rw [← (off_plain R off hJ z hz).2.2.1, ite_self] at f ⊢
    exact easy hJ (fun _ c => by obtain ⟨_, c⟩ := c; cases c) z hz f
  | «open» ℓ S ds salt sum terms =>
    have pl := easy (.inl rfl) fun _ c => by obtain ⟨_, c⟩ := c; cases c
    simp only [host]
    split
    next r e =>
      split_ifs with c
      · exact off_open R c.1 e c.2.1 S ds salt sum terms
      · exact pl
    · exact pl
  | commit ℓ =>
    refine easy ?_ fun _ c => by obtain ⟨_, c⟩ := c; cases c
    split_ifs
    exacts [.inr ⟨rfl, .inr ⟨ℓ, rfl⟩⟩, .inl rfl]
  | finish ℓ ops =>
    refine post (fun z => raised ..) fun y hy f => ?_
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := off_plain R off (.inl rfl) y hy
    obtain ⟨f1, f2⟩ := fair_lost f
    rw [a1]
    refine ⟨R.targetsL.keep a2 a3 a4 (fun _ _ _ ss c => ⟨ss, c⟩) fun m r r' key l c inG e e' k k' => ?_, a5 f1⟩
    obtain ⟨_, c⟩ := c; cases c
    exact ⟨not_not.1 fun z => f2 ⟨l, inG, key, by rw [e']; exact k', z⟩, a6 _ _ rfl r r' e e' (by rw [k, k']; nofun)⟩
  | reveal ℓ k salt ds sum ctx M =>
    have pl := easy (.inl rfl) fun _ c => by obtain ⟨_, c⟩ := c; cases c
    simp only [host]
    split
    next r e =>
      refine post (fun z => ?_) ?_
      · split_ifs
        · exact raised ..
        · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
      by_cases c : u + 1 ≤ ℓ ∧ dL.InGroup ℓ ∧ r.p ∉ dL.s.2.corrupt
      · rw [if_pos c]; exact off_reveal R c.1 e c.2.1 k salt ds sum ctx M ⟨c.1, c.2.1⟩
      · rw [if_neg c]
        refine fun y hy f => pl y hy ?_
        split_ifs at f
        · exact (fair_raise (f := .clash) nofun f).1
        · exact f
    · exact pl
  | answer ℓ k ops =>
    intro y hy f
    simp only [host, runAt_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    have pl := easy (.inl rfl) (fun _ c => by obtain ⟨_, c⟩ := c; cases c) z hz
    split_ifs at hy
    swap
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact pl f
    simp only [runAt_bind, runAt_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have same : w.2 = z.2 := by
      rw [runAt_many] at hw
      refine leaves_fixed _ (X := fun w : Option (Vec 7 ℤ) × Signers P => w.2 = z.2) (Leaves.map _ ?_) w hw
      simp only [Many.simHost]
      split
      next st c =>
        show (z.2.1, _) = z.2
        have : ∀ v : Option (Vec 7 ℤ) × ShortLived.State (signer P), v.2 = st →
          (z.2.1, { z.2.2 with slots := update z.2.2.slots ℓ (some (.real v.2)) }) = z.2 := fun v e => by rw [e, ← c, update_eq_self]
        refine this _ ?_
        split
        · split_ifs <;> rfl
        · rfl
      next p t ss c =>
        show (z.2.1, _) = z.2
        have : ∀ v : Option (Vec 7 ℤ) × Sim, v.2 = ⟨z.2.2.table, t, ss⟩ → (z.2.1, (⟨v.2.table, update z.2.2.slots ℓ
          (some (.sim p v.2.t v.2.sessions)), z.2.2.shifts, z.2.2.next⟩ : Many.Desk (signer P))) = z.2 := fun v e => by
          rw [e, ← c, update_eq_self]
        refine this _ ?_
        split
        · split_ifs <;> rfl
        · rfl
      · rfl
    exact same ▸ pl f
  | corrupt p =>
    exact post (fun z => raised ..) fun y hy f => easy (Or.inl rfl) (no_finish p) y hy (fair_lost f).1
  | other p ctx M => exact easy (.inl rfl) fun _ c => by obtain ⟨_, c⟩ := c; cases c
end Nilas.U.Hands
