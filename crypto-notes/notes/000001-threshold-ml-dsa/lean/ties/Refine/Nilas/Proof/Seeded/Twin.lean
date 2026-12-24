import Refine.Nilas.Proof.Seeded.Plan
import Refine.Nilas.Proof.Game.All
/-! # Two states of the code that hold one state of the model -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code
open scoped ENNReal

section Couplings
variable {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β}
theorem coupled_symm (c : Coupled R 1 0 p q) : Coupled (fun b a => R a b) 1 0 q p := fun G G' h1 h => by
  have k := c (fun a => 1 - min (G' a) 1) (fun b => 1 - G b) (fun _ => tsub_le_self)
    fun a b r => tsub_le_tsub_left (le_min (h b a r) (h1 b)) 1
  rw [one_mul, add_zero] at k ⊢
  have e1 : mean p (fun a => 1 - min (G' a) 1) + mean p (fun a => min (G' a) 1) = 1 := by
    rw [← mean_add]; simp only [tsub_add_cancel_of_le (min_le_right _ _), mean_const]
  have e2 : mean q (fun b => 1 - G b) + mean q G = 1 := by
    rw [← mean_add]; simp only [tsub_add_cancel_of_le (h1 _), mean_const]
  have fin : mean q (fun b => 1 - G b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => tsub_le_self)
  refine le_trans ((ENNReal.add_le_add_iff_left fin).1 ?_) (mean_mono p fun a _ => min_le_left (G' a) 1)
  exact (e2.trans e1.symm).le.trans (add_le_add_left k _)
theorem coupled_support (c : Coupled R 1 0 p q) : Coupled (fun a b => R a b ∧ a ∈ p.support ∧ b ∈ q.support) 1 0 p q :=
  fun F F' h1 h => by
  have k := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ q.support then F' b else 1)
    (fun a => by split; exacts [h1 a, zero_le_one]) fun a b r => by
      split
      · split; exacts [h a b ⟨r, ‹_›, ‹_›⟩, h1 a]
      · exact zero_le
  rw [one_mul, add_zero] at k ⊢
  exact (mean_mono p fun a ha => (if_pos ha).ge).trans (k.trans (mean_mono q fun b hb => (if_pos hb).le))
end Couplings

/-! ## The records of draws and the lasting secrets play no part in the quiet moves -/
abbrev Ghost := ℕ → Drawn × (ℕ → Option Drawn)
def wear (v : Drawn × (ℕ → Option Drawn)) (r : Run) : Run := { r with share := v.1, nonces := v.2 }
def dress (gh : Ghost) (ps : List Party) (s : Code.State) : Code.State :=
  { s with parties := ps, runs := fun ℓ => (s.runs ℓ).map (wear (gh ℓ)) }
variable {Y : Setting}
def Quiet : Code.Move Y → Prop | .offer .. | .commit _ | .corrupt _ => False | _ => True
def Alike (ps ps' : List Party) : Prop := ∀ p : ℕ, ps[p]?.map (fun x => (x.seed, x.id)) = ps'[p]?.map fun x => (x.seed, x.id)
theorem onRun_dress {gh ps} {s : Code.State} {ℓ : ℕ} {f : Run → Option (Said × Run)}
    (h : ∀ r, f (wear (gh ℓ) r) = (f r).map (Prod.map id (wear (gh ℓ)))) :
    onRun ℓ (dress gh ps s) f = Prod.map id (dress gh ps) (onRun ℓ s f) := by
  unfold onRun
  rcases e : s.runs ℓ with _ | r
  · simp only [dress, e, Option.map_none]; rfl
  simp only [dress, e, Option.map_some, h, show (wear (gh ℓ) r).p = r.p from rfl]
  split
  · rfl
  cases f r
  · rfl
  · refine Prod.ext rfl ?_
    simp only [Option.map_some, Prod.map, dress]
    congr 1
    funext j
    by_cases c : j = ℓ
    · subst c; simp only [update_self, Option.map_some]
    · simp only [update_of_ne c]
section Steps
variable [X : nilas.Ext] (v : Drawn × (ℕ → Option Drawn)) (r : Run)
theorem open_wear (request τ) : «open» request τ (wear v r) = («open» request τ r).map (Prod.map id (wear v)) := by
  obtain ⟨_, _, _, stage, _, _, _, _⟩ := r
  cases stage <;> simp only [«open», wear, Option.map_map, Option.map_some, Prod.map, id]
  congr 1; funext y; rcases y with ⟨_, _⟩ | _ <;> rfl
theorem finish_wear (request rnd) : finish request rnd (wear v r) = (finish request rnd r).map (Prod.map id (wear v)) := by
  obtain ⟨_, _, _, stage, _, _, _, _⟩ := r
  cases stage <;> simp only [finish, wear, Option.map_bind, Option.map_some, Prod.map, id]
  congr 1; funext y; rcases y with ⟨_, _⟩ | _
  · simp only [comp, Option.map_map]; rfl
  · rfl
theorem reveal_wear (n request ctx M) :
    reveal n request ctx M (wear v r) = (reveal n request ctx M r).map (Prod.map id (wear v)) := by
  obtain ⟨_, _, _, stage, held, _, _, _⟩ := r
  unfold reveal wear
  dsimp only
  cases stage <;> rcases held n with _ | _ | _ <;> try rfl
  simp only [Option.map_map]; congr 1; funext y; rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> rfl
theorem answer_wear (n request) : answer n request (wear v r) = (answer n request r).map (Prod.map id (wear v)) := by
  obtain ⟨_, _, _, stage, held, _, _, _⟩ := r
  unfold answer wear
  dsimp only
  cases stage <;> rcases held n with _ | _ | _ <;> try rfl
  simp only [Option.map_map]; rfl
end Steps
variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat)
theorem onCode_dress {x : Code.Move Y} (hx : Quiet x) {gh ps} {s : Code.State} (h : Alike ps s.parties) :
    onCode C g a x (dress gh ps s) = (onCode C g a x s).map (Prod.map id (dress gh ps)) := by
  cases x with
  | point z => exact (PMF.pure_map (Prod.map id (dress gh ps)) (g z, s)).symm
  | offer => exact hx.elim
  | commit => exact hx.elim
  | corrupt => exact hx.elim
  | «open» ℓ request τ =>
    refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm
    split
    · exact onRun_dress fun r => @open_wear (C.X (C.O g a)) _ r _ _
    · rfl
  | answer ℓ n request => exact Eq.trans (congrArg PMF.pure (onRun_dress fun r => @answer_wear (C.X (C.O g a)) _ r _ _)) (PMF.pure_map _ _).symm
  | reveal ℓ n request ctx M =>
    refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm
    rw [onRun_dress fun r => @reveal_wear (C.X (C.O g a)) _ r _ _ _ _]
    rcases onRun ℓ s (@reveal (C.X (C.O g a)) n request ctx M) with ⟨_ | _ | _, s'⟩ <;> simp only [dress] <;>
      cases s.runs ℓ <;> rfl
  | finish ℓ request =>
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine congrArg (PMF.bind _) (funext fun rnd => Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm)
    rw [onRun_dress fun r => @finish_wear (C.X (C.O g a)) _ r _ _]
    rcases onRun ℓ s (@finish (C.X (C.O g a)) request rnd) with ⟨_ | _ | _, s'⟩ <;> simp only [dress] <;>
      cases s.runs ℓ <;> rfl
  | other p ctx M =>
    have e := h p
    simp only [onCode, Code.host, show (dress gh ps s).parties = ps from rfl, show (dress gh ps s).corrupt = s.corrupt from rfl]
    rcases e1 : ps[p]? with _ | ⟨_, _, _ | i⟩ <;> rcases e2 : s.parties[p]? with _ | ⟨_, _, _ | j⟩ <;> rw [e1, e2] at e <;>
      cases e <;> try exact (PMF.pure_map (Prod.map id (dress gh ps)) (none, s)).symm
    dsimp only
    split
    · refine Eq.trans ?_ (PMF.map_bind ..).symm
      refine congrArg (PMF.bind _) (funext fun rnd => Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm)
      split <;> rfl
    · exact (PMF.pure_map (Prod.map id (dress gh ps)) (none, s)).symm
def ghostOf (s : Code.State) : Ghost := fun ℓ => (s.runs ℓ).elim (0, fun _ => none) fun r => (r.share, r.nonces)
theorem dress_self (s : Code.State) : dress (ghostOf s) s.parties s = s := by
  unfold dress; congr 1; funext ℓ
  rcases e : s.runs ℓ with _ | r <;> simp only [ghostOf, e, Option.map_none, Option.map_some, Option.elim]; rfl
/-- A quiet move keeps the parties and the records of draws. -/
theorem quiet_keeps {x : Code.Move Y} (hx : Quiet x) {s : Code.State} {y} (hy : y ∈ (onCode C g a x s).support) :
    y.2.parties = s.parties ∧ ∀ ℓ, ∀ r ∈ y.2.runs ℓ, (r.share, r.nonces) = ghostOf s ℓ := by
  have e := onCode_dress C g a hx (gh := ghostOf s) (ps := s.parties) (s := s) fun _ => rfl
  rw [dress_self] at e
  rw [e, PMF.mem_support_map_iff] at hy
  obtain ⟨y', -, rfl⟩ := hy
  refine ⟨rfl, fun ℓ r hr => ?_⟩
  obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hr)
  rfl

/-- Both states hold one state of the model, once their records of draws and their lasting secrets are replaced. -/
def Twin (ps : List Party) (s s' : Code.State) : Prop :=
  ∃ gh t m, Code.Rel (Y := Y) (C.O g a) ps (dress gh ps s) t m ∧ Code.Rel (Y := Y) (C.O g a) ps (dress gh ps s') t m
theorem twin_quiet (H : Claim) (ok : Y.Ok) {ps} (good : Good C g a ps) {x : Code.Move Y} (hx : Quiet x) {s s' : Code.State}
    (h : Twin C g a ps s s') (l : Alike ps s.parties) (l' : Alike ps s'.parties) :
    Coupled (fun u v => u.1 = v.1 ∧ Twin C g a ps u.2 v.2) 1 0 (onCode C g a x s) (onCode C g a x s') := by
  obtain ⟨gh, t, m, r, r'⟩ := h
  have c := (follows H Y C g a ps x ok good _ t m r).trans (coupled_symm (follows H Y C g a ps x ok good _ t m r'))
  rw [onCode_dress C g a hx l, onCode_dress C g a hx l', one_mul, mul_zero, add_zero] at c
  exact c.of_map.mono (fun u v ⟨b, e, e'⟩ => ⟨e.1.trans e'.1.symm, gh, b.2.1, b.2.2, e.2, e'.2⟩) le_rfl le_rfl

/-! ## Each step keeps the hedge -/
def hedgeAt : Stage → Option Dig
  | .offer x => some (fixed 64 x.secret.hedge.val) | .opened x => some (fixed 64 x.share.secret.hedge.val)
  | .signer x => some (fixed 64 x.share.secret.hedge.val) | .gone => none
def HedgeKept (r r' : Run) : Prop := ∀ n ∈ hedgeAt r'.stage, n ∈ hedgeAt r.stage
variable {C g a} {ps : List Party} {v r t} {z : Nilas.Run Bytes Y.P.b} (H : Claim) (h : RunRel (C.O g a) ps (wear v r) t z)
include H h
theorem open_keeps {request τ} (sh : Short request) : ∀ y ∈ @«open» (C.X (C.O g a)) request τ r, HedgeKept r y.2 := by
  obtain ⟨-, -, hg, -, -, hs, -⟩ := h
  change StageRel _ _ _ _ r.stage at hs
  intro y hy
  unfold «open» at hy
  split at hy
  swap; · cases hy; exact fun _ => id
  next w e =>
  rw [e] at hs
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.1 (C.X (C.O g a)) r.grp w z
    request τ (C.runs g a).1 hg hs.2 (by unfold Short at sh; omega))
  rw [value_ok er] at hy
  rcases res with ⟨w', reply⟩ | k <;> cases hy
  swap; · exact nofun
  have : w'.share.secret.hedge = w.secret.hedge := by
    revert post
    split; · exact nofun
    split; · exact nofun
    split; · exact nofun
    split
    · next e1 => cases e1; exact fun p => p.2.1
    · next e1 => cases e1
    · exact False.elim
  simp only [HedgeKept, e, hedgeAt, this]; exact fun _ => id
theorem finish_keeps {request rnd} : ∀ y ∈ @finish (C.X (C.O g a)) request rnd r, HedgeKept r y.2 := by
  obtain ⟨-, -, hg, -, -, hs, -⟩ := h
  change StageRel _ _ _ _ r.stage at hs
  intro y hy
  unfold finish at hy
  split at hy
  swap; · cases hy; exact fun _ => id
  next w e =>
  rw [e] at hs
  obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.1 (C.X (C.O g a)) r.grp w z
    request (C.runs g a).1 hg hs.2)
  rw [value_ok er] at hy
  rcases res with ⟨w', st⟩ | k
  swap; · cases hy; exact nofun
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hy)
  have : w'.share.secret.hedge = w.share.secret.hedge := by
    revert post
    split; · exact nofun
    split
    · next e1 => cases e1; exact fun p => p.2.1
    · next e1 => cases e1
    · exact False.elim
  simp only [HedgeKept, e, hedgeAt, this]; exact fun _ => id
theorem reveal_keeps {n request ctx M} : ∀ y ∈ @reveal (C.X (C.O g a)) n request ctx M r, HedgeKept r y.2 := by
  obtain ⟨-, -, hg, -, -, hs, hh⟩ := h
  have hn := hh n
  change StageRel _ _ _ _ r.stage at hs
  change HeldRel _ _ _ (r.held n) _ at hn
  intro y hy
  unfold reveal at hy
  split at hy
  swap; · cases hy; exact fun _ => id
  next w b e e' =>
  rw [e] at hs; rw [e'] at hn
  obtain ⟨-, o, ho, u, hu, hb⟩ := hn
  obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
  cases ho.symm.trans ho'
  obtain ⟨⟨res, w'⟩, er, hd, -⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.1
    (C.X (C.O g a)) r.grp w z b n u o request ctx M (C.runs g a).1 hg hs.2.1 ho hu (hsh.2.2.2.2.2.1 ▸ hb))
  rw [value_ok er] at hy
  dsimp only at hd
  rcases res with ⟨_, _⟩ | _ <;> cases hy <;> simp only [HedgeKept, e, hedgeAt, hd] <;> exact fun _ => id
theorem answer_keeps {n request} : ∀ y ∈ @answer (C.X (C.O g a)) n request r, HedgeKept r y.2 := by
  obtain ⟨-, -, hg, -, -, hs, hh⟩ := h
  have hn := hh n
  change StageRel _ _ _ _ r.stage at hs
  change HeldRel _ _ _ (r.held n) _ at hn
  intro y hy
  unfold answer at hy
  split at hy
  swap; · cases hy; exact fun _ => id
  next w b e e' =>
  rw [e] at hs; rw [e'] at hn
  obtain ⟨-, o, ho, u, hu, hb⟩ := hn
  obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
  cases ho.symm.trans ho'
  obtain ⟨⟨res, w'⟩, er, hd, -⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.2.1
    (C.X (C.O g a)) r.grp w z b n u o request (C.runs g a).1 hg hs.2.1 ho hu (hsh.2.2.2.2.2.1 ▸ hb))
  rw [value_ok er] at hy
  dsimp only at hd
  cases hy; simp only [HedgeKept, e, hedgeAt, hd]; exact fun _ => id
omit h
/-- The hedge that a run holds is that of its share's draw. -/
def Hedged (s : Code.State) : Prop := ∀ ℓ, ∀ r ∈ s.runs ℓ, ∀ n ∈ hedgeAt r.stage, n = hedgeOf r.share.2
omit H in
theorem onRun_runs {s : Code.State} {ℓ f} (k : ∀ r ∈ s.runs ℓ, ∀ y ∈ f r, HedgeKept r y.2) (j : ℕ) :
    ∀ r' ∈ (onRun ℓ s f).2.runs j, ∃ r ∈ s.runs j, HedgeKept r r' := by
  intro r' hr'
  unfold onRun at hr'
  split at hr'
  · next r e =>
    split at hr'
    · exact ⟨r', hr', fun _ => id⟩
    split at hr'
    · next y ey =>
      by_cases c : j = ℓ
      · subst c; cases (update_self j (some y.2) s.runs).symm.trans hr'; exact ⟨r, e, k r e y ey⟩
      · exact ⟨r', (update_of_ne c ..).symm.trans hr', fun _ => id⟩
    · exact ⟨r', hr', fun _ => id⟩
  · exact ⟨r', hr', fun _ => id⟩
theorem quiet_hedged {x : Code.Move Y} (hx : Quiet x) {gh} {s : Code.State} {t m}
    (r : Code.Rel (Y := Y) (C.O g a) ps (dress gh ps s) t m) (hs : Hedged s) {y} (hy : y ∈ (onCode C g a x s).support) :
    Hedged y.2 := by
  have rel : ∀ ℓ, ∀ x ∈ s.runs ℓ, ∃ t z, RunRel (Y := Y) (C.O g a) ps (wear (gh ℓ) x) t z := fun ℓ x e => by
    have := r.runs ℓ
    simp only [dress, Option.mem_def.1 e, Option.map_some] at this
    rcases e1 : t.runs ℓ with _ | u <;> rcases e2 : m.runs ℓ with _ | z <;> rw [e1, e2] at this <;> try exact this.elim
    exact ⟨u, z, this⟩
  have runs : ∀ j, ∀ r' ∈ y.2.runs j, ∃ r ∈ s.runs j, HedgeKept r r' := by
    have same : y.2.runs = s.runs → ∀ j, ∀ r' ∈ y.2.runs j, ∃ r ∈ s.runs j, HedgeKept r r' :=
      fun e j r' h => ⟨r', e ▸ h, fun _ => id⟩
    cases x with
    | point z => cases (PMF.mem_support_pure_iff ..).1 hy; exact same rfl
    | offer => exact hx.elim
    | commit => exact hx.elim
    | corrupt => exact hx.elim
    | «open» ℓ request τ =>
      cases (PMF.mem_support_pure_iff ..).1 hy
      split
      · exact onRun_runs fun x e => (rel ℓ x e).elim fun _ ⟨_, h⟩ => open_keeps H h ‹_›
      · exact fun j r' h => ⟨r', h, fun _ => id⟩
    | answer ℓ n request =>
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact onRun_runs fun x e => (rel ℓ x e).elim fun _ ⟨_, h⟩ => answer_keeps H h
    | reveal ℓ n request ctx M =>
      cases (PMF.mem_support_pure_iff ..).1 hy
      have := onRun_runs (s := s) (ℓ := ℓ) fun x e => (rel ℓ x e).elim fun _ ⟨_, h⟩ =>
        reveal_keeps (n := n) (request := request) (ctx := ctx) (M := M) H h
      split
      · next e _ => rw [e] at this; exact this
      · exact this
    | finish ℓ request =>
      obtain ⟨rnd, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      have := onRun_runs (s := s) (ℓ := ℓ) fun x e => (rel ℓ x e).elim fun _ ⟨_, h⟩ =>
        finish_keeps (request := request) (rnd := rnd) H h
      split
      · next e _ => rw [e] at this; exact this
      · exact this
    | other p ctx M =>
      refine same ?_
      simp only [onCode, Code.host] at hy
      split at hy
      · split at hy
        · obtain ⟨rnd, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          cases (PMF.mem_support_pure_iff ..).1 hy
          split <;> rfl
        · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
      · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  intro ℓ r' hr' n hn
  obtain ⟨r₀, e, k⟩ := runs ℓ r' hr'
  have := (quiet_keeps C g a hx hy).2 ℓ r' hr'
  rw [ghostOf, Option.mem_def.1 e] at this
  rw [hs ℓ r₀ e n (k n hn), show r'.share = r₀.share from congrArg Prod.fst this]
end Refine.Nilas.Seeded
