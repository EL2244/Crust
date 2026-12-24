import Glaze.Game.Quantum.Proof.Pool.PartedDefs
/-! # Points under seeds: level 5 is the early box, and what the desk spends -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

/-- The calls of oracles in the box. -/
def asks : Named Γ m → Bool | .ask .. => true | _ => false
abbrev marked : Named Γ m ⊕ Floor Γ Z → Bool := Sum.elim asks fun _ => true
theorem below_one (g : Floor Γ Z) : ∃ y, ∃ f : Both V Γ m y → Ground V g, marked y ∧ below g = .ask y fun r => .ret (f r) := by
  rcases past_or g with h | ⟨x, n, rfl⟩
  exacts [⟨.inr g, id, rfl, below_past h⟩, ⟨.inl (.ask n x), x.val n, rfl, below_point x n⟩]
theorem lift_route (g : Prog (Floor Γ Z) (Ground V) α) : (Extract.lift g : Work V Γ α).via (route (m := m)) = Extract.lift (g.via below) := by
  simp only [Extract.lift, via_via, via_call]; rfl
theorem slot_route {f : Work V Γ α} (h : Slot (fun _ => true) 1 f) : Slot marked 1 (f.via (route (m := m))) := by
  rcases h with ⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩
  · exact .inl ⟨c, e, rfl⟩
  refine .inr ⟨_, ?_, lift_route g⟩
  cases g with
  | ret => trivial
  | draw => exact hg.elim
  | ask y k =>
    obtain ⟨y', f, hy, e⟩ := below_one (V := V) (m := m) y
    rw [Prog.via, e]
    refine ⟨hy, one_pos, fun r => ?_⟩
    have := hg.2.2 (f r)
    show Law.Plain _ ((k (f r)).via below) _
    cases e' : k (f r) with
    | ret => trivial
    | draw => rw [e'] at this; exact this.elim
    | ask => rw [e'] at this; exact absurd this.2.1 (by simp)
theorem slot_ground (g : Floor Γ Z) : Slot (fun _ => true) 1 (ground (V := V) g) := .inr ⟨call g, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_session (z : Ora Γ) : Slot (fun _ => true) 1 (Bureau.session (V := V) z) := by cases z <;> exact slot_ground _
section
open Hybrid (Paid)
open Hybrid.Count
variable {c : Call (Cell₂ Γ) (Label Γ × Dig) (Named Γ m ⊕ Floor Γ Z) → Bool} (hc : ∀ y, (c y).toNat ≤ weighs 0 0 1 y)
  (free' : ∀ h, c (.other (.inl (.show h))) = false)
include hc in
theorem paid_route {p : Work V Γ α} {n} (h : Paid (weighs 0 0 1) p n) : Paid (fun y => (c y).toNat) (p.via route) n := by
  refine via (fun x => ?_) h
  cases x with
  | hash => exact ⟨hc _, fun _ => trivial⟩
  | extract => exact ⟨hc _, fun _ => trivial⟩
  | other g => obtain ⟨y, f, -, e⟩ := below_one (V := V) (m := m) g; rw [route, e]; exact ⟨hc _, fun _ => trivial⟩
include hc free' in
theorem priced : (named (V := V) C m).Priced marked c 0 0 1 where
  slots := ⟨fun _ _ => slot_route (slot_read ..), fun _ => slot_route (slot_ground _), fun _ => slot_route (slot_session _), fun _ => slot_route (slot_ground _)⟩
  serve _ _ := calls (fun _ => rfl) (map (paid_route hc (Tally.paid_bureau ..)))
  read _ _ := calls (fun _ => rfl) (paid_route hc (Tally.paid_read ..))
  hash _ := calls (fun _ => rfl) (paid_route hc (Hybrid.Count.one _ le_rfl))
  session _ := calls (fun _ => rfl) (paid_route hc (Tally.paid_session _))
  hold k id S cms s := by
    refine calls (fun _ => rfl) (map (paid_route hc ?_))
    unfold Bureau.hold; split
    · refine Tally.folded (a := 0) (fun s l => map (Tally.paid_lifted ?_)) _
      unfold Lists.find; split; exacts [trivial, map (Hybrid.Count.one _ le_rfl)]
    · trivial
  opening k w id i s := by
    refine calls (fun _ => rfl) (free (paid_route hc (map (Tally.paid_cell ..))) fun _ => map (Tally.folded (a := 0) (fun s l => elim (ret _) fun ⟨_, _⟩ => ?_) _))
    dsimp only; unfold drawn; split
    · refine Hybrid.Count.map ?_
      unfold pick; split
      exacts [⟨by simp only [free']; rfl, fun _ => trivial⟩, draw _]
    · trivial
end

section
variable {X : Type} {Y : X → Type} {T : Tab Y} {x x' : X} {v : Y x}
/-- A new entry of a table. -/
def put (T : Tab Y) (x : X) (v : Y x) : Tab Y := update T x (some v)
theorem put_self : put T x v x = some v := update_self ..
theorem put_ne (h : x' ≠ x) : put T x v x' = T x' := update_of_ne h ..
theorem ro_put (ν : (x : X) → PMF (Y x)) (h : T x = none) : ro ν x T = (ν x).map fun v => (v, put T x v) := ro_none ν h
end
/-- The tables below agree, the first copy under seeds is the base of the box, and the names from k on are unread. -/
def Early (k : ℕ) (t : Tab (Ground (Γ := Γ) V)) (u : Tab (Ground (Γ := Γ) V) × Unit × Tab (Cells Γ m)) : Prop :=
  (∀ g, Past g → u.1 g = t g) ∧ (∀ x n, t (one (Leg.point x n)) = (u.2.2 (.base n x)).map (x.val n)) ∧ ∀ j : Fin m, k ≤ j → u.2.2 (.name j) = none
variable {ν : (z : Z) → PMF (V z)}
abbrev sides (ν : (z : Z) → PMF (V z)) (Γ : Setting) (m : ℕ) : Hosts (Ground (Γ := Γ) V) (Both V Γ m) :=
  .plain (ro (laws ν)) (boxed (laws ν) (cells Γ m) early)
theorem not_past (x : Leg Γ) (n : Dig) : ¬ Past (Z := Z) (one (x.point n)) := fun h => by
  rw [Past, x.seed] at h; cases h
theorem law_point (x : Leg Γ) (n : Dig) : laws ν (one (x.point n)) = (x.point n).law := rfl
theorem sim_call {k e} (x) {t u} (j : Early k t u) :
    (sides ν Γ m).Sim (fun _ a b => a.1 = b.1 ∧ Early k a.2 b.2) e (call x : Work V Γ _) t (route x) u := by
  obtain ⟨T₀, s, T⟩ := u
  cases x with
  | hash c => exact .hash c fun _ => .pure (And.intro rfl j)
  | extract c => exact .extract c fun _ => .pure (And.intro rfl j)
  | other g =>
    rcases past_or g with h | ⟨x, n, rfl⟩
    · rw [route, below_past h]
      show (sides ν Γ m).Sim _ e (.ask (.other g) .ret) t (.ask (.other (.inr g)) .ret) (T₀, s, T)
      have same : T₀ g = t g := j.1 g h
      cases a : t g with
      | some v =>
        have r : (sides ν Γ m).host' (.inr g) (T₀, s, T) = .pure (v, T₀, s, T) := by
          show (ro _ g T₀).map _ = _
          rw [ro_some _ (same.trans a)]; exact PMF.pure_map ..
        exact .sure_left (ro_some _ a) (.sure_right r (.pure (And.intro rfl j)))
      | none =>
        have r : (sides ν Γ m).host' (.inr g) (T₀, s, T) = (laws ν g).map fun v => (v, put T₀ g v, s, T) := by
          show (ro _ g T₀).map _ = _
          rw [ro_put _ (same.trans a), PMF.map_comp]; rfl
        refine .both (Hosts.Left.call (H := sides ν Γ m) (ro_put _ a) _) (Hosts.Right.call r _) fun v _ =>
          .pure (And.intro rfl ⟨fun g' h' => ?_, fun x n => ?_, j.2.2⟩)
        · by_cases d : g' = g
          · subst d; exact put_self.trans put_self.symm
          · exact (put_ne d).trans ((j.1 g' h').trans (put_ne d).symm)
        · exact (put_ne fun d => not_past x n (by rw [d]; exact h)).trans (j.2.1 x n)
    · rw [route, below_point]
      show (sides ν Γ m).Sim _ e (.ask (.other (one (x.point n))) .ret) t (.ask (.other (.inl (.ask n x))) fun y => .ret (x.val n y)) (T₀, s, T)
      have same : t (one (x.point n)) = (T (.base n x)).map (x.val n) := j.2.1 x n
      cases a : T (.base n x) with
      | some y =>
        rw [a] at same
        have r : (sides ν Γ m).host' (.inl (.ask n x)) (T₀, s, T) = .pure (y, T₀, s, T) := by
          show ((ro _ (Keyed.Cell.base n x) T).bind _).map _ = _
          rw [ro_some _ a, PMF.pure_bind]; exact PMF.pure_map ..
        exact .sure_left (ro_some _ same) (.sure_right r (.pure (And.intro rfl j)))
      | none =>
        rw [a] at same
        have l : (sides ν Γ m).host (one (x.point n)) t = x.law.map fun y => (x.val n y, put t (one (x.point n)) (x.val n y)) := by
          show ro _ _ t = _
          rw [ro_put _ same, law_point, ← x.law_val, PMF.map_comp]; rfl
        have r : (sides ν Γ m).host' (.inl (.ask n x)) (T₀, s, T) = x.law.map fun y => (y, T₀, s, put T (.base n x) y) := by
          show ((ro _ (Keyed.Cell.base n x) T).bind _).map _ = _
          rw [ro_put _ a, PMF.bind_map, PMF.map_bind]
          exact congrArg _ (funext fun _ => PMF.pure_map ..)
        refine .both (Hosts.Left.call l _) (Hosts.Right.call r _) fun y _ => .pure (And.intro rfl ⟨fun g h => ?_, fun x' n' => ?_, fun i hi => ?_⟩)
        · exact (j.1 g h).trans (put_ne fun d => not_past x n (by rw [← d]; exact h)).symm
        · by_cases d : x' = x ∧ n' = n
          · obtain ⟨rfl, rfl⟩ := d; exact put_self.trans (congrArg (Option.map (x'.val n')) (put_self (T := T) (x := .base n' x') (v := y))).symm
          · refine (put_ne fun c => d (Leg.inj (by simpa using c))).trans ((j.2.1 x' n').trans ?_)
            exact congrArg _ (put_ne (T := T) fun c => d (by cases c; exact ⟨rfl, rfl⟩)).symm
        · exact (put_ne (T := T) (by nofun)).trans (j.2.2 i hi)
theorem sim_route {k e} (p : Work V Γ α) {t u} (j : Early k t u) :
    (sides ν Γ m).Sim (fun _ a b => a.1 = b.1 ∧ Early k a.2 b.2) e p t (p.via route) u := by
  have := Hosts.Sim.via (H := sides ν Γ m) (J := fun _ => Early k) (e := e) (fun x _ _ _ j => sim_call x j) p j
  rwa [via_self] at this
theorem twins_route {k e} {P : Prop} {f : Work V Γ α} (h : Slot (fun _ => true) 1 f) {t u} (a : P) (j : Early k t u) :
    (sides ν Γ m).Twins (fun _ t u => P ∧ Early k t u) e f t (f.via route) u := by
  rcases h with ⟨c, g, rfl⟩ | ⟨g, -, rfl⟩
  exacts [.inl ⟨⟨c, g, rfl, rfl⟩, a, j⟩, .inr ⟨g, _, rfl, lift_route g, (sim_route _ j).mono fun _ _ _ v => ⟨v.1, a, v.2⟩⟩]
theorem sim_pick {k e t u} (j : Early k t u) :
    (sides ν Γ m).Sim (fun _ a b => a.1 = b.1 ∧ Early (k + 1) a.2 b.2) e (sample (Common.unif Dig) : Work V Γ _) t (pick k) u := by
  obtain ⟨T₀, s, T⟩ := u
  unfold pick; split
  · rename_i h
    have r : (sides ν Γ m).host' (.inl (.show ⟨k, h⟩)) (T₀, s, T) = (Common.unif Dig).map fun n => (n, T₀, s, put T (.name ⟨k, h⟩) n) := by
      show ((ro _ (Keyed.Cell.name ⟨k, h⟩) T).bind _).map _ = _
      rw [ro_put _ (j.2.2 ⟨k, h⟩ le_rfl), PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun _ => PMF.pure_map ..)
    refine .both (.draw _ _) (Hosts.Right.call r _) fun n _ =>
      .pure (And.intro rfl ⟨j.1, fun x n' => (j.2.1 x n').trans (congrArg _ (put_ne (T := T) (by nofun)).symm), fun i hi => ?_⟩)
    exact (put_ne (T := T) fun c => by cases c; exact absurd hi (by simp)).trans (j.2.2 i (by omega))
  · exact .draw fun n _ => .pure ⟨rfl, j.1, j.2.1, fun i hi => j.2.2 i (by omega)⟩
theorem sim_opening (k w id i) {e b s t u} (a : s.1 = b) (j : Early s.2 t u) :
    (sides ν Γ m).Sim (fun _ r r' => r.1.1 = r'.1.1 ∧ r'.1.2.1 = r.1.2 ∧ Early r'.1.2.2 r.2 r'.2) e
      ((desk C 5).opening k w id i b) t ((named C m).opening k w id i s) u := by
  subst a
  refine (sim_route _ j).bind fun e r t r' u v => ?_
  obtain ⟨rfl, v⟩ : r = r' ∧ _ := v
  refine .map (Hosts.Sim.mono (.foldl (Rel := fun _ a a' => a'.1.1 = a.1 ∧ Early a'.1.2 a.2 a'.2) _ ?_ ⟨rfl, v⟩) fun _ _ _ v => ⟨rfl, v⟩)
  rintro l - e b t ⟨b', n⟩ u ⟨rfl, v⟩
  dsimp only at v ⊢
  generalize (do let p ← w.sheet k id l; pure (p, ← b'.secrets (kind k) id p.set (p.cms k)) : Option _) = o
  rcases o with _ | ⟨p, x⟩
  · exact .pure ⟨rfl, v⟩
  simp only [Option.elim_some, Bureau.draw, Bureau.fill, drawn, le_refl, true_and, show ¬ 6 ≤ 5 by decide, if_false, bind_pure]
  split
  · rw [bind_pure_comp]
    exact .map ((sim_pick v).mono fun _ _ _ c => ⟨by rw [c.1], c.2⟩)
  · exact .pure ⟨rfl, v⟩
theorem match_early : Match Qr (sides ν Γ m) (desk C 5) (named C m) fun _ _ _ a a' => a'.1.1 = a.1 ∧ Early a'.1.2 a.2 a'.2 where
  down _ _ _ _ _ _ j _ := j
  read z _ _ _ _ _ _ _ j := by obtain ⟨rfl, j⟩ := j; exact twins_route (slot_read ..) rfl j
  hash _ _ _ _ _ _ _ _ j := twins_route (slot_ground _) j.1 j.2
  session _ _ _ _ _ _ _ _ j := twins_route (slot_session _) j.1 j.2
  own _ _ _ _ _ _ _ _ j := twins_route (slot_ground _) j.1 j.2
  serve x _ _ _ _ _ _ _ _ j := by
    obtain ⟨rfl, j⟩ := j
    exact .map_right ((sim_route _ j).mono fun _ _ _ v => ⟨congrArg Prod.fst v.1, congrArg Prod.snd v.1.symm, v.2⟩)
  accept id i p _ _ _ w _ _ s _ _ j := by
    obtain ⟨rfl, j⟩ := j
    refine (Hosts.Sim.map_right (Rel₂ := fun _ a a' => a'.1.1 = a.1 ∧ Early a'.1.2 a.2 a'.2) ((sim_route _ j).mono fun _ _ _ v => ⟨v.1.symm, v.2⟩)).bind
      fun _ _ _ s _ v => ?_
    obtain ⟨rfl, v⟩ := v
    exact (Hosts.Sim.map_right (Rel₂ := fun _ a a' => a'.1.1 = a.1 ∧ Early a'.1.2 a.2 a'.2) ((sim_route _ v).mono fun _ _ _ v => ⟨v.1.symm, v.2⟩)).bind
      fun _ _ _ _ _ v => sim_opening _ _ _ _ v.1 v.2
  opening _ _ _ _ _ _ _ _ _ _ _ _ j := sim_opening _ _ _ _ j.1 j.2
  hold _ _ _ _ _ _ _ _ _ _ j := by
    obtain ⟨rfl, j⟩ := j
    exact .map_right ((sim_route _ j).mono fun _ _ _ v => ⟨v.1.symm, v.2⟩)
theorem early_le {𝒜 : Quantal (scheme₂ Γ) V} {q d h M : ℕ} (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (u : Setup Γ) :
    (desk C 5).odds C Qa Qs Qr (opens C 5 u) clean u 𝒜 (ro (laws ν)) (fun _ => none) ≤
      (named C m).odds C Qa Qs Qr (opens C 5 u, 0) verdict u 𝒜 (boxed (laws ν) (cells Γ m) early) (fun _ => none, (), fun _ => none) := by
  refine ((match_early (ν := ν) (m := m)).le (e := 0) row cnt (fin := clean) (fin' := verdict) (fun _ _ _ _ _ _ _ _ j c => by obtain ⟨rfl, -⟩ := j; exact c)
    (b' := (opens C 5 u, 0)) (t := fun _ => none) (t' := (fun _ => none, (), fun _ => none)) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ u).trans_eq (add_zero _)

end Glaze.Game.Quantum.Pool.Seeds.Apart
