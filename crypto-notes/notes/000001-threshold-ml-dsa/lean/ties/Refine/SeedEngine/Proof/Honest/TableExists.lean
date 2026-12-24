import Refine.SeedEngine.Proof.Honest.TableValues
/-! # A true table exists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Exists
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {drawnAs values publics handed V U : ℕ → Vec}

/-- V and U solve the equations. -/
structure Solves (P : Plan) (drawnAs values publics handed V U : ℕ → Vec) : Prop where
  drawn : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → V w = drawnAs w
  given : ∀ w < P.nodes.val.length, (node P w).op = .Given ∨ (∃ S, (node P w).op = .OfSet S) → V w = values w
  sums : ∀ w < P.nodes.val.length, Local (node P w).op → (∀ S, (node P w).op ≠ .OfSet S) → V w = linear (node P w) V U
  kept : ∀ w p, KeptAt P w p → V w = formValue P handed V p
  free : ∀ w < P.nodes.val.length, (node P w).op = .Shown → (¬ ∃ p, KeptAt P w p) → V w = values w
  shown : ∀ u p, ShownAt P u p → U u = reply P values handed V p
  other : ∀ u, (¬ ∃ p, ShownAt P u p) → U u = publics u

theorem out_wire (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) {o : Wire} (e : (step P p).out = some o) :
    IsWire P o.val (step P p).ring (step P p).count.val ∧ (node P o.val).op = .Shown := by
  have S := h.stepsF p hp
  have := (Safe.out_facts (h.steps p hp) e).2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := S
  exact ⟨ho o e, this⟩

theorem solves (h : OnFields P) (pl : Placed P) (drawnAs values publics handed : ℕ → Vec) : ∃ V U, Solves P drawnAs values publics handed V U := by
  obtain ⟨x, e⟩ := fixed before_wf _ (rule_congr h drawnAs values publics handed)
  refine ⟨x ∘ .inl, x ∘ .inr, fun w hw r a c => ?_, fun w hw c => ?_, fun w hw l c => ?_, fun w p c => ?_, fun w hw c n => ?_,
    fun u p c => ?_, fun u c => ?_⟩ <;> refine (e _).trans ?_
  · simp only [rule, if_pos hw, c]
  · rcases c with c | ⟨S, c⟩ <;> simp only [rule, if_pos hw, c]
  · simp only [rule, if_pos hw]
    split
    · rename_i d; rw [d] at l; exact l.elim
    · rename_i d; rw [d] at l; exact l.elim
    · rename_i d; exact absurd d (c _)
    · rename_i d; rw [d] at l; exact l.elim
    · rfl
  · obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 c.2.2
    have ex : ∃ p, KeptAt P o.val p := ⟨p, c⟩
    simp only [rule, if_pos (out_wire h c.1 eo).1.1, (out_wire h c.1 eo).2, dif_pos ex]
    rw [out_once pl ex.choose_spec.1 c.1 ex.choose_spec.2.2 c.2.2]
  · simp only [rule, if_pos hw, c, dif_neg n]
  · have ex : ∃ p, ShownAt P u p := ⟨p, c⟩
    simp only [rule, dif_pos ex]
    rw [public_once pl ex.choose_spec.1 c.1 ex.choose_spec.2.2 c.2.2]
  · simp only [rule, dif_neg c]

theorem formValue_fills (h : OnFields P) (F : Filled P values publics handed) {p : ℕ} (hp : p < P.steps.val.length)
    (ih : ∀ a < P.nodes.val.length, (node P a).ready.val < (step P p).round.val → (V a).Fills (deg P) 1 (node P a).ring (node P a).count.val) :
    (formValue P handed V p).Fills (deg P) 1 (step P p).ring (step P p).count.val := by
  unfold formValue
  cases c : (step P p).form with
  | none => exact F.2.2 p hp
  | some f =>
    obtain ⟨hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := h.stepsF p hp
    refine (evaluate_shares h.degree hr (s := 0) (S := 0) (f := 0) (d := 0) (x := fun _ => V) f (hf f c).1.1 le_rfl (fun _ => le_rfl) fun w hw => ?_).1
    obtain ⟨w1, w2, w3⟩ := (hf f c).1.2.2 w hw
    exact .const h.degree (w2 ▸ w3 ▸ ih w w1 ((hf f c).2.2 w hw)) ..

theorem Solves.filled (h : OnFields P) (F : Filled P values publics handed) (S : Solves P drawnAs values publics handed V U)
    (D : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → (drawnAs w).Fills (deg P) 1 (node P w).ring (node P w).count.val) :
    Filled P V U handed := by
  suffices ∀ i : ℕ ⊕ ℕ, i.elim (fun w => w < P.nodes.val.length → (V w).Fills (deg P) 1 (node P w).ring (node P w).count.val)
      fun u => u < P.publics.val.length → (U u).Fills (deg P) 1 (Batch.shown P u).ring (Batch.shown P u).count.val from
    ⟨fun w => this (.inl w), fun u => this (.inr u), F.2.2⟩
  intro i
  induction i using (before_wf (P := P)).induction with
  | _ i ih =>
  cases i with
  | inl w =>
    intro hw
    by_cases l : Local (node P w).op
    · by_cases c : ∃ U, (node P w).op = .OfSet U
      · rw [S.given w hw (.inr c)]; exact F.1 w hw
      · have c : ∀ U, (node P w).op ≠ .OfSet U := fun U e => c ⟨U, e⟩
        obtain ⟨m1, m2, m3⟩ := local_more (h.nodesF w hw) l
        obtain ⟨b1, b2⟩ := local_before h hw l
        rw [S.sums w hw l c, m1]
        refine ((localShares_holds P (fun _ => ⟨V, V, U, handed, []⟩) V U h 0 (by positivity) w hw).2 l c (fun a ha => ?_) fun p hp => ⟨?_, fun _ _ => rfl⟩).1
        · exact .const h.degree ((m2 a ha).2.1 ▸ ih _ (b1 a ha) ((m2 a ha).1.trans hw)) ..
        · obtain ⟨p1, p2, p3, -⟩ := (m3 p hp).1
          exact p2 ▸ p3 ▸ ih _ (b2 p hp) p1
    · cases e : (node P w).op with
      | Drawn r a => rw [S.drawn w hw r a e]; exact D w hw r a e
      | Given => rw [S.given w hw (.inl e)]; exact F.1 w hw
      | Shown =>
        by_cases c : ∃ p, KeptAt P w p
        · obtain ⟨p, c⟩ := c
          have := formValue_fills h F c.1 fun a ha hr => ih _ (wire_before hr (kept_rank h c)) ha
          obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 c.2.2
          obtain ⟨-, w2, w3⟩ := (out_wire h c.1 eo).1
          rwa [S.kept _ p c, w2, w3]
        · rw [S.free w hw e c]; exact F.1 w hw
      | Second => simpa only [e] using (h.nodesF w hw).2.2.2.2
      | _ => exact absurd (by rw [e]; trivial) l
  | inr u =>
    intro hu
    by_cases c : ∃ p, ShownAt P u p
    swap; · rw [S.other u c]; exact F.2.1 u hu
    obtain ⟨p, c⟩ := c
    have before := fun a ha hr => ih (.inl a) (wire_before hr (shown_rank h c)) ha
    have fv := formValue_fills h F c.1 before
    obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 c.2.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -, hs, -, -, -, hk⟩ := h.stepsF p c.1
    have mask : ∀ a ∈ (step P p).mask, (V a.val).Fills (deg P) 1 (step P p).ring (step P p).count.val := fun a ea => by
      obtain ⟨w1, w2, w3⟩ := (hm a ea).1
      exact w2 ▸ w3 ▸ before _ w1 ((reads_before h c.1).2 a ea)
    rw [S.shown _ p c, (hs o eo).1.2.1, (hs o eo).1.2.2.1]
    unfold reply
    split
    · rename_i j ek
      simp only [ek] at hk
      obtain ⟨a, b, -, ea, eb, -⟩ := hk.2.2.2
      obtain ⟨w1, w2, w3⟩ := (out_wire h c.1 eb).1
      rw [ea, eb]
      exact Vec.Fills.sub h.degree (.inl rfl) (w2 ▸ w3 ▸ F.1 _ w1) (mask a ea)
    · unfold masked
      simp only [show ∀ y, pointsAt y (step P p) = _ from fun y => funext (h.pointsAt c.1 y)]
      cases ea : (step P p).mask with
      | none => exact fv
      | some a => exact fv.sub h.degree (.inl rfl) (mask a ea)

theorem drawn_free {aes k rid w r a} (e : (node P w).op = .Drawn r a) (x y : Mem) :
    (drawn aes P k (region P r.val).stream rid x).points w = (drawn aes P k (region P r.val).stream rid y).points w := by
  simp only [drawn, drawnOn, e, if_true]
theorem formed_congr {w j : ℕ} {x y : ℕ → Vec} (h : ∀ a ∈ operands (node P w).op, x a = y a) :
    (formed P ⟨x, V, U, handed, []⟩ w j).points w = (formed P ⟨y, V, U, handed, []⟩ w j).points w := by
  unfold formed
  dsimp only
  split <;> simp only [Function.update_self]
  exact linear_congr h fun _ _ => rfl
def MaskedBy (P : Plan) (w : ℕ) (a : Wire) : Prop := ∃ p < P.steps.val.length, (step P p).mask = some a ∧ (step P p).out.map (·.val) = some w
/-- The equations of the points of holder j, where d gives those that are drawn. -/
def pointRule (P : Plan) (d given V U handed : ℕ → Vec) (j w : ℕ) (y : ℕ → Vec) : Vec :=
  if w < P.nodes.val.length then match (node P w).op with
    | .Drawn .. => d w
    | .Given => given w
    | .Shown => if h : ∃ a, MaskedBy P w a then (d h.choose.val).add ((V w).sub (V h.choose.val)) else .none
    | _ => (formed P ⟨y, V, U, handed, []⟩ w j).points w
  else .none
theorem point_fixed (h : OnFields P) (d given : ℕ → Vec) (j : ℕ) : ∃ y, ∀ w, y w = pointRule P d given V U handed j w y :=
  fixed Nat.lt_wfRel.wf _ fun w x y e => by
    unfold pointRule
    split
    swap; · rfl
    rename_i hw
    split
    · rfl
    · rfl
    · rfl
    · rename_i c1 c2 c3
      exact formed_congr fun a ha => e a ((local_facts (h.nodesF w hw) (local_of h hw c1 c2 c3)).2 a ha).1

theorem _root_.Refine.SeedEngine.Batch.Proof.tableExists_holds : TableExists := by
  intro aes P setup seed k rid points values publics handed h pl A F
  let none : Mem := ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
  let drawnAs (w : ℕ) : Vec := match (node P w).op with
    | .Drawn r a => pieceSum aes P.terms setup seed rid (region P r.val) (node P w) a.val
    | _ => .none
  let d (j w : ℕ) : Vec := match (node P w).op with
    | .Drawn r _ => (drawn aes P (k j) (region P r.val).stream rid none).points w
    | _ => .none
  obtain ⟨V, U, S⟩ := solves h pl drawnAs values publics handed
  have fill := S.filled h F fun w hw r a e => by
    simp only [drawnAs, e]
    exact ((drawShares_holds aes P setup seed k _ rid (fun _ => none) h A w hw r a e rfl).1 0 (by positivity)).1
  choose Y hY using fun j => point_fixed (V := V) (U := U) (handed := handed) h (d j) (points j) j
  have Yd : ∀ j, ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → Y j w = d j w := fun j w hw r a e => by
    rw [hY, pointRule, if_pos hw]; simp only [e]
  have out : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out, ∀ j,
      Y j o.val = (Y j a.val).add ((V o.val).sub (V a.val)) := fun p hp a ea o eo j => by
    have ex : ∃ a, MaskedBy P o.val a := ⟨a, p, hp, ea, by rw [show (step P p).out = some o from eo]; rfl⟩
    obtain ⟨p', hp', e1, e2⟩ := ex.choose_spec
    obtain rfl := out_once pl hp' hp e2 (by rw [show (step P p).out = some o from eo]; rfl)
    have e3 : ex.choose = a := Option.some.inj (e1.symm.trans ea)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := h.stepsF p' hp
    obtain ⟨w, r, i, ed⟩ := hm a ea
    rw [hY j o.val, pointRule, if_pos (out_wire h hp eo).1.1, Yd j _ w.1 r i ed]
    simp only [(out_wire h hp eo).2, dif_pos ex, e3]
  have val : ∀ p < P.steps.val.length, ∀ o ∈ (step P p).out,
      V o.val = if (step P p).kind = .Kept then formValue P handed V p else values o.val := fun p hp o eo => by
    have eo' : (step P p).out.map (·.val) = some o.val := by rw [show (step P p).out = some o from eo]; rfl
    split
    · rename_i c; exact S.kept _ p ⟨hp, c, eo'⟩
    · rename_i c
      exact S.free _ (out_wire h hp eo).1.1 (out_wire h hp eo).2 fun ⟨p', k'⟩ => c (out_once pl k'.1 hp k'.2.2 eo' ▸ k'.2.1)
  refine ⟨⟨Y, V, U, handed⟩, ⟨fun w hw r a e => ⟨?_, fun j _ => ?_⟩, fun w hw l => ⟨fun j _ => ⟨?_, S.sums w hw l⟩, fun _ _ => ?_, fun p hp => ?_⟩,
    fun s hs a ea o eo => ?_⟩, fill, rfl, fun w hw => ⟨fun e => ⟨S.given w hw (.inl e), fun j => ?_⟩, fun U e => S.given w hw (.inr ⟨U, e⟩)⟩,
    fun p hp => ⟨val p hp, fun sh j _ => ?_⟩, fun u c => S.other u fun ⟨p, k'⟩ => c p k'.1 k'.2.1 k'.2.2⟩
  · refine (S.drawn w hw r a e).trans ?_; simp only [drawnAs, e]
  · refine (Yd j w hw r a e).trans ?_; simp only [d, e]; exact drawn_free e _ _
  · refine (hY j w).trans ?_
    rw [pointRule, if_pos hw]
    split
    · rename_i e; rw [e] at l; exact l.elim
    · rename_i e; rw [e] at l; exact l.elim
    · rename_i e; rw [e] at l; exact l.elim
    · rfl
  · exact (local_facts (h.nodesF w hw) l).1 ▸ fill.1 w hw
  · obtain ⟨p1, p2, p3, -⟩ := ((local_more (h.nodesF w hw) l).2.2 p hp).1
    exact p2 ▸ p3 ▸ fill.2.1 p p1
  · obtain ⟨p, hp, rfl⟩ := Safe.exists_step hs
    obtain ⟨w1, w2, w3⟩ := (out_wire h hp eo).1
    exact ⟨w2 ▸ w3 ▸ fill.1 _ w1, fun j _ => out p hp a ea o eo j⟩
  · refine (hY j w).trans ?_
    rw [pointRule, if_pos hw]; simp only [e]
  · have same : reply P values handed V p = Table.shown ⟨Y, V, U, handed⟩ P p := by
      unfold reply Table.shown
      dsimp only
      cases ek : (step P p).kind with
      | Input i =>
        cases eo : (step P p).out with
        | none => rfl
        | some o => simp only [Option.elim, val p hp o eo, ek, reduceCtorEq, if_false]
      | _ => rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, hk⟩ := h.stepsF p hp
    refine ⟨fun a ea o eo => (out p hp a ea o eo j).trans (congrArg _ ?_), fun u eu => (S.shown _ p ⟨hp, sh, ?_⟩).trans same, fun u eu => ?_⟩
    · have ea' : (step P p).mask = some a := ea
      have eo' : (step P p).out = some o := eo
      have := val p hp o eo
      unfold Table.shown masked
      simp only [show ∀ y, pointsAt y (step P p) = _ from fun y => funext (h.pointsAt hp y)]
      rcases sh with (c | c | ⟨t, c⟩) | ⟨t, c⟩ <;> simp only [c] at hk this ⊢
      · rw [ea', this]; rfl
      · rw [hk.1.2.1] at eo'; cases eo'
      · rw [hk.2.2.2.2.1] at eo'; cases eo'
      · rw [ea', eo']; rfl
    · rw [show (step P p).public = some u from eu]; rfl
    · obtain ⟨c, e⟩ := hv u eu
      rcases sh with (c | c | ⟨t, c⟩) | ⟨t, c⟩ <;> rw [e] at c <;> cases c

end Refine.SeedEngine.Batch.Proof.Exists
