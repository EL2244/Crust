import Ml87.Glaze.Centred.Proof.Plants.WritesReads
-- A copy of `Glaze.Centred.Proof.Plants.WritesAgree` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: the values under agree -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

theorem held_piece {d : Deal Γ.ρ} {V} (h : i ∉ V.1) : (held d i).piece V = d.piece V := if_neg h
theorem held_estimate {d : Deal Γ.ρ} {G} (h : i ∈ G) : (held d i).estimate G = d.estimate G := (update_of_ne (ne_empty_of_mem h) ..).trans (if_pos (.inl h))
theorem commonSum_congr {d d' : Deal Γ.ρ} {G : Finset (Party Γ.ρ)} (p : ∀ V, Disjoint V.1 G → d'.piece V = d.piece V) (e : ∀ H, G ⊆ H → d'.estimate H = d.estimate H) :
    commonSum d' G = commonSum d G := by
  have a (H) (h : G ⊆ H) : ∑ V with Disjoint V.1 H, d'.piece V = ∑ V with Disjoint V.1 H, d.piece V :=
    sum_congr rfl fun V v => p V ((mem_filter.1 v).2.mono_right h)
  simp only [commonSum, a G le_rfl]
  rw [sum_congr rfl fun H v => congrArg₂ _ (e H (mem_filter.1 v).2.1) (a H (mem_filter.1 v).2.1)]
theorem known_piece (sub : C ⊆ U.1) (x : Drawn Γ.ρ) {V : PieceSet Γ.ρ} {l} (hl : l ∈ C) (h : l ∉ V.1) : (known U (early U.1 C x)).piece V = x.2.1.piece V := by
  obtain ⟨c, e, k⟩ := Keys.anyOf_some (P := (· ∈ U.1 \ V.1)) (mem_sdiff.2 ⟨sub hl, h⟩)
  simp only [known, e, early, Option.bind_some, if_pos (mem_sdiff.1 k).1, Option.elim_some, Deal.heldBy, if_neg (mem_sdiff.1 k).2]
theorem known_estimate (sub : C ⊆ U.1) (x : Drawn Γ.ρ) {G} {l} (hl : l ∈ C) (h : l ∈ G) : (known U (early U.1 C x)).estimate G = x.2.1.estimate G := by
  obtain ⟨c, e, k⟩ := Keys.anyOf_some (P := (· ∈ U.1 ∩ G)) (mem_inter.2 ⟨sub hl, h⟩)
  simp only [known, if_neg (ne_empty_of_mem h), e, early, Option.bind_some, if_pos (mem_inter.1 k).1, Option.elim_some, Deal.heldBy, if_pos (Or.inl (mem_inter.1 k).2)]
/-- The point of the value between `i` and `l`. -/
abbrev spot (d : Deal Γ.ρ) (i : Party Γ.ρ) (r : Run π Γ.ρ) (out : Bool) (l : Party Γ.ρ) : Use Γ.ρ :=
  .agree r.salt (if out then i else l) (if out then l else i) (commonSum d {i, l})
variable (C) in
def third (d : Deal Γ.ρ) (i : Party Γ.ρ) (r : Run π Γ.ρ) (out : Bool) (l : Party Γ.ρ) (ag : Agreed Γ) : Code π D R (B32 × Agreed Γ) :=
  if l ∈ C then (·, ag) <$> fetch C i r.cm (spot d i r out l) else cell ag (r.sid, if out then i else l, if out then l else i) (sample (Common.unif B32))
theorem agreeing_two {d} (key : (m.secrets (i, r.cm)).key = held d i) (out l) : agreeing C U 2 X i r out l m = (·, m) <$> fetch C i r.cm (spot d i r out l) := by
  have : commonSum (keyOf 2 X m i r) {i, l} = commonSum d {i, l} := by
    rw [keyOf, if_pos le_rfl, key]
    exact commonSum_congr (fun V v => held_piece fun w => disjoint_left.1 v w (mem_insert_self ..)) fun H v => held_estimate (v (mem_insert_self ..))
  rw [agreeing, if_pos (le_refl 2)]; exact congrArg (fun y => (·, m) <$> fetch C i r.cm (.agree r.salt _ _ y)) this
theorem agreeing_three (sub : C ⊆ U.1) {x ψ k} (e : m.number r.sid = some k) (sec ag out l) : agreeing C U 3 (build C x ψ) i r out l (alt m sec ag) =
    (fun y => (y.1, alt m sec y.2)) <$> third C (x k).2.1 i r out l ag := by
  rw [agreeing, if_neg (show ¬ 3 ≤ 2 by norm_num), third]
  by_cases c : l ∈ C
  · rw [if_pos c, if_pos c]
    have l' : l ∈ ({i, l} : Finset _) := by simp
    have : commonSum (((alt m sec ag).number r.sid).elim ⟨0, 0⟩ fun k => known U (shows C U (build C x ψ) k)) {i, l} = commonSum (x k).2.1 {i, l} := by
      rw [show (alt m sec ag).number r.sid = some k from e]
      exact commonSum_congr (fun V v => known_piece sub _ c fun w => disjoint_left.1 v w l') fun H v =>
        (known_estimate sub _ c (v l')).trans (update_of_ne (ne_empty_of_mem (v l')) ..)
    rw [Functor.map_map]
    exact congrArg (fun y => (·, alt m sec ag) <$> fetch C i r.cm (.agree r.salt _ _ y)) this
  · rw [if_neg c, if_neg c]; rfl
theorem Core.agree [inst : DecidableEq (Dig × Party Γ.ρ × Party Γ.ρ)] {sec ag k} (I : Core C μ ν xs m b T (Writing.alt m sec ag) T') (e : m.number r.sid = some k) (sd : m.seed r.sid = some (r.salt, r.a)) {a c} (v)
    (free : T (.cell r.sid (.agree r.salt a c (commonSum (xs k).2.1 {a, c}))) = none) :
    Core C μ ν xs m b (update T (.cell r.sid (.agree r.salt a c (commonSum (xs k).2.1 {a, c}))) (some v)) (Writing.alt m sec (update ag (r.sid, a, c) (some v))) T' := by
  refine ⟨rfl, I.op, fun y j => (update_of_ne (by rintro rfl; cases j) ..).trans (I.tie y j), fun sid w => ?_, I.pin, fun sid k' w => ?_, I.deals, I.noises⟩
  · have ne : sid ≠ r.sid := by rintro rfl; simp [e] at w
    exact ⟨fun y j => (update_of_ne (by simp [ne]) ..).trans ((I.empty sid w).1 y j), fun a' c' => (show update ag _ _ _ = ag _ from update_of_ne (by simp [ne]) ..).trans ((I.empty sid w).2 a' c')⟩
  · obtain ⟨salt, H⟩ := I.fits sid k' w
    refine ⟨salt, H.laid.mono (fun y x _ h => (update_of_ne (by rintro rfl; simp [free] at h) ..).trans h) (.refl b), H.seed, H.key, fun a' ha c' hc => ?_⟩
    by_cases g : (sid, a', c') = (r.sid, a, c)
    · cases g; obtain rfl := Option.some.inj (e.symm.trans w); obtain rfl : r.salt = salt := congrArg Prod.fst (H.seed _ sd)
      exact (update_self ..).trans (show _ = update ag _ _ _ by rw [update_self])
    · refine (update_of_ne (fun w => g ?_) ..).trans ((H.agree a' ha c' hc).trans (show ag _ = update ag _ _ _ from (update_of_ne g ..).symm))
      injection w with w₁ w₂; injection w₂ with _ w₂ w₃; rw [w₁, w₂, w₃]
section
variable (lt : Γ.ρ.T < Γ.ρ.N) {sec k} (f : b.Fine C 5) (h : i ∉ C) (e : m.number r.sid = some k) (sd : m.seed r.sid = some (r.salt, r.a))
  (sid : (b.sec (i, r.cm)).sid = some r.sid) (st : (b.sec (i, r.cm)).stage = 4) (out : Bool) {s : Outer D R}
include lt h e sd sid st
theorem one_le {ag} (I : Core C μ ν xs m b T (alt m sec ag) T') (l) {F : B32 × _ → ℝ≥0∞} {G : (B32 × Agreed Γ) × _ → ℝ≥0∞}
    (le : ∀ a ag₁ T₁ T₁', Core C μ ν xs m b T₁ (alt m sec ag₁) T₁' → F (a, (b, T₁), s) ≤ G ((a, ag₁), (b, T₁'), s)) :
    val (under test C n Qr 5 z u X) early₁ (fetch (D := D) C i r.cm (spot (xs k).2.1 i r out l)) F ((b, T), s) ≤
      val (under test C n Qr 5 z u X) early₁ (third C (xs k).2.1 i r out l ag) G ((b, T'), s) := by
  have grp : (spot (xs k).2.1 i r out l).group = {i, l} := by cases out <;> simp [spot, Use.group, pair_comm]
  unfold third fetch
  by_cases c : l ∈ C
  · have mix : ¬ Disjoint (spot (xs k).2.1 i r out l).group C := fun d => disjoint_left.1 d (by simp [grp]) c
    have rd := (Reads.root (D := D) (test := test) (n := n) (Qr := Qr) (z := z) (u := u) (X := X) h sid mix).bind
      (f := fun x => (spot (xs k).2.1 i r out l).read pub x) fun x => .pub _
    rw [if_pos c, if_neg mix, val_map, rd, rd]
    refine low_quiet (q_bind (.call_zero rfl _) fun _ => by exact .call_zero rfl _) I.tie fun a T₁ T₁' t mv => ?_
    exact le a ag _ _ (I.move (.refl m) t mv (.refl b))
  · have apart : Disjoint (spot (xs k).2.1 i r out l).group C := by simp [grp, h, c]
    obtain ⟨salt, H⟩ := I.fits _ k e
    obtain rfl : r.salt = salt := congrArg Prod.fst (H.seed _ sd)
    have eq := H.agree (if out then i else l) (by split <;> assumption) (if out then l else i) (by split <;> assumption)
    have pr : ({if out then i else l, if out then l else i} : Finset _) = {i, l} := grp
    rw [if_neg c, if_pos apart, Reads.use ⟨h, st, by simp [grp], apart, by rw [grp]; exact card_le_two.trans (by simp only [Row.m]; omega)⟩ sid, low, lawWith_call, cell]
    have I' := I.agree (inst := fun _ _ => propDecidable _) (a := if out then i else l) (c := if out then l else i) e sd
    rw [pr] at eq I'
    change T (.cell r.sid (spot ..)) = ag _ at eq
    rcases g : ag (r.sid, if out then i else l, if out then l else i) with _ | v
    · rw [ro_none _ (eq.trans g), mean_map, Option.elim_none, val_map, val_sample]
      exact mean_mono _ fun v _ => le v _ _ _ (I' v (eq.trans g))
    · rw [ro_some _ (eq.trans g), mean_pure, Option.elim_some, val_pure]; exact le v ag _ _ I
theorem loop_le (p : Prog (Party Γ.ρ) (fun _ => B32) α) {ag} (I : Core C μ ν xs m b T (alt m sec ag) T') {F : α × _ → ℝ≥0∞} {G : (α × Agreed Γ) × _ → ℝ≥0∞}
    (le : ∀ a ag₁ T₁ T₁', Core C μ ν xs m b T₁ (alt m sec ag₁) T₁' → F (a, (b, T₁), s) ≤ G ((a, ag₁), (b, T₁'), s)) :
    val (under test C n Qr 5 z u X) early₁ (p.via fun l => fetch (D := D) C i r.cm (spot (xs k).2.1 i r out l)) F ((b, T), s) ≤
      val (under test C n Qr 5 z u X) early₁ (p.serve (third C (xs k).2.1 i r out) ag) G ((b, T'), s) := by
  induction p generalizing T T' ag with
  | ret a => exact (val_ret _).trans_le ((le a ag _ _ I).trans_eq (val_ret _).symm)
  | draw d g ih => exact (val_draw ..).trans_le ((mean_mono _ fun a _ => ih a I).trans_eq (val_draw ..).symm)
  | ask l g ih => exact (val_seq ..).trans_le ((one_le lt h e sd sid st out I l fun a _ _ _ J => ih a J).trans_eq (val_seq ..).symm)
end
theorem loop_step (lt : Γ.ρ.T < Γ.ρ.N) (sub : C ⊆ U.1) {y : Inner π Γ} (out : Bool) (p : Prog (Party Γ.ρ) (fun _ => B32) y.Ans)
    (code : ∀ (R R₀ : ℕ) j (z : Stock Γ π R₀) X (m : Mach π D R), answer test C U j z X y m = p.serve (agreeing C U j X i r out) m)
    (need : ∀ (R : ℕ) (m : Mach π D R), m.Allows C n Qr y → i ∉ C ∧ m.Mine i r ∧ m.made (r.sid, i) ≠ none)
    (keeps : ∀ (R : ℕ) (m : Mach π D R) a, Alike m (m.after C y a)) : Step (D := D) test C U n Qr y := by
  intro R R₀ z u X₀ Q q F F' m b T s m' T' μ ν xs N I t f _ a
  have a' : m'.Allows C n Qr y := I.alt ▸ (allows_alt ..).2 a
  obtain ⟨h, mine, made⟩ := need R m a
  obtain ⟨k, e, lk, -, key, sid, st⟩ := I.run t f mine (t.passed (t.made _ made))
  refine close (c₀ := (fun x => (x.1, (alt m m'.secrets x.2).after C y x.1)) <$> p.serve (third C (xs k).2.1 i r out) m'.agreed) (fun x hx ψ _ => ?_) ?_
  · rw [machine_of a', code, I.alt, ← serve_abs (alt m m'.secrets) (h := third C (xs k).2.1 i r out)
      (fun l ag => by rw [agreeing_three sub e, I.pin x hx k lk]), Functor.map_map]; rfl
  · have two : p.serve (agreeing C U 2 X₀ i r out) m = (·, m) <$> p.via fun l => fetch (D := D) C i r.cm (spot (xs k).2.1 i r out l) := by
      clear code need keeps; induction p with
      | ret a => rfl
      | draw d g ih => exact congrArg _ (funext ih)
      | ask l g ih => simp only [Prog.serve, Prog.via, agreeing_two key, ← bind_eq, _root_.bind_map_left, map_bind, ih]
    rw [machine_of a, code, two, val_map, val_map, val_map]
    refine loop_le lt h e mine.2 sid st out p (I.alt ▸ I) fun v ag T₁ T₁' J => ?_
    rw [after_alt]
    exact (N.le _ _ _ _ _ _ _ _ _ _ (J.move (keeps R m v) J.tie (.refl _) (.refl b))).trans (add_le_add_right (left_mono (Nat.le_add_right ..) (keeps R m v).count) _)
theorem step_agree (lt : Γ.ρ.T < Γ.ρ.N) (sub : C ⊆ U.1) (run l) : Step (D := D) test C U n Qr (.act i run (.agree r l)) :=
  loop_step lt sub true (call l) (fun _ _ _ _ _ _ => (serve_call ..).symm) (fun _ _ a => ⟨a.2.1, a.2.2.1, a.2.2.2.1⟩) fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem step_check (lt : Γ.ρ.T < Γ.ρ.N) (sub : C ⊆ U.1) (run g) : Step (D := D) test C U n Qr (.act i run (.check r g)) :=
  loop_step (i := i) (r := r) lt sub false ((fun y : Party Γ.ρ → B32 => ∀ l ≠ i, y l = g l) <$> forMembers (univ.erase i) 0 call) (fun _ _ _ _ _ _ => by rw [serve_map]; rfl)
    (fun _ _ a => ⟨a.2.1, a.2.2.1, a.2.2.2.1⟩) fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Glaze.Game.Generated.Plants.Writing
