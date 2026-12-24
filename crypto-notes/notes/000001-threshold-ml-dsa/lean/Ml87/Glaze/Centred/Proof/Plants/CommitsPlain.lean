import Ml87.Glaze.Centred.Proof.Plants.CommitsDefs
-- A copy of `Glaze.Centred.Proof.Plants.CommitsPlain` at the constants of ML-DSA-87.
/-! # Uniform commitments: the calls that are answered alike -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
  {ω : Hid Γ} {m m' : Mach π D R} {s s' : Held Γ} {T T' T₁ T₁' : Table π Γ R₀} {Q : ℕ}

/-! ## Changes that keep the tie -/
theorem Owed.loud {p : Low π Γ R₀} (h : Owed ω m s p) : Loud p := by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ := h <;> trivial
theorem Tie.level (h : Tie ω m s T T') : Level T T' T T' := fun p => ⟨fun _ => ⟨rfl, rfl⟩, fun c => h.rest p (mt Owed.loud c)⟩
theorem Tie.track {p : Code π D R α} {p' : Code π D R β} {L F F' b o} (tie : Tie ω m s T T') (h : Tracks C 5 z u (outside test C n Qr X) L p p')
    (le : ∀ a a' b T₁ T₁' o, L a a' → Level T T' T₁ T₁' → F (a, (b, T₁), o) ≤ F' (a', (b, T₁'), o)) :
    val (under test C n Qr 5 z u X) early₁ p F ((b, T), o) ≤ val (under test C n Qr 5 z u X) early₁ p' F' ((b, T'), o) :=
  h T T' _ _ _ _ _ ⟨rfl, rfl, tie.level⟩ fun a a' ⟨⟨b, T₁⟩, o⟩ ⟨⟨_, T₁'⟩, _⟩ l ⟨e, e', lv⟩ => by cases e; cases e'; exact le a a' b T₁ T₁' o l lv
variable (C) in
structure Keeps (m : Mach π D R) (s : Held Γ) (m' : Mach π D R) (s' : Held Γ) : Prop where
  same : Same s' m'
  held : ∀ y, (s' y).coin = (s y).coin ∧ (s' y).op = (s y).op
  tossed : m'.tossed = m.tossed
  opened : m'.opened = m.opened
  made : m'.made = m.made
  holds : ∀ sid y c, Holds m' sid y c ↔ Holds m sid y c
  extra : Extra C m'
theorem Level.c (lv : Level T T' T₁ T₁') (l c) : T₁ (.pub (.coin l c)) = T (.pub (.coin l c)) ∧ T₁' (.pub (.coin l c)) = T' (.pub (.coin l c)) := (lv _).1 trivial
theorem Level.o (lv : Level T T' T₁ T₁') (sid l x) : T₁ (.pub (.commit sid l x)) = T (.pub (.commit sid l x)) ∧ T₁' (.pub (.commit sid l x)) = T' (.pub (.commit sid l x)) :=
  (lv _).1 trivial
theorem Tie.keep (h : Tie ω m s T T') (k : Keeps C m s m' s') (lv : Level T T' T₁ T₁') : Tie ω m' s' T₁ T₁' := by
  have w (y) : Waits m' y ↔ Waits m y := by rw [Waits, Waits, k.tossed, k.opened]
  have o (p : Low π Γ R₀) : Owed ω m' s' p ↔ Owed ω m s p := by simp only [Owed, w, k.holds, (k.held _).2]
  refine ⟨k.same, fun y c => ?_, fun sid y c d => ?_, fun p c => ?_⟩
  · rw [(k.held y).1, (lv.c ..).1, (lv.c ..).2]; exact h.coin y ((w y).1 c)
  · rw [(k.held y).2, (lv.o ..).1, (lv.o ..).2]; exact h.com sid y c ((k.holds ..).1 d)
  · by_cases l : Loud p
    · rw [((lv p).1 l).1, ((lv p).1 l).2]; exact h.rest p (mt (o p).2 c)
    · exact (lv p).2 l
theorem Level.coins (lv : Level T T' T₁ T₁') : coins T₁' = coins T' := by simp only [Commit.coins, (lv.c ..).2]
theorem Level.asks (lv : Level T T' T₁ T₁') (m : Mach π D R) : asks m T₁' = asks m T' := by simp only [Commit.asks, (lv.o ..).2]
theorem Keeps.grows (k : Keeps C m s m' s') (lv : Level T T' T₁ T₁') : Grows C Q 0 0 m T' m' T₁' :=
  ⟨k.extra, by simp [k.tossed], by simp [lv.coins], by rw [lv.asks, asks, asks, k.made]; simp⟩
variable (C) in
def Kept (m : Mach π D R) (s : Held Γ) (r r' : α × Mach π D R) : Prop := r.1 = r'.1 ∧ ∃ s', r.2 = lower r'.2 s' ∧ Keeps C m s r'.2 s'
theorem plain {y : Inner π Γ} {t : State π D R R₀} (h : ∀ s, Same s t.1 → Tracks C 5 z u (outside test C n Qr X) (Kept C t.1 s)
    (go C test U z X 1 y (lower t.1 s)) (go C test U z X 2 y t.1)) : Step C test U n Qr z u X Q 0 0 y t := fun f A ahead => by
  rw [add_zero, run, val_mean]
  refine mean_mono _ fun ω _ => peak_le fun s T tie => tie.track (h s tie.same) ?_
  rintro ⟨a, _⟩ ⟨_, m'⟩ b T₁ T₁' o ⟨e, s', e', k⟩ lv
  dsimp only at e e' k; subst e e'
  exact ahead.2 ω (a, m', (b, T₁'), o) _ (.inr ⟨s', rfl, rfl, rfl, tie.keep k lv⟩) (k.grows lv)
theorem after_lower (y : Inner π Γ) (a : y.Ans) : (lower m s).after C y a = lower (m.after C y a) s := by
  have note (y) : (lower m s).note y = lower (m.note y) s := by cases y <;> rfl
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · rfl
  · exact note y
  · cases x <;> rfl
  · cases x with
    | ora y => exact note y
    | meet r _ => simp only [Mach.after]; split <;> rfl
    | _ => rfl
  · rfl
  · rfl
variable (C) in
/-- The answer changes no note on the order of calls. -/
structure Stays (m : Mach π D R) (s : Held Γ) (m' : Mach π D R) (s' : Held Γ) : Prop extends Keeps C m s m' s' where
  (owner : m'.owner = m.owner) (parts : m'.parts = m.parts)
def Idle : Inner π Γ → Prop | .act _ _ .toss | .act _ _ (.commit _) | .act _ _ (.open _) => False | _ => True
theorem Stays.after (k : Stays C m s m' s') {b} (tidy : Tidy C m b) {y : Inner π Γ} (al : m.Fits C n Qr y) (idle : Idle y) (a : y.Ans) :
    Keeps C m s (m'.after C y a) s' := by
  have e := k.extra
  have note (y) : Keeps C m s (m'.note y) s' := by cases y <;> exact ⟨k.same, k.held, k.tossed, k.opened, k.made, k.holds, e.1, e.2, e.3⟩
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact k.toKeeps
  · exact note y
  · cases x <;> exact ⟨k.same, k.held, k.tossed, k.opened, k.made, k.holds, e.1, e.2, e.3⟩
  · cases x with
    | ora y => exact note y
    | toss | commit | «open» => exact idle.elim
    | meet r _ => simp only [Mach.after]; split <;> exact ⟨k.same, k.held, k.tossed, k.opened, k.made, k.holds, e.1, e.2, e.3⟩
    | greet cm sid =>
      have own {sid' l} (h : m.made (sid', l) ≠ none) : update m'.owner (sid, i) (some cm) (sid', l) = m'.owner (sid', l) := update_of_ne (fun c => by
        obtain ⟨-, cm', o, -⟩ := tidy.drawn _ _ (tidy.passed (tidy.made _ h))
        cases c; rw [al.2.1] at o; cases o) ..
      refine ⟨k.same, k.held, k.tossed, k.opened, k.made, fun sid' y c => .trans ?_ (k.holds sid' y c), e.1, e.2, fun sid' p hp l cm' o => ?_⟩
      · exact and_congr_left fun h => (congrArg (· = some y.2) (own (by rw [← k.made, show m'.made (sid', y.1) = some c from h.1]; simp))).to_iff
      · by_cases d : (sid', l) = (sid, i)
        · cases d
          have := ((tidy.echo sid).2 (mt (tidy.echo sid).1.1 (by rw [← k.parts, show m'.parts sid = _ from hp]; simp))).2 i al.1
          exact e.3 sid p hp i cm' (own this ▸ o)
        · exact e.3 sid' p hp l cm' (update_of_ne d _ m'.owner ▸ o)
    | _ => exact ⟨k.same, k.held, k.tossed, k.opened, k.made, k.holds, e.1, e.2, e.3⟩
  · exact k.toKeeps
  · exact k.toKeeps
variable (C) in
def Stayed (m : Mach π D R) (s : Held Γ) (r r' : α × Mach π D R) : Prop := r.1 = r'.1 ∧ ∃ s', r.2 = lower r'.2 s' ∧ Stays C m s r'.2 s'
theorem Stays.refl (same : Same s m) (e : Extra C m) : Stays C m s m s := ⟨⟨same, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ _ => .rfl, e⟩, rfl, rfl⟩
theorem plain' {y : Inner π Γ} {t : State π D R R₀} (neat : Neat C 5 t) (al : t.1.Allows C n Qr y) (idle : Idle y)
    (h : ∀ s, Same s t.1 → Tracks C 5 z u (outside test C n Qr X) (Stayed C t.1 s) (answer test C U 1 z X y (lower t.1 s)) (answer test C U 2 z X y t.1)) :
    Step C test U n Qr z u X Q 0 0 y t := plain fun s same => (h s same).map <| by
  rintro ⟨a, _⟩ ⟨_, m'⟩ ⟨e, s', e', k⟩
  dsimp only at e e' k; subst e e'
  exact ⟨rfl, s', after_lower .., k.after neat.1 al.2 idle a⟩

/-! ## Code that touches no point under coin or commit -/
theorem still_pub {y : Ora₅ π Γ.ρ} (h : ¬ Loud (R₀ := 0) (.pub y)) : Only Still (pub (D := D) (R := R) y) := .call h
theorem still_offer (x : Offer D R) : Only Still (offer (π := π) x) := .call trivial
theorem still_stopIf (P : Prop) (v : Bool) : Only Still (stopIf (π := π) (D := D) (R := R) P v) := .ite (.map _ (.call trivial)) trivial
theorem still_fetch (i cm y) : Only Still (fetch (π := π) (D := D) (R := R) C i cm y) :=
  .ite (.call trivial) (.bind (.call trivial) fun _ => by cases y <;> exact still_pub id)
theorem only_register {Q : Type} {V : Q → Type} {P} (bad c) (x : Ask₅ Γ π) (g) : Only P (register (Q := Q) (R := V) bad c x g) := by
  cases x; exacts [trivial, trivial, .map _ (.sample _)]
theorem keyOf_lower (same : Same s m) (i r) : keyOf 1 X (lower m s) i r = keyOf 2 X m i r := (same _).1
theorem track_asking {m₀ s₀} (k : Stays C m₀ s₀ m s) (c) (x : Ask₅ Γ π) : Tracks C 5 z u (outside test C n Qr X) (Stayed C m₀ s₀) (asking C 1 c x (lower m s)) (asking C 2 c x m) := by
  have e := k.extra
  cases x <;> exact .both (only_register _ _ _ _) fun _ => ⟨rfl, s, rfl, ⟨k.same, k.held, k.tossed, k.opened, k.made, k.holds, e.1, e.2, e.3⟩, k.owner, k.parts⟩
theorem track_agreeing {m₀ s₀} (k : Stays C m₀ s₀ m s) (i r out l) :
    Tracks C 5 z u (outside test C n Qr X) (Stayed C m₀ s₀) (agreeing C U 1 X i r out l (lower m s)) (agreeing C U 2 X i r out l m) := by
  simp only [agreeing, le_refl, one_le_two, if_true]
  rw [keyOf_lower k.same]
  exact .both (still_fetch _ _ _) fun _ => ⟨rfl, s, rfl, k⟩
theorem still_safe {y : Chan π Γ} (h : Calm y) : Only Still (safe (D := D) (R := R) y) := .call h
theorem track_draw {b : Notes π Γ.ρ} (tidy : Tidy C m b) (e : Extra C m) (same : Same s m) {i run r coins} (met : (i, r.cm) ∈ m.met) :
    Tracks C 5 z u (outside test C n Qr X) (Stayed C m s) (acting test C U 1 z X i run (.draw r coins) (lower m s)) (acting test C U 2 z X i run (.draw r coins) m) := by
  simp only [acting, le_refl, one_le_two, if_true, show ¬ 3 ≤ 1 by omega, show ¬ 3 ≤ 2 by omega, false_and, or_false]
  refine .seq (still_pub (y := .toss _ _) id) fun _ => .seq (still_pub (y := .matrix _) id) fun _ => .seq (still_stopIf _ _) fun _ => ?_
  refine .seq ?_ fun p => ?_
  · exact .across fun _ => .ite (.pure _) (still_fetch _ _ _)
  refine .seq ?_ fun d => ?_
  · exact .across fun _ => .ite (.pure _) (.map _ (still_fetch _ _ _))
  refine .pure ⟨rfl, update s (i, r.cm) { s (i, r.cm) with key := ⟨p, d⟩ }, rfl,
    ⟨fun y => ?_, fun y => ?_, rfl, rfl, rfl, fun _ _ _ => .rfl, fun y c => ?_, e.2, fun sid p hp l cm o => ?_⟩, rfl, rfl⟩
  · by_cases d : y = (i, r.cm)
    · subst d; simpa using (same _).2
    · simpa [update_of_ne d] using same y
  · by_cases d : y = (i, r.cm) <;> simp [d]
  · have : y ≠ (i, r.cm) := fun d => c (d ▸ tidy.tossed i r.cm (by rw [tidy.met _ _ met]; simp))
    simpa [update_of_ne this] using e.1 y c
  · by_cases d : (l, cm) = (i, r.cm)
    · cases d; simpa using e.3 sid p hp i _ o
    · simpa [update_of_ne d] using e.3 sid p hp l cm o
theorem track_store (e : Extra C m) (same : Same s m) {i run r lst kid v t} : Tracks C 5 z u (outside test C n Qr X) (Stayed C m s)
    (acting test C U 1 z X i run (.store r lst kid v t) (lower m s)) (acting test C U 2 z X i run (.store r lst kid v t) m) := by
  simp only [acting, le_refl, one_le_two, if_true, show 1 ≤ 4 by omega, show 2 ≤ 4 by omega]
  rw [keyOf_lower same]
  refine .seq (still_pub (y := .list _ _) id) fun _ => .seq (still_pub (y := .id _) id) fun _ => .seq (still_stopIf _ _) fun _ => ?_
  refine .both ?_ fun _ => ⟨rfl, s, rfl, ⟨same, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ _ _ => .rfl, e.1, e.2, e.3⟩, rfl, rfl⟩
  exact .each fun _ => still_fetch _ _ _
theorem track_session (k : Stays C m s m s) {i run kid y} : Tracks C 5 z u (outside test C n Qr X) (Stayed C m s)
    (acting test C U 1 z X i run (.session kid y) (lower m s)) (acting test C U 2 z X i run (.session kid y) m) := by
  simp only [acting, show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, if_true, show (lower m s).stored = m.stored from rfl]
  rcases m.stored i kid with _ | w
  · exact .pure ⟨rfl, s, rfl, k⟩
  refine (Tracks.serve (I := fun a b => ∃ s', a = lower b s' ∧ Stays C m s b s') ?_ _ ⟨s, rfl, k⟩).map ?_
  · rintro (h | x) _ m' ⟨s', rfl, k'⟩
    exacts [.both (still_offer _) fun _ => ⟨rfl, s', rfl, k'⟩, track_asking k' (some i) (.coins kid x)]
  · rintro ⟨a, _⟩ ⟨_, m'⟩ ⟨e, s', e', k'⟩
    dsimp only at e e' k'; subst e e'
    exact ⟨rfl, s', rfl, ⟨k'.same, k'.held, k'.tossed, k'.opened, k'.made, k'.holds, k'.extra.1, k'.extra.2, k'.extra.3⟩, k'.owner, k'.parts⟩
/-- The calls that read no coin, string or point under coin or commit. -/
def Quiet : Inner π Γ → Prop
  | .ora y | .act _ _ (.ora y) => ¬ Loud (R₀ := 0) (.pub y)
  | .act _ _ .toss | .act _ _ (.coin _) | .act _ _ (.commit _) | .act _ _ (.open _) => False
  | _ => True
theorem track_quiet {y : Inner π Γ} {b : Notes π Γ.ρ} (tidy : Tidy C m b) (e : Extra C m) (al : m.Fits C n Qr y) (q : Quiet y) (same : Same s m) :
    Tracks C 5 z u (outside test C n Qr X) (Stayed C m s) (answer test C U 1 z X y (lower m s)) (answer test C U 2 z X y m) := by
  have k := Stays.refl same e
  have one {α : Type} (a : α) : Stayed C m s (a, lower m s) (a, m) := ⟨rfl, s, rfl, k⟩
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact .both (still_offer _) one
  · exact .both (still_pub q) one
  · exact track_asking k _ _
  · cases x with
    | ora y => exact .both (still_pub q) one
    | toss | coin | commit | «open» => exact q.elim
    | describe => exact track_asking k (some i) .describe
    | deal | greet =>
      simp only [answer, acting, stopIf, one_ne_zero, OfNat.ofNat_ne_zero, false_and, if_false, pure_bind]
      exact .both (still_safe (by trivial)) one
    | take | meet => exact .both (still_safe (by trivial)) one
    | draw r coins => exact track_draw (run := run) tidy e same al.2.2.1
    | agree r l => exact track_agreeing (U := U) k i r true l
    | check r agree =>
      refine (Tracks.serve (I := fun a b => ∃ s', a = lower b s' ∧ Stays C m s b s') ?_ _ ⟨s, rfl, k⟩).map fun a b h => ⟨by rw [h.1], h.2⟩
      rintro l _ m' ⟨s', rfl, k'⟩; exact track_agreeing (U := U) k' i r false l
    | store => exact track_store (U := U) (run := run) e same
    | sign => exact .both (.closed _) fun _ => ⟨rfl, s, rfl, ⟨same, k.held, rfl, rfl, rfl, k.holds, e.1, e.2, e.3⟩, rfl, rfl⟩
    | verify | load => exact .pure (one _)
    | session kid y => exact track_session (U := U) (run := run) k
  · exact .pure (one _)
  · simp only [answer, show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, if_true]
    exact .both (.bind (.bind (.bind (.bind (still_offer _) fun _ => .bind (still_offer _) fun _ => .pure _) fun _ => .bind (still_offer _) fun _ => .pure _)
      fun _ => .bind (still_offer _) fun _ => .pure _) fun _ => .pure _) one
theorem Quiet.idle {y : Inner π Γ} (q : Quiet y) : Idle y := by
  rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> first | trivial | (cases x <;> trivial)
theorem steps_quiet {y : Inner π Γ} (q : Quiet y) : Steps (D := D) C test U n Qr z u X Q y := fun _ _ _ good al =>
  ⟨0, Nat.zero_le _, 0, zero_le, plain' good.1 al q.idle fun _ => track_quiet good.1.1 good.2.1 al.2 q⟩

end Glaze.Game.Generated.Plants.Commit
