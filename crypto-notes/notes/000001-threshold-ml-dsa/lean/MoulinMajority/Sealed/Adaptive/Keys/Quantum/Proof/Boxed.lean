import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Calls
/-! # The step for the KEM, for a caller beside tables -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box plain_one)
open MoulinMajority.Adaptive.Sealed.Keys.Superposed (kemRead)
open MoulinMajority.Adaptive.OnBytes.Linking (RingCaller RingFair)
open MoulinMajority.Linking.Join (near_trans)
open Quantum (Same Tree Regs caps_after same_of_alike shadow_serve stays_plain)
open Quantum.Textbook (pr)
variable {G : Setup} {S Z : Type} {RS : S → Type} {k : Kit G}

def queried : RingCall G ⊕ S → Bool | .inl (.ask ..) | .inr _ => true | _ => false
theorem answer_calls (x : RingCall G ⊕ S) (b : Book k) : Law.Calls Box.strings (Book.answer (RS := RS) x b) (kemRead x).toNat := by
  rcases x with (_ | _ | _ | _ | h) | y
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · trivial
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => Law.calls_map.2 (senders_calls h _)⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem answer_opens (x : RingCall G ⊕ S) (b : Book k) : Law.Calls opens (Book.answer (RS := RS) x b) (kemRead x).toNat := by
  rcases x with (_ | _ | _ | _ | h) | y
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => Law.calls_map.2 (Calls.senders_opens h _)⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem answer_pointwise : Law.Pointwise queried (Box.queried fun _ => true) 1 (Book.answer (k := k) (RS := RS)) := by
  rintro ((_ | _ | _ | _ | _) | y) b o
  · exact ⟨hashAt _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  all_goals first | exact Bool.noConfusion o | exact ⟨.ask (.other y) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem caps_toBox {T : Regs} {c : (box k).Call S → Bool} (hc : ∀ x b, Law.Calls c (Book.answer (RS := RS) x b) (kemRead x).toNat)
    (t : Tree T (RingCall G ⊕ S) (Two RingCall.Reply RS) Bool) {q d n : ℕ} (ht : t.Caps kemRead (Law.Plain queried · 1) q d n) (b : Book k) :
    (t.serve (Book.answer (RS := RS)) (fun a _ => pure a) b).Caps c (Law.Plain (Box.queried fun _ => true) · 1) q d n := by
  induction t generalizing q d n b with
  | ret a => trivial
  | draw p f ih => exact fun c hc => ih c (ht c hc) b
  | ask x f ih =>
    exact caps_after.2 (Law.spends_of_calls (hc x b) ht.1 fun r m l => (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op f ih => exact ⟨ht.1, fun o => ih o (ht.2 o) b⟩
  | layer l f t ih =>
    refine ⟨fun x => ?_, ht.2.1, ht.2.2.1, ih ht.2.2.2 b⟩
    show Law.Plain _ (Prod.fst <$> Prog.serve Book.answer (f x) b : Prog _ _ T.V) 1
    rcases plain_one (ht.1 x) with ⟨c, u⟩ | ⟨c, g, hc, u⟩ <;> rw [u]
    · trivial
    · obtain ⟨g', pl, e⟩ := answer_pointwise (k := k) (RS := RS) c b hc
      rw [Prog.serve, e]
      rcases plain_one pl with ⟨c', u'⟩ | ⟨c', g'', hc', u'⟩ <;> rw [u']
      · trivial
      · exact ⟨hc', one_pos, fun _ => trivial⟩

abbrev Caller (G : Setup) (RS : S → Type) := Quantum.Attacker (Party G → Bytes) (RingCall G ⊕ S) (Two RingCall.Reply RS) Bool
variable {A₁ : Caller G RS} {E : Env S RS} {q d n : ℕ}
theorem chance_eq {pt : (box k).State → (Fin 1 → (box k).Place) → (box k).X → Z} {pt' : Eager k → (box k).Place × (box k).X → Z} {ok : Book k → Spot k → Prop}
    (hp : ∀ s x, pt' s x = pt s.2 (fun _ => x.1) x.2) (ho : ∀ b e, ok b e) (hA : A₁.Meets kemRead (Law.Plain queried · 1) q d n) :
    Box.chance (M := box k) pt E (A₁.inside (toBox k _)) (· = true) = pr (E.law ((plus (eager pt' ok) _).run A₁.shadow ())) (· = true) := by
  have same (pub : (box k).Public) : Same (((A₁.shadow pub.1).serve Book.answer { pub := pub }).bind fun r => pure r.1) ((A₁.inside (toBox k RS)).shadow pub) :=
    same_of_alike (shadow_serve (fun a _ => pure a) (hA.2 pub.1) (fun f v => stays_plain answer_pointwise v) _ _)
  have all : Same ((Box.game (M := box k) pt Bool).run (A₁.inside (toBox k RS)).shadow ()) ((plus (eager pt' ok) _).run A₁.shadow ()) := by
    have e := funext₂ (hosts_eq (RS := RS) hp ho)
    have one (s : (box k).State) : Same ((((A₁.inside (toBox k RS)).shadow s.pub).serve (boxHost pt) s).bind fun r => .ret r.1)
        (((A₁.shadow s.pub.1).serve (plus (eager pt' ok) RS).host ({ pub := s.pub }, s)).bind fun r => .ret r.1) := by
      refine .trans (.bind ((same _).symm.serve _ _) fun _ => .refl _) (.of_eq ((nest_run ..).trans ?_))
      exact congrArg (fun h => Prog.bind (Prog.serve h _ _) _) e
    have r : (plus (eager pt' ok) RS).run A₁.shadow () = aside (fun _ => unif Stream)
        (.draw (unif (box k).Coins) fun z => let s := (box k).deal (fun b => (k.K.gen (z.1 b)).1) z
          ((A₁.shadow s.pub.1).serve (plus (eager pt' ok) RS).host ({ pub := s.pub }, s)).bind fun r => .ret r.1) := rfl
    refine .trans (.of_eq (game_run (box k) pt _)) (.trans ?_ (.of_eq r.symm))
    exact Same.aside _ (same_draw (unif_eq _ _) fun z => one _)
  unfold Box.chance Env.law
  exact congrArg (pr · _) (congrArg _ (funext fun s => congrArg _ (all _ _ s)))
theorem plus_pointwise (pt : Eager k → (box k).Place × (box k).X → Z) (ok : Book k → Spot k → Prop) :
    Law.Pointwise queried (Sum.elim (fun _ => true) fun _ => true) 1 (plus (eager pt ok) RS).host := by
  rintro ((⟨key, y⟩ | _ | _ | _ | _) | y) s o <;> try cases o
  · by_cases c : s.2.Allows (fun _ => (inOpen (k := k) key y).1) (inOpen (k := k) key y).2
    · refine ⟨.ask (.inr (pt s (inOpen key y))) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, ?_⟩
      show (Hop.raise (Hop.lower (direct pt ok (.ask key y) s))).via _ = _
      simp only [direct, if_pos c]
      rfl
    · refine ⟨.ret 0, trivial, ?_⟩
      show (Hop.raise (Hop.lower (direct pt ok (.ask key y) s))).via _ = _
      simp only [direct, if_neg c]
      rfl
  · exact ⟨.ask (.inl y) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
theorem table_pointwise (only : Bool) : Law.Pointwise queried (Sum.elim (fun _ => true) fun _ => true) 1 (plus (tableBox k only) RS).host :=
  plus_pointwise (tablePoint fun b e => only → e ∈ b.made) fun b e => only → e ∈ b.made
theorem unused_near {c s : ℝ} (sp : Spread k.K c s) (meets : A₁.Meets kemRead (Law.Plain queried · 1) q d n) (tab : Quantum.Tabled E fun _ => true) :
    Near (pr (E.law ((plus (tableBox k false) _).run A₁.shadow ())) (· = true)) (pr (E.law ((plus (tableBox k true) _).run A₁.shadow ())) (· = true))
      (2 * √(d * unused k c q n)) (unused k c q n) := by
  let L := plus (tableBox k true) RS
  let hit (s : L.σ) (x : RingCall G ⊕ S) : Prop := ∃ y, x = .inl y ∧ NamesUnused s y
  have fits : Quantum.Puncture.Fits L E A₁ queried kemRead (fun _ => true) 1 q d n := ⟨meets, table_pointwise true, tab⟩
  have one := (Quantum.Puncture.main.2.2.1 _ _ _ _ _ _ _ _ L E () A₁ _ _ _ _ _ _ _ fits (plus (tableBox k false) RS).host hit (· = true)
    (table_pointwise false) (by
      rintro s (y | y) u
      · exact table_agree s y fun v => u ⟨y, rfl, v⟩
      · rfl)).2.1.2.2
  have two := Quantum.Puncture.main.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ L E () A₁ _ _ _ _ _ _ _ fits hit (3 * places k * c)
    (by rintro s _ ⟨y, rfl, u⟩; cases y <;> first | rfl | cases u) fun p => namesRare G k c s _ _ E p sp
  have f1 : 0 ≤ Quantum.Puncture.finds L E () A₁ hit Quantum.Puncture.none' true := ENNReal.toReal_nonneg
  have f2 : 0 ≤ Quantum.Puncture.finds L E () A₁ hit Quantum.Puncture.none' false := ENNReal.toReal_nonneg
  refine le_trans one (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))) zero_le_two)) <;> unfold unused <;> linarith

/-- The bounds of the walk, for any player. -/
def Walked (w : Walk) (k : Kit G) (E : Env S RS) (B : (box k).Player RS Bool) (q n : ℕ) : Prop := let C := pairCells k; let e := Box.State.entry (M := box k)
  (0 < w.s ∧ 0 ≤ w.B ∧ 0 ≤ w.B') ∧ C.Walks Box.symbols E B w.s w.J w.B ∧ C.Walks e E B w.s w.J w.B ∧ C.AtCalls e E B w.B ∧
  (Box.Passes w.s w.J fun y => C.Reads Box.symbols E B q n (Real.tanh y) w.B' ∧ C.Reads e E B q n (Real.tanh y) w.B') ∧ C.Reads e E B q n 1 w.B'
theorem terms_nonneg {w : Walk} {c s : ℝ} (spread : Spread k.K c s) (hw : 0 < w.s ∧ 0 ≤ w.B ∧ 0 ≤ w.B') (small : (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1) :
    0 ≤ w.root k c q d n ∧ 0 ≤ w.rest k c s q d n := by
  obtain ⟨s0, B0, B0'⟩ := hw
  obtain ⟨c0, s0'⟩ := spread.nonneg
  have κ0 := equalKeys_nonneg k
  have m0 := places_nonneg k
  have r0 : 0 ≤ w.rate k q d n := div_nonneg (by positivity) (sub_nonneg.2 small.le)
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have t0 : 0 ≤ unused k c q n := sq_nonneg _
  refine ⟨add_nonneg (mul_nonneg zero_le_two (Calls.reach_nonneg _ _ _ _ _ s0)) (mul_nonneg zero_le_two (Real.sqrt_nonneg _)), ?_⟩
  unfold Walk.rest; generalize w.rate k q d n = r at *; generalize unused k c q n = u at *
  generalize equalKeys k = κ at *; generalize places k = m at *; positivity
theorem ring_near {w : Walk} {c s : ℝ} {B : RingCaller G} (meets : A₁.Meets kemRead (Law.Plain queried · 1) q d n) (tabled : Quantum.Tabled E fun _ => true)
    (law : ∀ Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool, pr (E.law ((plus Γ _).run A₁.shadow ())) (· = true) = Γ.chance B)
    (len : ∀ y m, (k.K.enc y m).1.length = 1568) (fair : ∀ pk, RingFair [] (B pk)) (theirs : ∀ pk, Law.Calls (· matches .theirs ..) (B pk) n)
    (spread : Spread k.K c s) (holds : Walked w k E (A₁.inside (toBox k RS)) q n) (small : (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1) :
    Near ((ring k false).chance B) ((ring k true).chance B) (w.root k c q d n) (w.rest k c s q d n) := by
  have pmeets : (A₁.inside (toBox k RS)).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) q d n :=
    ⟨meets.1, fun pub => caps_toBox answer_calls _ (meets.2 pub.1) _⟩
  have e1 : Box.chance Box.State.point E (A₁.inside (toBox k RS)) (· = true) = pr (E.law ((plus (realBox k) _).run A₁.shadow ())) (· = true) :=
    chance_eq (fun _ _ => rfl) (fun _ _ => trivial) meets
  have e2 : Box.chance (fun s => ((pairCells k).whole s).entry) E (A₁.inside (toBox k RS)) (· = true) =
      pr (E.law ((plus (tableBox k false) _).run A₁.shadow ())) (· = true) :=
    chance_eq (fun s x => by simp only [tablePoint, Bool.false_eq_true, false_imp_iff, and_true]; rfl) (fun _ _ u => nomatch u) meets
  obtain ⟨tw, cl, fl, few⟩ := tangles G k c s spread
  obtain ⟨⟨s0, B0, B0'⟩, w1, w2, w3, w4, w5⟩ := holds
  have both := _root_.Adaptive.Tables.cellsNamed.2.2 _ _ _ _ (box k) _ _ _ q d _ pmeets tabled (pairCells k) 2 w.s w.J w.B w.B' (· = true) s0 few w1 w2 w3 w4 w5
  simp only [card_spot, card_coins, Nat.cast_one, mul_one, Nat.cast_ofNat] at both
  have b1 := (both small).1
  rw [e1, e2, law, fl] at b1
  have u := unused_near spread meets tabled
  rw [law (tableBox k true)] at u
  have r := realBox_le G k _ len fair
  have l := looseRing G k _ len fair
  have e := early G k c s _ _ spread fair len theirs
  obtain ⟨c0, s0'⟩ := spread.nonneg
  have m0 := places_nonneg k
  have t0 : 0 ≤ unused k c q n := sq_nonneg _
  have z1 := Hop.chance_nonneg (tableBox k true) B
  have z2 := Hop.chance_nonneg (ring k true) B
  have κ0 := equalKeys_nonneg k
  have r0 : 0 ≤ w.rate k q d n := div_nonneg (by positivity) (sub_nonneg.2 small.le)
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have tw0 : 0 ≤ (box k).twins := ENNReal.toReal_nonneg
  have j := near_trans (e := w.B + equalKeys k + n * w.rate k q d n + places k * k.K.fail + (box k).twins) b1 u
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg B0 κ0) (mul_nonneg (Nat.cast_nonneg _) r0)) (mul_nonneg m0 f0)) tw0) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (add_nonneg z1 t0)
  refine near_mono j r ?_ le_rfl
  unfold Walk.rest
  dsimp only
  nlinarith
end MoulinMajority.Adaptive.OnBytes.Superposed.Beside
