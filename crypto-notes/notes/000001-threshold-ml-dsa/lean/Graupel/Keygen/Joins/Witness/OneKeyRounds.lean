import Graupel.Keygen.Joins.Witness.OneKeySpec
import Graupel.Keygen.Joins.Witness.OwnTop
import Graupel.Keygen.Joins.Proof.OneKey.Real
/-! # One KEM key: the tie to Own, and a path through all rounds -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey.Control
open Classical Finset Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_hosts)
open MoulinUnaided.Played (Walk still)
open Moulin.Engine (Top Crs)
open Program (rules)
open Crossed (held)
open Links.Control (quiet exchanged owners gateOn derived_pos pairKey reads_pair exchange sideOf)

/-! ## A map on the states that no answer reads -/
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α X : Type} {RX : X → Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) (ψ : F.S → F.S) (hψ : ∀ y g, F.store y (ψ g) = ψ (F.store y g))
  (s : Crs (Program.setup T N C R))
def moved (u : Own.State J loads F Q) : Own.State J loads F Q := ((u.1.1, keyed ψ u.1.2), u.2)
include hψ
attribute [local irreducible] Named.lines in
theorem net_keyed (x) (h : ∀ v, x ≠ .inl (.base (.inl (.later v)))) (v) (k : (Own.Later J loads F Q).σ) :
    (Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl x) (v, keyed ψ k)).Same
      ((fun r => (r.1, r.2.1, keyed ψ r.2.2)) <$> Named.host J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl x) (v, k)) := by
  let mark : Top (face J loads F Q) → Bool | .base (.inl (.later _)) | .base (.inr _) => true | _ => false
  have c : Law.Calls (Sum.elim mark fun _ => false) (Named.lines J.wider (rules T N C R n) L s x v) 0 := by
    by_cases b : ∃ y, x = .inl (.base y)
    · obtain ⟨y | y, rfl⟩ := b
      · rw [Active.lines_base (F := face J loads F Q) (x := .inl y) _ _ _ _ rfl]
        rcases y with _ | _ | _ | y
        iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
        exact absurd rfl (h y)
      · rw [Links.Split.lines_inner (F := face J loads F Q) (x := .inr y) _ _ _ _ nofun]; trivial
    · exact Active.calls_lines _ L _ s (fun _ _ => rfl) (fun _ _ => rfl) (fun y e => b ⟨y, e⟩) _
  rw [Named.host, Named.host, Functor.map_map]
  refine ((serve_hosts (B := fun _ => True) (φ := keyed ψ) (fun _ _ _ _ => Apart.leaves_all _ fun _ => trivial) ?_ _ c k trivial).map _).trans
    (.of_eq (Functor.map_map ..))
  rintro (y | y) k m -
  · simp only [Named.atop]
    rw [around_keyed _ hψ y, via_map]
    rintro (z | z) rfl
    · exact ⟨z, rfl, by rintro _ rfl; cases m⟩
    · cases m
  · rfl
attribute [local irreducible] Named.lines in
theorem host_keyed (ans : ∀ x g, F.answer x (ψ g) = (fun r => (r.1, ψ r.2)) <$> F.answer x g) (x) (u : Own.State J loads F Q) :
    (Own.host (RX := RX) J loads F Q L n s x (moved ψ u)).Same ((fun r => (r.1, moved ψ r.2)) <$> Own.host J loads F Q L n s x u) := by
  obtain ⟨⟨v, k⟩, p⟩ := u
  have net (x) (h : ∀ v, x ≠ .inl (.base (.inl (.later v)))) : ((fun r => (r.1, r.2, p)) <$>
      Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl x) (v, keyed ψ k)).Same
      ((fun r => (r.1, moved ψ r.2)) <$> (fun r => (r.1, r.2, p)) <$>
        Named.host J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl x) (v, k)) :=
    ((net_keyed L n ψ hψ s x h v k).map _).trans (.of_eq (by
      generalize Named.host (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl x) (v, k) = q
      exact (Functor.map_map ..).trans (Functor.map_map (fun r => (r.1, r.2, p)) (fun r => (r.1, moved ψ r.2)) q).symm))
  rcases x with ((y | _ | _ | _ | ⟨c, _, tags⟩ | _ | _) | _) | y
  case inl.inl.base =>
    rcases y with (y | y | ⟨z, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩ | y) | y
    case inl.name => exact .refl _
    case inl.within.inr.inr.inr.begin =>
      simp only [Own.host, moved]
      cases p (z, i)
      exacts [.refl _, net _ nofun]
    case inl.later =>
      refine .of_eq ?_
      dsimp only [moved]
      rw [host_later, host_later]
      show _ <$> (F.answer y (ψ k.1.1.2.2)).via _ = _
      rw [ans]; erw [via_map, Functor.map_map, Functor.map_map]; rfl
    all_goals exact net _ nofun
  case inl.inl.pass =>
    refine .of_eq ?_
    simp only [Own.host, moved]
    rcases v.2.2.1.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases (a.kept.bind fun y => y.out.map (y, ·)) with _ | ⟨_, _⟩
    · rfl
    dsimp only
    by_cases z : a.dg.1.to = none ∧ a.dg.1.old = Finset.univ ∧ p (nameOf a.dg, Fin.ofNat 128 a.party) = none
    swap; · erw [if_neg z, if_neg z]; rfl
    erw [if_pos z, if_pos z]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (_root_.map_bind ..).symm
    by_cases y : ∀ ok ∈ r, ok
    · erw [if_pos y, if_pos y]; rfl
    · erw [if_neg y, if_neg y]; rfl
  case inr => exact .refl _
  all_goals exact net _ nofun
end

section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α K₀ P : Type} {κ : Capsule K₀}
  {σ : Slots} {Q : ℕ} (L : Limits) (n : ℕ) {H : K₀ → P × Fin σ.U × κ.CT → Key}
theorem derived_same (Φ : Rooted J.late) {Y Y' : Prog (Outer J) Outer.Ans Prop} (e : Y.Same Y') : (derived Φ Y).Same (derived Φ Y') :=
  ((((e.via _).serve _ _).map _).serve _ _).map _
theorem walk_sample {Y β γ U : Type} {V : Y → Type} {h : MoulinUnaided.Played.Host V U} {l : PMF β} {f : β → Prog Y V γ} {w a u u'} (m : w ∈ l.support)
    (g : Walk h (f w) u a u') : Walk h (sample l >>= f) u a u' := .draw w m g
theorem serve_lift {β τ : Type} {Y : Type} {RY : Y → Type} {h : (y : Oracle ⊕ Y) → τ → Prog Oracle Oracle.Ans (Two Oracle.Ans RY y × τ)}
    (e : ∀ z t, h (.inl z) t = (·, t) <$> call z) (p : Prog Oracle Oracle.Ans β) (t) :
    (p.via fun z => call (R := Two Oracle.Ans RY) (Sum.inl z)).serve h t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    show (Prog.ask (.inl x) fun r => (k r).via _).serve h t = _
    rw [Prog.serve, e]; exact congrArg (Prog.ask _) (funext ih)
theorem lift_answer {F : After J.late.Hist α} (x g t) : (real (lift P κ σ F) H).answer x (g, t) = (fun r => (r.1, r.2, t)) <$> F.answer x g :=
  (congrArg _ (serve_lift (fun _ _ => rfl) (F.answer x g) t)).trans (Functor.map_map ..)
theorem lift_last {F : After J.late.Hist α} (a g t) : (real (lift P κ σ F) H).last a (g, t) = F.last a g :=
  (congrArg _ (serve_lift (fun _ _ => rfl) (F.last a g) t)).trans ((Functor.map_map ..).trans (id_map _))
attribute [local irreducible] constants Own.host in
theorem reading_started {F : Opener κ σ P J.late.Hist α} (A : Adversary loads F Q H) :
    Own.reading L n A = OneKey.named (started L (real F H).init (Own.host J loads (real F H) Q L n) lastOne A) :=
  congrArg₂ Prog.via (funext fun y => by rcases y with (_ | _ | _) | _ | _ <;> rfl) rfl
variable [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] Own.reading Crossed.gated in
theorem real_answers {F : After J.late.Hist α} (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Sender J κ) Key)) : Own.real L n party G A =
    sample drawAll >>= fun w => (Crossed.gated party (Own.reading L n A)).via (answers party G w (one party G)) := by
  refine congrArg (_ >>= ·) (funext fun w => congrArg (Prog.via · _) (funext ?_))
  rintro ((y | _ | _ | _) | ⟨⟨s, b⟩, p, stored, x⟩) <;> rfl
omit [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] Own.reading Crossed.gated started OneKey.named in
theorem walk_played {F : Opener κ σ P J.late.Hist α} (A : Adversary loads F Q H) {o} (g : let w : Drawn κ σ := drawAll.support_nonempty.some
    Walk (still o) ((Crossed.gated party (Own.reading L n A)).via (Crossed.keyed J.prf J.flat (OnKem.half party G) w fun _ p => (w.2 p.slot).2)) () True ()) :
    Walk (still o) (played L n party G A) () True () := by
  have e (w : Drawn κ σ) : Crossed.keyed J.prf J.flat (OnKem.half party G) w (fun _ p => (w.2 p.slot).2) = answers party G w (one party G) := by
    funext y; rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
  dsimp only at g
  have i : (real F H).init = (F.init, (drawAll (κ := κ) (σ := σ)).support_nonempty.some) := rfl
  rw [e, reading_started, i] at g
  rw [played_eq]
  exact walk_sample (Set.Nonempty.some_mem _) g
end

attribute [local irreducible] constants Own.host in
theorem lifts : Lifts := fun T N C R J K₀ P κ σ _ _ _ party G H loads α F Q L n A Φ => by
  refine (derived_same Φ ?_).pr _
  rw [played_eq, real_answers, reading_started]
  refine .right _ fun w => ?_
  rw [gated_named, gated_named]
  refine .map (Prog.Same.serve ?_ _ _) _
  let ψ (g : (real (lift P κ σ F) H).S) : (real (lift P κ σ F) H).S := (g.1, w)
  refine .right _ fun s => ?_
  refine ((serve_alike (moved ψ) (host_keyed L n ψ (fun _ _ => rfl) s fun x g => ?_) (A ((), s))
    ((_, ((_, none, (real (lift P κ σ F) H).init), []), []), fun _ => none)).left _).trans (.of_eq ?_)
  · exact (lift_answer x g.1 w).trans (Eq.trans (by erw [Functor.map_map]; rfl) (congrArg _ (lift_answer x g.1 g.2)).symm)
  · rw [bind_map_left]
    refine congrArg _ (funext fun ⟨a, ⟨v, ⟨⟨m, o, g, t⟩, l⟩, e⟩, p⟩ => ?_)
    show _ <$> Prog.via _ (_ <$> _ <$> Prog.via _ ((real (lift P κ σ F) H).last a (g, w))) =
      _ <$> Prog.via _ (_ <$> _ <$> Prog.via _ ((real (lift P κ σ F) H).last a (g, t)))
    rw [lift_last, lift_last]; rfl

theorem reached : Reached := fun T N R J Q n h hQ hn hR => by
  obtain ⟨c, q⟩ := quiet
  refine ⟨fun _ _ => c, ?_⟩
  intro J
  have e (k x) : J.own k x = c := rfl
  clear_value J
  refine ⟨⟨fun _ _ => c, fun k x => (e k x).symm⟩, fun α K₀ P κ σ F _ _ _ party G H a p k m sure few ha _ hf => ⟨?_, ?_, fun y => ?_⟩⟩
  · let w : Drawn κ σ := drawAll.support_nonempty.some
    have hw : w ∈ (drawAll (κ := κ) (σ := σ)).support := Set.Nonempty.some_mem _
    have right (a) : κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2 :=
      not_not.1 ((mean_ind_eq_zero ..).1 ((fails a).trans (by rw [hf, ENNReal.ofReal_zero])) w hw)
    obtain ⟨v, U, m, all⟩ := exchanged (o := Links.Control.answers J c) (F₀ := OnKem.half party G) (F := J.prf) (hashed := J.flat) (w := w)
      (RM := Asking (face J (fun _ => True) (real F H) Q) J.engine) injective_id owners ha
      (H := fun | .inl _ => fun _ _ _ => False | .inr z => gateOn (Links.Control.answers J c) (OnKem.half party G) J.prf J.flat w party (.inl (.inr z)))
      fun _ _ _ _ => id
    have path := Joins.Control.core h hQ hn sure (u := ((U, False), ()))
      (h := gateOn (Links.Control.answers J c) (OnKem.half party G) J.prf J.flat w party)
      (k := fun p => pairKey (OnKem.half party G) w (Links.Control.named J, p) (a p.1 p.2) (a p.2 p.1)) q
      ⟨fun z => .ask _ () (.call rfl) (.ret _ _), fun b x i j l root => reads_pair right b
        (by simpa [sideOf, Links.Control.holding, held, l.le, l.not_gt] using all i j l.ne) (by simpa [sideOf, Links.Control.holding, held, l.le, l] using all j i l.ne') root⟩
      (exchange (sideOf J) a) v (m.mono fun z _ _ _ => by cases z <;> exact id)
    have g := (Walk.serve path).map fun r => r.1 ∧ ¬ r.2.2
    rw [show (True ∧ ¬ False) = True from eq_true ⟨trivial, id⟩] at g
    refine derived_pos e ?_
    exact walk_played ⟨0, 0⟩ n party G _ (Walk.via g)
  · exact Joins.Control.capped hR few (p := exchange (sideOf J) a) ((Prog.Calls.each fun i => Prog.Calls.each (a := 0) fun j => by
      exact .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).mono (by simp))
  · refine Prog.Calls.bind_le (p := exchange (sideOf J) a) (Prog.Calls.each fun i => Prog.Calls.each (a := 2) fun j => by
      exact .ite trivial ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      (fun _ => Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Joins.Control.calls_none _)) (le_of_eq (by ring))
end Graupel.Keygen.Links.Joins.OneKey.Control
