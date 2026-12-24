import MoulinHelped.Adaptive.Counted.Proof.Code.GameLMore
import MoulinHelped.Adaptive.Counted.Proof.DeltaPackedLast
import MoulinHelped.Adaptive.Counted.Proof.DeltaPackedOut
import MoulinHelped.Adaptive.Static.Proof.Packed.FlowAll
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
/-! # The move of the kept deal of a packed batch -/
open Common Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Delta
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
open MoulinHelped.Adaptive.Code.Early MoulinHelped.Adaptive.Code.PkDeal MoulinHelped.Adaptive.Code.Engine MoulinHelped.Adaptive.Packed MoulinHelped.Adaptive.Packed.Solve
variable {G : Setup}

theorem listed_made : Made 18000 fun g => ∀ (G : Setup) E β (t : Task G) (γ : ℕ → Broadcast G) n u₁ u₂, view t u₁ → common β (γ n) u₂ →
    Ev E (pair u₁ u₂) (listed t γ n) vals g (50 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β t γ n u₁ u₂ p q => ?_, ?_⟩
  · have := p.fair
    have : Has view t u₁ := ⟨p⟩
    have : Cost.Sub (seatOf t) cnt := ⟨fun _ _ u => sized_le (by decide) u.1⟩
    have a : Ev E (pair u₁ u₂) (γ n).list (sparse 0 vals) _ _ := (ev_snd q).place 2 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
    have h0 := a.keep fun w s => have : Has (sparse 0 vals) (γ n).list w := ⟨s⟩
      ev_quick (n := 2 ^ 22) ((dealers_subset t).trans p.ok.1) (by have := (dealers_card p.fair.ok p.ok).1; have := dealers_gt p.fair.ok p.ok; omega)
        (fun a _ => let ⟨_, _, _, u, _⟩ := s; (u a).2) (seekAs E (pair (pair u₁ u₂) w) ((t.dealers.toFinset.sort (· ≤ ·)).map fun a =>
          ((a, G.point a), (γ n).list a)) (many (Cost.both node cellsT) 128)) (seek E _ t.f) le_rfl
    exact (h0.caseOption (fun o : Option (ℕ → Vals) => o.getD 0 0) (Ev.blank (r := vals) (x := 0)) fun z => seek E _ (z.a 0)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem sumsAt_made : Made 600 fun g => ∀ (G : Setup) E β (r : Broadcast G) u, Has (common β) r u →
    Ev E u (fun e : Fin 6400 => (wide (skip (8 * e, 0) r.sum)).1) sums g (102 * 2 ^ 20) :=
  ⟨_, fun _ _ _ _ _ _ => Ev.le Ev.want (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The challenges and sums that the replies γ give. -/
def toldBy (t : Task G) (γ : ℕ → Broadcast G) : Told := let y := course t γ; (y.r₀, y.σ, y.τ₂, y.r₁, y.τ₄, y.r₂)
theorem ev_reply {E β v c m} {d : Transcript G} (h : Ev E v d (digest β) c m) (e : 2 ≤ β) (n : ℕ) (l : n ≤ 128) :
    Ev E v (d.reply n) (common β) (.comp (reply_made G).code (.pair c (.num n))) (m + 24 + 2 ^ 16 + 2) :=
  Early.use2 h ((ev_upto (l.trans (by decide))).as (r' := upto 128) fun _ p => ⟨p.1, l⟩) fun _ _ p p' => (reply_made G).spec E β d n _ _ e p p'
theorem toldBy_made (G : Setup) : Made 70000 fun g => ∀ E β (d : Transcript G) u₁ u₂, 2 ≤ β → view d.task u₁ → digest β d u₂ →
    Ev E (pair u₁ u₂) (toldBy d.task d.reply) told g (151 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun E β d u₁ u₂ e p q => ?_, ?_⟩
  · have l := fun n (h : n ≤ 128) => Early.use2 (ev_at' (E := E) (v := pair u₁ u₂) .fst 1 p) (ev_reply (ev_snd q) e n h) fun _ _ p p' =>
      listed_made.spec G E β d.task d.reply n _ _ p p'
    have s := fun n (h : n ≤ 128) => (ev_reply (ev_snd (E := E) (v := u₁) q) e n h).comp fun w p => sumsAt_made.spec G E β _ w ⟨p⟩
    have c := fun n (h : n ≤ 128) => (l n h).once (f := fun z => (wide z).1) fun z => seek E z.w (wide z.a).1
    exact (((l 12 (by decide)).once (f := fun z => (wide z, quad z 8)) fun z => seekAs E z.w (wide z.a, quad z.a 8) (Cost.both broad four)).keep
      (y := toldBy d.task d.reply) fun u p => ev_pair (ev_at' (.comp .fst .snd) 3 p.1) (ev_pair (ev_at' (.comp .snd .snd) 3 p.2)
        (ev_pair (s 13 (by decide)) (ev_pair (c 14 (by decide)) (ev_pair (s 15 (by decide)) (c 16 (by decide))))).inRound)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-- The move u of the first kept values, the move of the check's own values, and the move μ of the MAC keys and masks. -/
def joined (t : Task G) (y : Packed.Course) (u μ : Vals) : Vals := cat (mid t, 2816 * t.candidates) (cat (top t true, 2816 * t.candidates) u (ofP (flatten
  (closing (plan t).k2 (2 * (plan t).k1 + 2) y.r₂ (ends (c₅' t y (keptAs (cat (mid t, 2816 * t.candidates) u μ))) - ends (c₅' t y (keptAs 0))))))) μ
theorem solution_eq (t : Task G) (γ : ℕ → Broadcast G) (total : OutputShares) : solution t γ total true =
    blinded ((count t true).1 - 8, 2816 * t.candidates + t.macCount.2) (course t γ).r₀ (joined t (course t γ)
      (cut (top t true, 2816 * t.candidates) (outMove t γ total)) (cut t.macCount (total .macKeys))) := by
  have a : top t true ≤ mid t ∧ mid t + t.macCount.1 = (count t true).1 - 8 := by simp only [top, mid, count, if_true]; omega
  have o₁ (n) (l : top t true ≤ n) : (outMove t γ total n).1 = (total .macKeys (n - mid t)).1 := by
    have : rest t true + 2816 ≤ top t true := Nat.le_add_right ..
    simp only [outMove]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have o₂ (n) (l : 2816 * t.candidates ≤ n) : (outMove t γ total n).2 = (total .macKeys (n - 2816 * t.candidates)).2 := if_neg (not_lt.2 l)
  rw [solution, if_pos rfl, ← blinded_cut, ← blinded_cut _ _ (joined _ _ _ _), joined, show keptAs 0 = 0 from funext fun b => by cases b <;> rfl]
  generalize outMove t γ total = u at *
  rw [show keptAs _ = fun b : Bool => if b then (fun n => if n < top t true ∨ mid t ≤ n ∧ n < (count t true).1 - 8 then (u n).1 else 0) else 0 from
    funext fun b => by
      cases b; · rfl
      funext n; simp only [keptAs, cat, cut, if_true]; split_ifs <;> first | rfl | omega | exact (o₁ n (by omega)).symm]
  congr 1; funext n; simp only [cut, cat, withCheck]
  congr 1 <;> split_ifs <;> first | rfl | omega | exact o₁ n (by omega) | exact o₂ n (by omega)
theorem solve_made : Made (2 ^ 20) fun g => ∀ (G : Setup) E (x : Ctx G) γ z u μ u₁ u₂ u₃ u₄ u₅ u₆, pk x u₁ → x.i ∈ x.t.holders →
    Engine.lives (candidateOf x.t (γ 3)) u₂ → Cost.both vals vals ((γ 7).sum, (γ 11).word) u₃ → Has told z u₄ → Has (short (2 ^ 18)) u u₅ →
    Has vals μ u₆ → Ev E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆) (blinded ((count x.t true).1 - 8, 2816 * x.t.candidates + x.t.macCount.2) z.1
      (joined x.t (courseOf x.t γ z) u (cut x.t.macCount μ))) vals g (2 ^ 45) := by
  apply Exists.intro; refine ⟨fun G E x γ z u μ u₁ u₂ u₃ u₄ u₅ u₆ h₁ hi h₂ h₃ _ _ _ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have : Has pk x u₁ := ⟨h₁⟩
    let V := pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) u₆
    have e : mid x.t + x.t.macCount.1 ≤ Packed.place x.t true 11 := by
      have := place_mono x.t true (show 3 ≤ 11 by omega); rw [place_3] at this; simp only [mid, count, if_true] at this ⊢; omega
    have := rest_le F; have := F.K32; have := k2_le F; have := (seek E V (plan x.t).k1).most
    have h0 : Ev E V (top x.t true) (upto (2 ^ 18)) _ _ := (seek E V (rest x.t true + 2816 + 256 * x.t.attempts)).upto (by omega)
    have h0' : Ev E V (mid x.t) (upto (2 ^ 18)) _ _ := (seek E V ((count x.t true).1 - 8 - x.t.macCount.1)).upto (by simp only [count, if_true]; omega)
    have last := fun {y c m} (h : Ev E V y vals c m) (h' : ∀ n, Packed.place x.t true 11 ≤ n → (y n).1 = 0) => holder_vals (e := x.o.dither) hi h' ▸ Early.use4
      (Early.use4 (Ev.want (E := E) (v := V) (e := x.t) (r := view)) (seek E V x.i) (seek E V x.o.dither) h fun _ _ _ _ p₁ p₂ p₃ p₄ => holder_made.spec G E _ _ _ y _ _ _ _ p₁ p₂ p₃ p₄ h₁.ok.packed)
      (ev_at' (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 h₂) (ev_at' (.comp .snd (.comp .fst (.comp .fst .fst))) 7 h₃) (seek E V z)
      fun _ _ _ _ p₁ p₂ p₃ p₄ => last_made.spec G E ⟨x.t, x.i, holder x.i x.o.dither y⟩ γ z _ _ _ _ p₁ p₂ p₃ ⟨p₄⟩
    have h1 := (ev_pair (last (seekAs E V (cat (mid x.t, 2816 * x.t.candidates) u (cut x.t.macCount μ)) vals) fun n l => by
        simp only [cat, cut]; rw [if_neg (by omega), if_neg (by omega)])
      (last (Ev.blank (x := 0)) fun _ _ => rfl)).once (f := fun y => y.1 - y.2) fun y =>
        seekAs E y.w (y.a.1.1 - y.a.2.1, y.a.1.2.1 - y.a.2.2.1, y.a.1.2.2 - y.a.2.2.2) three
    have h2 := Early.use4 (seek E V (plan x.t).k2) (seekUp E V (2 * (plan x.t).k1 + 2) 4100) (seek E V z.2.2.2.2.2) h1 fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      closing_made.spec E _ _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h3 := hold (fun y => cat (mid x.t, 2816 * x.t.candidates) (cat (top x.t true, 2816 * x.t.candidates) u y) (cut x.t.macCount μ)) h2 fun y =>
      have := h0.inRound (s := y.w); have := h0'.inRound (s := y.w); seekAs E _ _ cellsT
    exact (Early.use3 (ev_pair (seekUp E V ((count x.t true).1 - 8) (3 * 2 ^ 20)) (seekUp E V (2816 * x.t.candidates + x.t.macCount.2) (2 ^ 18)))
      (seek E V z.1) h3 fun _ _ _ p₁ p₂ p₃ => blinded_made.spec E _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- A packed run that has passed its commit point has passed the test on reply 3. -/
theorem lives_le {d : Transcript G} (ok : Ok d.task) {i κ} (h : (d.task.plan.party d.task i).after d.gots = .done κ) :
    (lives d.task (d.reply 3)).length ≤ 32 := by
  obtain ⟨a, -, c⟩ := stages G d.task ok d.task.plan i d rfl
  have go : Goes d.task d.reply (min d.past.length 17) := by_contra fun g => by rw [c g] at h; cases h
  have n : 18 ≤ d.past.length := by_contra fun l => by
    obtain ⟨k, e⟩ := (a (by omega) (by rwa [min_eq_left (by omega)] at go)).1; rw [e] at h; cases h
  exact (lives_length (go 3 (by omega))).trans_le ok.facts.K32
theorem _root_.MoulinHelped.Adaptive.Code.deltaPacked (k : Kit G) : DeltaPacked k := by
  apply Exists.intro; refine ⟨fun E β π L D j S d w x u sc hx ⟨hk, q⟩ => ?_, ?_⟩
  · have ok : Ok d.task := ⟨L.ok.1, sc.said.1.2.1, hk⟩
    have F := ok.facts
    have hβ : 2 ≤ β := le_trans (by decide) L.large.1
    have l : 0 < (d.task.holders.sort (· ≤ ·)).length := by rw [length_sort]; have := F.keep; omega
    obtain ⟨_, _, -, done⟩ := sc.passed
    have a : Ev E (pair w u) d (digest β) (.comp (placeCode 3) .fst) _ := (ev_at' (y := ()) (p := fun _ s => s = w) .fst 1 rfl).place 3 fun _ e => e ▸ sc.said
    have h0 := (a.place (r' := task) 0 fun _ p => p.1).comp fun s p => (view_made k).spec E β π d.task s p
    have h1 := fun (s : Val) (p : view d.task s) =>
      have : Has view d.task s := ⟨p⟩
      have b := seek E (pair (pair w u) s) ((d.task.holders.sort (· ≤ ·))[0])
      have o : Ev E (pair (pair w u) s) S.own (atSeats d.task (holding d.task)) (.comp (placeCode 2) (.comp .fst .fst)) _ :=
        (ev_at' (y := ()) (p := fun _ s => s = w) (.comp .fst .fst) 3 rfl).place 2 fun _ e => e ▸ sc.crew
      Early.use4 (ev_snd p) b ((o.op .get b (r'' := holding d.task) fun _ _ g g' => ⟨g'.1.1 ▸ g _ g'.2, Nat.mul_le_mul_left 2 g'.1.2⟩).comp
          (c' := .comp .snd .snd) (m' := 3) fun _ p => ⟨_, _, rfl, p.2.2, le_rfl⟩)
        (Ev.blank (x := 0)) fun _ _ _ _ p₁ p₂ p₃ p₄ => holder_made.spec G E _ _ _ 0 _ _ _ _ p₁ p₂ p₃ p₄ hk
    have h2 := fun (y : Ctx G) (e : y.t = d.task) (hi : y.i ∈ y.t.holders) (s : Val) (p : pk y s) =>
      have a₁ : Ev E (pair (pair w u) s) y pk .snd 1 := ev_snd p
      have a₂ : Ev E (pair (pair w u) s) y.t view _ _ := Ev.want
      have r := fun n (l : n ≤ 128) => ev_reply (a.inRound (s := s)) hβ n l
      Early.use6 a₁ (Early.use2 a₂ (r 3 (by decide)) fun _ _ p p' => (live_made.spec G E β _ _ _ _ ⟨p⟩ ⟨p'⟩).as fun _ p => p.1)
        (ev_pair ((r 7 (by decide)).place (r' := vals) (y := (d.reply 7).sum) 0 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.1)
          ((r 11 (by decide)).place (r' := vals) (y := (d.reply 11).word) 1 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.1))
        (Early.use2 a₂ a.inRound fun _ _ p p' => (toldBy_made G).spec E β d _ _ hβ (e ▸ p) p')
        (Early.use3 a₁ (r 3 (by decide)) (ev_at' (.comp .snd .fst) 3 hx) fun _ _ _ p₁ p₂ p₃ => outMove_made.spec G E β y d.reply x _ _ _ p₁ p₂ p₃ (e ▸ lives_le ok done) q)
        (have : Has keep x u := ⟨hx⟩; seek E _ (x .macKeys))
        fun _ _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ p₆ => solve_made.spec G E y d.reply _ _ _ _ _ _ _ _ _ p₁ hi p₂ p₃ ⟨p₄⟩ ⟨p₅⟩ ⟨p₆⟩
    simp only [solution_eq]
    exact ((h0.keep h1).keep fun s p => h2 _ rfl ((mem_sort _).1 (List.getElem_mem l)) s p).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Delta
