import Sylvanite.Proof.Math.Passwords.RaidFreeMono
import Sylvanite.Proof.Math.Passwords.ToolsDraw2
/-! The raid on cells against the same game without the password. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Bounded)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak α β : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (π : Par) (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-- The game without the password. -/
noncomputable def fstep : ∀ q : AQ M, GS ef ob blank X →
    MA ef blank (SumR (SumR M.RE H) (SumR Op.Ans fun _ => List Leak) q × GS ef ob blank X)
  | .inr (.inl (.draw D)), s => if s.1.pw = none then pure ((), afterDraw π D [] [] s)
    else tstep ef ob blank hard S X ver shape rates π true false _ s
  | q, s => tstep ef ob blank hard S X ver shape rates π true false q s

def drawOf : AQ M → Option (PMF Bytes) | .inr (.inl (.draw D)) => some D | _ => none

variable {hard S X ver π shape rates}

theorem fstep_eq {z : AQ M} {s : GS ef ob blank X} (e : s.1.pw = none → ∀ D, z ≠ .inr (.inl (.draw D))) :
    fstep hard S X ver π shape rates z s = tstep ef ob blank hard S X ver shape rates π true false z s := by
  rcases z with _ | (_ | _ | _ | D | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> try rfl
  exact if_neg fun c => e c _ rfl

theorem ghost_plain {τ} (g : ∀ q : AQ M, τ → PMF (SumR (SumR M.RE H) (SumR Op.Ans fun _ => List Leak) q × τ)) {z s d}
    (e : d = none → ∀ D, z ≠ .inr (.inl (.draw D))) : ghost g drawOf z (s, d) = (g z s).map fun o => (o.1, o.2, d) := by
  rcases d with _ | d
  · rcases z with _ | (_ | _ | _ | D | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact (e rfl _ rfl).elim
  · unfold ghost; cases drawOf z <;> rfl

/-- The password is named or tested on the side that does not know it. -/
def Core (C : Ctx ef blank) (π : Par) (name : Option Bytes) (pw : PW) (s' : GS ef ob blank X) (d : PW) : Prop :=
  ∃ D w, d = some (D, w) ∧ pw = some (D, w) ∧ Dict π.g' π.p D ∧ w ∈ D.support ∧ s'.1.pw.map Prod.fst = some D ∧
    s'.aux.cand.card ≤ π.g ∧ (w ∈ name ∨ inp C w ∈ s'.aux.cand)

theorem free_lift {qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {w : M.E ⊕ Bytes → ℕ} (hA : Bounded A qH q w) (b : Bool)
    (name : α → Option Bytes) (ω : Fns O fun _ : Empty => Unit) :
    Lift (fun o o' => ((¬ o.2.1.aux.spent ∧ ∃ w ∈ name o.1, o.2.1.1.pw.map Prod.snd = some w) ∨ ¬ o.2.1.aux.Good) →
        Core (ctxOf ω q) π (name o'.1) o.2.1.1.pw o'.2.1.1 o'.2.2) (q * (q / 2 ^ 256))
      (A.run (Comp.compose (tstep ef ob blank hard S X ver shape rates π true b) (prodH (ctxOf ω q).g cellH))
        (({}, [], X.init, {}, {}), ctx0 ω q, []))
      (A.run (ghost (Comp.compose (fstep hard S X ver π shape rates) (prodH (ctxOf ω q).g cellH)) drawOf)
        ((({}, [], X.init, {}, {}), ctx0 ω q, []), none)) := by
  let C : Ctx ef blank := ctxOf ω q
  refine (run_lift_pair (w := wq) (v := wq) (ε := q / 2 ^ 256)
    (fun k s s' => ∃ m x d', m + k ≤ q ∧ (∀ e ∈ s'.2, x = inp C e.2 ∧ e.2 ∈ e.1.support) ∧
      GR (C := C) π s'.2 d' x [] m s s'.1)
    (fun (i : (PMF Bytes × Bytes) × Bool) s => s.1.1.pw = some i.1 ∧ (i.2 = false → s.1.aux.spent ∧ s.1.aux.Good))
    (fun i s' => s'.2 = some i.1 ∧ s'.1.1.1.pw.map Prod.fst = some i.1.1 ∧ (i.2 = true → Dict π.g' π.p i.1.1 ∧
      i.1.2 ∈ i.1.1.support ∧ s'.1.1.aux.cand.card ≤ π.g ∧ inp C i.1.2 ∈ s'.1.1.aux.cand))
    ?_ ?_ ?_ hA.2 hA.2 ⟨0, [], none, by simp, by simp, .init⟩).mono ?_ le_rfl
  · rintro i z s ⟨h1, h2⟩ _ ho
    simp only [Comp.compose] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨e1, e2⟩ := (mono_tstep b z (by rw [h1]; rfl)).run _ _ o ho'
    refine ⟨e1.trans h1, fun c => ⟨(e2.spent (h2 c).1).1, ?_⟩⟩
    have := (h2 c).2
    simp only [Aux.Good] at this ⊢
    rwa [e2.x, (e2.spent (h2 c).1).2]
  · rintro i z ⟨⟨s', t', L'⟩, d⟩ ⟨h1, h2, h3⟩ _ ho
    have hs : s'.1.pw.isSome := by simpa using congrArg Option.isSome h2
    rw [ghost_plain _ fun c => by cases c.symm.trans h1] at ho
    obtain ⟨_, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    simp only [Comp.compose] at ho'
    rw [fstep_eq fun c => by rw [c] at hs; cases hs] at ho'
    obtain ⟨o, ho'', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho'
    obtain ⟨e1, e2⟩ := (mono_tstep false z hs).run _ _ o ho''
    exact ⟨h1, (congrArg _ e1).trans h2, fun c => ⟨(h3 c).1, (h3 c).2.1, e2.card (h3 c).2.2.1, e2.sub (h3 c).2.2.2⟩⟩
  · rintro z k s ⟨⟨s', t', L'⟩, d⟩ ⟨m, x, d', hm, hx, h⟩
    have h1 : s'.1.pw = d' := by have := h.1.eq; dsimp only at this; rw [this]
    by_cases e : d = none → ∀ D, z ≠ .inr (.inl (.draw D))
    · rw [ghost_plain _ e]
      simp only [Comp.compose]
      rw [fstep_eq fun c => e (by have := h.1.law; rw [h1.symm.trans c] at this; simpa using this), PMF.map_comp]
      refine .map_iff ((tstep_lift h (.inr (by decide)) b false z e (by change _ ≤ q; omega)).mono ?_ le_rfl)
      rintro o o' (e | ⟨-, hd, e1, e2, ⟨_, _, _, ha⟩, e3⟩)
      · exact .inr ⟨e.1, _, x, d', by omega, hx, e.2⟩
      obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 hd
      obtain ⟨rfl, hw⟩ := hx _ rfl
      have hl : o'.1.2.1.pw.map Prod.fst = some i.1 := by rw [e2]; exact h.1.law.symm
      have hc : o'.1.2.aux.cand = o.1.2.aux.cand := by obtain ⟨_, e⟩ := ha.eq; rw [e]; rfl
      by_cases c : inp C i.2 ∈ o.1.2.aux.cand
      · refine .inl ⟨(i, true), ⟨e1, by simp⟩, rfl, hl, fun _ => ⟨?_, hw, hc ▸ ha.card, hc ▸ c⟩⟩
        by_contra n
        have := (ha.bad ⟨_, rfl, n⟩).2
        simp [Aux.cand, this.1, this.2] at c
      · exact .inl ⟨(i, false), ⟨e1, fun _ => ⟨e3.resolve_left c, by rw [Aux.Good, ha.x]; exact c⟩⟩, rfl, hl, by simp⟩
    · simp only [not_forall, not_not] at e
      obtain ⟨rfl, D, rfl⟩ := e
      obtain rfl : d' = none := by simpa using h.1.law.symm
      simp only [ghost, drawOf, Comp.compose, fstep, h1, if_true]
      change Lift _ _ (PMF.map _ (C.run _ s.2.1 s.2.2)) _
      rw [run_draw h.1.pw]
      erw [Comp.run_pure]
      simp only [PMF.pure_map, PMF.map_comp]
      refine .of_map _ _ _ (fun w hw => .inr ⟨trivial, m + 1, _, _, by simp [wq] at hm; omega, ?_, h.draw D w [] _ _⟩) _
      rintro _ ⟨⟩; exact ⟨rfl, hw⟩
  · rintro ⟨r, s, _⟩ ⟨_, ⟨s', t', L'⟩, d⟩ (⟨⟨⟨D, w⟩, _ | _⟩, ⟨h1, h2⟩, h3, h4, h5⟩ | ⟨⟨⟩, _, _, x, d', -, hx, hs, ⟨-, -, -, ha⟩, -⟩) e
    · exact (e.elim (fun e => e.1 (h2 rfl).1) fun e => e (h2 rfl).2).elim
    · exact ⟨D, w, h3, h1, (h5 rfl).1, (h5 rfl).2.1, h4, (h5 rfl).2.2.1, .inr (h5 rfl).2.2.2⟩
    dsimp only [GS.aux, unsec, frOf] at hx hs ha e ⊢
    have hc : s'.aux.cand = s.2.2.2.2.cand := by
      obtain ⟨_, e⟩ := ha.eq
      exact (congrArg Aux.cand e :)
    have hne : ¬ s.2.2.2.2.Good → ¬ (s.2.2.2.2.used = [] ∧ s.2.2.2.2.tried = []) := fun g u =>
      g (by simp [Aux.Good, Aux.cand, u.1, u.2])
    obtain ⟨⟨D, w⟩, rfl⟩ : ∃ e, d = some e := by
      refine Option.ne_none_iff_exists'.1 fun c => e.elim ?_ fun g => hne g (ha.pre c)
      rintro ⟨-, _, -, e⟩; rw [hs.pw, c] at e; cases e
    obtain ⟨rfl, hw⟩ := hx _ rfl
    refine ⟨D, w, rfl, hs.pw, ?_, hw, by rw [hs.eq]; exact hs.law.symm, hc ▸ ha.card, e.imp ?_ fun g => hc ▸ ?_⟩
    · by_contra c
      have := ha.bad ⟨_, rfl, c⟩
      exact e.elim (fun e => e.1 this.1) fun g => hne g this.2
    · rintro ⟨-, u, hu, e⟩; rw [hs.pw] at e; cases e; exact hu
    · have := ha.x
      dsimp only [fr] at this
      simpa [Aux.Good, this] using g

end Sylvanite.Pw.Raid
