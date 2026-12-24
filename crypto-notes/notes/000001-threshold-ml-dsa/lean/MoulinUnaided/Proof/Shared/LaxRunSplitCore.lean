import Moulin.Proof.Engine.EndCountBuilt
import Moulin.Proof.Engine.EndCountMember
import MoulinUnaided.Proof.Shared.LaxRedrawDefs
import MoulinUnaided.Proof.Shared.RedrawDefs
open _root_.Common Moulin.Base Moulin.Engine MoulinUnaided.Engine.Shared.Redraw
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax
open Classical Finset Moulin.Engine.Redraw MoulinUnaided.Engine.Shared.Redraw MoulinUnaided.Engine.Shared.Redraw.Lax
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G}
  {π : Moulin.Engine.Task G → Trapdoor G} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop} {i : ℕ} {w : World G}

theorem flows_support (h : Network G σ) (p : PartyProg G β) (hp : End.cost End.price p ≠ ⊤) (s : σ) :
    (flows false h p s).support ⊆ (flows true h p s).support := by
  induction p generalizing s with
  | ret b => exact subset_rfl
  | coin n k ih =>
    intro r hr
    obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ih c (ne_top_of_le_ne_top hp (le_iSup (fun c => End.cost _ (k c)) c)) s hr⟩
  | ask x k ih =>
    intro r hr
    cases x with
    | draw l =>
      obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hp
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      refine (PMF.mem_support_bind_iff _ _ _).2
        ⟨z, fun e => hz ?_, ih z (ne_top_of_le_ne_top h2 (le_iSup (fun z => End.cost _ (k z)) z)) s hr⟩
      simpa [e] using End.built.1 l h1 z
    | send m =>
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact (PMF.mem_support_bind_iff _ _ _).2
        ⟨y, hy, ih y.1 (ne_top_of_le_ne_top hp (le_iSup (fun y => End.cost _ (k y)) y.1)) y.2 hr⟩
theorem drawn_support (D : Scene G) (j : Party G) (exact : Bool) : (lawD exact (drawn j)).support ⊆ (lawD true (drawn j)).support := by
  cases exact
  · have h : End.cost End.price (drawn j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_self_add.trans ((End.counts _ G D j).trans End.built.2))
    intro x hx
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, flows_support _ _ h _ hr, e⟩
  · exact subset_rfl

variable (ρ S π) in
abbrev plain (i : ℕ) (b : Bool) : Mode F := hybrid ρ S π i (some fun D => D.party) b
variable (F ρ S π) in
abbrev Met (w : World G) : Prop := Reach ρ S (Redraw.mode (F := F) ρ S π ρ.nb 0 false) w
theorem Met.moves {b x w'} (h : Met F ρ S π w) (hm : Moves ρ S (plain (F := F) ρ S π i b) x w w') : Met F ρ S π w' := by
  refine h.step (x := x) ?_
  cases hm with
  | stay => exact .stay _ _
  | @start _ j t x y h1 h2 h3 =>
    have hc := h1.2.2.1
    have e : (plain (F := F) ρ S π i b).steps ρ (S t) w.runs.length j t x =
        (Redraw.mode (F := F) ρ S π ρ.nb 0 false).steps ρ (S t) w.runs.length j t x := by
      by_cases hi : w.runs.length = i
      · simp [Mode.steps, hybrid, Option.filter, hi, (hi ▸ hc).ne]
      · simp [Mode.steps, hybrid, Option.filter, hc.ne, hi]
    refine .start h1 ?_ (e ▸ h3)
    by_cases hh : (honest t.old).head? = some j
    · simpa [hh, hybrid, hc] using drawn_support (scene ρ noStr t) j _ h2
    · simpa [hh] using h2
  | reply h1 h2 h3 h4 h5 => exact .reply h1 h2 h3 h4 h5
  | refuse h1 h2 => exact .refuse h1 h2
  | audit h1 h2 => exact .audit h1 h2
  | four h1 h2 h3 h4 => exact .four h1 h2 h3 h4
  | pass h1 h2 h3 h4 h5 => exact .pass h1 h2 h3 h4 h5

variable (C : Lax.Ctx ρ H U clean takes)
  (hbox : ∀ w c a v, Met F ρ S π w → AtGate w c a → Tame H U clean (w.finalCall ρ (S a.dg.1) a v))
include C
theorem tame_text (c : ℕ) (a : Run G) (v : F.W) : Tame H U clean ((real ρ).pass w c a v) := by
  change Tame H U clean ((w.entry ρ noStr a).elim _ _)
  cases w.entry ρ noStr a with
  | none => exact .pure C _
  | some e => intro z; rw [Option.elim_some, lawU_enter, lawU_enter]; exact C.law.enter v e z
include hbox
theorem tame_plain (b : Bool) (h : Met F ρ S π w) (x : Move F) : Tame H U clean (answer ρ S (plain ρ S π i b) x w) := by
  cases x with
  | base x =>
    rw [answer_base]; simp only [Moulin.Engine.answer]
    split
    next hx => exact (tame_base C hx).map C _
    next => exact .pure C _
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ S _ hs]
      exact (tame_advance C _ _).bind fun | .inl _ => tame_settle C _ _ _ _ _ | .inr _ => .pure C _
    · rw [answer_start_not ρ S _ hs]; exact .pure C _
  | reply c r held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ S _ r held off hi]; exact .pure C _
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ S _ r held off ha hw]
    split
    · refine Tame.bind ?_ fun _ => tame_settle C _ _ _ _ _
      unfold World.fourFor
      split
      exacts [tame_four C _ _ _, .pure C _]
    · exact .pure C _
  | coin e d =>
    by_cases he : Early w e d
    · rw [answer_early ρ S _ he]; exact .pure C _
    rw [answer_late ρ S _ (x := .coin e d) he]
    simp only [Moulin.Engine.answer]
    split_ifs
    exacts [(tame_four C _ _ _).map C _, .pure C _, .pure C _]
  | pass c v =>
    rw [answer_gate]
    cases ha : w.runs[c]? with
    | none => simp only [Moulin.Engine.answer, ha]; exact .pure C _
    | some a =>
      simp only [Moulin.Engine.answer, ha]
      split
      next h1 =>
        refine Tame.map C ?_ _
        simp only [hybrid]
        split
        exacts [hbox w c a v h ⟨ha, h1.1, h1.2.1, h1.2.2.2⟩, tame_text C c a v]
      next => exact .pure C _
  | audit c => exact .pure C _
  | look => exact .pure C _
theorem earns_same {φ : Payoff U α} (hφ : ∀ f w u, φ f w (clean u) = φ f w u) (b : Bool) (A : Att F α) (h : Met F ρ S π w)
    {u u' : U.σ} (hu : Redraw.Lax.Same clean u u') :
    earns H U ρ S (plain ρ S π i b) φ A w u = earns H U ρ S (plain ρ S π i b) φ A w u' := by
  induction A generalizing w u u' with
  | ret f => rw [earns_ret, earns_ret, ← hφ f w u, ← hφ f w u', hu]
  | coin n k ih => rw [earns_coin, earns_coin]; exact congrArg _ (funext fun c => ih c h hu)
  | ask x K ih =>
    rw [earns_ask, earns_ask]
    refine (tame_plain C hbox b h x).joint hu _ _ fun r hr r' _ e => ?_
    rw [← e.1]
    exact ih _ (h.moves (moves_of_law hr)) e.2
omit hbox in
theorem gate_cases (w : World G) (c : ℕ) (a : Run G) (v : F.W) (u : U.σ) :
    lawU H U ((real ρ).pass w c a v) u = .pure (none, u) ∧
      (∀ r ∈ (lawU H U (w.finalCall ρ (S a.dg.1) a v) u).support, r.1 = none ∧ Redraw.Lax.Same clean u r.2) ∨
      ∀ r ∈ (lawU H U ((real ρ).pass w c a v) u).support, r.1.isSome := by
  have stay {p : Mid F (Option F.T)} (e : p = pure none) : ∀ r ∈ (lawU H U p u).support, r.1 = none ∧ Redraw.Lax.Same clean u r.2 := by
    intro r hr
    rw [e, lawU_pure, PMF.mem_support_pure_iff] at hr
    rw [hr]; exact ⟨rfl, rfl⟩
  cases hk : a.kept with
  | none => exact .inl ⟨by simp only [real, Moulin.Engine.real, World.entry, hk]; rfl, stay (by simp only [World.finalCall, hk])⟩
  | some kept =>
    cases ho : kept.out with
    | none => exact .inl ⟨by simp only [real, Moulin.Engine.real, World.entry, hk, Option.bind_eq_bind, Option.bind_some, ho]; rfl,
        stay (by simp only [World.finalCall, hk, ho])⟩
    | some o =>
      obtain ⟨e, he, ht⟩ : ∃ e, w.entry ρ noStr a = some e ∧ e.t = a.dg.1 :=
        ⟨_, by simp only [World.entry, hk, Option.bind_eq_bind, Option.bind_some, ho]; rfl, rfl⟩
      have e0 : lawU H U ((real ρ).pass w c a v) u = distM H (U.enter v e u) := by
        simp only [real, Moulin.Engine.real, he]; exact lawU_enter H U v e u
      rw [e0]
      by_cases hf : takes e.t u
      · exact .inr ((C.law.fits v e u).2 hf)
      · refine .inl ⟨(C.law.fits v e u).1 hf, fun r hr => ?_⟩
        simp only [World.finalCall, hk, ho, lawU_inTop] at hr
        have := (PMF.mem_support_map_iff (wash clean) _ _).2 ⟨r, hr, rfl⟩
        rw [show PMF.map (wash clean) _ = _ from C.law.refuse _ _ _ _ _ (ht ▸ hf :), PMF.mem_support_pure_iff] at this
        exact Prod.mk.inj this
theorem unpassed_le {event : α → U.σ → Prop} (he : ∀ f u, event f (clean u) ↔ event f u) (A : Att F α) (h : Met F ρ S π w)
    (u : U.σ) : earns H U ρ S (plain ρ S π i false) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u ≤
      earns H U ρ S (plain ρ S π i true) (fun f w u => if event f u ∧ i ∉ w.passed then 1 else 0) A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret]
  | coin n k ih => rw [earns_coin, earns_coin]; exact mean_mono _ fun c _ => ih c h u
  | ask x K ih =>
    rw [earns_ask, earns_ask]
    by_cases e : answer ρ S (plain ρ S π i false) x w = answer ρ S (plain ρ S π i true) x w
    · rw [show lawMove H U ρ S (plain ρ S π i true) x w u = lawMove H U ρ S (plain ρ S π i false) x w u from
        congrArg (lawU H U · u) e.symm]
      exact mean_mono _ fun r hr => ih _ (h.moves (moves_of_law hr)) _
    cases x with
    | pass c v =>
      obtain rfl : c = i := by_contra fun hc => e (by
        have e' (a : Run G) : (plain (F := F) ρ S π i false).pass w c a v = (plain ρ S π i true).pass w c a v := by
          simp only [hybrid, hc, false_and]
        rw [answer_gate, answer_gate]
        simp only [Moulin.Engine.answer, e'])
      cases ha : w.runs[c]? with
      | none => exact (e (by rw [answer_gate, answer_gate]; simp only [Moulin.Engine.answer, ha])).elim
      | some a =>
        have h1 : a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg := by_contra fun h1 =>
          e (by rw [answer_gate, answer_gate]; simp only [Moulin.Engine.answer, ha, if_neg h1])
        have e0 : (plain (F := F) ρ S π c false).pass w c a v = (real ρ).pass w c a v := by simp [hybrid]
        have e1 : (plain (F := F) ρ S π c true).pass w c a v = w.finalCall ρ (S a.dg.1) a v := by simp [hybrid]
        rw [lawMove, lawMove, answer_gate, answer_gate]
        simp only [Moulin.Engine.answer, ha, if_pos h1, lawU_map, mean_map, e0, e1]
        obtain ⟨h2, h3⟩ | h2 := gate_cases (S := S) C w c a v u
        · rw [h2, mean_pure, ← mean_const (lawU H U (w.finalCall ρ (S a.dg.1) a v) u) (earns ..)]
          refine mean_mono _ fun r hr => ?_
          rw [(h3 r hr).1]
          exact (earns_same C hbox (fun f w u => by simp only [he]) false _ h (h3 r hr).2).le.trans (ih _ h _)
        · refine (mean_le _ fun r hr => ?_).trans zero_le
          refine earns_le (I := fun w => c ∈ w.passed) (fun x w w' h hm => hm.grows.passed.subset h)
            (fun f w u h => (if_neg fun h' => h'.2 h).le) _ (by simp [h2 r hr]) _
    | coin => exact (e (answer_congr ρ S _ rfl)).elim
    | _ => exact (e rfl).elim
end MoulinUnaided.Engine.Shared.Lax
