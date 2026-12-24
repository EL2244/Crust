import MoulinHelped.Proof.Fast.GapRuleAll
noncomputable section
namespace MoulinHelped.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Brief (Trail Caller Ruled Fits)
variable {G : Setup} {α β : Type} {g : Oracles} {w w' : World G} {s s' : State G} {ds : List (Due G)} {z : Bool} {l : Trail G}
  {P : Trail G → Brief.Ask G → Prop} {c : ℕ} {a a' : OnlineRun G}

/-- One move of Rules. -/
theorem rules_step (fronts : Fronts) (firsts : Firsts) (kept : Kept') (hG : G.Ok) {aim : Aim G} (bare : z → Bare aim) (x : Move G) (y₀ : St G)
    (l : Trail G) (inv : Inv g z y₀ l) : Obeys (Both G) (move g z aim x y₀) l fun r => Inv g z r.2 := by
  obtain ⟨w, s, b⟩ := y₀
  intro y hy
  cases b with
  | true =>
    cases y with
    | said r w' => exact .inl rfl
    | late y f =>
      simp only [rest, if_true]
      intro r hr
      obtain ⟨_, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      exact .inl rfl
    | pass w' a κ f =>
      simp only [rest]
      cases a.transcript.sid with
      | none => exact .inl rfl
      | some I =>
        simp only [Option.elim, true_or, if_true]
        split_ifs
        · exact fun r hr => .inl (lost_enters f rfl r hr)
        · intro r hr
          obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          have := first_cases aim w' a κ I _ v hv
          refine .inl (lost_enters f ?_ r hr)
          split_ifs at this
          exacts [congrArg (·.2) this.1, this]
  | false =>
  obtain ⟨ds, W, R⟩ := inv.resolve_left nofun
  obtain ⟨k1, k2, -, -⟩ := (kept G g hG).2 w s ds W
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w' => exact .inr ⟨ds, k1 w' fr.1 fr.2.1, Up.crowds_congr fr.2.1.passed ds ▸ R⟩
  | late y f =>
    simp only [rest, Bool.false_eq_true, if_false]
    refine obeys_map _ _ _ ?_
    have mono {γ : Type} {Q Q' : γ → Trail G → Prop} (h : ∀ r l, Q r l → Q' r l) (p : Caller G γ) :
        ∀ l, Obeys (Both G) p l Q → Obeys (Both G) p l Q' := by
      induction p with
      | ret a => exact h a
      | draw p k ih => exact fun l o y hy => ih y l (o y hy)
      | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
    exact mono (fun _ _ => .inr) _ _ (good_late hG kept W R y)
  | pass w' a κ f =>
    obtain ⟨I, ps⟩ := fr
    have rd := k2 w' a κ I ps
    have sane := ps.sane
    have cc := Up.crowds_congr ps.grows.passed ds
    simp only [rest, ps.run.2.2, Option.elim, ps.grows.passed]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at rd ⊢
      exact good_enters hG kept (cc ▸ R) f rd false
    rw [if_neg c] at rd sane ⊢
    by_cases sd : w'.Sound Task.plan a.transcript
    swap
    · rw [if_pos (.inr sd)]
      intro r hr
      obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      have := first_cases aim w' a κ I _ v hv
      rw [if_neg sd] at this
      exact .inl (lost_enters f this r hr)
    rw [if_neg (not_or.2 ⟨nofun, not_not.2 sd⟩)]
    have owes : w'.Owes ds := by
      unfold World.Owes; rw [ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    have len : ds.length = w'.committed.length := owes.length_eq
    obtain ⟨-, lt, ix, -⟩ := firsts G w' ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    rw [← ps.grows.passed, ← len]
    refine ⟨⟨⟨len ▸ lt, fun y m => lt_irrefl _ ((R.opens _).1 ⟨y, m⟩)⟩, trivial⟩, fun r _ v hv => ?_⟩
    obtain ⟨⟨w₁, y₁⟩, h1, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    have := first_cases aim w' a κ I _ _ h1
    rw [if_pos sd] at this
    obtain ⟨rfl, h2⟩ : y₁ = (s, false) ∧ _ := this
    obtain ⟨o, ho, π, rfl⟩ : ∃ o ∈ (aim w' a κ).support, ∃ π, w₁ = w'.with I (w'.added a κ o π) := h2 ix
    have rd' := rd sd o π 0
    rw [show (fun j => Pi.single .wideMask ((0 : Party G → MoulinMajority.Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
      add_zero] at rd'
    have cr := Up.crowds_with len I (w'.added a κ o π) (w'.due a κ s)
    refine good_enters hG kept ⟨fun no => ?_, fun x b m => ?_, fun j d m => ?_, R.extra, fun hz C hC hb => ?_⟩ f rd' false v hv
    · rw [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq, ← R.opens]
      simp only [List.mem_cons, Prod.mk.injEq, Sum.inl.injEq, exists_or, exists_and_left, exists_eq, and_true, or_comm]
    · obtain ⟨h3, C, hC, h4⟩ := R.sends x b ((List.mem_cons.1 m).resolve_left nofun)
      refine ⟨h3, C, ?_, h4⟩
      rw [cr, cc, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1]; exact hC
    · obtain ⟨x, b, m, e⟩ := R.marks j d m
      exact ⟨x, b, List.mem_cons_of_mem _ m, e⟩
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
      have ok := rd'.well.tidy.ok hn
      rw [cr, cc] at hC
      rcases List.mem_append.1 hC with hC | hC
      · exact R.bare hz C hC hb
      · obtain ⟨b1, b2⟩ := tot_guard hG len o π C (List.mem_singleton.1 hC) ok hb
        exact b2.trans (bare hz w' a κ b1 o ho)
end MoulinHelped.Gap
