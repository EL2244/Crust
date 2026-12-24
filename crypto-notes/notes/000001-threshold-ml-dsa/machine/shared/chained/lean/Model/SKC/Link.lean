import Model.SKC.Walk
import Model.SKC.Event
import Model.SK.Levels
import Model.SR.EnB
namespace E2E.SKC
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SK E2E.SR
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {b b' : ISt K} {rid rid' th : Y}

inductive Desc (b : ISt K) (rid : Y) : Y → Prop
  | first {nl rc th} : N.Tab b (.first rid nl rc) th → Desc b rid th
  | view {t a th} : Desc b rid t → N.Tab b (.view t a) th → Desc b rid th
theorem Desc.aft (h : Desc b rid th) (g : N.Aft b b') : Desc b' rid th := by
  induction h with
  | first a => exact .first (g.tab _ _ a)
  | view _ a ih => exact .view ih (g.tab _ _ a)
theorem Desc.inj (I : N.Inv b) (h : Desc b rid th) (h' : Desc b rid' th) : rid = rid' := by
  induction h with
  | first a => cases h' with
    | first a' => cases I.pinj _ _ _ a a'; rfl
    | view _ a' => cases I.pinj _ _ _ a a'
  | view _ a ih => cases h' with
    | first a' => cases I.pinj _ _ _ a a'
    | view d a' => cases I.pinj _ _ _ a a'; exact ih d
theorem tab_of {q y} (h : Hs x q y) : N.Tab x.1 q y := let ⟨v, a, e⟩ := h; ⟨v, N.look_mem a, e⟩
theorem desc_chain {U hd cs} (h : Chain x U rid hd cs th) : Desc x.1 rid th := by
  induction h with
  | first _ a _ _ e => exact .view (.first (tab_of a)) (tab_of e)
  | view _ _ e ih => exact .view ih (tab_of e)
theorem desc_chainB {U hd cs} (h : ChainB x U rid hd cs th) : Desc x.1 rid th := let ⟨_, _, _, _, k⟩ := h; desc_chain k
def From (b : ISt K) (hd : Head) (rid th : Y) : Prop := (∃ nm nl, N.Tab b (.rid hd nm nl) rid) ∧ Desc b rid th
theorem from_core (H : RInv c s x σ z) {P u ρ} (co : Core c s x P u ρ) : From x.1 P.hd ρ.rid P.th := by
  have sy := H.inv.toInv0.says co
  obtain ⟨_, _, ns, t, a, _, _, f, _, e⟩ := sy.rid
  refine ⟨⟨_, _, tab_of a⟩, ?_⟩
  by_cases n : csOf P = []
  · exact e n ▸ .first (tab_of f)
  · have := sy.chain n
    split at this
    · exact desc_chainB this
    · exact desc_chain this
theorem From.inj (I : N.Inv b) {hd hd'} (h : From b hd rid th) (h' : From b hd' rid' th) : rid = rid' ∧ hd = hd' := by
  obtain rfl := h.2.inj I h'.2
  obtain ⟨_, _, a⟩ := h.1; obtain ⟨_, _, a'⟩ := h'.1
  cases I.pinj _ _ _ a a'; exact ⟨rfl, rfl⟩

structure Link (s : RWorld K) (b : ISt K) : Prop where
  inv : N.Inv b
  tag : ∀ hd rid i n th, .tagged hd rid i n th ∈ s.log → From b hd rid th
  disk : ∀ p, ∀ d ∈ s.disk p, ∃ hd rid i n, .tagged hd rid i n d.name ∈ s.log ∧ .wrote hd p d.key ∈ s.log
theorem Link.init : Link ({} : RWorld K) ({} : ISt K) :=
  ⟨⟨fun _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ _ ⟨_, m, _⟩ => (nomatch m),
    fun _ _ _ _ _ _ _ ⟨_, m, _⟩ => nomatch m⟩, fun _ _ _ _ _ m => (nomatch m), fun _ _ m => nomatch m⟩
theorem hr_supp {Q A α τ : Type} {st : Step τ Q A} {p : α → τ → Prop} {T : Prog Q A α} {v : τ} (h : N.Hr st p T v) {r : α × τ}
    (hr : (T.run st v).Supp r) : p r.1 r.2 := by
  induction T generalizing v with
  | ret a => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, hu, hr⟩ := supp_bind hr; exact ih u.1 (h u hu) hr
  | coin d f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u (h u) hr
def Moved (s : RWorld K) (x : SB K) (t : RWorld K) (y : SB K) : Prop := N.Aft x.1 y.1 ∧ New s t ∧ s.log ⊆ t.log
theorem post_moved (q : RCmd K) (L : Link s x.1) : Post c (rctrl c.U c.cap c.E c.np c.named s q) x fun r y => Moved s x r.2 y := fun r hr => by
  have a := hr_supp (N.ctrl_hr (U := c.U) (named := c.named) (cd := c.cd) (nk := c.nk) (cm := c.cm) (kem := true) (real := false) (σ := x)
    c.cap c.E c.np L.inv s q) hr
  have b := En.all_supp (nw_step (U := c.U) (cap := c.cap) (E := c.E) c.np c.named (s.wake q) q) hr
  have d := (SK.L.Eff.grow (En.all_supp (SK.L.rctrl_all c.U c.cap c.E c.np c.named s q) hr)).2
  obtain ⟨_, _, e⟩ := N.wake_eq s q
  rw [e] at b d
  exact ⟨a.1, b, d⟩
theorem Link.step {t : RWorld K} {y : SB K} (L : Link s x.1) (M : Moved s x t y) (H : RInv c t y σ z) : Link t y.1 := by
  obtain ⟨af, nw, lg⟩ := M
  refine ⟨af.inv, fun hd rid i n th m => ?_, fun p d m => ?_⟩
  · rcases nw.1 _ _ _ _ _ m with o | ⟨P, hP, rfl, a, rfl, dd, e⟩
    · obtain ⟨⟨_, _, u⟩, v⟩ := L.tag _ _ _ _ _ o
      exact ⟨⟨_, _, af.tab _ _ u⟩, v.aft af⟩
    · have pi := H.procs P hP
      obtain ⟨P₀, u, ρ, co, rfl, _, _, eq⟩ := pi.live rid a dd
        (e.elim (fun g => Bool.eq_false_iff.2 fun w => g (pi.dead_t w)) id)
      have f := from_core H co
      rcases eq with rfl | ⟨⟨_, _, _, _, _, _, ch, e⟩, _⟩
      · exact f
      · exact ⟨by rw [e]; exact f.1, desc_chainB ch⟩
  · rcases nw.2 p d m with o | o
    · obtain ⟨hd, rid, i, n, a, b⟩ := L.disk p d o; exact ⟨hd, rid, i, n, lg a, lg b⟩
    · exact o

end E2E.SKC
