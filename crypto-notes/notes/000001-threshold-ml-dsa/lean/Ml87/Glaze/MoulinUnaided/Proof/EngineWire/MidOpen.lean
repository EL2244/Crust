import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidHear
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidLate
-- A copy of `MoulinUnaided.Proof.EngineWire.MidOpen`, cut to what is used here, with no constant changed.
/-! # The opening that goes with an echo -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
  {c k : ℕ} {a b : Run G} {r : Seen G × World G} {τ : Tag G}
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod

theorem TriS.ite {β' γ' : Type} {U : Coins G → St K Γ} {c : Prop} [Decidable c] {p q : Code K.face Γ β} {p' q' : Code K.face Γ γ}
    {Q : β → γ → St K Γ → Prop} {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop}
    (h : TriS ρ s L U (if c then p else q) (if c then p' else q') Q) (hf : ∀ a b u', Q a b u' → Tri ρ s L u' (f a) (f' b) Q') :
    TriS ρ s L U (if c then p >>= f else q >>= f) (if c then p' >>= f' else q' >>= f') Q' := by
  split_ifs at h ⊢ <;> exact h.bind hf
theorem TriS.map {β' γ' : Type} {U : Coins G → St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {f : β → β'} {f' : γ → γ'}
    {Q : β' → γ' → St K Γ → Prop} (h : TriS ρ s L U p p' fun a b => Q (f a) (f' b)) : TriS ρ s L U (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ q => .pure q
theorem TriS.mono {U : Coins G → St K Γ} {p : Code K.face Γ β} {p' : Code K.face Γ γ} {Q Q' : β → γ → St K Γ → Prop}
    (h : TriS ρ s L U p p' Q) (hQ : ∀ a b u', Q a b u' → Q' a b u') : TriS ρ s L U p p' Q' :=
  Cp.mono h fun _ _ ⟨u', a, b, q⟩ => ⟨u', a, b, hQ _ _ _ q⟩
/-- The state after the opening. -/
def Head (u : St K Γ) (D : Desk G) (c : ℕ) (a : Run G) (r : Seen G × World G) (τ : Tag G) (u' : St K Γ) : Prop :=
  ∃ y, let t := recoin a.Leads y τ; u'.w.runs = r.2.runs ∧ u'.w.tags = t :: u.w.tags ∧ u'.own = update u.own c (τ.dealing a.party) ∧
    u'.tags = u.tags ∧ u'.seals = u.seals ∧ u'.cr.length ≤ u.cr.length + 1 ∧
    (Still (u.core D) (u'.core D) a (some t) ∨ ∃ v last, Late (u.core D) (u'.core D) c a t v last)
theorem tri_open (hG : G.Ok) (hP : Plants) (I : Inv L (u.core D)) (P : Pre (u.core D) c k a) (h1 : r.2.runs = u.w.runs.set c b)
    (h2 : r.2.tags.head? = some τ) (M : Moved a b a.dg.2.length k r.1 (some τ)) (hR : u.cr.length < G.R) :
    let p : Code K.face Γ (List ℕ) := if τ.echo ≠ .final ∧ a.party ∈ τ.echo.pieces a.dg.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf a.dg, τ.echo) a.party (view τ.echo a.dg))) else pure []
    TriS ρ s L (u.after c a.party a.Leads r) p p fun x x' u' => x = x' ∧ Head u D c a r τ u' := by
  intro p
  obtain ⟨ok, mem, non, cap⟩ := P.facts I
  obtain ⟨pa, dg, n1, nf, -⟩ := M.tag τ rfl
  let U := u.after c a.party a.Leads r
  have tg (y) : (U y).w.tags = recoin a.Leads y τ :: u.w.tags := by simp only [U, St.after, h2]; rfl
  have ow (y) : (U y).own = update u.own c (τ.dealing a.party) := by simp only [U, St.after, h2]; rfl
  have quiet (y) (h : τ.echo ≠ .final → a.party ∉ Γ.plan.late (nameOf a.dg, τ.echo)) : Head u D c a r τ (U y) :=
    ⟨y, rfl, tg y, ow y, rfl, rfl, Nat.le_succ _, .inl ⟨by rintro _ ⟨⟩; exact h, rfl, rfl, rfl, rfl, rfl⟩⟩
  by_cases q : τ.echo ≠ .final ∧ a.party ∈ τ.echo.pieces a.dg.1
  swap
  · simp only [p, if_neg q]
    exact .all (fun _ => rfl) fun y => .pure ⟨rfl, quiet y fun f l => q ⟨f, ((mem_late hG ok).1 l).1⟩⟩
  simp only [p, if_pos q]
  refine .map ?_
  obtain ⟨⟨c₀, o⟩, hv, hl⟩ := P.vows _ q.1 q.2
  by_cases l : a.party ∈ Γ.plan.late (nameOf a.dg, τ.echo)
  swap
  · have np (c) : u.toss.vowed ((nameOf a.dg, τ.echo), a.party) ≠ some (c, none) := fun h => l (I.pending _ _ _ h)
    refine .all (fun _ => rfl) fun y => (tri_toss _ (by rintro _ _ _ c ⟨⟩; exact np c)).mono ?_
    rintro x _ _ ⟨rfl, z, rfl, m⟩
    cases Tosses.mem_reveal np m
    exact ⟨rfl, quiet y fun _ => l⟩
  have new {τ'} (m : τ' ∈ u.w.tags) := P.new I (nf q.1).1 q.1 m
  obtain rfl : o = none := by
    rcases o with _ | o
    · rfl
    · obtain ⟨τ', m, p, e, -, nm⟩ := I.shown _ _ _ _ _ hv l
      exact absurd e (new m p nm)
  obtain ⟨a₀, r₀, p₀, t₀, -⟩ := P.was
  have slot (y) (e : τ.echo = .two) {j} (hj : j ∈ a.dg.1.new) :
      slotOf L (U y).w (nameOf a.dg) a.party = cnt u.w.runs c + 1 := by
    have ld := ((mem_late hG ok).1 l).2
    rw [if_neg (by simp [e])] at ld
    rw [slotOf, non, earlier_looks, show (U y).w.runs = _ from h1,
      cnt_set (l := u.w.runs) r₀ (M.party.trans p₀) (M.dg ▸ t₀)]
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (cap ld (by rw [home_new hj]; rfl)))
  have late (y v f cr x u') (O : Opened L (U y) (nameOf a.dg) τ.echo a.party (view τ.echo a.dg) c₀ v f cr x u') (hcr : cr.length ≤ u.cr.length + 1)
      (last : Prop) (hlast : Tosses.IsLast u.toss (nameOf a.dg, τ.echo) a.party (view τ.echo a.dg) c₀ ↔ last)
      (h3 : τ.echo ≠ .four → last ∧ v.1 = y ∧ f = u.w.fours) (h4 : τ.echo = .four → (last ↔ Near (U y).w.tags a.dg.1.new .four a.dg) ∧
        f = if last then (a.dg.near, v.2) :: u.w.fours else u.w.fours) : Head u D c a r τ u' := by
    obtain ⟨z, T, m, rfl, hz, r1, r2, r3⟩ := O
    obtain ⟨z1, z2, z3, z4⟩ := Tosses.mem_opening' hz
    refine ⟨y, rfl, tg y, ow y, rfl, rfl, hcr, .inr ⟨(v, @ite _ (Γ.plan.seeded (nameOf a.dg, τ.echo)) (propDecidable _) m default), last, q.1, l,
      ⟨c₀, x, hv, z1.1⟩, z1.2, z2.1, z2.2, fun h => z3 (hlast.2 h), fun p h => z4 p fun l => h (hlast.1 l),
      fun f => ⟨(h3 f).1, ?_, (h3 f).2.2⟩, h4, r1, fun p h => ?_, fun e j hj => ?_⟩⟩
    · have ld := ((mem_late hG ok).1 l).2
      rw [if_neg (show τ.echo ≠ .four from f)] at ld
      rw [(h3 f).2.1]
      have f : τ.echo ≠ .four := f
      exact if_pos ⟨ld, by have := q.1; revert f this; cases τ.echo <;> simp⟩
    · exact (r2 p h).imp id fun ⟨e, j, h', h⟩ => ⟨e, (congrArg Prod.fst h).trans (slot y e h'), Option.isSome_iff_exists.2 ⟨_, home_new h'⟩⟩
    · show T _ = some (nth (@ite _ _ (propDecidable _) _ _) _)
      rw [if_pos ⟨e, by rw [show (nameOf a.dg, _).1.1.to = _ from home_new hj]; rfl⟩]
      exact slot y e hj ▸ r3 e j hj
  by_cases f : τ.echo = .four
  · have hi : a.party ∈ a.dg.1.new := by have := q.2; rwa [f] at this
    have hc := (mem_sdiff.1 mem).2
    refine .all (fun _ => rfl) fun y => ?_
    have la : Tosses.IsLast u.toss (nameOf a.dg, τ.echo) a.party (view τ.echo a.dg) c₀ ↔ Near (U y).w.tags a.dg.1.new .four a.dg := by
      rw [tg, f, view_four]; exact P.last I hG (t := recoin a.Leads y τ) ⟨pa, f, dg⟩ hi ⟨rfl, rfl⟩ (f ▸ hv)
    have vw : view τ.echo a.dg = a.dg.near := f ▸ view_four _
    have iff : (∀ j ∈ (view τ.echo a.dg).1.new \ G.C, ((U y).w.tag .four (view τ.echo a.dg) j).isSome) ↔
        Near (U y).w.tags a.dg.1.new .four a.dg := by
      rw [vw, four_iff (by rwa [near_task]), near_task]
      exact ⟨fun h => h.congr (Digest.near_near _), fun h => h.congr (Digest.near_near _).symm⟩
    by_cases n : Near (U y).w.tags a.dg.1.new .four a.dg
    · refine (late_four hG hP (u := U y) hv f ⟨by rw [vw, near_task]; exact ⟨_, mem_sdiff.2 ⟨hi, hc⟩⟩, iff.2 n, fun j hj => ?_⟩ ?_ hR).mono ?_
      · have two : 2 ≤ a.dg.2.length := by have := List.length_pos_iff.2 P.ne; have := n1 f; omega
        rw [vw, near_rid, near_task] at hj
        obtain ⟨τ', m, h⟩ := P.past two j hj
        exact nearTag_isSome.2 ⟨τ', tg y ▸ List.mem_cons_of_mem _ m, h.1, h.2.1, by rw [vw, near_rid, Digest.near_near]; exact h.2.2⟩
      · rw [vw, Digest.near_near]
        refine Option.eq_none_iff_forall_ne_some.2 fun g hg => ?_
        obtain ⟨τ', m, p, e, nr⟩ := (I.fours _ g hg).1 a.party (by rw [near_task]; exact mem_sdiff.2 ⟨hi, hc⟩)
        exact new m p ((name_of_near nr).trans (nameOf_near _)) (e.trans f.symm)
      · rintro x _ u' ⟨rfl, v, y', O⟩
        exact ⟨rfl, late y v _ _ x u' O le_rfl _ la (fun h => absurd f h) fun _ => ⟨.rfl, by rw [if_pos n, vw, Digest.near_near]; rfl⟩⟩
    · refine (late_none hG hP (u := U y) hv f (mt iff.1 n)).mono ?_
      rintro x _ u' ⟨rfl, v, O⟩
      exact ⟨rfl, late y v _ _ x u' O (Nat.le_succ _) _ la (fun h => absurd f h) fun _ => ⟨.rfl, (if_neg n).symm⟩⟩
  · have ld := ((mem_late hG ok).1 l).2
    rw [if_neg f] at ld
    have vw : view τ.echo a.dg = a.dg := if_neg f
    have tag (y) : (U y).w.tag τ.echo a.dg a.party = some (recoin a.Leads y τ) := by
      rw [World.tag, tg, List.find?_cons_of_pos (by simp [recoin, pa, dg])]
    refine (late_lead hG hP (U := U) (fun _ => rfl) (fun _ => hv) (fun y => ⟨f, ?_⟩) (fun y => ?_) fun y e j hj => ?_).mono ?_
    · rw [vw, show (honest a.dg.1.old).head? = _ from ld, Option.bind_some, tag]; rfl
    · rw [vw, World.coin, show (honest a.dg.1.old).head? = _ from ld, Option.bind_some, tag, Option.bind_some, recoin,
        if_pos ⟨ld, by have := q.1; revert f this; cases τ.echo <;> simp⟩]; rfl
    · rw [slot y e hj]
      by_contra h
      obtain ⟨c', b', r', l', e', eq, τ', m, mine, e2⟩ := I.rows _ (Nat.succ_ne_zero _) h
      have l₀ : a₀.Leads := by rw [Run.Leads, ← p₀, ← t₀]; exact ld
      obtain rfl : c' = c := by
        rcases lt_trichotomy c' c with h | h | h
        exacts [absurd (cnt_lt r' l' e' h) (by rw [← Nat.succ.inj eq]; exact lt_irrefl _), h,
          absurd (cnt_lt r₀ l₀ (t₀ ▸ Option.isSome_iff_exists.2 ⟨_, home_new hj⟩) h) (by rw [← Nat.succ.inj eq]; exact lt_irrefl _)]
      cases r₀.symm.trans r'
      have := P.rank τ' m (p₀ ▸ mine)
      have := (nf q.1).1
      rw [e2, ← e] at *; omega
    · rintro x _ u' ⟨rfl, v, O⟩
      refine ⟨rfl, late v.1 v _ _ x u' O (Nat.le_succ _) True (iff_true_intro fun j hj => ?_) (fun _ => ⟨trivial, rfl, rfl⟩) fun h => absurd h f⟩
      have := ((mem_late hG ok).1 hj).2
      rw [if_neg f] at this
      obtain rfl := Option.some.inj (ld.symm.trans this)
      rw [if_pos rfl, vw, hl]
end MoulinUnaided.EngineWire
