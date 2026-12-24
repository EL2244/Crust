import SeedEngine.Proof.Game.MendShowsSums
import SeedEngine.Proof.Game.MendShowsPoints
/-! Results agree with what was stored, shown and noted. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s : G.Func}

theorem occurs_more (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : l.Occurs X M) :
    ∃ s, Inv X l s ∧ Staged X l s ∧ Entered l s ∧ Turns X l s ∧ Summed X l s ∧ Reads X l s ∧ Pointed X l s := by
  obtain ⟨α, A, h⟩ := h
  obtain ⟨s₀, h0, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨t, rfl⟩ := mem_start h0
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨y.2.1, (lawWith_serve_inv (g := host X M)
    (Inv := fun (l : G.Log) (u : G.Func × Tb G) =>
      (Inv X l u.1 ∧ Staged X l u.1 ∧ Entered l u.1 ∧ Turns X l u.1 ∧ Summed X l u.1 ∧ Reads X l u.1 ∧ Pointed X l u.1) ∧ Stood u.1)
    (fun c l u ⟨⟨h, sg, en, tn, sm, rd, pt⟩, st⟩ r hr => ?_) A
    ⟨⟨inv_first t, staged_first t, entered_first t, turns_first t, summed_first t, reads_first t,
      fun _ _ _ _ e => by cases e⟩, fun _ _ _ _ e => by cases e⟩ y hy).1⟩
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hw
  have m := (step c u w hw).1
  have f := fine c u w hw
  exact ⟨⟨h.move st m, sg.move sh h st m f, en.move h m f, tn.move h sg en m f, sm.move h sg en tn m f, rd.move h m,
    pt.move h rd m⟩, st.move m⟩

theorem shows (within : G.corrupt ⊆ G.plus.1) (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Inv X l s)
    (k : Staged X l s) (n : Entered l s) (sm : Summed X l s) (pt : Pointed X l s) : (reading s).Shows X l := by
  have pick : ∀ {rid y}, rid ∈ (reading s).done → l.Names X rid y → ∃ B, s.records rid = some B ∧ B.req = y ∧ B.first.isSome ∧
      B.Joined ∧ B.req.prog.span ≤ B.stage ∧ (reading s).hand rid = B.hand (s.streams B.req.prog rid) ∧
      ∀ x, (reading s).run rid = B.run (s.streams B.req.prog rid) x := fun hd q => by
    obtain ⟨C, B, d, e, f⟩ := hd
    replace f : (strip B).first.isSome := e ▸ f
    obtain ⟨w, f'⟩ := Option.isSome_iff_exists.1 f
    have c : Closed s _ (strip B) := ⟨B, d, rfl, f⟩
    obtain ⟨jn, dp, j, a, p, -⟩ := (h.sound c).1
    obtain ⟨-, r2, r3, -⟩ := reading_at within sh h c (g := w.1) (z := w.2) f' p
    exact ⟨B, d, h.closed_req (C := strip B) q c, f, jn, dp, r2, fun x => r3.trans (run_indep within (sh _ _ (h.sound c).2) jn ..)⟩
  refine ⟨fun rid d y q t m a => ?_, fun rid d y q S a l₁ l₂ e j p hp r => ?_, fun rid d y q => ?_,
    fun rid d y q => ?_⟩
  · obtain ⟨B, b, rfl, -, -, -, r2, -⟩ := pick d q
    rw [r2, ← k.store]
    exact k.las _ _ b t m a
  · obtain ⟨B, b, rfl, -, -, dp, r2, r3⟩ := pick d q
    have sp := (sh _ _ (h.each _ _ b).parse).places p
    refine ⟨fun how o => ?_, fun A φ w o => ?_⟩
    · obtain ⟨-, x, v⟩ := k.shown rid S a l₁ l₂ e j B b p hp r (.inr ⟨how, o⟩)
      obtain ⟨A, φ, o⟩ := o
      rw [v, r3 x]
      refine (run_true ?_ ?_ (sp.2.trans dp)).symm
      · simp only [Program.Formed, o]
      · have := sp.1
        simp only [Program.Fitted, o] at this
        exact this.1
    · obtain ⟨-, x, v⟩ := k.shown rid S a l₁ l₂ e j B b p hp r (.inl ⟨A, φ, w, o⟩)
      rw [v, r2, r3 x]
      simp only [Program.truth, o, map_sub, sub_sub_cancel]
  · obtain ⟨B, b, rfl, f, -, -, r2, r3⟩ := pick d q
    obtain ⟨j₀, a₀, -, h1, h2⟩ := n.held _ _ b f
    have S := sh _ _ (h.each _ _ b).parse
    have honest : ∀ {j m x a}, l.Started j m x a rid → j ∉ G.corrupt := fun st => by
      obtain ⟨B₀, b₀, -, pr, -⟩ := h.run _ _ _ _ _ st
      exact ((h.each _ _ b₀).priv _ _ pr).1
    have full : ∀ {p A t w cut c j}, B.req.prog.role p = .sum A t w cut c → j ∈ A → j ∉ G.corrupt → (B.terms p j).isSome ∧
        ∀ e, B.given j (B.req.prog.round p) = some e → B.req.prog.pub (B.req.prog.before (B.req.prog.round p) e) =
          B.req.prog.pub (B.req.prog.before (B.req.prog.round p) (B.run (s.streams B.req.prog rid) a₀)) :=
        fun {p A t w cut c j} r m hj => by
      have ft := (S.places p).1
      simp only [Program.Fitted, r] at ft
      obtain ⟨e, g, v⟩ := h2 j (ft.2.1 m) hj _ ft.1
        ((S.round_depth fun ⟨_, _, _, e⟩ => nomatch r.symm.trans e).trans (Nat.le_succ _))
      exact ⟨sm.all _ _ b p j ⟨A, t, w, cut, c, r, m⟩ (by simp [g]), fun e' g' => Option.some.inj (g.symm.trans g') ▸ v⟩
    refine ⟨privsOf B, padsOf B, fun j p z => ?_, fun p A t w cut c r j m i x a st => ?_, fun p A t w cut c r ne => ?_,
      fun p j value c m x a st => ?_⟩
    · refine (n.termed _ _ b p j ?_).1
      cases e : B.terms p j with
      | none => simp [padsOf, e] at z
      | some _ => rfl
    · obtain ⟨f1, f2⟩ := full r m (honest st)
      obtain ⟨e, g, v⟩ := sm.term _ _ b p j f1
      obtain ⟨v1, z, o, l₂, v2, v3⟩ := v i x a st
      refine ⟨v1 A t w cut c r, z, o, l₂, v2, ?_⟩
      rw [v3, r2, r3 a₀]
      simp only [Program.privately, f2 e g]
      rfl
    · obtain ⟨-, -, j, hj, i, x, a, z, o, l₂, v1, v2, v3, x₀, v4⟩ :=
        sm.sum _ _ b p A t w cut c r ne fun j hj => (full r (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2).1
      exact ⟨j, hj, i, x, a, z, o, l₂, v1, v2, v3, by rw [r2, r3 x₀]; exact v4⟩
    · have ft := (S.places p).1
      simp only [Program.Fitted, c] at ft
      obtain ⟨e, g, w⟩ := h2 j ft.2 (honest st) _ ft.1
        ((S.round_depth fun ⟨_, _, _, e⟩ => nomatch c.symm.trans e).trans (Nat.le_succ _))
      obtain ⟨n1, n4⟩ := n.noted j m x a rid B st b p value e c g
      rw [r2, r3 a₀, h1 p _ n1, ← w]
      exact ⟨rfl, n4⟩
  · obtain ⟨B, b, rfl, f, -⟩ := pick d q
    obtain ⟨⟨g, z⟩, f'⟩ := Option.isSome_iff_exists.1 f
    have c : Closed s rid (strip B) := ⟨B, b, rfl, f⟩
    obtain ⟨-, -, j, a, p, -⟩ := (h.sound c).1
    obtain ⟨r1, -, -, r4⟩ := reading_at within sh h c f' p
    obtain ⟨i, m, e, got, l₁, l₂, v1, v2, v3⟩ := pt _ _ _ _ b f'
    refine ⟨i, m, e, got, z, l₁, l₂, r1 ▸ v1, v2, r1 ▸ v3, fun t o w j hj => ?_⟩
    obtain ⟨u, w⟩ := Option.isSome_iff_exists.1 w
    rw [r4 t o u w]
    exact (Proof.fills _ _ (G.kind t).pts _ ((G.kind t).isSlot u.wire.slot) G.plus.1 _ (z t o)).2.1 j hj

theorem stands : Stands := fun _ _ within _ _ sh _ o =>
  let ⟨_, h, k, n, _, sm, rd, pt⟩ := occurs_more sh o
  ⟨_, explains within sh h rd, shows within sh h k n sm pt⟩

end SeedEngine.Proof.Promise
