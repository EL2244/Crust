import SeedEngine.Proof.Game.MendHidesAdv
/-! A verdict keeps the relation. -/
noncomputable section
namespace SeedEngine.Proof.Game.Hide
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {pass pv : Prop} {s s' : G.Func}

/-- The runs of a record on two streams agree at loose and covered places. -/
def Veils (B : G.Record) (las : G.Lass) (pr : G.H → Option G.Priv) (t t' : G.Sets → G.Stream) (x : G.Priv) : Prop :=
  ∀ p, B.req.prog.Veiled p → B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p =
    B.req.prog.truth (({ B with las := las, priv := pr } : G.Record).hand t') (({ B with las := las, priv := pr } : G.Record).privs x)
      (({ B with las := las, priv := pr } : G.Record).run t' x) p

theorem shields {B : G.Record} {N las pr t₀ t t' x} (h : Ends pv B.req.prog N) (tidy : Tidy X B t₀)
    (mem : ∀ s l, las s l ∈ (G.kind s).W) (kn : known t = known t') (rest : N.rest t = N.rest t')
    (priv : Differ pv B.req.prog B.priv pr) (same : pv → las = B.las) (d : B.req.prog.span ≤ B.stage)
    (v : Veils B las pr t t' x) : (∀ j, B.req.prog.late j (Program.held j t) = B.req.prog.late j (Program.held j t')) ∧
      ∀ s o u, B.req.prog.out s o = some u → u.tag.isSome → B.req.prog.wire u.wire none (B.hand t) (B.run t x) =
        B.req.prog.wire u.wire none (({ B with las := las, priv := pr } : G.Record).hand t')
          (({ B with las := las, priv := pr } : G.Record).run t' x) :=
  h (B.hand t) (({ B with las := las, priv := pr } : G.Record).hand t') _ _ _ _ tidy.values ⟨tidy.values.1, mem⟩
    ⟨kn, rest, rfl, rfl⟩ (fun k => (same k).symm) (priv.unlike x) (B.req.prog.depth_le_span.trans d) v

/-- The run of a record that all have joined reads no default. -/
theorem run_default (within : G.corrupt ⊆ G.plus.1) {B : G.Record} (hP : B.req.prog.Shape X) (jn : B.Joined) (t x x') :
    B.run t x = B.run t x' := run_priv hP (fun j hj m => by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (jn j (hP.preparers.1 hj) fun c => m (within c))
  simp only [Record.privs, e, Option.getD_some]) ..

theorem truth_veiled {P : G.Program} {p} (v : P.Veiled p) (h : G.Hand) (x x' e) : P.truth h x e p = P.truth h x' e p :=
  truth_priv (fun j a k => by rcases v with ⟨_, _, _, r⟩ | ⟨_, _, r⟩ <;> cases k.symm.trans r) e

theorem honest_preparer (within : G.corrupt ⊆ G.plus.1) {P : G.Program} (hP : P.Shape X) : ∃ j ∈ P.preparers, j ∉ G.corrupt := by
  by_contra k
  have := card_le_card fun j hj => within (by_contra fun c => k ⟨j, hj, c⟩)
  have := hP.preparers.2
  have := G.plus.2
  omega

theorem allows_imp (within : G.corrupt ⊆ G.plus.1) {B : G.Record} {N las pr t t' x v} (hP : B.req.prog.Good N X) (tidy : Tidy X B t)
    (mem : ∀ s l, las s l ∈ (G.kind s).W) (al : N.Alike (B.hand t) (({ B with las := las, priv := pr } : G.Record).hand t'))
    (priv : Differ pv B.req.prog B.priv pr) (jn : B.Joined) (e : Veils B las pr t t' x)
    (a : B.Allows t x v) : ({ B with las := las, priv := pr } : G.Record).Allows t' x v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  obtain ⟨pub, rest⟩ := ends_eq within hP tidy.values (h' := ({ B with las := las, priv := pr } : G.Record).hand t')
    ⟨tidy.values.1, mem⟩ al (x := B.privs x) (x' := ({ B with las := las, priv := pr } : G.Record).privs x) (priv.unlike x)
    (B.req.prog.depth_le_span.trans a2) e
  obtain ⟨j₀, p₀, c₀⟩ := honest_preparer within hP.shape
  obtain ⟨e₀, g₀, -⟩ := a4 j₀ p₀ c₀ 1 le_rfl (Nat.le_add_left ..)
  obtain ⟨holds, gap⟩ := rest (tidy.entry _ _ _ g₀).1 fun j hj hc => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (jn j hj hc)
    have xj : B.privs x j = b := by simp [Record.privs, hb]
    refine ⟨xj ▸ tidy.allowed j b hb, fun p value r => ?_⟩
    have f := (hP.shape.places p).1
    simp only [Program.Fitted, r] at f
    by_cases m : j ∈ G.plus.1
    · obtain ⟨e', g, k⟩ := a4 j f.2 hc _ f.1 ((hP.shape.round_depth fun ⟨_, _, _, l⟩ => by simp [r] at l).trans (Nat.le_succ _))
      refine (a5 p _ (tidy.stands p j value e' b r m g hb)).trans ?_
      simp only [Program.truth, r, xj, k]
      rfl
    · exact run_formed (by simpa only [Program.Formed, r] using m) f.1 ((hP.shape.places p).2.trans a2) ..
  refine ⟨a1, a2, a3.trans pub, fun j p c r r1 r2 => ?_, fun p w k => ?_, fun c => holds c (a6 c),
    fun l => (gap l).symm.trans (a7 l), fun r r1 r2 => ?_⟩
  · obtain ⟨e', g, k⟩ := a4 j p c r r1 r2
    exact ⟨e', g, k.trans (pub_before pub r)⟩
  · exact (run_named (tidy.own p (by rw [show B.own p = some w from k]; rfl)) ..).trans (a5 p w k)
  · exact pub_before pub (r + 1) ▸ a8 r r1 r2

/-- The state before a verdict. -/
def refit (M : G.Program → G.Matching) (τ : G.Dg → G.Replies) (s : G.Func) (i : G.H) (n : ℕ) : G.Func :=
  match s.stand i n with
  | .going rid _ => ((s.records rid).bind fun B => (B.priv i).map fun x => s.reset B.req.prog (M B.req.prog) rid fun t =>
      ∀ p, B.req.prog.Veiled p → B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p = τ rid p).getD s
  | _ => s

theorem Rel.failed (h : Rel X M pass pv s s') (i n) :
    Rel X M pass pv { s with stand := put s.stand i n .over } { s' with stand := put s'.stand i n .over } :=
  { h with
    stand := runs_put h.stand i n (.inl ⟨rfl, nofun⟩)
    recs := h.recs.still rfl rfl rfl rfl rfl rfl rfl fun _ _ _ _ e => (going_put e).resolve_right fun k => nomatch k.2.2 }

variable (hG : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X)
  (hS : pass → ∀ x y, X.parse x = some y → Ends pv y.prog (M y.prog))
include hG hS

theorem Rel.refit (within : G.corrupt ⊆ G.plus.1) (τ : G.Dg → G.Replies) (h : Rel X M pass pv s s') (i n) :
    Rel X M pass pv (refit M τ s i n) (refit M τ s' i n) ∧ ∀ rid r B las pr x, (refit M τ s i n).stand i n = .going rid r →
      (refit M τ s i n).records rid = some B → (refit M τ s' i n).records rid = some { B with las := las, priv := pr } →
        B.priv i = some x →
          Veils B las pr ((refit M τ s i n).streams B.req.prog rid) ((refit M τ s' i n).streams B.req.prog rid) x := by
  rcases (h.stand i n).cases with e₁ | ⟨out, out', e₁, e₂⟩
  · cases k₁ : s.stand i n with
    | going rid r =>
      obtain ⟨B, hB, jn⟩ := h.recs.going i n rid r k₁
      obtain ⟨kn, las, pr, hB', pair⟩ := h.recs.some _ _ hB
      cases hx : B.priv i with
      | none =>
        simp only [Hide.refit, e₁, k₁, hB, hB', hx, (pair.priv.none i).2 hx, Option.bind_some, Option.map_none, Option.getD_none]
        refine ⟨h, fun _ _ C _ _ _ a b _ d => ?_⟩
        cases a
        obtain rfl := Option.some.inj (b.symm.trans hB)
        simp [hx] at d
      | some x =>
        have good := hG _ _ pair.tidy.parse
        obtain ⟨x', hx', -⟩ := pair.priv.some hx
        simp only [Hide.refit, e₁, k₁, hB, hB', hx, hx', Option.bind_some, Option.map_some, Option.getD_some]
        obtain ⟨a1, a2, a3⟩ := reset_spec (s := s) (P := B.req.prog) (N := M B.req.prog) (rid := rid) (T := fun t =>
          ∀ p, B.req.prog.Veiled p → B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p = τ rid p) kn
          (((run_oneOne good pair.tidy.values (B.privs x) B.named B.stage).surj (τ rid)).imp fun a k =>
            ⟨k.1, fun p v => k.2 p (matched_of_ask v)⟩)
        obtain ⟨b1, b2, b3⟩ := reset_spec (s := s') (P := B.req.prog) (N := M B.req.prog) (rid := rid) (T := fun t =>
          ∀ p, B.req.prog.Veiled p → B.req.prog.truth (({ B with las := las, priv := pr } : G.Record).hand t)
            (({ B with las := las, priv := pr } : G.Record).privs x') (({ B with las := las, priv := pr } : G.Record).run t x') p = τ rid p)
          (h.recs.known ▸ kn) (((run_oneOne good
            (h := ({ B with las := las, priv := pr } : G.Record).hand (s'.streams B.req.prog rid))
            ⟨pair.tidy.values.1, pair.mem⟩ (({ B with las := las, priv := pr } : G.Record).privs x') B.named B.stage).surj
              (τ rid)).imp fun a k => ⟨k.1, fun p v => k.2 p (matched_of_ask v)⟩)
        have kn' := a1.trans (pair.known.trans b1.symm)
        have rest := a2.trans (pair.rest.trans b2.symm)
        have veils : Veils B las pr _ _ x := fun p v => (a3 p v).trans ((b3 p v).symm.trans (by
          rw [run_default within (B := { B with las := las, priv := pr }) good.shape (pair.joined.2 jn) _ x' x]
          exact truth_veiled v ..))
        refine ⟨{ h with recs := ?_ }, fun _ _ C l q y a b c d => ?_⟩
        · exact h.recs.note (B := B) (las := las) (pr := pr) kn rfl rfl (reset_hid _ _ _ _) (reset_hid _ _ _ _)
            (by rw [← hB, update_eq_self]; rfl) (by rw [← hB', update_eq_self]; rfl)
            ⟨pair.tidy.congr (pv := pv) a1.symm pair.tidy.values.2 fun _ => .inl rfl, pair.mem, kn', rest, fun f =>
              ⟨(pair.first f).1, (pair.first f).2.1, (pair.first f).2.2.1, (shields (hS (pair.first f).1 _ _ pair.tidy.parse)
                pair.tidy pair.mem kn' rest pair.priv pair.same (pair.first f).2.2.1 veils).1⟩, pair.priv, pair.same⟩
            (fun B₀ e => by obtain rfl := Option.some.inj (e.symm.trans hB); exact ⟨rfl, id⟩) rfl fun _ _ _ r e => ⟨r, e⟩
        · cases k₁.symm.trans a
          obtain rfl := Option.some.inj (b.symm.trans hB)
          obtain rfl : l = las := congrArg Record.las (Option.some.inj (c.symm.trans hB'))
          obtain rfl : q = pr := congrArg Record.priv (Option.some.inj (c.symm.trans hB'))
          obtain rfl := Option.some.inj (d.symm.trans hx)
          exact veils
    | _ => simp only [Hide.refit, e₁, k₁]; exact ⟨h, nofun⟩
  · simp only [Hide.refit, e₁, e₂]; exact ⟨h, nofun⟩

theorem judge_after (within : G.corrupt ⊆ G.plus.1) (h : Rel X M pass pv s s') (i n o) (ho : o.isSome → pass)
    (v : ∀ rid r B las pr x, s.stand i n = .going rid r → s.records rid = some B →
      s'.records rid = some { B with las := las, priv := pr } → B.priv i = some x →
        Veils B las pr (s.streams B.req.prog rid) (s'.streams B.req.prog rid) x) :
    Twin (Next X M pass pv) (adversary M (.judge i n o) s) (adversary M (.judge i n o) s') := by
  refine .ret ⟨rfl, ?_⟩
  have fail := h.failed i n
  rcases (h.stand i n).cases with e₁ | ⟨out, out', e₁, e₂⟩
  · cases k₁ : s.stand i n with
    | going rid r =>
      obtain ⟨B, hB, jn⟩ := h.recs.going i n rid r k₁
      obtain ⟨kn, las, pr, hB', pair⟩ := h.recs.some _ _ hB
      rcases o with _ | ⟨g, e, got, y⟩
      · simpa only [e₁, k₁] using fail
      cases hx : B.priv i with
      | none => simpa only [e₁, k₁, hB, hB', hx, (pair.priv.none i).2 hx] using fail
      | some x =>
        have good := hG _ _ pair.tidy.parse
        have veils := v rid r B las pr x k₁ hB hB' hx
        obtain ⟨x', hx', -⟩ := pair.priv.some hx
        have run := run_default within (B := { B with las := las, priv := pr }) good.shape (pair.joined.2 jn)
          (s'.streams B.req.prog rid) x' x
        have al : ({ B with las := las, priv := pr } : G.Record).Allows (s'.streams B.req.prog rid) x' e ↔
            ({ B with las := las, priv := pr } : G.Record).Allows (s'.streams B.req.prog rid) x e := by simp only [Record.Allows, run]
        have first : (B.first.elim (s'.made g = none) fun a => a.1 = g) ↔ B.first.elim (s.made g = none) fun a => a.1 = g := by
          cases B.first
          exacts [(h.made g).1.symm, Iff.rfl]
        simp only [e₁, k₁, hB, hB', hx, hx', al]
        by_cases c : B.Allows (s.streams B.req.prog rid) x e ∧ B.first.elim (s.made g = none) fun a => a.1 = g
        · rw [if_pos c, if_pos ⟨allows_imp within good pair.tidy pair.mem pair.alike pair.priv jn veils c.1, first.2 c.2⟩]
          obtain ⟨late, outs⟩ := shields (hS (ho rfl) _ _ pair.tidy.parse) pair.tidy pair.mem pair.known pair.rest pair.priv
            pair.same c.1.2.1 veils
          have t := pair.tidy
          have := h.noted (C := { B with first := some (g, (B.first.map (·.2)).getD y) }) hB
            ⟨⟨t.1, t.2, t.3, t.4, t.5, t.6⟩, pair.mem, pair.known, pair.rest, fun _ => ⟨ho rfl, jn, c.1.2.1, late⟩, pair.priv,
              pair.same⟩ rfl id
          exact { this with
            holds := by simp only [h.holds]
            stand := runs_put h.stand i n (.inr ⟨ho rfl, _, _, rfl, rfl⟩)
            made := fun g' => by
              by_cases z : g' = g
              · subst z
                simp only [update_self]
                refine ⟨by simp, fun k u => ?_⟩
                simp only [Option.bind_some, Record.outputs, run]
                cases w : B.req.prog.out k u with
                | none => exact ⟨rfl, zero_mem _, fun _ => rfl⟩
                | some a =>
                  exact ⟨rfl, Swap.wire_mem t.values _ _, fun f => congrArg some (outs k u a w (by simpa using f)).symm⟩
              · simp only [update_of_ne z]
                exact h.made g'
            recs := this.recs.still rfl rfl rfl rfl rfl rfl rfl fun _ _ _ _ e =>
              (going_put (a := s.stand) (i := i) (n := n) e).resolve_right fun k => nomatch k.2.2 }
        · rw [if_neg c, if_neg fun k => c ⟨allows_imp (B := { B with las := las, priv := pr }) (las := B.las)
            (pr := B.priv) within good (pair.tidy.congr pair.known pair.mem pair.priv) pair.tidy.values.2
            ⟨pair.known.symm, pair.rest.symm, rfl, rfl⟩ pair.priv.symm (pair.joined.2 jn) (fun p z => (veils p z).symm) k.1,
            first.1 k.2⟩]
          exact fail
    | joined rid => simpa only [e₁, k₁] using fail
    | _ => simpa only [e₁, k₁] using h
  · simpa only [e₁, e₂] using h

theorem step_judge (within : G.corrupt ⊆ G.plus.1) (τ : G.Dg → G.Replies) (h : Rel X M pass pv s s') (i n o) (ho : o.isSome → pass) :
    Twin (Next X M pass pv) (drawing M τ (.judge i n o) s) (drawing M τ (.judge i n o) s') :=
  judge_after hG hS within (h.refit hG hS within τ i n).1 i n o ho (h.refit hG hS within τ i n).2

end SeedEngine.Proof.Game.Hide
