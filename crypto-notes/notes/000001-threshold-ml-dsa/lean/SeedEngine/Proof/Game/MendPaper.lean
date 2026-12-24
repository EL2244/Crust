import SeedEngine.Proof.Game.MendPaperTwin
import SeedEngine.Proof.Game.MendPaperCalm
/-! The functionality equals its form in section 2 of `proofs/seed-engine.md`. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting Swap
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {τ : G.Dg → G.Replies} {s : G.Func} {a b : G.Dg → G.Stream}

namespace Paper

variable (G) in
/-- First hidden streams and a table. -/
abbrev Pair := (G.Dg → G.Stream) × (G.Dg → G.Replies)

variable (M) in
/-- The streams `a` have the rests of the first streams of the other form, and give its table as far as rounds are named. -/
def Match (s : G.Func) (a : G.Dg → G.Stream) (ω : Pair G) : Prop := ∀ rid B, s.records rid = some B →
  (M B.req.prog).rest (strm s a B.req.prog rid) = (M B.req.prog).rest (strm s ω.1 B.req.prog rid) ∧
  (B.Joined → ∀ x p, B.req.prog.Veiled p → B.req.prog.round p ≤ B.stage + 1 → val B (strm s a B.req.prog rid) x p = ω.2 rid p)

variable (M) in
/-- The streams `f ω` of the other form keep the rests of its first streams, and give its table after a pass. -/
def Keeps (s : G.Func) (f : Pair G → G.Dg → G.Stream) : Prop := ∀ ω rid, (s.records rid = none → f ω rid = ω.1 rid) ∧
  ∀ B, s.records rid = some B →
    (M B.req.prog).rest (strm s (f ω) B.req.prog rid) = (M B.req.prog).rest (strm s ω.1 B.req.prog rid) ∧
    (B.first.isSome → ∀ x p, B.req.prog.Veiled p → val B (strm s (f ω) B.req.prog rid) x p = ω.2 rid p)

variable (within : G.corrupt ⊆ G.plus.1) (good : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) (hs : Inv X s)
include within good hs

theorem fair : ∃ β : Equiv.Perm (Pair G), ∀ y, Match M s y.1 (β y) := by
  have one (rid : G.Dg) : ∃ β : G.Stream × G.Replies → G.Stream × G.Replies, Involutive β ∧ ∀ y B k, s.records rid = some B →
      s.known = some k →
        (M B.req.prog).rest (pick y.1 (k B.req.prog rid)) = (M B.req.prog).rest (pick (β y).1 (k B.req.prog rid)) ∧
        (B.Joined → ∀ x p, B.req.prog.Veiled p → val B (pick y.1 (k B.req.prog rid)) x p = (β y).2 p) := by
    cases e : s.records rid with
    | none => exact ⟨id, fun _ => rfl, nofun⟩
    | some B =>
      have R := hs.each _ _ e
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 R.known
      obtain ⟨j, x, -⟩ := R.priv
      obtain ⟨β, i, h⟩ := exists_swap (fun c => (M B.req.prog).rest (pick c (k B.req.prog rid))) (fun p => matched_of_ask)
        (fun c => val B (pick c (k B.req.prog rid)) x) fun c => by
          have := run_oneOne (good _ _ R.parse) (R.values (pick c (k B.req.prog rid))) (B.privs x) B.named B.stage
          simp only [handWith, Record.hand, pick_pick] at this
          exact this
      refine ⟨β, i, fun y B' k' e' hk' => ?_⟩
      cases e'
      obtain rfl := Option.some.inj (hk.symm.trans hk')
      exact ⟨(h y).1, fun hj x' p hp => (val_priv within (good _ _ R.parse).shape hj _ _ _ hp).trans ((h y).2 p hp)⟩
  choose β inv h using one
  have : Involutive fun y : Pair G => ((fun n => (β n (y.1 n, y.2 n)).1, fun n => (β n (y.1 n, y.2 n)).2) : Pair G) := fun y =>
    Prod.ext (funext fun n => congrArg Prod.fst (inv n _)) (funext fun n => congrArg Prod.snd (inv n _))
  refine ⟨this.toPerm, fun y rid B e => ?_⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hs.each _ _ e).known
  rw [strm_eq hk, strm_eq hk]
  exact (h rid (y.1 rid, y.2 rid) B k e hk).imp_right fun v hj x p hp _ => v hj x p hp

omit within good in
theorem refines {s' c r} (n : Next X s c r s') {ω} (h : Match M s' a ω) : Match M s a ω := fun rid B e => by
  obtain ⟨B', e', x, -⟩ := n.old _ _ e
  have k := (hs.each _ _ e).known
  have := h rid B' e'
  rw [strm_congr k (n.known k) rfl, strm_congr k (n.known k) rfl, x.req] at this
  exact ⟨this.1, fun hj y p hp le => (x.val hj le _ _).symm.trans
    (this.2 (x.joined hj) y p hp (le.trans (Nat.succ_le_succ x.stage)))⟩

theorem after_cases (c r rid) :
    (after X M τ c r (hidF s b) rid = b rid ∧ ∀ i n o k B x, c = .inr (.judge i n o) → s.stand i n = .going rid k →
      s.records rid = some B → B.priv i ≠ some x) ∨
    (∃ i x priv n y, (⟨c, r⟩ : (c : G.Both) × Both.Ans G c) = ⟨.inl (.start i x priv), some (rid, n)⟩ ∧ X.parse x = some y ∧
      (s.known.isSome →
        (M y.prog).rest (strm s (after X M τ c r (hidF s b)) y.prog rid) = (M y.prog).rest (strm s b y.prog rid))) ∨
    ∃ B, s.records rid = some B ∧ B.Joined ∧
      (M B.req.prog).rest (strm s (after X M τ c r (hidF s b)) B.req.prog rid) = (M B.req.prog).rest (strm s b B.req.prog rid) ∧
      ∀ x p, B.req.prog.Veiled p → val B (strm s (after X M τ c r (hidF s b)) B.req.prog rid) x p = τ rid p := by
  rcases c with c | c
  · cases c with
    | start i x priv =>
      cases e : X.parse x with
      | none => exact .inl ⟨by simp only [after, e]; rfl, nofun⟩
      | some y =>
        rcases r with _ | ⟨m, n⟩
        · exact .inl ⟨by simp only [after, e]; rfl, nofun⟩
        · by_cases k : rid = m
          · subst k
            refine .inr (.inl ⟨i, x, priv, n, y, rfl, e, fun hk => ?_⟩)
            simp only [after, e, Option.bind_some, Option.map_some, Option.getD_some]
            exact (reset_spec hk _ _ _ ⟨strm s b y.prog rid G.plus, by rw [pick_self], trivial⟩).1
          · refine .inl ⟨?_, nofun⟩
            simp only [after, e, Option.bind_some, Option.map_some, Option.getD_some]
            exact update_of_ne k ..
    | _ => exact .inl ⟨rfl, nofun⟩
  · cases c with
    | judge i n o =>
      by_cases h : ∃ m k B x, s.stand i n = .going m k ∧ s.records m = some B ∧ B.priv i = some x
      · obtain ⟨m, k, B, x, h₁, hB, hx⟩ := h
        by_cases e : rid = m
        · subst e
          obtain ⟨C, hC, hj⟩ := hs.going _ _ _ _ h₁
          obtain rfl := Option.some.inj (hB.symm.trans hC)
          obtain ⟨f₁, f₂⟩ := fit_spec (τ := τ) (b := b) good hs h₁ hB hx
          exact .inr (.inr ⟨B, hB, hj, f₁, fun x' p hp =>
            (val_priv within (good _ _ (hs.each _ _ hB).parse).shape hj _ _ _ hp).trans (f₂ p hp)⟩)
        · refine .inl ⟨?_, fun _ _ _ _ _ _ c d => ?_⟩
          · show (fit M τ (hidF s b) i n).hid rid = _
            rw [fit_at h₁ hB hx]
            exact update_of_ne e ..
          · cases c
            rw [h₁] at d
            cases d
            exact absurd rfl e
      · refine .inl ⟨?_, fun _ _ _ k B x c d e f => by cases c; exact h ⟨rid, k, B, x, d, e, f⟩⟩
        show (fit M τ (hidF s b) i n).hid rid = _
        unfold fit
        split
        · next m k d =>
          cases e : (hidF s b).records m with
          | none => rfl
          | some B =>
            cases f : B.priv i with
            | none => simp only [Option.bind_some, f]; rfl
            | some x => exact absurd ⟨m, k, B, x, d, e, f⟩ h
        · rfl
    | _ => exact .inl ⟨rfl, nofun⟩

theorem keeps {s' c r} (n : Next X s c r s') {f} (h : Keeps M s f) :
    Keeps M s' fun ω => after X M ω.2 c r (hidF s (f ω)) := fun ω rid => by
  obtain ⟨h₁, h₂⟩ := h ω rid
  have cs := after_cases (τ := ω.2) (b := f ω) within good hs c r rid
  cases e : s.records rid with
  | none =>
    refine ⟨fun e' => ?_, fun B' e' => ⟨?_, fun k => by simp [n.new _ _ e e'] at k⟩⟩
    · rcases cs with ⟨k, -⟩ | ⟨i, x, priv, m, y, k, -⟩ | ⟨B, k, -⟩
      · exact k.trans (h₁ e)
      · obtain ⟨B', d, -⟩ := n.start _ _ _ _ _ k
        rw [e'] at d; cases d
      · rw [e] at k; cases k
    · rcases cs with ⟨k, -⟩ | ⟨i, x, priv, m, y, k, hy, q⟩ | ⟨B, k, -⟩
      · rw [strm_congr (n.inv.each _ _ e').known rfl (k.trans (h₁ e))]
      · obtain ⟨B'', d, hx, -, hk⟩ := n.start _ _ _ _ _ k
        obtain rfl := Option.some.inj (e'.symm.trans d)
        obtain rfl := Option.some.inj ((n.inv.each _ _ e').parse.symm.trans (hx ▸ hy))
        rw [strm_congr hk (n.known hk) rfl, q hk, strm_congr hk (n.known hk) (h₁ e).symm]
      · rw [e] at k; cases k
  | some B =>
    obtain ⟨B', e', x, fs⟩ := n.old _ _ e
    refine ⟨fun d => (by rw [e'] at d; cases d), fun B'' d => ?_⟩
    obtain rfl := Option.some.inj (e'.symm.trans d)
    have R := hs.each _ _ e
    have le (p) (d : B.req.prog.span ≤ B.stage) : B.req.prog.round p ≤ B.stage + 1 :=
      ((((good _ _ R.parse).shape.places p).2).trans d).trans (Nat.le_succ _)
    obtain ⟨k₁, k₂⟩ := h₂ B e
    rw [strm_congr R.known (n.known R.known) rfl, strm_congr R.known (n.known R.known) rfl, x.req]
    rcases cs with ⟨k, no⟩ | ⟨i, x', priv, m, y, k, hy, q⟩ | ⟨C, k, hj, q₁, q₂⟩
    · rw [strm_congr R.known rfl k]
      refine ⟨k₁, fun f y p hp => ?_⟩
      rcases fs f with f | ⟨i, m, o, j, z, c₁, c₂, c₃, -⟩
      · exact (x.val (R.first f).1 (le p (R.first f).2) _ _).trans (k₂ f y p hp)
      · exact absurd c₃ (no _ _ _ _ _ _ c₁ c₂ e)
    · obtain ⟨B'', d, hx, f, hk⟩ := n.start _ _ _ _ _ k
      obtain rfl := Option.some.inj (e'.symm.trans d)
      obtain rfl := Option.some.inj ((n.inv.each _ _ e').parse.symm.trans (hx ▸ hy))
      exact ⟨(x.req ▸ q hk).trans k₁, fun k => by simp [f] at k⟩
    · obtain rfl := Option.some.inj (e.symm.trans k)
      refine ⟨q₁.trans k₁, fun f y p hp => (x.val hj (le p ?_) _ _).trans (q₂ y p hp)⟩
      rcases fs f with f | ⟨_, _, _, _, _, -, -, -, d⟩
      exacts [(R.first f).2, d]

omit within good hs in
theorem Next.blank {s₁ c r} (n : Next X (hidF s a) c r s₁) (b) : Next X s c r (hidF s₁ b) :=
  ⟨n.inv.hidF b, n.known, n.old, n.new, n.start⟩

omit hs in
theorem run {α : Type} (A : Prog G.Both (Both.Ans G) α) (g : α → ℝ≥0∞) :
    mean (unif (G.Dg → G.Stream)) (fun a => mean (lawWith (under (ro (Hash.law G)) (left X M)) A (Promise.first a, fun _ => none))
      fun r => g r.1) = mean (unif (Pair G)) fun ω =>
        mean (lawWith (under (ro (Hash.law G)) (right X M ω.2)) A (Promise.first ω.1, fun _ => none)) fun r => g r.1 := by
  have := twin_run (Z := G.Func × Promise.Tb G × (Pair G → G.Dg → G.Stream)) (h := under (ro (Hash.law G)) (left X M))
    (h' := fun ω => under (ro (Hash.law G)) (right X M ω.2)) (plug := fun z a => (hidF z.1 a, z.2.1)) (plug' := fun z ω => (hidF z.1 (z.2.2 ω), z.2.1))
    (Inv := fun z => Inv X z.1 ∧ Keeps M z.1 z.2.2) (Match := fun z => Match M z.1) (fun z hz => fair within good hz.1)
    (fun c ⟨s, T, f⟩ ⟨hs, hf⟩ => by
      let out (r : (Both.Ans G c × G.Func) × Promise.Tb G) : Both.Ans G c × G.Func × Promise.Tb G × (Pair G → G.Dg → G.Stream) :=
        (r.1.1, r.1.2, r.2, fun ω => after X M ω.2 c r.1.1 (hidF s (f ω)))
      refine ⟨fun a => (lawWith (ro (Hash.law G)) (blank <$> left X M c (hidF s a)) T).map out,
        fun ω => (lawWith (ro (Hash.law G)) (blank <$> right X M ω.2 c (hidF s (f ω))) T).map out, fun a => ?_, fun ω => ?_,
        fun a ω m => ?_, fun a y hy => ?_⟩
      · dsimp only
        rw [lawWith_map, PMF.map_comp, PMF.map_comp]
        refine ext_mean fun φ => ?_
        refine (mean_map _ _ _).trans ((mean_congr _ fun r hr => ?_).trans (mean_map _ _ _).symm)
        have e := lawWith_leaves (left_hid (X := X) (M := M) c (hidF s a)) T r hr
        obtain ⟨⟨o, u⟩, T'⟩ := r
        obtain rfl : a = u.hid := e.symm
        rfl
      · dsimp only
        rw [lawWith_map, PMF.map_comp, PMF.map_comp]
        refine ext_mean fun φ => ?_
        refine (mean_map _ _ _).trans ((mean_congr _ fun r hr => ?_).trans (mean_map _ _ _).symm)
        have e := lawWith_leaves (right_hid (X := X) (M := M) (τ := ω.2) c (hidF s (f ω))) T r hr
        obtain ⟨⟨o, u⟩, T'⟩ := r
        show φ (o, u, T') = φ (o, hidF u (after X M ω.2 c o (hidF s (f ω))), T')
        rw [← show u.hid = _ from e]
        rfl
      · dsimp only
        rw [calm (τ := ω.2) good hs fun rid B e =>
          ⟨(m rid B e).1.trans ((hf ω rid).2 B e).1.symm, (m rid B e).2, ((hf ω rid).2 B e).2⟩]
      · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
        have n := (next (hs.hidF a) (Promise.step (X := X) (M := M) c (hidF s a, T) (r.1.1, r.1.2, r.2)
          ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr', rfl⟩)).1).blank blankΩ.1
        exact ⟨⟨n.inv, keeps within good hs n hf⟩, fun a ω => refines hs n⟩)
    g A (Promise.first blankΩ.1, fun _ => none, Prod.fst)
    ⟨⟨⟨nofun, nofun, nofun, nofun⟩, nofun, nofun⟩, fun _ _ => ⟨fun _ => rfl, nofun⟩⟩ 1 1 fun _ _ _ => rfl
  simp only [Pi.one_apply, one_mul] at this
  exact this
end Paper

theorem paperForm : PaperForm := fun G _ within X M good α A => ext_mean fun g => by
  have := Paper.run within good A g
  rw [mean_unif_prod, mean_comm] at this
  simp only [mean_bind, Env.mean_law]
  simp only [drawn, func, oracle, Env.random, mean_bind, mean_map, mean_pure]
  exact this

end SeedEngine.Proof.Game
