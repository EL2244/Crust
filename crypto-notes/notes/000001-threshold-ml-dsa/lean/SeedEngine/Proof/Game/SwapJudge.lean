import SeedEngine.Proof.Game.SwapKeeps
/-! A pass or a fail. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The state after a fail. -/
def failed (F : G.Func) (i : G.H) (n : ℕ) : G.Func := { F with stand := put F.stand i n .over }

/-- The state after a pass. -/
def passed (F : G.Func) (i : G.H) (n : ℕ) (rid : G.Dg) (B : G.Record) (g : G.Dg) (y : G.Outs) (out : G.Result)
    (made : (s : G.S) → G.Out s → Option (Option G.Address × (G.kind s).P)) : G.Func :=
  { F.note rid { B with first := some (g, y) } with
    stand := put F.stand i n (.passed out)
    made := update F.made g (some made)
    holds := fun j g' => F.holds j g' ∨ (j = i ∧ g' = g) }

theorem judge_cases (F : G.Func) (i n o) :
    (∀ a, adversary M (.judge i n o) (hidF F a) = pure ((), hidF F a)) ∨
    (∀ a, adversary M (.judge i n o) (hidF F a) = pure ((), failed (hidF F a) i n)) ∨
    ∃ rid r B x g e got y, F.stand i n = .going rid r ∧ F.records rid = some B ∧ B.priv i = some x ∧ o = some (g, e, got, y) ∧
      ∀ a, adversary M (.judge i n o) (hidF F a) = pure ((),
        if B.Allows ((hidF F a).streams B.req.prog rid) x e ∧ (B.first.elim (F.made g = none) fun a => a.1 = g) then
          passed (hidF F a) i n rid B g ((B.first.map (·.2)).getD y)
            (B.result ((hidF F a).streams B.req.prog rid) x rid i g got ((B.first.map (·.2)).getD y))
            (B.outputs ((hidF F a).streams B.req.prog rid) x rid)
        else failed (hidF F a) i n) := by
  cases hs : F.stand i n with
  | going rid r =>
    cases o with
    | none => exact .inr (.inl fun a => by simp only [adversary, hidF, hs, failed])
    | some o =>
      obtain ⟨g, e, got, y⟩ := o
      cases hB : F.records rid with
      | none => exact .inr (.inl fun a => by simp only [adversary, hidF, hs, hB, failed])
      | some B =>
        cases hx : B.priv i with
        | none => exact .inr (.inl fun a => by simp only [adversary, hidF, hs, hB, hx, failed])
        | some x =>
          exact .inr (.inr ⟨rid, r, B, x, g, e, got, y, rfl, hB, hx, rfl, fun a => by
            simp only [adversary, hidF, hs, hB, hx, failed, passed]
            congr⟩)
  | joined rid => exact .inr (.inl fun a => by simp only [adversary, hidF, hs, failed])
  | _ => exact .inl fun a => by simp only [adversary, hidF, hs]

section Static
variable {P : G.Program} {N : G.Matching}

theorem actual_matched (N : G.Matching) {p : G.Place} (hp : P.Matched p) (W : G.World) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z (.prog p) = P.truth W.toHand x (P.replies v) p :=
  tau_prog (N := N) (w := fun _ => some (v, z)) hp

theorem pub_before {e e' : G.Replies} (h : P.pub e = P.pub e') (r : ℕ) : P.pub (P.before r e) = P.pub (P.before r e') := by
  funext p
  have := congrFun h p
  unfold Program.pub at this ⊢
  unfold Program.before
  split <;> simp_all

theorem matched_of_ask {p : G.Place} (h : P.Loose p ∨ P.Opens p .covered) : P.Matched p := by
  rcases h with ⟨S, φ, w, e⟩ | ⟨S, φ, e⟩ <;> simp only [Program.Matched, e]

theorem run_opens (hP : P.Shape X) {p : G.Place} {how} (hp : P.Opens p how) {r : ℕ} (hr : P.round p ≤ r) (h : G.Hand)
    (x : G.H → G.Priv) (named : G.Replies) : P.run h x named r p = P.truth h x (P.run h x named r) p := by
  obtain ⟨S, φ, e⟩ := hp
  have f := (hP.places p).1
  simp only [Program.Fitted, e] at f
  exact run_formed (by simp only [Program.Formed, e]) f.1 hr h x named

/-- What two complete runs share if they agree at loose and covered places. -/
theorem runs_agree (hP : P.Good N X) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h') (las : h.las = h'.las)
    {x : G.H → G.Priv} {named : G.Replies} {r : ℕ} (hr : P.depth ≤ r)
    (e : ∀ p, P.Loose p ∨ P.Opens p .covered → P.truth h x (P.run h x named r) p = P.truth h' x (P.run h' x named r) p) :
    P.pub (P.run h x named r) = P.pub (P.run h' x named r) ∧
    (∀ c, P.Holds h (P.run h x named r) c ↔ P.Holds h' (P.run h' x named r) c) ∧
    P.gap h (P.run h x named r) = P.gap h' (P.run h' x named r) ∧
    (∀ j, P.late j (Program.held j h.t) = P.late j (Program.held j h'.t)) ∧
    ∀ s o u, P.out s o = some u → P.wire u.wire none h (P.run h x named r) = P.wire u.wire none h' (P.run h' x named r) := by
  obtain ⟨c1, c2⟩ := hP.cancels h h' x named r hh al las fun p hp le => by
    rw [run_opens hP.shape hp le, run_opens hP.shape hp le, e p (.inr hp)]
  obtain ⟨d1, d2, d3, d4⟩ := c2 hr
  refine ⟨funext fun p => ?_, d1, d2, d3, d4 fun p hp => e p (.inl hp)⟩
  unfold Program.pub
  split
  · next S φ how k =>
    have hp : P.Opens p how := ⟨S, φ, k⟩
    have le : P.round p ≤ r := (hP.shape.round_depth fun ⟨_, _, _, k'⟩ => by rw [k] at k'; cases k').trans hr
    rw [run_opens hP.shape hp le, run_opens hP.shape hp le]
    cases how with
    | fixed => exact (hP.unread.1 h h' hh al).1 _ _ _ _ p hp
    | covered => exact e p (.inr hp)
    | bare => exact (c1 p (le.trans (Nat.le_succ r))).1 hp
  · next k => exact run_named (by simp only [Program.Formed, k, not_false_eq_true]) ..
  · next k => exact run_named (by simp only [Program.Formed, k, not_false_eq_true]) ..
  · rfl
end Static

variable {s : Vault G} {rid : G.Dg} {B : G.Record} {ω ω' : Omega G}

theorem left_truth (hB : s.F.records rid = some B) (hl : Left M (plug s ω)) {p : G.Place} {b} (hb : s.log rid (.prog p) = some b)
    (hp : B.req.prog.Matched p) (x : G.Priv) :
    B.req.prog.truth (B.hand ((plug s ω).F.streams B.req.prog rid)) (B.privs x) (B.req.prog.replies b.1) p = b.2.2 :=
  (actual_matched (M B.req.prog) hp ((plug s ω).world rid B) _ _ _).symm.trans ((hl rid B hB).2.1 _ b x hb)

/-- If all matched places are logged, the left test fixes the streams of the name. -/
theorem left_unique (hX : X.Ok M) (hk : Kept X M s rid B) (hB : s.F.records rid = some B)
    (all : ∀ p, B.req.prog.Matched p → ∃ b, s.log rid (.prog p) = some b) (x : G.Priv) (hl : Left M (plug s ω))
    (hl' : Left M (plug s ω')) : (plug s ω').F.streams B.req.prog rid = (plug s ω).F.streams B.req.prog rid := by
  have hP := hk.good hX
  have al := hk.alike (hl' rid B hB).1 (hl rid B hB).1
  have pe := piece_eq hP (hk.values _) al rfl (x := B.privs x)
    (w := fun p => (s.log rid (.prog p)).map fun l => B.req.prog.replies l.1) fun p hp => by
      obtain ⟨b, hb⟩ := all p hp
      simp only [tauP, hb, Option.map_some]
      rw [left_truth hB hl' hb hp, left_truth hB hl hb hp]
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk.known
  have r := al.2.1
  simp only [Record.hand] at pe r
  rw [plug_streams e, plug_streams e] at pe r ⊢
  have := (hP.splits (pick (ω.1 rid) (k B.req.prog rid))).1 (ω'.1 rid) (by rwa [pick_pick]) (by rwa [pick_pick])
  rw [this, pick_plus]

/-- All matched places are logged on views that agree with the run, and loose and covered places are asked. -/
def Complete (s : Vault G) (rid : G.Dg) (B : G.Record) (e : G.Replies) : Prop :=
  ∀ p, B.req.prog.Matched p → ∃ b, s.log rid (.prog p) = some b ∧
    B.req.prog.before (B.req.prog.round p) (B.req.prog.replies b.1) = B.req.prog.before (B.req.prog.round p) e ∧
    (B.req.prog.Loose p ∨ B.req.prog.Opens p .covered → s.asked rid p)

theorem asked_eq (hB : s.F.records rid = some B) {x : G.Priv}
    (hc : Complete s rid B (B.run ((plug s ω).F.streams B.req.prog rid) x))
    (hl : Left M (plug s ω)) (hr : Right M (plug s ω')) (p : G.Place) (hp : B.req.prog.Loose p ∨ B.req.prog.Opens p .covered) :
    B.req.prog.truth (B.hand ((plug s ω).F.streams B.req.prog rid)) (B.privs x) (B.run ((plug s ω).F.streams B.req.prog rid) x) p =
      B.req.prog.truth (B.hand ((plug s ω').F.streams B.req.prog rid)) (B.privs x) (B.run ((plug s ω').F.streams B.req.prog rid) x) p := by
  obtain ⟨b, hb, e, a⟩ := hc p (matched_of_ask hp)
  rw [← truth_before e, left_truth hB hl hb (matched_of_ask hp), (hr rid B hB).2 p b x (a hp) hb]

/-- Two complete runs of a record that agree in what a pass reads. -/
theorem pass_eq {t t' : G.Sets → G.Stream} {x : G.Priv} (own : ∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p)
    (h1 : B.req.prog.pub (B.run t x) = B.req.prog.pub (B.run t' x))
    (h2 : ∀ c, B.req.prog.Holds (B.hand t) (B.run t x) c ↔ B.req.prog.Holds (B.hand t') (B.run t' x) c)
    (h3 : B.req.prog.gap (B.hand t) (B.run t x) = B.req.prog.gap (B.hand t') (B.run t' x))
    (h4 : ∀ k o u, B.req.prog.out k o = some u →
      B.req.prog.wire u.wire none (B.hand t) (B.run t x) = B.req.prog.wire u.wire none (B.hand t') (B.run t' x)) :
    (∀ e, B.Allows t x e ↔ B.Allows t' x e) ∧ (∀ i g got y, B.result t x rid i g got y = B.result t' x rid i g got y) ∧
      B.outputs t x rid = B.outputs t' x rid := by
  refine ⟨fun e => ?_, fun i g got y => ?_, ?_⟩
  · have h5 (p v) (h : B.own p = some v) : B.run t x p = B.run t' x p := run_named (own p (by rw [h]; rfl)) ..
    have h6 : (∀ p v, B.own p = some v → B.run t x p = v) ↔ ∀ p v, B.own p = some v → B.run t' x p = v :=
      forall₃_congr fun p v h => by rw [h5 p v h]
    simp only [Record.Allows, h1, pub_before h1, h2, h3, h6]
  · unfold Record.result
    dsimp only
    congr 1
    · funext p
      unfold Program.showing
      split
      · next k => exact run_named (by simp only [Program.Formed, k, not_false_eq_true]) ..
      · rfl
      · exact congrFun h1 p
    · funext k o
      cases e : B.req.prog.out k o with
      | none => rfl
      | some u => simp only [Option.map_some, h4 k o u e]
  · funext k o
    unfold Record.outputs
    cases e : B.req.prog.out k o with
    | none => rfl
    | some u => simp only [Option.map_some, h4 k o u e]

theorem follows_failed (hs : Inv X M s) (a i n) : Follows M s (failed (hidF s.F a) i n) :=
  Follows.of_records hs ⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩ (fun _ => rfl) rfl

theorem step_judge (ok : G.Ok) (hX : X.Ok M) (i n o) : Step X M (.inl (.inr (.judge i n o))) := by
  refine step_adv _ fun s hs ω ω' hl fair hr => ?_
  show blank <$> adversary M _ (hidF s.F ω.1) = blank <$> adversary M _ (hidF s.F ω'.1) ∧
    Common.Leaves _ (adversary M _ (hidF s.F ω.1))
  rcases judge_cases (M := M) s.F i n o with h | h | ⟨rid, r, B, x, g, e, got, y, st, hB, hx, rfl, h⟩
  · rw [h, h]
    exact ⟨rfl, Follows.of_records hs ⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩ (fun _ => rfl) rfl⟩
  · rw [h, h]
    exact ⟨rfl, follows_failed hs ..⟩
  rw [h, h]
  by_cases sp : B.spoiled
  · rw [if_neg fun k => k.1.1 sp, if_neg fun k => k.1.1 sp]
    exact ⟨rfl, follows_failed hs ..⟩
  have hk := hs.kept rid B hB
  have hP := hk.good hX
  obtain ⟨hd, he, hc⟩ := fair rid r B x st hB hx sp
  subst he
  have agree (ω₂ : Omega G) (h₂ : Right M (plug s ω₂)) := runs_agree hP (hk.values _) (hk.alike (hl rid B hB).1 (h₂ rid B hB).1)
    rfl (B.req.prog.depth_le_span.trans hd) (asked_eq hB hc hl h₂)
  obtain ⟨a1, a2, a3, -, a4⟩ := agree ω' hr
  obtain ⟨b1, b2, b3⟩ := pass_eq (rid := rid) hk.own a1 a2 a3 a4
  have late : Late M s rid B.req.prog := fun ω₁ ω₂ h₁ h₂ j => by
    rw [left_unique hX hk hB (fun p hp => (hc p hp).imp fun _ k => k.1) x hl h₁]
    exact (agree ω₂ h₂).2.2.2.1 j
  by_cases c : B.Allows ((hidF s.F ω.1).streams B.req.prog rid) x (B.run ((plug s ω).F.streams B.req.prog rid) x) ∧
      (B.first.elim (s.F.made g = none) fun a => a.1 = g)
  · rw [if_pos c, if_pos ⟨(b1 _).1 c.1, c.2⟩]
    refine ⟨?_, Follows.of_note hs (Tables.of_note (B' := { B with first := some (g, (B.first.map (·.2)).getD y) }) hs.tables hB
      rfl rfl (fun _ k => k) rfl rfl rfl fun g' o k u v h1 h2 => ?_) rfl hB rfl
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl, hk.own, id, hk.spoiled, fun _ => late⟩⟩
    · have b2' := b2 i g got ((B.first.map (·.2)).getD y)
      change B.result ((hidF s.F ω.1).streams B.req.prog rid) .. = B.result ((hidF s.F ω'.1).streams B.req.prog rid) .. at b2'
      change B.outputs ((hidF s.F ω.1).streams B.req.prog rid) x rid = B.outputs ((hidF s.F ω'.1).streams B.req.prog rid) x rid at b3
      rw [b2', b3]
      rfl
    · by_cases eg : g' = g
      · subst eg
        have h1 : update s.F.made g' (some (B.outputs ((hidF s.F ω.1).streams B.req.prog rid) x rid)) g' = some o := h1
        rw [update_self, Option.some.injEq] at h1
        subst h1
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h2
        exact wire_mem (hk.values _) _ _
      · have h1 : update s.F.made g (some (B.outputs ((hidF s.F ω.1).streams B.req.prog rid) x rid)) g' = some o := h1
        rw [update_of_ne eg] at h1
        exact hs.tables.made g' o k u v h1 h2
  · rw [if_neg c, if_neg fun k => c ⟨(b1 _).2 k.1, k.2⟩]
    exact ⟨rfl, follows_failed hs ..⟩

end SeedEngine.Proof.Game.Swap
