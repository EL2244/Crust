import SeedEngine.Proof.Game.MendHidesRel
import SeedEngine.Proof.Game.SwapUser
/-! The calls of honest parties keep the relation. -/
noncomputable section
namespace SeedEngine.Proof.Game.Hide
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {pass pv : Prop} {s s' : G.Func}

/-- Equal answers and related states. -/
abbrev Next (X : G.Profile) (M : G.Program → G.Matching) (pass pv : Prop) {A : Type} (r r' : A × G.Func) : Prop :=
  r.1 = r'.1 ∧ Rel X M pass pv r.2 r'.2

theorem Recs.still {u u' : G.Func} (h : Recs X M pass pv s s') (k : u.known = s.known) (k' : u'.known = s'.known)
    (hid : u.hid = s.hid) (hid' : u'.hid = s'.hid) (r : u.records = s.records) (r' : u'.records = s'.records)
    (went : u.went = s.went) (going : ∀ i n rid r, u.stand i n = .going rid r → s.stand i n = .going rid r) : Recs X M pass pv u u' :=
  h.same (k'.trans (h.known.trans k.symm)) (fun _ => k) hid hid' r r' (fun _ _ _ e => .inl (went ▸ e))
    fun i n rid r e => .inl ⟨r, going i n rid r e⟩

theorem Rel.stored (h : Rel X M pass pv s s') {t t' : G.Store} (k : Stores t t') (e : pv → t' = t) :
    Rel X M pass pv { s with store := t } { s' with store := t' } :=
  { h with store := k, kept := e, recs := h.recs.still rfl rfl rfl rfl rfl rfl rfl fun _ _ _ _ => id }

theorem Rel.unsalt (h : Rel X M pass pv s s') (i : G.H) :
    Rel X M pass pv { s with salt := update s.salt i none } { s' with salt := update s'.salt i none } :=
  { h with
    salt := by rw [h.salt]
    salted := fun j k => h.salted j (salt_less i j k)
    recs := h.recs.still rfl rfl rfl rfl rfl rfl rfl fun _ _ _ _ => id }

theorem step_draw (h : Rel X M pass pv s s') (i) : Twin (Next X M pass pv) (user X (.draw i) s) (user X (.draw i) s') := by
  simp only [user, h.recs.known]
  split_ifs with c
  · refine (Twin.refl _).map fun a b e => ⟨congrArg some e, ?_⟩
    subst e
    exact { h with
      count := by simp only [h.count]
      salt := by simp only [h.salt]
      stood := fun j => by
        by_cases k : j = i
        · subst k; simpa only [update_self] using h.store
        · simpa only [update_of_ne k] using h.stood j
      salted := fun j k => by
        by_cases e : j = i
        · exact e ▸ c
        · exact h.salted j (by simpa only [update_of_ne e] using k)
      recs := h.recs.still rfl h.recs.known.symm rfl rfl rfl rfl rfl fun _ _ _ _ => id }
  · exact .ret ⟨rfl, h⟩

theorem step_give (h : Rel X M pass pv s s') (i n y) : Twin (Next X M pass pv) (user X (.give i n y) s) (user X (.give i n y) s') :=
  .ret ⟨rfl, { h with entry := by simp only [h.entry], recs := h.recs.still rfl rfl rfl rfl rfl rfl rfl fun _ _ _ _ => id }⟩

theorem step_result (h : Rel X M pass pv s s') (no : ¬ pass) (i n) :
    Twin (Next X M pass pv) (user X (.result i n) s) (user X (.result i n) s') := by
  refine .ret ⟨?_, h⟩
  dsimp only
  rw [((h.stand i n).resolve_right fun k => no k.1).1]

theorem step_peek (hG : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) (h : Rel X M pass pv s s') (i n late) :
    Twin (Next X M pass pv) (user X (.peek i n late) s) (user X (.peek i n late) s') := by
  refine .ret ⟨?_, h⟩
  dsimp only
  rw [h.went]
  cases e : s.went i n with
  | none => rfl
  | some y =>
    obtain ⟨B, hB, k⟩ := h.recs.went i n y e
    obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
    simp only [Option.bind_some, hB, hB', Option.some.injEq, exists_eq_left', ← k]
    split_ifs with a b
    · rw [(pair.first b).2.2.2 i]
    · rfl
    · exact congrArg some (((hG _ _ pair.tidy.parse).unread.1 _ _ pair.tidy.values pair.alike).2.2.2.2 i)

/-- A party joins a record, and the hidden stream is set afresh. -/
theorem Rel.joins (h : Rel X M pass pv s s') {i priv priv' rid} {B : G.Record} {las : G.Lass} {pr} (kn : s.known.isSome)
    (pair : Pair X M pass pv B las pr (s.streams B.req.prog rid) (s'.streams B.req.prog rid))
    (old : ∀ B₀, s.records rid = some B₀ → B₀ = B)
    (hi : i ∈ B.req.prog.targets) (hc : i ∉ G.corrupt) (ha : B.req.prog.allowed i priv) (new : B.priv i = none)
    (hp : priv' = priv ∨ pv ∧ B.req.prog.Sealed ∧ i ∉ G.plus.1 ∧ B.req.prog.Blind i priv priv') :
    Rel X M pass pv ((joins s i priv rid B).reset B.req.prog (M B.req.prog) rid fun _ => True)
      ((joins s' i priv' rid { B with las := las, priv := pr }).reset B.req.prog (M B.req.prog) rid fun _ => True) := by
  have nj : ¬ B.Joined := fun k => by simpa [new] using k i hi hc
  obtain ⟨a1, a2, -⟩ := reset_spec (s := Swap.joins s i priv rid B) (P := B.req.prog) (N := M B.req.prog) (rid := rid)
    (T := fun _ => True) kn ⟨_, by rw [pick_self], trivial⟩
  obtain ⟨b1, b2, -⟩ := reset_spec (s := Swap.joins s' i priv' rid { B with las := las, priv := pr }) (P := B.req.prog)
    (N := M B.req.prog) (rid := rid)
    (T := fun _ => True) (h.recs.known ▸ kn) ⟨_, by rw [pick_self], trivial⟩
  have tidy : Tidy X { B with priv := update B.priv i (some priv) } (s.streams B.req.prog rid) :=
    { pair.tidy with
      allowed := fun j a e => by
        by_cases k : j = i
        · subst k
          obtain rfl : priv = a := by simpa using e
          exact ha
        · exact pair.tidy.allowed j a (by simpa only [update_of_ne k] using e)
      stands := fun p j v e a r m g q => by
        have k : j ≠ i := fun k => by simpa [k, new] using (pair.tidy.entry j _ e g).2
        exact pair.tidy.stands p j v e a r m g (by simpa only [update_of_ne k] using q)
      entry := fun j r e g => by
        have k : j ≠ i := fun k => by simpa [k, new] using (pair.tidy.entry j _ e g).2
        simpa only [update_of_ne k] using pair.tidy.entry j r e g }
  exact { h.unsalt i with
    stand := by
      have := runs_put h.stand i (s.count i) (b := .joined rid) (.inl ⟨rfl, nofun⟩)
      rwa [show put s'.stand i (s.count i) (.joined rid) = put s'.stand i (s'.count i) (.joined rid) by rw [h.count]] at this
    recs := h.recs.note (B := { B with priv := update B.priv i (some priv) }) (las := las) (pr := update pr i (some priv')) kn rfl rfl
      (reset_hid _ _ _ _) (reset_hid _ _ _ _) rfl rfl
      ⟨tidy.congr (pv := pv) a1.symm tidy.values.2 fun _ => .inl rfl, pair.mem, a1.trans (pair.known.trans b1.symm),
        a2.trans (pair.rest.trans b2.symm), fun f => absurd (pair.first f).2.1 nj, fun j => by
          by_cases k : j = i
          · subst k
            simp only [update_self]
            exact hp.imp (congrArg some) fun w => ⟨_, _, rfl, rfl, w⟩
          · simpa only [update_of_ne k] using pair.priv j, pair.same⟩
      (fun B₀ e => by obtain rfl := old B₀ e; exact ⟨rfl, fun k => absurd k nj⟩) rfl
      fun j m z r e => ⟨r, (going_put e).resolve_right fun k => nomatch k.2.2⟩ }

theorem step_start (h : Rel X M pass pv s s') (i x) {priv priv'}
    (hp : ∀ y, X.parse x = some y → priv' = priv ∨ pv ∧ y.prog.Sealed ∧ i ∉ G.plus.1 ∧ y.prog.Blind i priv priv') :
    Twin (Next X M pass pv) (forgetting X M (.start i x priv) s) (forgetting X M (.start i x priv') s') := by
  cases hy : X.parse x with
  | none =>
    simp only [forgetting, user, hy]
    exact .ret ⟨rfl, h⟩
  | some y =>
    have ad : (fun g k o => if s'.holds i g then ((s'.made g).bind (· k o)).bind (·.1) else none) =
        fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none := by
      funext g k o
      rw [h.holds, ((h.made g).2 k o).1]
    have al : y.prog.allowed i priv' ↔ y.prog.allowed i priv :=
      (hp y hy).elim (fun k => by rw [k]) fun k => iff_of_true k.2.2.2.2.1 k.2.2.2.1
    have fits : y.Fits i (s'.salt i) priv' (fun g k o => if s'.holds i g then ((s'.made g).bind (· k o)).bind (·.1) else none)
        (s'.stood i) ↔ y.Fits i (s.salt i) priv
          (fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none) (s.stood i) := by
      rw [ad, h.salt]
      simp only [Request.Fits, (h.stood i).isSome, al]
    by_cases c : y.Fits i (s.salt i) priv
        (fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none) (s.stood i)
    · have hi := h.salted i (by rw [c.2.1]; rfl)
      have e (u : G.Func) (priv : G.Priv) (k : y.Fits i (u.salt i) priv
          (fun g k o => if u.holds i g then ((u.made g).bind (· k o)).bind (·.1) else none) (u.stood i)) :
          forgetting X M (.start i x priv) u = .ask (.name x) fun rid => .ret ((started u i x y priv rid).1,
            ((started u i x y priv rid).1.map fun a =>
              (started u i x y priv rid).2.reset y.prog (M y.prog) a.1 fun _ => True).getD (started u i x y priv rid).2) := by
        simp only [forgetting, user, hy, if_pos k, Option.bind_some]
        rfl
      rw [e s _ c, e s' _ (fits.2 c)]
      refine .ask _ fun rid => .ret ?_
      cases hB : s.records rid with
      | none =>
        have same : s'.streams (fresh s x y).req.prog rid = s.streams (fresh s x y).req.prog rid :=
          streams_congr h.recs.known (h.recs.none rid hB).2
        have car (k u) : (fresh s x y).car k u ∈ (G.kind k).W ∧ (fresh s' x y).car k u = (fresh s x y).car k u := by
          simp only [fresh]
          cases r : y.prog.reads k u with
          | none => exact ⟨zero_mem _, rfl⟩
          | some a =>
            have z := c.2.2.2.2.1 k u a r
            beta_reduce at z
            split_ifs at z
            have m := (h.made (y.source k u).1).2 k (y.source k u).2
            exact ⟨m.2.1, by simp only [Option.bind_some, m.2.2 (by rw [z]; rfl)]⟩
        have fr : fresh s' x y = { fresh s x y with las := s'.store.at none } := by
          have : (fresh s' x y).car = (fresh s x y).car := funext fun k => funext fun u => (car k u).2
          simp only [fresh] at this ⊢
          rw [this]
        simp only [started, hB, (h.recs.none rid hB).1, Option.getD_none, fr]
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        refine ⟨by simp only [h.count], ?_⟩
        exact h.joins (B := fresh s x y) hi.2 ⟨⟨hy, ⟨fun k u => ⟨(car k u).1, rfl⟩, fun k l => (h.store.mem k l).1⟩, nofun, nofun,
          nofun, nofun⟩, fun k l => (h.store.mem k l).2, by rw [same], by rw [same], nofun, fun _ => .inl rfl,
          fun k => by rw [h.kept k]; rfl⟩ (by simp [hB]) c.1 hi.1 c.2.2.1 rfl (hp y hy)
      | some B =>
        obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
        simp only [started, hB, hB', Option.getD_some, pair.priv.none]
        split_ifs with k
        · obtain rfl : y = B.req := Option.some.inj (hy.symm.trans (k.1 ▸ pair.tidy.parse))
          exact ⟨by simp only [h.count],
            h.joins hi.2 pair (fun _ z => Option.some.inj (z.symm.trans hB)) c.1 hi.1 c.2.2.1 k.2 (hp _ hy)⟩
        · exact ⟨rfl, h.unsalt i⟩
    · simp only [forgetting, user, hy, if_neg c, if_neg (mt fits.1 c)]
      exact .ret ⟨rfl, h⟩

end SeedEngine.Proof.Game.Hide
