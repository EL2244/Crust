import SeedEngine.Proof.Game.MendHidesUser
/-! The calls of the adversary keep the relation, other than a verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game.Hide
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {pass pv : Prop} {s s' : G.Func}

theorem step_hash (h : Rel X M pass pv s s') (z) : Twin (Next X M pass pv) (adversary M (.hash z) s) (adversary M (.hash z) s') :=
  (Twin.refl _).map fun _ _ e => ⟨e, h⟩

theorem step_fix (h : Rel X M pass pv s s') (k) : Twin (Next X M pass pv) (adversary M (.fix k) s) (adversary M (.fix k) s') :=
  .ret ⟨rfl, { h with
    salted := fun i a => ⟨(h.salted i a).1, rfl⟩
    recs := h.recs.same (by simp only [h.recs.known]) (fun a => by
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 a
      simp only [e, Option.getD_some]) rfl rfl rfl rfl (fun _ _ _ => .inl) fun _ _ _ r e => .inl ⟨r, e⟩ }⟩

theorem step_points (h : Rel X M pass pv s s') : Twin (Next X M pass pv) (adversary M .points s) (adversary M .points s') := by
  refine .ret ⟨funext fun j => ?_, h⟩
  dsimp only
  split_ifs with c
  exacts [h.store.points c, rfl]

theorem step_go (h : Rel X M pass pv s s') (i n) : Twin (Next X M pass pv) (adversary M (.go i n) s) (adversary M (.go i n) s') := by
  refine .ret ⟨rfl, ?_⟩
  rcases (h.stand i n).cases with e | ⟨out, out', e, e'⟩
  · cases k : s.stand i n with
    | joined rid =>
      cases hB : s.records rid with
      | none => simpa only [e, k, hB, (h.recs.none rid hB).1] using h
      | some B =>
        obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
        simp only [e, k, hB, hB']
        by_cases c : B.Joined
        · rw [if_pos c, if_pos (pair.joined.2 c)]
          exact { h with
            went := by simp only [h.went]
            stand := runs_put h.stand i n (.inl ⟨rfl, nofun⟩)
            recs := h.recs.same h.recs.known (fun _ => rfl) rfl rfl rfl rfl
              (fun j m y z => by
                rcases put_cases s.went i n (some (B.req.prog, rid)) j m with ⟨-, -, a⟩ | ⟨-, a⟩
                · obtain rfl := Option.some.inj (a.symm.trans z)
                  exact .inr ⟨B, hB, rfl⟩
                · exact .inl (a.symm.trans z))
              fun j m z r a => (going_put a).imp (fun a => ⟨r, a⟩) fun a => by cases a.2.2; exact ⟨B, hB, c⟩ }
        · rwa [if_neg c, if_neg (mt pair.joined.1 c)]
    | _ => simpa only [e, k] using h
  · simpa only [e, e'] using h

/-- A change of a record that leaves the streams as they are. -/
theorem Rel.noted (h : Rel X M pass pv s s') {rid B C las pr} (hB : s.records rid = some B)
    (pair : Pair X M pass pv C las pr (s.streams C.req.prog rid) (s'.streams C.req.prog rid)) (req : C.req = B.req)
    (jn : B.Joined → C.Joined) :
    Rel X M pass pv (s.note rid C) (s'.note rid { C with las := las, priv := pr }) :=
  { h with
    recs := h.recs.note (h.recs.some _ _ hB).1 rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl pair
      (fun B₀ e => by obtain rfl := Option.some.inj (e.symm.trans hB); exact ⟨req, jn⟩) rfl fun _ _ _ r e => ⟨r, e⟩ }

theorem step_name (h : Rel X M pass pv s s') (rid e) :
    Twin (Next X M pass pv) (adversary M (.name rid e) s) (adversary M (.name rid e) s') := by
  refine .ret ⟨rfl, ?_⟩
  cases hB : s.records rid with
  | none => simpa only [hB, (h.recs.none rid hB).1] using h
  | some B =>
    obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
    simp only [hB, hB', pair.joined]
    obtain ⟨t, mem, kn, rest, first, priv, same⟩ := pair
    split_ifs with c
    · exact h.noted hB ⟨⟨t.1, t.2, t.3, t.4, t.5, t.6⟩, mem, kn, rest, fun f => absurd (first f).2.2.1 (not_le.2 c.2), priv, same⟩
        rfl id
    · exact h

theorem step_spoil (h : Rel X M pass pv s s') (rid) :
    Twin (Next X M pass pv) (adversary M (.spoil rid) s) (adversary M (.spoil rid) s') := by
  refine .ret ?_
  cases hB : s.records rid with
  | none => simp only [(h.recs.none rid hB).1]; exact ⟨rfl, h⟩
  | some B =>
    obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
    simp only [hB', pair.joined]
    obtain ⟨t, mem, kn, rest, first, priv, same⟩ := pair
    split_ifs with c
    · exact ⟨by rw [rest, priv.eq c.1], h.noted hB ⟨⟨t.1, t.2, t.3, t.4, t.5, t.6⟩, mem, kn, rest, first, priv, same⟩ rfl id⟩
    · exact ⟨rfl, h⟩

variable (hG : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X)
include hG

theorem step_show (τ : G.Dg → G.Replies) (h : Rel X M pass pv s s') (rid places) :
    Twin (Next X M pass pv) (drawing M τ (.show rid places) s) (drawing M τ (.show rid places) s') := by
  refine .ret ⟨funext fun p => ?_, h⟩
  cases hB : s.records rid with
  | none => simp [hB, (h.recs.none rid hB).1]
  | some B =>
    obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
    have good := hG _ _ pair.tidy.parse
    have one : (∃ j x, pr j = some x) ↔ ∃ j x, B.priv j = some x := by
      simp only [← Option.isSome_iff_exists, pair.priv.isSome]
    simp only [hB, hB', Option.some.injEq, exists_eq_left']
    by_cases c : B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧ B.req.prog.Veiled p
    · rw [if_pos c, if_pos ⟨pair.joined.2 c.1, c.2⟩]
    · rw [if_neg c, if_neg fun k => c ⟨pair.joined.1 k.1, k.2⟩]
      by_cases d : B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧
          (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) ∧ ∃ j x, B.priv j = some x
      · rw [dif_pos d, dif_pos ⟨pair.joined.2 d.1, d.2.1, d.2.2.1, d.2.2.2.1, one.2 d.2.2.2.2⟩]
        have nv : ¬ B.req.prog.Veiled p := fun v => c ⟨d.1, d.2.1, d.2.2.1, v⟩
        obtain ⟨how, o⟩ := d.2.2.2.1.resolve_left fun l => nv (.inl l)
        cases how with
        | fixed => exact (good.unread.1 _ _ pair.tidy.values pair.alike).1 _ _ _ _ p o
        | covered => exact absurd (.inr o) nv
        | bare =>
          obtain rfl := pair.priv.eq (unsealed o)
          exact bare_eq good pair.tidy.values pair.alike _ _ _ d.2.2.1 o
      · rw [dif_neg d, dif_neg fun k => d ⟨pair.joined.1 k.1, k.2.1, k.2.2.1, k.2.2.2.1, one.1 k.2.2.2.2⟩]

theorem enter_eq {B las pr t t'} (pair : Pair X M pass pv B las pr t t') {x x' : G.Priv} (i : G.H)
    (hx : x = x' ∨ pv ∧ B.req.prog.Sealed ∧ i ∉ G.plus.1 ∧ B.req.prog.Blind i x x') {r : ℕ} (hr : r ≤ B.stage + 1)
    (e : G.Replies) (y : G.Entry) (offset u : G.Replies) :
    ({ B with las := las, priv := pr } : G.Record).enter t' x' i r e y offset u =
      ((B.enter t x i r e y offset u).1, { (B.enter t x i r e y offset u).2 with las := las, priv := pr }) := by
  have hP := hG _ _ pair.tidy.parse
  have U := hP.unread.1 _ _ pair.tidy.values pair.alike
  have hs (a : G.Replies) : ({ B with las := las, priv := pr } : G.Record).shownTerms t' x' i r a offset u =
      B.shownTerms t x i r a offset u := funext fun p => by
    simp only [Record.shownTerms]
    split_ifs with k k'
    · rw [Record.run, Record.run, summed_eq hP pair.tidy.values pair.alike
        (x' := ({ B with las := las, priv := pr } : G.Record).privs x') (fun ns => by
          rw [pair.priv.eq ns, ← hx.resolve_right fun w => ns w.2.1]; rfl) _ _ (k.1 ▸ hr)]
    · rfl
    · rfl
  unfold Record.enter
  extract_lets P o a d lists P' o' a' d' lists'
  have ha : a = a' := funext fun p => ((U.2.2.1 i x e y p).trans
    (hx.elim (fun w => by rw [w]; rfl) fun w => (w.2.2.2.2.2 _ _ p).2 e y)).symm
  have hd : d = d' := by simp only [d, d', ha, hs]; rfl
  have hl : lists = lists' := funext fun p => by
    simp only [lists, lists', P, P']
    split_ifs
    · cases k : B.req.prog.role p with
      | input j value =>
        simp only
        split_ifs with c
        · rw [truth_plus pair.alike.1 pair.alike.2.2.2 k (c.1 ▸ c.2), hx.resolve_right fun w => w.2.2.1 c.2]
        · rfl
      | note j value =>
        simp only
        split_ifs with c
        · subst c
          rw [hd]
          exact congrArg some ((U.2.2.2.1 p j value x _ _ k).trans (hx.elim (fun w => by rw [w]; rfl) fun w =>
            congrFun (congrFun ((w.2.2.2.2.2 _ _ p).1 value k) _) _)).symm
        · rfl
      | _ => rfl
    · rfl
  simp only [ha, hd, hl]
  rfl

omit hG in
theorem Tidy.enter {B : G.Record} {t} (h : Tidy X B t) {x i} (hx : B.priv i = some x) {y : G.Entry} (r e offset u) :
    Tidy X (B.enter t x i r e y offset u).2 t where
  parse := h.parse
  values := h.values
  allowed := h.allowed
  own p hp := by
    by_cases k : (B.own p).isSome
    · exact h.own p k
    · simp only [Record.enter, Option.isSome_or, Bool.or_eq_true, k, or_false, Bool.false_eq_true] at hp
      show ¬ B.req.prog.Formed p
      unfold Program.Formed
      split_ifs at hp
      · cases e : B.req.prog.role p with
        | input j value =>
          simp only [e] at hp ⊢
          split_ifs at hp with c
          · exact not_not.2 (c.1 ▸ c.2)
          · simp at hp
        | note => exact id
        | _ => simp [e] at hp
      · simp at hp
  stands p j v e' a k m g q := by
    replace k : B.req.prog.role p = .input j v := k
    rcases put_cases B.given i r (some e) j (B.req.prog.round p) with ⟨rfl, rfl, z⟩ | ⟨c, z⟩
    · obtain rfl := Option.some.inj (z.symm.trans g)
      obtain rfl := Option.some.inj (hx.symm.trans q)
      simp only [Record.enter, k, m, and_self, if_true, Option.some_or]
      rfl
    · have := h.stands p j v e' a k m (z.symm.trans g) q
      simp only [Record.enter, k]
      split_ifs with b d
      · exact absurd ⟨d.1, b⟩ c
      all_goals exact this
  entry j m e' g := by
    refine ⟨⟨y⟩, ?_⟩
    rcases put_cases B.given i r (some e) j m with ⟨rfl, -, -⟩ | ⟨-, z⟩
    · exact Option.isSome_iff_exists.2 ⟨x, hx⟩
    · exact (h.entry j m e' (z.symm.trans g)).2

theorem step_enter (h : Rel X M pass pv s s') (i n e offset) :
    Twin (Next X M pass pv) (adversary M (.enter i n e offset) s) (adversary M (.enter i n e offset) s') := by
  have still : Twin (Q := G.Hash) (R := Hash.Ans G) (Next X M pass pv) (pure ((0 : G.Replies), s)) (pure (0, s')) := .ret ⟨rfl, h⟩
  rcases (h.stand i n).cases with e₁ | ⟨out, out', e₁, e₂⟩
  · cases k₁ : s.stand i n with
    | going rid r =>
      cases k₂ : s.entry i n with
      | none => simpa only [adversary, e₁, h.entry, k₁, k₂] using still
      | some y =>
        cases hB : s.records rid with
        | none => simpa only [adversary, e₁, h.entry, k₁, k₂, hB, (h.recs.none rid hB).1] using still
        | some B =>
          obtain ⟨-, las, pr, hB', pair⟩ := h.recs.some _ _ hB
          cases k₃ : B.priv i with
          | none => simpa only [adversary, e₁, h.entry, k₁, k₂, hB, hB', k₃, (pair.priv.none i).2 k₃] using still
          | some x =>
            obtain ⟨x', k₄, hx⟩ := pair.priv.some k₃
            have early := ((hG _ _ pair.tidy.parse).unread.1 _ _ pair.tidy.values pair.alike).2.2.2.2 i
            simp only [Record.hand] at early
            simp only [adversary, e₁, h.entry, k₁, k₂, hB, hB', k₃, k₄]
            split_ifs with c
            · refine (Twin.refl _).map fun u u' z => ?_
              subst z
              rw [enter_eq hG pair i hx c.2.2, ← early]
              refine ⟨rfl, ?_⟩
              have := h.noted (C := (B.enter (s.streams B.req.prog rid) x i r (B.extend i r e)
                (y (B.req.prog.early i (Program.held i (s.streams B.req.prog rid)))) offset u).2) hB
                ⟨pair.tidy.enter k₃ .., pair.mem, pair.known, pair.rest, pair.first, pair.priv, pair.same⟩ rfl id
              exact { this with
                entry := rfl
                stand := runs_put h.stand i n (.inl ⟨rfl, nofun⟩)
                recs := this.recs.same this.recs.known (fun _ => rfl) rfl rfl rfl rfl (fun _ _ _ => .inl)
                  fun j m z w a => .inl ((going_put (a := s.stand) (i := i) (n := n) (b := .going rid (r + 1)) a).elim
                    (fun b => ⟨w, b⟩) fun b => ⟨r, by rw [b.1, b.2.1, ← (Stand.going.inj b.2.2).1]; exact k₁⟩) }
            · exact still
    | _ => simpa only [adversary, e₁, k₁] using still
  · simpa only [adversary, e₁, e₂] using still

end SeedEngine.Proof.Game.Hide
