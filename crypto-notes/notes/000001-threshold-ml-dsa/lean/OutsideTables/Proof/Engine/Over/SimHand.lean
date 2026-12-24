import OutsideTables.Proof.Engine.Over.Hand.Match
import MoulinTables.Proof.Engine.Touch.Law

/-! # A helper hands off: both sides agree -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item)
open MoulinCores (coupled_maps)
namespace Over.Hand
section Count
omit [Draws]
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
/-- The book after the count of a list of attempts. -/
def countedAll (cap : ℕ) (b : Name) (l : List ℕ) (B : Book p) : Book p := l.foldl (fun B i => counted cap B (nameOf b i)) B
theorem counted_form (b) : ∀ (l : List ℕ) (B : Book p), ∃ c t, ∀ M, countedAll cap b l { B with made := M } = { B with made := M, committed := c, tries := t }
  | [], _ => ⟨_, _, fun _ => rfl⟩
  | i :: l, U => by
    by_cases h : nameOf b i ∉ U.committed ∧ U.tries < cap
    · obtain ⟨c, t, e⟩ := counted_form b l { U with committed := insert (nameOf b i) U.committed, tries := U.tries + 1 }
      exact ⟨c, t, fun M => (congrArg (countedAll cap b l) (if_pos h)).trans (e M)⟩
    · obtain ⟨c, t, e⟩ := counted_form b l U
      exact ⟨c, t, fun M => (congrArg (countedAll cap b l) (if_neg h)).trans (e M)⟩
theorem booked_commit {W : Desk R} (V : Vault p) {n s} (hk : W.book.key ≠ none) (hm : .attempt n ∈ W.book.made) (hs : s.Sums C n) :
    (·.2) <$> booked C Cs cap key True (.commit n s) (W, V) = pure ({ W with book := counted cap W.book n }, V) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [booked, Book.step, e, Book.act, hm, hs, true_and, and_true, counted]
  split_ifs
  · simp only [serve_map, vault, serve_call, Stays, Bool.false_eq_true, if_false, map_pure]
  · simp only [serve_pure, map_pure]
theorem fold_commit (V : Vault p) (b) (s : Name → MoulinTables.Split p.helpers) (hs : ∀ n, (s n).Sums C n) : ∀ (l : List ℕ) {W : Desk R}, W.book.key ≠ none →
    (∀ i ∈ l, .attempt (nameOf b i) ∈ W.book.made) →
    l.foldlM (fun t i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (s (nameOf b i))) t) (W, V) =
      pure ({ W with book := countedAll cap b l W.book }, V)
  | [], _, _, _ => rfl
  | i :: l, W, hk, hm => by
    have a : (counted cap W.book (nameOf b i)).key = W.book.key := by unfold counted; split_ifs <;> rfl
    have a' : (counted cap W.book (nameOf b i)).made = W.book.made := by unfold counted; split_ifs <;> rfl
    rw [List.foldlM_cons, booked_commit V hk (hm i List.mem_cons_self) (hs _), pure_bind,
      fold_commit V b s hs l (a.trans_ne hk) fun j hj => a' ▸ hm j (List.mem_cons_of_mem _ hj)]
    rfl
end Count
theorem noise_same {p : Profile} {R : Rings p} {m m' : Mine R} {b x} (h : Same m m' b x) {ν ν' : Named R} (sl : ν.slot = ν'.slot) (mv : ν.move = ν'.move)
    (a : p.Helper) : ∀ i < x.attempts, noiseBy m ν a (nameOf b i) = noiseBy m' ν' a (nameOf b i) := fun i hi => by
  obtain ⟨u₁, u₂, -⟩ := h.attempts i hi
  simp only [noiseBy, Mine.shares, Mine.share₁, Mine.share₂, u₁, u₂, sl, mv]
end Over.Hand
open Over Over.Hand

theorem simHand (vo : ValuesOut) : SimHand := by
  intro p F C C' Cs cap X g key ε ε' x G hx
  cases x <;> try exact hx.elim
  rename_i a n ν
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have runs : c.runs = s.runs := R.runs
  have idle : Coupled (fun a b => a.2.1.clash ∨ a.1 = b.1 ∧ Rel X g key a.2 b.2) 1 0 (fixed g (pure ((none : Option (Handed F.R)), s, f, ρ) : O F C C' _))
      (fixed g (pure ((none : Option (Handed F.R)), c, W, V) : O F C C' _)) := Coupled.pure (.inr ⟨rfl, R⟩)
  have st := R.twin.stand a n
  simp only [lateLeft, Over.left, trimmed, turnBy, Over.right, Copy.move, runs]
  rcases e : s.runs a n with _ | ⟨rid, o⟩
  · exact idle
  obtain ⟨-, -, B, rec, bx, pv, h⟩ := R.noted.runs a n rid o e
  have book : W.book = { s.desk.book with made := W.book.made } := R.desks.book
  have ord : W.book.orders (F.number rid) = some o.toOrder := (congrArg (·.orders (F.number rid)) book).trans (R.desks.orders a n rid o e)
  have res : serveRuns X (port ((F.runPorts C C').result a n)) f = port (user X.profile (.result a n) f) := serveRuns_user f _
  dsimp only at st
  by_cases done : (a, n) ∈ s.done
  · have no : ¬ W.Ready C a (F.number rid) o.toOrder := fun r => r.2.2.2.1 ((R.desks.handed _ _).2 ⟨n, rid, o, done, e, rfl⟩)
    simp only [Option.elim_some, if_pos done]
    split
    · rename_i h₁ _
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h₁)
      erw [serveWire_map, serveWire_move]
      simp only [moveBy, ord, Option.elim_some, if_neg no]
      exact idle
    · exact idle
  simp only [Option.elim_some, if_neg done, serveRuns_bind, res]
  rcases fa : f.stand a n with _ | _ | _ | _ | out <;> rcases cb : c.func.stand a n with _ | _ | _ | _ | out' <;> rw [fa, cb] at st <;>
    simp only [user, fa] <;> try first | exact idle | exact st.elim
  obtain ⟨out₁, y, got, w, fst, res⟩ : ∃ out y got, f.stand a n = .passed out ∧ B.first = some (out.digest, y) ∧
      out = B.result (Frame.under f rid) () rid a out.digest got y := by
    rw [← R.sound.even B.req.prog rid]
    rcases h with h | ⟨_, h⟩ | h | h <;> first | exact h | (rw [fa] at h; cases h)
  obtain rfl : out = out₁ := by rw [fa] at w; injection w
  obtain ⟨touched, o', bx', fits, req, -, fair, -, hon⟩ := R.sound.request rid B rec
  obtain rfl : o = o' := Sum.inl.inj (bx.symm.trans bx')
  have hk : s.desk.book.key ≠ none := R.noted.keyed a n (by rw [show s.runs a n = _ from e]; nofun)
  have wk : W.book.key ≠ none := (congrArg (·.key) book).trans_ne hk
  have hy : (((c.func.records rid).bind (·.first)).map (·.2)).getD 0 = y := by
    have := R.twin.records rid
    rw [show f.records rid = _ from rec] at this
    generalize c.func.records rid = r at this
    cases this with | some q => rw [q, Option.bind_some, fst]; rfl
  have inj {r r' : F.Dg} (q : F.number r = F.number r') : r = r' := (Fintype.equivFin _).injective (Fin.ext q)
  have made (z : Item) (q : o.toOrder.Has (F.number rid) z) (k : ∀ n, z ≠ .coin n) : z ∈ W.book.made := by
    rcases z with z | z | z
    · exact (R.secrets.made _).2 ⟨rid, ⟨_, q.2.trans_le fits.2.1⟩, touched, .inl (congrArg _ ((Nat.pair_unpair z).symm.trans (congrArg (Nat.pair · _) q.1)))⟩
    · exact (R.secrets.made _).2 ⟨rid, ⟨_, q.2.trans_le fits.2.2.1⟩, touched, .inr (congrArg _ ((Nat.pair_unpair z).symm.trans (congrArg (Nat.pair · _) q.1)))⟩
    · exact (k z rfl).elim
  have ready : W.Ready C a (F.number rid) o.toOrder := ⟨hon a pv, wk, fits, fun q => by
    obtain ⟨n', rid', o', d, e', q⟩ := (R.desks.handed _ _).1 q
    obtain rfl := inj q
    exact done (R.noted.one a n n' rid o o' e e' ▸ d), made⟩
  erw [hy, serveWire_map, serveWire_move]
  simp only [moveBy, ord, Option.elim_some, if_pos ready, port_pure, pure_bind]
  generalize hν : s.desk.naming (F.number rid) (parts ν) = ν₁
  generalize hν' : W.naming (F.number rid) { parts ν with points l := learn fun k o => y k o l } = ν₂
  have rel : ν₂ = { ν₁ with points := ν₂.points } ∧ ν₁.slot = (fun n => F.nonceSlot n.unpair.2) ∧ ν₁.move = 0 ∧
      (∀ l, { ν₂.points l with toKeyPart := {} } = learn fun k o => y k o l) ∧ ∀ l, (ν₂.points l).toKeyPart = s.desk.key l := by
    have := R.desks.named (F.number rid)
    have pts : W.key = s.desk.key := R.desks.points
    subst hν hν'
    unfold Desk.naming
    generalize s.desk.named (F.number rid) = u at this
    generalize W.named (F.number rid) = u' at this
    cases this with
    | none => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun l => congrFun pts l⟩
    | some q =>
      obtain ⟨q₁, q₂, q₃, rid', B', d', y', q₄, q₅, q₆, q₇⟩ := q
      obtain rfl := inj q₄
      obtain rfl := Option.some.inj (rec.symm.trans q₅)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (fst.symm.trans q₆))
      exact ⟨by rw [q₁]; rfl, q₂, q₃, q₇, fun l => congrFun pts l⟩
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := rel
  rw [fold_commit V (F.number rid) (ν₂.split C'.1) (split_sums G.profile G.rings G.within C'.2 ν₂) (List.range o.attempts) wk fun i hi =>
    made _ ⟨congrArg Prod.fst (Nat.unpair_pair ..), (congrArg Prod.snd (Nat.unpair_pair ..)).trans_lt (List.mem_range.1 hi)⟩ nofun]
  obtain ⟨cm, tr, form⟩ := counted_form (cap := cap) (F.number rid) (List.range o.attempts) s.desk.book
  have fl : (List.range o.attempts).foldl (fun B i => counted cap B (nameOf (F.number rid) i)) s.desk.book =
    { s.desk.book with committed := cm, tries := tr } := form s.desk.book.made
  have fr : countedAll cap (F.number rid) (List.range o.attempts) W.book = { s.desk.book with made := W.book.made, committed := cm, tries := tr } :=
    (congrArg _ book).trans (form _)
  simp only [pure_bind, fl, fr]
  have fin (hd hd' : Set (p.Helper × Name)) (dn : Set (p.Helper × ℕ)) (q : ∀ a n, (a, n) ∈ dn → s.runs a n ≠ none)
      (q' : ∀ a b, (a, b) ∈ hd' ↔ ∃ n rid o, (a, n) ∈ dn ∧ s.runs a n = some (rid, o) ∧ b = F.number rid) : Over.Rel X g key
      ({ s with done := dn, desk := { s.desk with
          book := { s.desk.book with committed := cm, tries := tr }, named := update s.desk.named (F.number rid) (some ν₁), handed := hd } }, f, ρ)
      (c, { W with
          book := { s.desk.book with made := W.book.made, committed := cm, tries := tr }, named := update W.named (F.number rid) (some ν₂), handed := hd' }, V) :=
    { R with
      noted := { R.noted with }, secrets := { R.secrets with }
      desks := { R.desks with
        book := rfl, handed := q', done := q
        named := fun b => by
          by_cases u : b = F.number rid
          · subst u; simp only [update_self]; exact .some ⟨r₁, r₂, r₃, rid, B, _, y, rfl, rec, fst, r₄⟩
          · simp only [update_of_ne u]; exact R.desks.named b } }
  by_cases all : ∀ i < o.attempts, nameOf (F.number rid) i ∈ cm
  swap
  · rw [if_neg all, if_neg all]
    exact Coupled.pure (.inr ⟨rfl, fin _ _ _ R.desks.done R.desks.handed⟩)
  rw [if_pos all, if_pos all]
  obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.1 hk
  have mat : Desk.matrix { W with
      book := { s.desk.book with made := W.book.made, committed := cm, tries := tr }, named := update W.named (F.number rid) (some ν₂) } = key.1.2 := by
    simp only [Desk.matrix, hk', R.desks.pub k hk', Option.map_some, Option.getD_some]; rfl
  have lk {α β : Type} (φ : α × _ → β) (k : F.R.L × F.R.K → F.Code (F.setting C C').Both (Both.Ans _) α) :
      fixed g (φ <$> serveRuns X (look .locks >>= k) f) = fixed g (φ <$> serveRuns X (k (g (.inr .locks))) f) := rfl
  have pt : fixed g (outer (points C'.1 key V ν₂ (F.number rid) a) : O F C C' _) = .pure ((truth key V (g (.inr .locks)) fun n =>
      beyond (fun i : F.Index => g (.inr (.guards (item rid i)))) n.unpair.2).fill C'.1 ν₂.slot ν₂.points a) := by
    rw [points, outer_bind, fixed_bind, show fixed g (outer (look .locks) : O F C C' _) = .pure (g (.inr .locks)) from rfl, PMF.pure_bind, outer_bind,
      fixed_bind, outer_each, @MoulinTables.Run.Touch.each_pure MoulinTables.Run.exactDraws _ _ _ g _ _ (fun i : F.Index => g (.inr (.guards (item rid i))))
      fun _ => rfl, PMF.pure_bind]
    rfl
  rw [Functor.map_map, lk, serveRuns_map, ← outer_hand, serveRuns_outer, mat, outer_bind]
  simp only [_root_.map_bind, fixed_bind, pt, PMF.pure_bind, outer_map, Functor.map_map, fixed_map]
  have sl : ν₂.slot = fun n => F.nonceSlot n.unpair.2 := (congrArg (·.slot) r₁).trans r₂
  have same := same_learn (j := a) (d := out.digest) (got := got) vo G req fits (fair _) (R.sound.first rid B _ y rec fst)
    (fun i => R.secrets.values rid i touched) r₄ (g (.inr .locks))
    (k := ((truth key {} (g (.inr .locks)) 0).fill C'.1 0 (fun l => { toKeyPart := s.desk.key l }) a).toKeyPart) (by simp only [Mine.fill, truth, r₅])
  rw [← res, ← sl] at same
  rw [hand_congr C Cs same (ν := ν₁) (ν' := ν₂) (by rw [r₁]) (by rw [r₁]) key.1.2 a (noise_same same (ν := ν₁) (ν' := ν₂) (by rw [r₁]) (by rw [r₁]) a)]
  refine coupled_maps _ fun u _ => .inr ⟨rfl, fin _ _ _ (fun a' n' q => ?_) fun a' b => ⟨fun q => ?_, fun ⟨n', rid', o', d, e', w'⟩ => ?_⟩⟩
  · rcases q with q | q
    · cases q; rw [e]; nofun
    · exact R.desks.done a' n' q
  · rcases q with q | q
    · cases q; exact ⟨n, rid, o, .inl rfl, e, rfl⟩
    · obtain ⟨n', rid', o', d, z⟩ := (R.desks.handed _ _).1 q; exact ⟨n', rid', o', .inr d, z⟩
  · rcases d with d | d
    · cases d; cases e.symm.trans e'; exact .inl (by rw [w'])
    · exact .inr ((R.desks.handed _ _).2 ⟨n', rid', o', d, e', w'⟩)

end OutsideTables.Run
