import Rime.Mldsa87.Proof.Stamped.InvEval
import Rime.Mldsa87.Proof.Stamped.InvKeep
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {act named : Bool} {G : Group (Gs ρ W)} {s : State ρ W}
theorem length_bytes {n : ℕ} (x : B n) : x.bytes.length = n := List.length_ofFn
theorem take_bytes_append (x : Dig) (y : Bytes) : (x.bytes ++ y).take 64 = x.bytes := List.take_left' (length_bytes x)
theorem Stamped.place {e : Content ρ} (h : Stamped e) (tr : Dig) :
    ((tr.bytes ++ e.msg).drop 66).take 64 = e.D.bytes ∧ (tr.bytes ++ e.msg).length ≤ longest ρ := by
  obtain ⟨ctr, ctx, M, q, a, b⟩ := h
  refine ⟨?_, by simp only [q, format, List.length_append, List.length_cons, length_bytes, longest]; omega⟩
  rw [show 66 = 64 + 2 from rfl, ← List.drop_drop, List.drop_left' (length_bytes tr), q, format]
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  exact take_bytes_append ..
theorem leads_unique {i j : Fin ρ.n} {S : SignerSet (Gs ρ W)} (h : Box.Leads i S) (h' : Box.Leads j S) : i = j :=
  le_antisymm (h.2 j h'.1) (h'.2 i h.1)
theorem stamp_inj {gid gid' : Dig} {S S' : SignerSet (Gs ρ W)} {cms cms' p p' : Fin ρ.n → Dig} {t t' : Wh ρ}
    (h : (Stamped.Point.stamp gid S (cms ·) t (p ·) : Pt ρ W) = .stamp gid' S' (cms' ·) t' (p' ·)) :
    S = S' ∧ t = t' ∧ ∀ j ∈ S.1, cms j = cms' j ∧ p j = p' j := by
  simp only [Stamped.Point.stamp.injEq] at h
  obtain ⟨-, rfl, a, rfl, b⟩ := h
  exact ⟨rfl, rfl, fun j hj => ⟨congrFun (eq_of_heq a) ⟨j, hj⟩, congrFun (eq_of_heq b) ⟨j, hj⟩⟩⟩
theorem point_stampOf {P : Plan ρ W} {pads a c e} (h : P.point G.gid pads = some (stampOf G a c e)) : a.S = P.S ∧
    c.total = P.batch.total ∧ ∀ j ∈ a.S.1, c.cms j = P.batch.cms j ∧ (P.slot j).elim pads some = some (e.pads j) := by
  obtain ⟨k, q⟩ := point_known h
  obtain ⟨a1, a2, a3⟩ := stamp_inj (p' := fun j => ((P.slot j).elim pads some).getD 0) q
  refine ⟨a1, a2, fun j hj => ⟨(a3 j hj).1, ?_⟩⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (k j (a1 ▸ hj))
  rw [(a3 j hj).2, hv]; rfl
theorem Under.token (u : Under G s) (A : s.kept.Apart) {n i n' i' d} (h : (n, i, d) ∈ s.kept.book.made)
    (h' : (n', i', d) ∈ s.kept.book.made) : n = n' ∧ i = i' := by
  obtain rfl : n = n' := Low.tok.inj (A _ (u.made _ _ _ h).2.2 _ (u.made _ _ _ h').2.2 rfl)
  exact ⟨rfl, (u.seat h h').1⟩
theorem Under.plan (u : Under G s) {P P'} (h : P ∈ s.kept.book.plans) (h' : P' ∈ s.kept.book.plans) (e : P.n = P'.n) : P = P' :=
  List.inj_on_of_nodup_map u.plansOnce h h' e
theorem Under.planD (u : Under G s) (A : s.kept.Apart) {P P'} (h : P ∈ s.kept.book.plans) (h' : P' ∈ s.kept.book.plans)
    (e : P.D = P'.D) : P = P' := u.plan h h' (Low.dig.inj (A _ (u.plans P h).1 _ (u.plans P' h').1 e))
theorem Under.same (u : Under G s) {i a c i' a' c'} (h : (i, a, c) ∈ s.kept.opened) (h' : (i', a', c') ∈ s.kept.opened)
    (e : a.n = a'.n) : i = i' ∧ a = a' ∧ c = c' := by simpa using List.inj_on_of_nodup_map u.openedOnce h h' e
theorem Under.planS (u : Under G s) (A : s.kept.Apart) {P P'} (h : P ∈ s.kept.book.plans) (h' : P' ∈ s.kept.book.plans)
    (e : P.S = P'.S) (q : ∀ j ∈ P.S.1, P.batch.cms j = P'.batch.cms j) : P = P' := by
  obtain ⟨-, -, i, a, -, -, -, l, o, r⟩ := u.plans P h
  obtain ⟨-, -, i', a', -, -, -, l', o', r'⟩ := u.plans P' h'
  obtain rfl := leads_unique l (e ▸ l')
  have m : i ∈ P.S.1 := (mem_sdiff.1 l.1).1
  exact u.plan h h' (u.token A ((r i m).1 _ o) (q i m ▸ (r' i (e ▸ m)).1 _ o')).1
theorem Sound.value (so : Sound g act named G s) {z d d'} (h : (z, d) ∈ s.kept.log) (h' : (z, d') ∈ s.kept.log) : d = d' :=
  (so.true _ h).trans (so.true _ h').symm
theorem Sound.mu_ne (so : Sound g act named G s) (gd : s.kept.Good) {i a c e tr} (x : (i, a, c, e) ∈ s.kept.signed)
    (h : (Low.f G.pk.encode, tr) ∈ s.kept.log) : e.mu ≠ tr := fun q => by
  obtain ⟨-, -, tr', t, m⟩ := so.signed _ _ _ _ x
  obtain rfl := so.value t h
  exact gd.2.1 _ _ m (by rw [take_bytes_append, q])
theorem Sound.over (so : Sound g act named G s) (gd : s.kept.Good) (u : ∀ P ∈ s.kept.book.plans, (Low.f G.pk.encode, P.tr) ∈ s.kept.log)
    {i a c e} (x : (i, a, c, e) ∈ s.kept.signed) (y : Bytes) : s.kept.book.over (e.mu.bytes ++ y) = none :=
  List.find?_eq_none.2 fun P h q => so.mu_ne gd x (u P h)
    (bytes_injective ((take_bytes_append ..).symm.trans (of_decide_eq_true q).1))
theorem over_short (b : Book ρ W) {y : Bytes} (h : y.length ≤ 66) : b.over y = none := List.find?_eq_none.2 fun P _ q => by
  have := congrArg List.length (of_decide_eq_true q).2.1
  rw [List.drop_eq_nil_of_le h, length_bytes] at this; cases this
variable (l : Live g act named s) (hG : G ∈ s.base.group)
include l hG
theorem Live.und : Under G s := (l.tidy.named G hG).2.2.2.2
theorem Live.value {z d d'} (h : (z, d) ∈ s.kept.log) (h' : (z, d') ∈ s.kept.log) : d = d' :=
  (l.sound G hG).value h h'
theorem Live.token {n i n' i' d} (h : (n, i, d) ∈ s.kept.book.made) (h' : (n', i', d) ∈ s.kept.book.made) : n = n' ∧ i = i' :=
  (l.und hG).token l.good.1 h h'
theorem Live.under {P} (h : P ∈ s.kept.book.plans) : s.kept.book.under P.D = some P := by
  cases e : s.kept.book.under P.D with
  | none => simpa using List.find?_eq_none.1 e P h
  | some P' => rw [(l.und hG).planD l.good.1 (List.mem_of_find?_eq_some e) h (by simpa using List.find?_some e)]
theorem Live.stamp {i a c e i' a' c' e'} (x : (i, a, c, e) ∈ s.kept.signed) (x' : (i', a', c', e') ∈ s.kept.signed)
    (h : e.D = e'.D) : a.S = a'.S ∧ c.total = c'.total ∧ ∀ j ∈ a.S.1, c.cms j = c'.cms j ∧ e.pads j = e'.pads j := by
  have u := l.und hG
  refine stamp_inj (gid := G.gid) (gid' := G.gid) (show stampOf G a c e = stampOf G a' c' e' from ?_)
  rcases ((l.sound G hG).signed _ _ _ _ x).2.1 with ⟨P, m, p, d⟩ | ⟨m, -⟩ <;>
    rcases ((l.sound G hG).signed _ _ _ _ x').2.1 with ⟨P', m', p', d'⟩ | ⟨m', -⟩
  · obtain rfl := u.planD l.good.1 m m' (d.trans (h.trans d'.symm))
    exact Option.some.inj (p.symm.trans p')
  · cases l.good.1 _ (u.plans P m).1 _ m' (d.trans h)
  · cases l.good.1 _ (u.plans P' m').1 _ m (d'.trans h.symm)
  · exact Low.s.inj (l.good.1 _ m _ m' h)
theorem Live.content {i a c e i' a' c' e'} (x : (i, a, c, e) ∈ s.kept.signed) (x' : (i', a', c', e') ∈ s.kept.signed) :
    (e.ct = e'.ct ↔ e.D = e'.D ∧ e.mu = e'.mu) ∧ (e.mu = e'.mu → e.msg = e'.msg) := by
  have m := ((l.und hG).signed _ _ _ _ x).2.1
  have m' := ((l.und hG).signed _ _ _ _ x').2.1
  refine ⟨⟨fun h => by simpa using l.good.1 _ m _ m' h, fun h => l.value hG m (h.1 ▸ h.2 ▸ m')⟩, fun h => ?_⟩
  obtain ⟨-, -, tr, -, t⟩ := (l.sound G hG).signed _ _ _ _ x
  obtain ⟨-, -, tr', -, t'⟩ := (l.sound G hG).signed _ _ _ _ x'
  exact (List.append_inj (Low.f.inj (l.good.1 _ t _ t' h)) (by rw [length_bytes, length_bytes])).2
theorem Live.once {i a c e a' c' e'} (x : (i, a, c, e) ∈ s.kept.signed) (x' : (i, a', c', e') ∈ s.kept.signed)
    (h : e.D = e'.D) : a = a' ∧ c = c' ∧ e = e' := by
  have u := l.und hG
  obtain ⟨m, hi, q, -⟩ := u.opened _ _ _ (u.signed _ _ _ _ x).1
  obtain ⟨m', -, q', -⟩ := u.opened _ _ _ (u.signed _ _ _ _ x').1
  rw [← q, ((l.stamp hG x x' h).2.2 i hi).1, q'] at m
  simpa using List.inj_on_of_nodup_map u.signedOnce x x' (l.token hG m m').1
theorem Live.slot {P j d} (h : P ∈ s.kept.book.plans) (hj : j ∈ P.S.1) (src : Source g G s.kept j (P.batch.cms j) d) :
    (P.slot j).elim s.kept.book.pads some = some d := by
  have u := l.und hG
  obtain ⟨-, -, _, _, -, -, -, -, -, r⟩ := u.plans P h
  cases q : P.slot j with
  | inl n =>
    rcases src with ⟨a, c, o, e, rfl⟩ | ⟨sd, m, -⟩
    · obtain ⟨m, -, -, p⟩ := u.opened _ _ _ o
      rw [(l.token hG ((r j hj).1 n q) (e ▸ m)).1]; exact p
    · cases l.good.1 _ (u.made _ _ _ ((r j hj).1 n q)).2.2 _ m rfl
  | inr v =>
    rcases src with ⟨a, c, o, e, rfl⟩ | ⟨sd, -, rfl⟩
    · exact (((r j hj).2 (by simp [q])).2 l.good.2.2 a.n (e ▸ (u.opened _ _ _ o).1)).elim
    · exact congrArg some ((l.sound G hG).slot P h j hj v q)
theorem Live.own {i a c e P} (x : (i, a, c, e) ∈ s.kept.signed) (h : P ∈ s.kept.book.plans) (n : P.n = a.n) : e.D = P.D := by
  have u := l.und hG
  obtain ⟨src, d, -⟩ := (l.sound G hG).signed _ _ _ _ x
  obtain ⟨-, -, i', a', o, an, aS, -⟩ := u.plans P h
  obtain ⟨rfl, rfl, rfl⟩ := u.same (u.signed _ _ _ _ x).1 o (n.symm.trans an.symm)
  have v : ∀ j ∈ P.S.1, (P.slot j).elim s.kept.book.pads some = some (e.pads j) := fun j hj => l.slot hG h hj (src j (aS ▸ hj))
  have p : P.point G.gid s.kept.book.pads = some (stampOf G a P.batch e) := by
    rw [Plan.point, if_pos fun j hj => by simp only [v j hj]; rfl, stampOf, aS]
    congr 2; funext j; simp only [v j j.2]; rfl
  rcases d with ⟨P', m, p', d⟩ | ⟨-, no⟩
  · obtain ⟨b1, -, b3⟩ := point_stampOf p'
    rw [u.planS l.good.1 h m (aS.symm.trans b1) fun j hj => (b3 j (aS ▸ hj)).1, d]
  · exact (no P h p).elim
theorem Live.point {i a c e P} (x : (i, a, c, e) ∈ s.kept.signed) (h : P ∈ s.kept.book.plans) (d : P.D = e.D) :
    P.point G.gid s.kept.book.pads = some (stampOf G a c e) := by
  rcases ((l.sound G hG).signed _ _ _ _ x).2.1 with ⟨P', m, p, d'⟩ | ⟨m, -⟩
  · rwa [(l.und hG).planD l.good.1 h m (d.trans d'.symm)]
  · cases l.good.1 _ ((l.und hG).plans P h).1 _ m d
theorem Live.mate {i a c e P} (x : (i, a, c, e) ∈ s.kept.signed) (h : P ∈ s.kept.book.plans) (d : P.D = e.D) :
    a.S = P.S ∧ P.slot i = .inl a.n ∧ c.total = P.batch.total := by
  have u := l.und hG
  obtain ⟨b1, b2, b3⟩ := point_stampOf (l.point hG x h d)
  obtain ⟨m, hi, q, -⟩ := u.opened _ _ _ (u.signed _ _ _ _ x).1
  obtain ⟨-, -, _, _, -, -, -, -, -, r⟩ := u.plans P h
  rw [← q, (b3 i hi).1] at m
  refine ⟨b1, ?_, b2⟩
  cases q : P.slot i with
  | inl n => rw [(l.token hG ((r i (b1 ▸ hi)).1 n q) m).1]
  | inr v => exact (((r i (b1 ▸ hi)).2 (by simp [q])).2 l.good.2.2 _ m).elim
theorem Live.over {i a c e} (x : (i, a, c, e) ∈ s.kept.signed) (y : Bytes) : s.kept.book.over (e.mu.bytes ++ y) = none :=
  (l.sound G hG).over l.good (fun P h => ((l.und hG).plans P h).2.1) x y
theorem Live.covers {i a c e P} (x : (i, a, c, e) ∈ s.kept.signed) (h : P ∈ s.kept.book.plans) (d : P.D = e.D) :
    s.kept.book.over (P.tr.bytes ++ e.msg) = some P := by
  obtain ⟨p1, p2⟩ := Stamped.place ((l.und hG).signed _ _ _ _ x).2.2 P.tr
  cases q : s.kept.book.over (P.tr.bytes ++ e.msg) with
  | none => exact (List.find?_eq_none.1 q P h (decide_eq_true ⟨take_bytes_append .., d ▸ p1, p2⟩)).elim
  | some P' =>
    have r := List.find?_some q
    rw [(l.und hG).planD l.good.1 (List.mem_of_find?_eq_some q) h
      ((bytes_injective ((of_decide_eq_true r).2.1.symm.trans p1)).trans d.symm)]
omit l hG in
theorem named_renamed (n : ℕ) (o : Out) (γ : B 55 → B 9) : let mu : Dig := B.take 64 (renamed o (Box.tag n + γ (B.take 55 o)))
    Box.Named n mu (γ (Box.head mu)) := by
  intro mu
  have h : Box.head mu = B.take 55 o := by
    funext i
    have := i.2
    simp only [mu, Box.head, B.take, B.slice, renamed, Nat.zero_add]
    rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by simp), dif_pos (by omega)]
  rw [h]
  funext i
  have := i.2
  simp only [mu, Box.tail, B.take, B.slice, renamed, Nat.zero_add]
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by simp; omega)]
  simp only [Nat.add_sub_cancel_left]
omit l in
theorem Live.names (l : Live g true true s) {i a c e P} (x : (i, a, c, e) ∈ s.kept.signed) (h : P ∈ s.kept.book.plans)
    (d : P.D = e.D) : Box.Named P.n e.mu (g (.gm (Box.head e.mu))) := by
  obtain ⟨-, -, tr, t, m⟩ := (l.sound G hG).signed _ _ _ _ x
  obtain rfl := l.value hG t ((l.und hG).plans P h).2.1
  have v : e.mu = B.take 64 (hashAt g true true s.kept.book (P.tr.bytes ++ e.msg)) := (l.sound G hG).true _ m
  rw [hashAt_eq, if_pos rfl, l.covers hG x h d] at v
  rw [v]; exact named_renamed P.n _ fun h => g (.gm h)
end Rime.Mldsa87.Share
