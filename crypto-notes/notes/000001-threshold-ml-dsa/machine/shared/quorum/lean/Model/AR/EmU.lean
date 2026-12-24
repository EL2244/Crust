import Model.AR.EmS
import Model.AR.Seal
import Model.AR.Rules
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q C : RProc K} {m m' : Inner}
  {hs hs' : List Nat} {ρ ρ' : Rec K} {cur : Option (RProc K)} {u : Msg}

theorem em_zip_left {α β : Type} : ∀ {l : List α} {r : List β}, r.length = l.length → ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip r
  | _ :: _, b :: _, _, _, .head _ => ⟨b, List.mem_cons_self⟩
  | _ :: _, _ :: _, h, a, .tail _ ha => let ⟨b, hb⟩ := em_zip_left (Nat.succ.inj h) a ha; ⟨b, List.mem_cons_of_mem _ hb⟩
  | _ :: _, [], h, _, _ => nomatch h
theorem em_zip_self {α β : Type} (r : List (α × β)) : (r.map (·.1)).zip (r.map (·.2)) = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem em_comp {th : Y} {i j : Id} {w : Wt} {n : KN K} {r} (h : CompN x th i w (j, n) r) :
    (isVal n = true ∧ ∃ v, r.2 = .val v) ∨ (isVal n = false ∧ r = (j, n)) := by
  cases n <;> first | exact .inr ⟨rfl, h⟩ | exact let ⟨_, _, e⟩ := h; .inl ⟨rfl, _, by rw [e]⟩
theorem em_look_cons {X Z : Type} [DecidableEq X] (a : X) (b : Z) (l : Table X Z) (k : X) :
    look ((a, b) :: l) k = if a = k then some b else look l k := rfl
theorem em_sk_eq (h : Sealed c.U x P) (h' : Sealed c.U x Q) (e : x.1.name P.sk = x.1.name Q.sk) : P.i = Q.i ∧ P.th = Q.th := by
  obtain ⟨r, _, _, a⟩ := h.name; obtain ⟨r', _, _, b⟩ := h'.name
  rw [a, b] at e; injection e with a b; exact ⟨b, a⟩
theorem em_bytes (h : Sealed c.U x P) : x.1.bytes (x.1.name P.sk) = look x.1.opened (x.1.name P.sk) := by
  obtain ⟨r, _, _, a⟩ := h.name; rw [a]; rfl
def Down (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) : Prop := ∀ Q m' ρ', Open c s x σ Q m' ρ' → 4 ≤ Q.round →
  ∃ Q₀ m₀ ρ₀, Open c s x σ Q₀ m₀ ρ₀ ∧ ρ₀.x ≠ none ∧ ρ₀.rid = ρ'.rid ∧ Q₀.i = Q.i ∧ Q₀.round + 1 = Q.round
theorem em_down0 (I : Inv0 c cur s x σ z)
    (hm : ∀ th i ids l, (look x.1.opened (.vk th i false ids l)).isSome → (look σ.msgs (.vk th i false ids l)).isSome) :
    Down c s x σ := fun _ _ _ o hr =>
  let ⟨_, co⟩ := o.core
  let ⟨Q, m, ρ, _, _, _, a, b, d, e, f, _⟩ := I.prev co hr fun _ _ _ _ _ q => hm _ _ _ _ q
  ⟨Q, m, ρ, a, b, d, e, f⟩
theorem em_down (I : Inv c cur s x σ z) : Down c s x σ := em_down0 I.toInv0 fun _ _ _ _ => (I.msgs _ _ _ _).2
theorem Down.to (D : Down c s x σ) {r : Nat} (h3 : 3 ≤ r) : ∀ (k : Nat) Q m ρ', Open c s x σ Q m ρ' → ρ'.x ≠ none → Q.round = r + k →
    ∃ Q₁ m₁ ρ₁, Open c s x σ Q₁ m₁ ρ₁ ∧ ρ₁.x ≠ none ∧ ρ₁.rid = ρ'.rid ∧ Q₁.round = r
  | 0, Q, m, ρ', o, n, e => ⟨Q, m, ρ', o, n, rfl, e⟩
  | k + 1, Q, m, ρ', o, _, e => by
    obtain ⟨Q₀, m₀, ρ₀, o₀, n₀, a, _, d⟩ := D Q m ρ' o (by omega)
    obtain ⟨Q₁, m₁, ρ₁, o₁, c0, c1, c3⟩ := D.to h3 k Q₀ m₀ ρ₀ o₀ n₀ (by omega)
    exact ⟨Q₁, m₁, ρ₁, o₁, c0, c1.trans a, c3⟩
theorem em_peers (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (k : ∀ j ∈ peers c.U P.hd P.i P.round, Hot x (x.1.name (P.pk j)) ∨
    ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Anc σ Q ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j)) :
    ∀ j ∈ peers c.U P.hd P.i P.round, if (c.U.par P.hd).C j then Hot x (x.1.name (P.pk j)) else
      ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Anc σ Q ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j) := fun j hj => by
  rcases k j hj with a | ⟨Q, m', hs', ρ', a, an, b, d, e⟩
  · rw [if_pos (Bool.of_not_eq_false fun o => a.not_cold ((I.says h).cold j (peers_others hj) o))]; exact a
  · obtain ⟨_, co⟩ := a.core'
    have := (I.says co).static.hon
    rw [(co.same_th I.sound h d).2.1, b] at this
    rw [if_neg (by simp [this])]; exact ⟨Q, m', hs', ρ', a, an, b, d, e⟩
theorem em_due_or (I : Inv0 c cur s x σ z) (r : Reg c s x σ (x.1.name P.sk) P m hs ρ) (nw : look σ.msgs (x.1.name P.sk) = none)
    (dn : ∀ th i ids l, (look x.1.opened (.vk th i false ids l)).isSome → .vk th i false ids l ≠ x.1.name P.sk →
      (look σ.msgs (.vk th i false ids l)).isSome) (dw : Down c s x σ) (hc : ∀ C, cur = some C → C.th = P.th)
    (hop : ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome → (look x.1.opened (.vk th i false ids l)).isSome)
    (aw : ∀ P₀ y sum rc, P.hd.kind = .batch → P.round = (c.U.par P.hd).k + 9 → Got c x P₀ y sum rc P.th → WarmAt x P₀.th false)
    (k : ∀ j ∈ peers c.U P.hd P.i P.round, Hot x (x.1.name (P.pk j)) ∨
      ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Anc σ Q ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j)) :
    Due c cur s x σ z P m hs ρ ∨ Doom c.U s := by
  obtain ⟨_, co⟩ := r.sent.core'
  have op := em_peers I co k
  by_cases hx : ρ.x = none
  · exact .inl ⟨I, r, nw, dn, hc, op, fun q => absurd hx q, dw, aw⟩
  have ta := I.tagged_all r.sent hx fun j hj hC => by
    have := op j hj; rw [if_neg (by simp [hC])] at this
    obtain ⟨Q, m', hs', ρ', a, _, b, d, _⟩ := this; exact ⟨Q, m', hs', ρ', a, b, d⟩
  by_cases g : ∀ t, look σ.line (ρ.rid, P.round) = some t → t = P.th
  · by_cases b : ρ.rid ∈ σ.burnt → P.round < (c.U.par P.hd).k + 8
    · exact .inl ⟨I, r, nw, dn, hc, op, fun _ => ⟨g, b⟩, dw, aw⟩
    obtain ⟨b1, b2⟩ := Classical.not_imp.1 b
    obtain ⟨Q, l17, t, _, f⟩ := I.burnt _ b1
    obtain ⟨Q₀, _, ρ₀, c₀, _, er, e⟩ := I.two_core t
    have eh : Q.hd = P.hd := by rw [e]; exact (c₀.same_rid I.sound co er).1
    rw [eh] at l17
    by_cases e17 : P.round = (c.U.par P.hd).k + 8
    · exact .inr (doom_burn co.static.supports co.static.ok ta.1.1 (e17 ▸ ta.2) fun i hi => eh ▸ (f i (eh ▸ hi)).1)
    · obtain ⟨Q₁, m₁, ρ₁, _, _, _, o₁, n₁, a₁, _, d₁, _⟩ := I.prev co (by omega) fun th i ids l ne q => dn th i ids l q fun e => by
        obtain ⟨_, _, e', _⟩ := r.sealed.isVk; rw [e'] at e; injection e with e; exact ne e
      obtain ⟨Q₂, m₂, ρ₂, o₂, n₂, a₂, d₂⟩ := dw.to (r := (c.U.par P.hd).k + 8) (by omega) (Q₁.round - ((c.U.par P.hd).k + 8)) Q₁ m₁ ρ₁ o₁ n₁ (by omega)
      rw [(I.line _ _ _).2 ⟨Q₂, m₂, ρ₂, o₂, n₂, a₂.trans a₁, d₂, rfl⟩] at l17; cases l17
  · obtain ⟨t, g⟩ := Classical.not_forall.1 g
    obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
    obtain ⟨Q, m', ρ', o, nx, a, b, d⟩ := (I.line _ _ _).1 g1
    obtain ⟨hs', q1, q2, _⟩ := o.sent
    obtain ⟨_, cq⟩ := q1.core'
    obtain ⟨_, _, e', _⟩ := q2.isVk
    have t2 := (I.tagged_all q1 nx fun j hj hC => by
      have := I.partners cq (q2.allTags I.sound (by rw [e']; exact hop _ _ _ _ (by rw [← e', o.2]; rfl))) j hj
      rw [if_neg (by simp [hC])] at this
      obtain ⟨Q', m₂, hs₂, ρ₂, kn, u, v, _⟩ := this; exact ⟨Q', m₂, hs₂, ρ₂, kn.sent.1, u, v⟩).2
    rw [(cq.same_rid I.sound co a).1, a, b, d] at t2
    exact .inr (doom_line co.static.ok co.static.supports ta.1 g2 t2 ta.2)

/-- The sum that one tag of a round opens. -/
theorem em_due0 (I : Inv0 c cur s x σ z)
    (hm : ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome)
    (go : ∀ n ∈ x.1.names, Gone x n → (look x.1.opened n).isSome)
    (aw : ∀ n P m hs ρ P₀ r sum rc, Reg c s x σ n P m hs ρ → P.hd.kind = .batch → P.round = (c.U.par P.hd).k + 9 →
      Got c x P₀ r sum rc P.th → WarmAt x P₀.th false) {k : KN K} {i₀ j : Id} {t : Y} (hc : ∀ C, cur = some C → C.th = t)
    (al : Hot x k ∨ ∃ C m hs ρ, Sent c s x C m hs ρ ∧ Anc σ C ∧ C.i = i₀ ∧ C.th = t ∧ x.1.name (C.pk j) = k) :
    dueAt x.1 (k, .vtag i₀ j t false) = [] ∨
    ∃ P m' hs' ρ', dueAt x.1 (k, .vtag i₀ j t false) = [x.1.name P.sk] ∧
      look σ.recs (x.1.name P.sk) = some ρ' ∧ (Due c cur s x σ z P m' hs' ρ' ∨ Doom c.U s) := by
  have key : ∀ n ∈ dueAt x.1 (k, .vtag i₀ j t false), ∃ P m' hs' ρ', n = x.1.name P.sk ∧ Sent c s x P m' hs' ρ' ∧
      Sealed c.U x P ∧ P.i = j ∧ P.th = t ∧ look σ.recs (x.1.name P.sk) = some ρ' ∧
      (Due c cur s x σ z P m' hs' ρ' ∨ Doom c.U s) := fun n hn => by
    obtain ⟨_, _, d1, th, i, w', ids, l, e, d2, kn⟩ := mem_dueAt.1 hn
    have ex : i = j ∧ th = t ∧ w' = false := byContradiction fun ne => due_nil.1 I.sound.due n ⟨d1, th, i, w', ids, l, e, d2,
      fun u hu => (kn u hu).resolve_right fun q => by injection q with _ q; injection q with _ a b d; exact ne ⟨a, b, d⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := ex
    obtain ⟨ρ', hr⟩ := Option.isSome_iff_exists.1 (I.vk _ _ _ _ (e ▸ d1))
    obtain ⟨P, m', hs', r⟩ := (I.recs _ _ hr).resolve_right fun q => by have := go _ (e ▸ d1) q.1; rw [← e, d2] at this; cases this
    obtain ⟨rr, r1, r2, r3⟩ := r.sealed.name
    have nm := r3.symm.trans r.name
    injection nm with n1 n2 _ n4 n5
    have en : n = x.1.name P.sk := e.trans r.name.symm
    have nw : look σ.msgs (x.1.name P.sk) = none := by
      cases q : look σ.msgs (x.1.name P.sk) with
      | none => rfl
      | some _ =>
        have := (hm _ _ _ _).1 (by rw [← r.name, q]; rfl)
        rw [← e, d2] at this; cases this
    refine ⟨P, m', hs', ρ', en, r.sent, r.sealed, n2, n1, r.name ▸ hr, em_due_or I (r.name ▸ r) nw
      (fun _ _ _ _ o _ => (hm _ _ _ _).2 o) (em_down0 I fun _ _ _ _ => (hm _ _ _ _).2) (fun C q => (hc C q).trans n1.symm) (fun _ _ _ _ => (hm _ _ _ _).1)
      (fun _ _ _ _ => aw _ _ _ _ _ _ _ _ _ r) fun j' hj' => ?_⟩
    obtain ⟨u, hu⟩ := em_zip_left r1 j' hj'
    rcases em_comp (r2 _ hu) with ⟨q, _⟩ | ⟨q, eu⟩
    · exact .inl (.ofVal q)
    · have := kn u (by rw [← n4, ← n5, em_zip_self]; exact (List.of_mem_zip hu).2)
      dsimp only at eu; rw [eu] at this
      rcases this with (⟨v, g⟩ | g) | g
      · dsimp only at g; rw [g] at q; cases q
      · obtain ⟨v, g⟩ := Option.isSome_iff_exists.1 g
        exact (I.vtag _ _ _ _ _ g).imp_right fun ⟨Q, m₂, hs₂, ρ₂, g2, g3, g4, _, g6⟩ =>
          ⟨Q, m₂, hs₂, ρ₂, g2.sent.1, g2.sent.2, g3, g4.trans n1.symm, n2 ▸ g6⟩
      · injection g with g1 g2; injection g2 with g2
        exact al.imp (fun q => by rw [← g1] at q; exact q) fun ⟨C, m, hs, ρ, S, A, a1, a2, a3⟩ =>
          ⟨C, m, hs, ρ, S, A, a1.trans g2.symm, a2.trans n1.symm, by rw [n2, a3]; exact g1.symm⟩
  have nd := nodup_dueAt x.1 (k, .vtag i₀ j t false)
  match e : dueAt x.1 (k, .vtag i₀ j t false) with
  | [] => exact .inl rfl
  | [n] => obtain ⟨P, m', hs', ρ', a, _, _, _, _, b⟩ := key n (e ▸ List.mem_cons_self); exact .inr ⟨P, m', hs', ρ', by rw [a], b⟩
  | a :: b :: l =>
    rw [e] at key nd
    obtain ⟨P, _, _, _, a1, a2, a3, a4, a5, _⟩ := key a List.mem_cons_self
    obtain ⟨Q, _, _, _, b1, b2, b3, b4, b5, _⟩ := key b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (a1.trans (((I.base.twin a2 b2 (a4.trans b4.symm) (a5.trans b5.symm)).2.2.2.2.2.2.2 a3 b3).trans b1.symm))
      fun q => (List.nodup_cons.1 nd).1 (q ▸ List.mem_cons_self)
theorem em_due_cases (I : Inv c (some C) s x σ z) (S : Sent c s x C m hs ρ) (A : Anc σ C) {j} :
    dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false) = [] ∨
    ∃ P m' hs' ρ', dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false) = [x.1.name P.sk] ∧
      look σ.recs (x.1.name P.sk) = some ρ' ∧ (Due c (some C) s x σ z P m' hs' ρ' ∨ Doom c.U s) :=
  em_due0 I.toInv0 I.msgs I.gone (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => I.warm.at I.sound _) (fun _ q => by cases q; rfl)
    (.inr ⟨C, m, hs, ρ, S, A, rfl, rfl, rfl⟩)

end E2E.AR
