import Rep3.Protocol.Along
/-! Unless a tag is forged or a check misses, the actual run is part of the completed run. -/
namespace Faest.Rep3.Three
namespace Nw

theorem gets_mono {F : Full} {a b : Sent} {i r m} (s : Sub a b) (g : F.Gets a i r m) : F.Gets b i r m := by
  refine ⟨?_, g.2⟩
  have e := g.1
  obtain ⟨t, p⟩ := s i
  unfold incoming at e ⊢
  split at e <;> rename_i z
  · rwa [ite_eq_left z, ← p, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
  · rwa [ite_eq_right z]

theorem reveal_toNext (me : Me) {op : Op} {i} (s : (op.shows i).isSome) : me.toNext op = me.own.secret (me.own.j + 1) op ++ me.own.drawn .pad := by
  cases op <;> first | rfl | cases s

theorem reveal_toPrev (me : Me) {op : Op} {i} (e : me.own.j + 2 = i) (s : (op.shows i).isSome) :
    me.toPrev op = me.own.tag (me.nxt.drawn .pad) (me.nxt.secret i op) := by
  subst e
  cases op <;> first | exact ite_eq_left s | (cases s <;> simp [Me.toPrev, Op.shows])

theorem reveal_size {op : Op} {i} (s : (op.shows (i + 2)).isSome) : (op.sizeToPrev i).isSome := by
  cases op <;> first | exact Option.isSome_map.trans s | (cases s <;> rfl)

/-- What `me` learns in an opening from its predecessor `p`. -/
theorem opening_value (me : Me) {p : Me} {all x} (s : p.Sized (.opening all x)) (e : p.own.j + 1 = me.own.j) (b) :
    me.value (.opening all x) (p.toNext (.opening all x)) b =
      me.own.secret me.own.j (.opening all x) ⊻ me.nxt.secret me.own.j (.opening all x) ⊻ p.own.secret me.own.j (.opening all x) := by
  simp only [Me.value, Me.toNext, Me.i, e, List.take_left' (s.own.secret _)]

theorem rotate (a b c : Bits) : c ⊻ a ⊻ b = a ⊻ b ⊻ c := by rw [xorBits_assoc, xorBits_comm]

variable {F : Full} {C : Choice} {P : Program} {B : Nat} {sent : Sent} {r : Nat}

theorem forced_eq (g : F.Good C P B) (e : F.secret r F.c = target F.path F.c F.out r) : F.forced r = (F.left r).own.secret F.c (F.op r) := by
  have a := (g.leftSized r).nxt.secret F.c
  have b := (g.rightSized r).own.secret F.c
  have c := (g.leftSized r).own.secret F.c
  rw [Full.forced, ← e, Full.secret, xorBits_assoc, xorBits_comm]
  exact xor_cancel_left (by simp [Full.nominal, a, b, c])

/-- The real test of `R` on a tag is the ideal one. -/
theorem tag_ideal (g : F.Good C P B) (v : ValueFacts F P) (nf : ¬ F.Forged sent) {m} (x : F.reach sent r (F.c + 1))
    (o : ∀ j, j ≠ F.c → ((F.op r).size j (F.c + 1)).isSome → F.reach sent r j) (gets : F.Gets sent (F.c + 1) r m) :
    (((F.op r).shows (F.c + 1)).isNone || F.agreed r && decide (m = (F.nominal r).toNext (F.op r))) = F.tagOk r m := by
  have t : F.tagOk r m = ((F.op r).shows (F.c + 1)).all fun n =>
    decide ((F.left r).toPrev (F.op r) = (F.right r).nxt.tag (m.drop n) (m.take n)) := rfl
  cases e : (F.op r).shows (F.c + 1) with
  | none => rw [t, e]; rfl
  | some n =>
    have s : ((F.op r).shows (F.c + 1)).isSome := by rw [e]; rfl
    rw [Bool.eq_iff_iff]
    simp only [Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨ag, hm⟩ => ?_, fun ok => Classical.not_not.1 fun no => nf ⟨r, m, s, x, o _ (ne20 _) ?_, gets, ok, no⟩⟩
    · have l : ((F.nominal r).own.secret ((F.nominal r).own.j + 1) (F.op r)).length = n :=
        ((g.nominalSized r).own.secret (F.c + 1)).trans (by rw [e]; rfl)
      rw [t, e, Option.all_some, decide_eq_true_eq, hm, reveal_toNext _ s, List.take_left' l, List.drop_left' l, v.hidden r ag]
      exact reveal_toPrev (F.left r) (p22 F.c) s
    · rw [Len.size_LR]; exact reveal_size (by rwa [p22])

end Nw

open Nw in
theorem agreeStep (hv : ValueStep) (ho : OrderStep) : AgreeStep := by
  intro I E h σ input sent o coins hc F sub hcoins hout nf nm
  have g : F.Good I.C I.P I.B := I.good ..
  have v := hv F _ _ _ g
  have ord := ho F _ _ _ sent g
  have got {i r m} (x : F.Gets sent i r m) : F.got i r = m :=
    (congrArg (fun q : Option Bits => fit (((F.op r).size F.c i).getD 0) (q.getD [])) x.1).trans (fit_self x.2)
  have hL (r) : F.left r = meAt I.C.settings.fixed F.path (I.streams σ) (input (F.c + 2)) (F.c + 2) r (F.shares r).1 := by
    rw [meAt, p21]; rfl
  have hR (r) : F.right r = meAt I.C.settings.fixed F.path (I.streams σ) (input (F.c + 1)) (F.c + 1) r (F.shares r).2 := by
    rw [meAt, p11]; rfl
  have fo : F.out = o.to F.c := rfl
  change E.corrupt = some F.c at hc
  clear_value F
  have opens {r i all y} (x : F.reach sent r i) (e : F.op r = .opening all y) :
      (F.right r).nxt = (F.left r).own ∧ ∀ j, F.secret r j = target F.path j (o.to j) r := by
    obtain ⟨ag, cl, -⟩ := ord.opening r all y ⟨i, x⟩ e
    exact ⟨v.hidden r ag, fun j => hout ▸ v.opens coins hcoins (by rw [fo, hout]; rfl) r all y j e ag (cl nm)⟩
  have lineL {r} (x : F.reach sent r (F.c + 2)) : F.line (F.c + 2) r = F.leftLine r := by simp [Full.line, ord.alive r ⟨_, x⟩]
  have lineR {r} (x : F.reach sent r (F.c + 1)) : F.line (F.c + 1) r = F.rightLine r := by simp [Full.line, ord.alive r ⟨_, x⟩]
  have which {i} (hi : E.corrupt ≠ some i) : i = F.c + 1 ∨ i = F.c + 2 := (party_cases F.c i).resolve_left fun e => hi (e ▸ hc)
  rw [show F.body = fun i => scripted E.corrupt i (F.line i) F.path 0 by rw [hc]; rfl]
  refine real_scripted I E h σ input hout (by rw [g.path, fo]; rfl) F.line (fun i r => if i = F.c + 2 then (F.shares r).1 else (F.shares r).2)
    (fun i r => if i = F.c + 2 then F.left r else F.right r) (F.reach sent) (fun i r hi => ?_) (fun i hi => ?_) (fun i r x c s => ?_)
    (fun i r x c s => ?_) fun i r a b m l hi x ha hb ea eb ma mb => ?_
  · rcases which hi with rfl | rfl <;> simp only [Three.ne12, ite_true, ite_false, hL, hR]
  · exact ⟨by split <;> rfl, fun e => hi (e ▸ hc)⟩
  · obtain rfl : i = F.c + 1 := by rw [Option.some.inj (hc.symm.trans c), p21]
    simp only [lineR x, Three.ne12, ite_false, Full.rightLine]
    cases e : F.op r with
    | opening all y =>
      have s : ((F.op r).shows F.c).isSome := by
        change ((F.op r).sizeToPrev _).isSome at s
        rw [e] at s ⊢; simpa [Op.sizeToPrev] using s
      rw [ite_eq_left rfl, forced_eq g (fo ▸ (opens x e).2 _), ← (opens x e).1]
      exact (reveal_toPrev (F.right r) (p12 F.c) s).symm
    | _ => exact congrArg (F.right r).toPrev e.symm
  · obtain rfl : i = F.c + 2 := by rw [Option.some.inj (hc.symm.trans c), p12]
    simp only [lineL x, ite_true, Full.leftLine]
    change _ = (F.left r).toNext (F.op r)
    cases e : F.op r with
    | opening all y =>
      rw [ite_eq_left rfl, forced_eq g (fo ▸ (opens x e).2 _), e]
      exact congrArg (fun j => (F.left r).own.secret j (.opening all y) ++ (F.left r).own.drawn .pad) (p21 F.c).symm
    | _ => rfl
  obtain ⟨gets, other⟩ := Got.both (X := F.reach sent r) hc hi ha hb
  replace gets := gets_mono sub gets
  have next := reach_step x l other gets
  clear ha hb
  rcases which hi with rfl | rfl <;>
    simp only [hc, p11, p12, p21, p22, ne_eq, Option.some.injEq, ne01, ne02, Three.ne12, not_false_eq_true, not_true_eq_false, forall_const,
      false_implies, ite_true, ite_false] at ea eb ma mb gets next ⊢
  · subst ma eb
    have t := tag_ideal g v nf x other gets
    have acc : (F.line (F.c + 1) r).accepts m = (F.right r).accepts (F.op r) m ((F.left r).toPrev (F.op r)) := by
      rw [lineR x]; exact congrArg (· && _) t
    refine ⟨acc, fun ok => ?_⟩
    have nom (s : ((F.op r).shows (F.c + 1)).isSome) : m = (F.nominal r).toNext (F.op r) := by
      obtain ⟨n, s⟩ := Option.isSome_iff_exists.1 s
      have := t.trans (Bool.and_eq_true_iff.1 ok).1
      simp only [s, Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    refine ⟨next.2 (acc.trans ok), congrArg ((F.right r).update (F.op r) · ((F.left r).toPrev (F.op r))) ?_, fun all y (e : F.op r = _) => ?_⟩
    · split
      · exact (nom ‹_›).symm
      · exact got gets
    · rw [← (opens x e).2, Full.secret, rotate, ← (opens x e).1]
      change (F.right r).value (F.op r) _ _ = _
      cases s : y (F.c + 1) with
      | none => simp [e, Me.value, Hand.secret, s, show (F.right r).i = F.c + 1 from rfl]
      | some _ => rw [nom (by simp [e, Op.shows, s]), e]; exact opening_value (F.right r) (e ▸ g.nominalSized r) rfl _
  · subst mb ea
    have acc : (F.line (F.c + 2) r).accepts m = (F.left r).accepts (F.op r) ((F.right r).toNext (F.op r)) m := by rw [lineL x]; rfl
    refine ⟨acc, fun ok => ⟨next.2 (acc.trans ok), congrArg ((F.left r).update (F.op r) ((F.right r).toNext (F.op r))) (got gets),
      fun all y (e : F.op r = _) => ?_⟩⟩
    change (F.left r).value (F.op r) ((F.right r).toNext (F.op r)) _ = _
    rw [← (opens x e).2, Full.secret, ← rotate, e]
    exact opening_value (F.left r) (e ▸ g.rightSized r) (p11 F.c) _

end Faest.Rep3.Three
