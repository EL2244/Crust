import Adaptive.NDef
import Adaptive.JTop
import Moulin.NTop
import Model.AG.Upper
/-! From refinement to the statement on disputes, under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

theorem upA_eq {α : Type} (T : RC α) : upA T = upC T := by
  induction T with
  | ret a => rfl
  | ask q k ih => rw [upA, upC]; exact congrArg _ (funext fun a => by cases a; exact ih _; rfl)
  | coin d k ih => rw [upA, upC]; exact congrArg _ (funext ih)
theorem find_left {α : Type} {l : List α} {p q r : α → Bool} {y : α} (h : ((l.filter p).filter q).find? r = some y) (k : ∀ a, r a = true → p a = true) :
    (l.filter q).find? r = some y := by
  rw [List.find?_filter, List.find?_filter] at h
  rw [List.find?_filter, ← h]
  refine congrArg (l.find? ·) (funext fun a => ?_)
  cases e : r a
  · simp
  · simp [k a e]
theorem left_input {σ τ : Type} {s : State σ τ} {V V' : Num → Com} {p : Id} {inp y} (h : s.left.input V p .batch 0 inp = some y) :
    Honest s.1 p ∧ s.2.1.input V' p .batch 0 inp = some y := by
  obtain ⟨f, a, e⟩ := Option.map_eq_some_iff.1 h
  have k := List.find?_some a
  have hon : Honest s.1 p := of_decide_eq_true k ▸
    of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 (List.mem_of_find?_eq_some a)).1).2
  exact ⟨hon, Option.map_eq_some_iff.2 ⟨f, find_left a fun g m => decide_eq_true (of_decide_eq_true m ▸ hon), e⟩⟩
section
variable (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
include h
theorem hears {p : Id} (hp : Honest x.W p) (name y) : Passes Z E (setup x.W0 h0) z (.hear (party p) name y) [] := by
  have fr := h.partySlots.free h.kept.fit hp
  refine pass_of trivial (fun _ a => (Option.some.inj a).symm) fr ?_
  obtain ⟨c, k, e⟩ := h.partySlots.typ
  rw [e] at fr ⊢
  refine Br.hear_congr _ _ _ _ _ ((Bool.eq_false_iff.2 fr).trans ?_)
  have hon := h.kept.sub p hp
  rw [show (party p).1 = p.1.val from rfl, st_com_at]
  exact (decide_eq_false (by rw [st_party_val h0 hon.1]; exact hon.2)).symm
theorem com_now (d : Num) : z.U.com d.val = cmtOf (x.W d) d := by
  obtain ⟨c, hc, e⟩ := h.partySlots.typ
  have a := funext (h.partySlots.cor d)
  have k : z.U.com d.val = { (setup x.W0 h0).com d.val with cor := (z.U.com d.val).cor } := by rw [e]; rfl
  rw [k, a, st_com_at, congrFun h.kept.like d]; rfl
theorem plead_givesA {o : Plea} {f d} (hp : Honest x.W o.1) (a : Loads x.W0 (setup x.W0 h0) z.s b o.1 o.2.1.nat f d)
    (c : (o.2.1.nat[65]? = some 3 ∧ Honest x.W (o.1.1, o.2.1.nat.getD 131 0) ∧ hear (opsOf Ω E) (x.W0 o.1.1) (party o.1) f o.2.1.nat ≠ .quiet) ∨
      ∃ y, o.2.2 ≠ o.1.2 ∧ Honest x.W (o.1.1, o.2.2) ∧ w.input x.W0 (o.1.1, o.2.2) .batch 0 o.2.1.nat = some y ∧
        keyTo (fileSec x.W0 (party o.1) f) o.2.2 ≠ keyTo y.2 o.1.2) :
    ∃ y b', Gives Ω (playA Z E (upA (pleadA (cmtOf (x.W o.1.1) o.1.1) (pleaOf x.W0 o))) z b) ((y, z), b') ∧ Ext b b' ∧
      (Bared (z.U.com y.1.1.1) y ∨ Coll b'.1.ro) := by
  obtain ⟨p, inp, l⟩ := o
  have cm : z.U.com (party p).1 = cmtOf (x.W p.1) p.1 := com_now h p.1
  have fp : fpIn (K := K) (cmtOf (x.W p.1) p.1) = fpIn (cmtOf (x.W0 p.1) p.1) := by rw [congrFun h.kept.like p.1]; rfl
  have pv := st_party_val h0 a.hon.1
  obtain ⟨_, b1, g1, e1, o1, rfl⟩ := a.ask (L := Z.lim) (E := E) h.rel.good
    (hear_on (E := E) _ _ _ f (a.keys (.refl b)) ((hearRead (x.W0 p.1) p.2 inp.nat).getD .row))
  simp only [pleadA, pleaOf, a.name.2]
  by_cases op : Opened (cmtOf (x.W p.1) p.1) ((hearRead (x.W0 p.1) p.2 inp.nat).getD .row)
    (disputeCall (opsOf Ω E) (cmtOf (x.W0 p.1) p.1) p.1 (oldId (party p).2) f ((hearRead (x.W0 p.1) p.2 inp.nat).getD .row))
  · exact ⟨_, b1, (hears h hp ..).ask g1 (by rw [if_pos op]; rfl), e1.ext, .inl (.inl (cm ▸ op))⟩
  rcases c with ⟨k, hon, ne⟩ | ⟨y, ne, hl, hy, df⟩
  · refine absurd ?_ op
    unfold hear at ne
    rw [pv] at ne
    cases r : hearRead (x.W0 p.1) p.2 inp.nat with
    | none => rw [r] at ne; exact absurd rfl ne
    | some y =>
      rw [r] at ne
      obtain ⟨st, sl, rfl, e⟩ := read_show k r
      refine ⟨ne, fun i ei => ?_⟩
      rw [e, ei] at hon
      rw [Cmt.bad, show (cmtOf (x.W p.1) p.1).cor i = false from decide_eq_false hon.2, Bool.and_false]
  obtain ⟨f', d', a', rfl⟩ := loads h.rel h0 (st_isBytes_nat inp) hy
  have lv := st_party_val h0 a'.hon.1
  have n1 : (party (p.1, l)).2 ≠ (party p).2 := fun z => ne (lv.symm.trans ((congrArg Fin.val z).trans pv))
  have l1 : (party (p.1, l)).2.val < (x.W0 p.1).N := lv.symm ▸ a'.hon.1
  have l2 : (party p).2.val < (x.W0 p.1).N := pv.symm ▸ a.hon.1
  obtain ⟨r, b2, g2, e2, o2, q2⟩ := a.ask (L := Z.lim) (E := E) o1 (y_row E _ _ _ l1 n1 (a.keys e1.ext))
  obtain ⟨r', b3, g3, e3, -, q3⟩ := a'.ask (L := Z.lim) (E := E) o2 (y_row E _ _ _ l2 n1.symm (a'.keys (e1.trans e2).ext))
  rw [a'.name.2.symm.trans a.name.2] at g3 q3
  apply Exists.intro
  refine ⟨b3, (hears h hp ..).ask g1 ?_, ((e1.trans e2).trans e3).ext, ?_⟩
  · rw [if_neg op]; exact (hears h hp ..).ask g2 ((hears h hl ..).ask g3 rfl)
  refine Classical.or_iff_not_imp_right.2 fun no => .inr ⟨n1, q2.1, q3.1, fun y => no ((q2.2.ext e3.ext).coll q3.2 ?_ fun k => df ?_)⟩
  · rw [← fp, ← cm]; exact y
  have k1 := keyTo_file a.ok (l := (party (p.1, l)).2) ((comAt_val x.W0 p.1).symm ▸ l1) n1
  have k2 := keyTo_file a'.ok (l := (party p).2) ((comAt_val x.W0 p.1).symm ▸ l2) n1.symm
  rw [lv] at k1; rw [pv] at k2
  exact k1.trans (k.trans k2.symm)
theorem last_leA (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (o : Plea) :
    (under Ω (onto (askE E pad) (lastN code x.W (o, State.left (x.W, w, ()))))).E ind ≤
      (under Ω (endA Z E BorneA bared (upA (pleadA (cmtOf (x.W o.1.1) o.1.1) (pleaOf x.W0 o))) z b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have n : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  have fl : (State.left (x.W, w, ())).flag = false := h.rel.flag
  unfold lastN
  cases h2 : (State.left (x.W, w, ())).input x.W o.1 .batch 0 o.2.1.nat with
  | none =>
    simp only [step, h2, Prog.map, Prog.bind, onto, under_ret]
    rw [decide_eq_false]
    · exact E_nonneg _ n
    rintro (c | ⟨-, ⟨-, -, l, e, c⟩ | ⟨_, _, -, c, -⟩⟩)
    · rw [fl] at c; cases c
    · cases e; rcases c with ⟨_, c, -⟩ | ⟨_, c, -⟩ <;> cases c
    · exact nomatch h2.symm.trans c
  | some y =>
  obtain ⟨hon, h3⟩ := left_input (V' := x.W0) h2
  obtain ⟨f, d, a, rfl⟩ := loads h.rel h0 (st_isBytes_nat o.2.1) h3
  obtain ⟨a1, a2, a3, a4⟩ := hR.hear x.W0 _ _ h0 (tied Ω hE hp) o.1.1 (party o.1).2 f o.2.1.nat ((st_party_val h0 a.hon.1).symm ▸ a.hon.1) a.ok
    a.name.1 (st_isBytes_nat o.2.1)
  have k1 := (st_both (L := Z.lim) (U := setup x.W0 h0) (t := z.s) hR .hear _ _ _ _ _ _ a1 a2 h.rel.good).1
  unfold Lang.marks at a1 a2 a3 a4
  rw [reveals_noLeak] at a2; rw [replies_noLeak] at a3
  generalize Lang.trace _ _ _ = l at a1 a2 a3 a4 k1
  simp only [step, h2]
  rw [st_onto_map', st_onto_map']
  refine Rat.le_trans (le_of_eq' (gives_under ((k1.map _).map _) ind)) (ind_le_of (E_nonneg _ n) fun c => ?_)
  obtain ⟨nb, c⟩ := c.resolve_left (Bool.eq_false_iff.1 (by
    simp only [fl, any_fault (fault_noLeak a1), orderly_noLeak a4, not_true_eq_false, decide_false] <;> rfl))
  obtain ⟨y, b', g, e, k⟩ := plead_givesA (Z := Z) h hon a (c.imp (fun ⟨c1, c2, l', e, c3⟩ => ⟨c1, c2, fun q => by
      obtain rfl : l.map (see (codeMachine code)) = l' := Threshold.Ans.seen.inj e
      replace q : hear (opsOf Ω E) (x.W0 o.1.1) (o.1.1.val, (party o.1).2) f o.2.1.nat = .quiet := q
      rw [q] at a2 a3
      rw [show shown .hear .quiet = [[0]] from if_neg (by decide)] at a2
      rcases c3 with ⟨r, m, n⟩ | ⟨r, m, n⟩
      · rw [replies_see, a3] at m; cases List.mem_singleton.1 m; exact n rfl
      · obtain ⟨v, m, e⟩ := List.mem_map.1 m
        refine n (List.mem_singleton.1 (a2.subset (List.mem_filterMap.2 ⟨v, m, ?_⟩)))
        cases v <;> cases e <;> rfl⟩)
    fun ⟨_, y, c1, c2, c3, c4⟩ => have t := left_input (s := (x.W, w, ())) (V := x.W) (V' := x.W0) c3; ⟨y, c1, t.1, t.2, by cases h2.symm.trans c2; exact c4⟩)
  rw [endA, under_bind, gives_under g]
  have one : ∀ v : Bool, v = true ∨ Coll b'.1.ro → 1 ≤ (under Ω ((Prog.ret v : AP K Bool).via (boxPA codec Z.k Z.r) b')).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := fun v k => by
    rw [via, under_ret]
    have := ind_nonneg v; have := ind_nonneg (decide (Coll b'.1.ro))
    rcases k with rfl | k
    · simp only [ind, if_true] at *; grind
    · rw [decide_eq_true k] at *; simp only [ind, if_true] at *; grind
  dsimp only
  split
  · exact one _ (k.imp_left decide_eq_true)
  · next hb =>
    obtain ⟨_, _, _, _, q1, q2, q⟩ : Coll b.1.ro := Classical.byContradiction fun hc => hb (borneA (h.borne hc nb))
    exact one _ (.inr ⟨_, _, _, _, e.ro _ _ q1, e.ro _ _ q2, q⟩)
end

theorem heard_of (hR : Refines code room Rep) (hB : Blind Rep) (H : AG.HopsU K) (hH : StmtHeardA K) : HeardA code (reduceN code room) := by
  intro W A Z ν γ ⟨hW, hγ, hq, hn, h0, h1, h2, h3, h4, h5⟩
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) (2 ^ 31) := fun e s x =>
    let ⟨_, h1, h2⟩ := hR.cost_le e; (Lang.events_budget _ _ h2).mono h1
  have pl := fun {f : RCmd K → Nat} {m k : Nat} (h : ∀ p n y, f (.hear p n y) = m) c o => budget_upA (m := k) (pleadA_budget h c o)
  refine below_of (AG.storeA H) hγ hn (fin := bared) (fun _ _ _ _ => trivial)
    (.of (N := Z.q + 2 ^ 32 * Z.n + 3 * 0 + 2 ^ 15 * (2 * Z.n + 3 * 1)) (m := 0) ?_ (by unfold Size.all; omega) (Nat.zero_le _) fun E => ?_) ?_
  · rw [stepA_eq]
    refine Rat.le_trans (to_ptA _ code W () A (fun d => (hW d).1) _ ((late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h0 h1 _).bind
      (m := 0 + 2 ^ 31 * 1) fun r => budget_map (Blk.step_budget _ _ _ hK _ _) _)) (Rat.le_trans (Rat.add_le_add_right.2 (times_le (by omega) ?_))
      (le_of_eq' (by rw [show ((0 : Nat) : Rat) / 2 ^ 528 = 0 by decide +kernel, Rat.add_zero])))
    exact to_typed hR hB H.count (fun d => (hW d).1) (fun _ _ _ _ _ => ⟨beside_true, trivial⟩) A (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 _ _ BorneA
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => ⟨pl (fun _ _ _ => rfl) .., pl (fun _ _ _ => rfl) ..⟩)
      fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ _ => last_leA r hR hE hp o
  · have b := fun pad => padA_within (room := room) hR.cost W A h0 h1 pad E
    exact ⟨fun pad _ => ((b pad).1.bind fun _ => pl (m := 0) (fun _ _ _ => rfl) ..).mono (by omega),
      fun pad _ => ((b pad).2.1.bind fun _ => pl (m := 0) (fun _ _ _ => rfl) ..).mono (by omega),
      fun pad _ => ((b pad).2.2.1.bind fun _ => pl (m := 1) (fun _ _ _ => rfl) ..).mono (by omega),
      fun pad _ => ((b pad).2.2.2.bind fun _ => pl (m := 0) (fun _ _ _ => rfl) ..).mono (by omega)⟩
  · have e : advN code room W A = fun E => (advLate code room W A (fun _ _ o x => .ret (cmtOf (x.W o.1.1) o.1.1, pleaOf x.W0 o)) E).bind
        fun o => upC (pleadA o.1 o.2) := by
      funext E
      simp only [advN, advLate, Prog.bind, bind_bind, upA_eq]
    rw [typed, e]
    exact hH _ _ _ _ _ _ _ (by omega)
end Threshold.Moulin.Adaptive
