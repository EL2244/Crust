import Adaptive.Many
import Adaptive.JSim
import Adaptive.ManyLogC
import Model.PM.End
/-! Requests that the model has launched stand in the list of the game. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim} {v : Nat}

def noteM {σ : Type} (w : World σ) (t : Reqs) (c : Cmd XQ) (r : Threshold.Ans × World σ) : Reqs := begins w c r.2 ++ t
theorem stepMA_eq {σ : Type} (m : Machine XQ σ) : stepMA m = (over1 noteM).adaptive (step m) := by funext s c; cases c <;> rfl
namespace Log
section
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {β : Num → List Nat} {R : Option SP → Lang.Store → Prop} {s : Shadow} {t : RWorld K} {l : Reqs}
  {κ : Nat → Fin 128 → Bool} {gk : ∀ d, (((setup W hW).com d).parties.filter (κ d)).length ≤ ((setup W hW).com d).f}
/-- Q is a process of a batch in the run rid. -/
structure Wit (W : Num → Com) (hW : ∀ d, (W d).Fit) (Ω : Pt → Big) (b : BK) (Q : Proc Lang.Store) (P : SP) (rid : Y) (c : Call) : Prop where
  started : Started (setup W hW) W Ω b Q P
  facts : Facts W Q P
  batch : Q.task.e = .batch
  tie : Tie Q.task.msg P.hd
  joined : Joined (setup W hW) b Q P rid c
theorem Noted.wit (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {hd rid i I M'} (a : Noted w l s t hd rid i I M') (hb : hd.kind = .batch) :
    ∃ Q P c inp M, Wit W hW Ω b Q P rid c ∧ P.hd = hd ∧ P.i = i ∧ (Q.who, Q.req inp, M) ∈ l ∧ Reads inp M I M' := by
  obtain ⟨n, Q, j, rp, inp, M, c, a1, a2, a3, a4, a5, a6, -, a8, a9, a10⟩ := a
  obtain ⟨hon, k⟩ := h.procs n Q a1
  split at k
  · cases k.1.symm.trans a2
  · next P _ =>
    obtain ⟨j', k1, k⟩ := k
    cases k1.symm.trans a2
    obtain ⟨rp', x1, bx⟩ := k.box
    cases x1.symm.trans a3
    obtain ⟨-, e2, -, e4, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P k.started.inv
    have e : P.hd = hd := e2.symm.trans (bx.same.2.1.symm.trans a4)
    obtain ⟨c', j⟩ := k.rid rid (bx.same.2.2.2.2.2.2.1.symm.trans a6)
    exact ⟨Q, P, c', inp, M, ⟨k.started, facts hW hon k.started, k.started.kind.2.1 (e ▸ hb), e ▸ a10, j⟩, e,
      e4.symm.trans (bx.same.2.2.2.1.symm.trans a5), a8, a9⟩
variable {Q Q' : Proc Lang.Store} {P P' : SP} {rid rid' : Y} {c c' : Call}
theorem Wit.run (a : Wit W hW Ω b Q P rid c) : Q.run = (true, Q.who.1, Q.who.1, Q.task.inp) := by simp [Proc.run, a.batch]
theorem Wit.len (a : Wit W hW Ω b Q P rid c) : ((setup W hW).par P.hd).places.length = (setOf Q.task.inp).length := by
  have := congrArg List.length (a.facts.places_eq a.started.inv)
  rw [a.run] at this
  simpa [places] using this.symm
theorem Wit.req (a : Wit W hW Ω b Q P rid c) (inp : Bytes) : Q.req inp =
    ⟨Q.who.1, Q.task.inp, c.inp.take (64 * ((setup W hW).par P.hd).places.length), (Q.task.msg.drop 1632).take 8736, inp⟩ := by
  simp only [Proc.req, a.joined.1, a.len, Option.map_some, Option.getD_some]
theorem Wit.head (a : Wit W hW Ω b Q P rid c) : ∃ x : File, P.hd = ⟨.batch, Q.task.inp.getD 64 0, Q.who.1, toFin (setOf Q.task.inp), Q.who.1,
    some x.key, Q.task.inp.getD 65 0, Q.task.inp.getD 66 0⟩ ∧ P.name = some x.name ∧ bytesOf x.name = Q.task.inp.take 64 := by
  obtain ⟨file, _, ht, -, hf⟩ := a.started.task
  rw [a.batch] at ht
  simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨x, e, -, e1, e2⟩ := ht
  exact ⟨x, e1.symm, e2.symm, (hf x e).1⟩
theorem nonces_take (U : Setup) (hd : E2E.Head) (inp : Bytes) :
    noncesIn U hd (inp.take (64 * (U.par hd).places.length)) = noncesIn U hd inp :=
  List.map_congr_left fun k m => funext fun j => by
    have := List.mem_range.1 m
    simp only [yAt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
theorem Wit.inj (a : Wit W hW Ω b Q P rid c) (a' : Wit W hW Ω b Q' P' rid' c') {inp inp'} (e : Q.req inp = Q'.req inp') :
    rid = rid' ∧ inp = inp' := by
  rw [a.req, a'.req] at e
  injection e with e1 e2 e3 e4 e5
  obtain ⟨x, x1, x2, x3⟩ := a.head
  obtain ⟨y, y1, y2, y3⟩ := a'.head
  have ek : x.key = y.key := key_inj ((a.tie _ (by rw [x1])).symm.trans (e4.trans (a'.tie _ (by rw [y1]))))
  have eh : P.hd = P'.hd := by rw [x1, y1, e1, e2, ek]
  have en : P.name = P'.name := by rw [x2, y2, bytesOf_inj (x3.trans (e2 ▸ y3.symm))]
  obtain ⟨-, -, -, -, z, z1, rfl⟩ := a.joined
  obtain ⟨-, -, -, -, z', z2, rfl⟩ := a'.joined
  rw [← nonces_take, e3, eh, en, nonces_take, z2] at z1
  cases z1
  exact ⟨rfl, e5⟩
theorem Wit.same (hc : ¬ Coll b.1.ro) (a : Wit W hW Ω b Q P rid c) (a' : Wit W hW Ω b Q' P' rid c') (inp : Bytes) : Q.req inp = Q'.req inp := by
  obtain ⟨e1, e2, -, e4⟩ := joined_same hc a.joined a'.joined
  have r := (a.facts.same a'.facts e1).2.2 e2
  rw [a.run, a'.run] at r
  simp only [Prod.mk.injEq, true_and] at r
  obtain ⟨x, x1, -⟩ := a.head
  have k : P.hd.kh = some x.key := by rw [x1]
  rw [a.req, a'.req, e4, a.tie _ k, a'.tie _ (e1 ▸ k), r.1, r.2.2, e1]
theorem Reads.inj {inp inp' M M' ms N : Bytes} {I} (a : Reads inp M I (ms ++ N)) (a' : Reads inp' M' I (ms ++ N)) (hm : ms.length = 32) :
    ms = inp.take 32 ∧ N = M ∧ inp = inp' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := a'
  obtain ⟨x1, x2⟩ := List.append_inj a1 (hm.trans a2.symm)
  obtain ⟨y1, -⟩ := List.append_inj b1 (hm.trans b2.symm)
  rw [List.length_take] at a2 b2
  refine ⟨x1, x2, ?_⟩
  rw [← List.take_append_drop 32 inp, ← List.take_append_drop 32 inp', ← x1, ← y1, codes_inj (fun y m => a4 y (List.mem_of_mem_drop m))
    (fun y m => b4 y (List.mem_of_mem_drop m)) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (a3.symm.trans b3)]
theorem launched_two (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d))
    (hc : ¬ Coll b.1.ro) (x : Inv w l s t) {k : Key} {M : Bytes} {y : Y × List Nat} (hs : RLaunched ((setup W hW).recor κ gk) t k M y) :
    ∃ r, Launched (rebad W β, w, l) k.pk M r ∧ ∃ Q P c inp, Wit W hW Ω b Q P y.1 c ∧ r = Q.req inp ∧ y.2 = codesOf (inp.drop 32) := by
  obtain ⟨hd, k', th, ms, L, hb, hk, e, hm, nd, sub, n1, n2, hne, ha⟩ := hs
  have ev := fun i hi => (x.2 _ _ _ _ _ _ (ha i hi)).wit h hb
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨Q₀, P₀, c₀, inp, M₀, a₀, rfl, -, -, r₀⟩ := ev i₀ hi₀
  have f₀ := a₀.facts
  have lo := fun j m => idOf_low Q₀.run (a₀.started.inv.ok.S_old j (sub m))
  change ((setup W hW).com P₀.hd.desc).need ((setup W hW).par P₀.hd).S.length ≤ _ at n1
  change ((setup W hW).com P₀.hd.desc).t ≤ _ at n2
  change L ⊆ ((setup W hW).par P₀.hd).S at sub
  rw [f₀.com_eq] at n1 n2
  have he := f₀.holders_eq (hW := hW) hb
  have hl := congrArg List.length he
  have g := (f₀.sign hb).2.1.2.1
  have hon := fun j => f₀.honest_two (hW := hW) (gk := gk) cor (j := j)
  have hh : ∀ j ∈ L, j.val ∈ holders Q₀.task.inp := fun j hj => by
    have m := List.mem_map_of_mem (f := idOf Q₀.run) (sub hj)
    rw [← he, lo j hj, f₀.run.2.2.2.2] at m
    obtain ⟨u, hu, z⟩ := List.mem_map.1 m
    exact (Prod.mk.inj z).2 ▸ hu
  have d : Q₀.run.2.1 = Q₀.who.1 := by rw [a₀.run]
  have ms' : asked inp = asked ms := by rw [(r₀.inj r₀ hm).1, asked_take]
  rw [List.length_map, List.length_map, f₀.run.2.2.2.2] at hl
  rw [d] at n1 n2 g lo
  refine ⟨Q₀.req inp, ⟨?_, L.map (·.val), ⟨by rw [List.length_map]; exact Nat.le_trans (need_eq (W Q₀.who.1) _ _).1 n1, Nat.le_trans n2 ?_,
    List.pairwise_map.2 (nd.imp fun ne e => ne (Fin.ext e)), fun i hi => ?_⟩, fun i hi => ?_, ?_, fun i hi hn => ?_⟩,
    Q₀, P₀, c₀, inp, a₀, rfl, r₀.2.2.1⟩
  · show ((Q₀.task.msg.drop 1632).take 8736).take 2592 = _
    rw [a₀.tie _ hk, List.take_left' (Orc.pk_facts _).1, e]
  · show _ ≤ ((L.map (·.val)).filter (· ∈ asked inp)).length
    rw [ms', List.filter_map, List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun j _ a => decide_eq_true (mem_asked (of_decide_eq_true a))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact g _ (hh j hj)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact hh j hj
  · have := Nat.le_trans (Nat.le_max_right ..) n1
    show (holders Q₀.task.inp).length + (W Q₀.who.1).b ≤ _
    change (_ + (W Q₀.who.1).b + 1) / 2 ≤ _ at this
    rw [List.length_map]; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    obtain ⟨Q, P, c, inp', M', a, a1, a2, a3, r⟩ := ev j (List.mem_filter.2 ⟨hj, by rw [hon j (lo j hj ▸ hn)]; rfl⟩)
    obtain ⟨-, rfl, rfl⟩ := r.inj r₀ hm
    have sm := a.facts.same f₀ a1
    have : Q.who = (Q₀.who.1, j.val) := by rw [a.facts.who, a2, ← lo j hj, idOf, idOf, sm.1, sm.2.1]
    rw [this, a.same hc a₀] at a3
    exact a3
end
end Log
theorem listed (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) :
    ∃ I, Beside code room Rep E pad Ω L noteM I ∧ (∀ W, I W (start _) [] .init {}) ∧
      ∀ {w t x h0 z b gs fs u v}, RelA code Rep E pad Ω w x h0 z b gs fs u v → I x.W0 w t x.s z.s → ¬ Coll b.1.ro →
        ∀ c k M, Count c (RLaunched z.U z.s k M) → Covers (x.W, w, t) k.pk M c := by
  refine ⟨fun _ => Log.Inv, ⟨fun h i hu g1 g2 _ => i.step hR hE hp h _ hu g1 g2, fun i _ _ _ _ => i,
    fun i => by unfold Shadow.shed World.shed; split <;> split <;> exact i⟩, fun _ => ⟨nofun, nofun⟩,
    fun h i hc c k M hs => ?_⟩
  obtain ⟨κ, g, e⟩ := h.partySlots.typ
  have a := h.partySlots.cor
  rw [e] at a hs
  rw [h.kept.like]
  refine (hs.of _ (fun y m => Log.launched_two h.rel a hc i m) fun y y' r _ _ ⟨_, _, _, _, a1, a2, a3⟩ ⟨_, _, _, _, b1, b2, b3⟩ => ?_).2
  obtain ⟨e1, e2⟩ := a1.inj b1 (a2.symm.trans b2)
  exact Prod.ext e1 (by rw [a3, b3, e2])
end Threshold.Moulin
