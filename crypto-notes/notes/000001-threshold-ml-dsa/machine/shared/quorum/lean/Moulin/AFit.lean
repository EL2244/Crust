import Moulin.AEnd
/-! From the fit in the model to the replies in the game. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {u : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow} {t t' : RWorld K} {b b' : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {es : List (Nat × Nat × Vec)} {Q Q' : Proc Lang.Store} {P P' : SP} {rid rid' : Y} {p a : Nat} {v v' : List FP}

/-- Q started as P, and has sent the entry v at step a of phase number p in the run rid. -/
structure Spoke (W : Num → Com) (U : Setup) (Ω : Pt → Big) (b : BK) (t' : RWorld K) (es : List (Nat × Nat × Vec)) (Q : Proc Lang.Store) (P : SP)
    (rid : Y) (p a : Nat) (v : List FP) : Prop where
  hon : Honest W Q.who
  started : Started U W Ω b Q P
  batch : P.hd.kind = .batch
  joined : Q.said <+: Q.calls ∧ ∃ c, Joined U b Q P rid c
  ne : v ≠ []
  sent : ∃ e ∈ es, e.2.2.p = v ∧ ∃ rp φ, t'.procs[e.1]? = some rp ∧ rp.hd = P.hd ∧ rp.name = P.name ∧ rp.rid = some rid ∧ rp.i = P.i ∧
    rp.phases[e.2.1]? = some φ ∧ phNo φ.I = p ∧ φ.r = a + 1
theorem call_msg (o : Ops) (P : SP) (inp msg : Bytes) : call o U P .phase inp msg = call o U P .phase inp [] := rfl
theorem spoke (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {x y} (hy : heardOf (oracleOf Ω E pad) code w x = some y)
    (k : ∀ c Q P, replyOf (setup W hW) s x = some c → w.procs[x.1]? = some Q → gs.getD x.1 none = some P →
      (c.1, c.2.1, (lastRes (setup W hW) E Ω Q P x.2.1).1.ent) ∈ es ∧
        ∃ rp, t'.procs[c.1]? = some rp ∧ Box (setup W hW) b' rp (lastRes (setup W hW) E Ω Q P x.2.1).2.1)
    (h2 : y.2.1.take 2 = [p, a]) (ha : a = 1 ∨ a = 2) {z} (hz : z ∈ y.2.2) (ne : z.1 ≠ []) :
    ∃ P rid v, Spoke W (setup W hW) Ω b t' es y.1 P rid p a v ∧ Starts (mates (setup W hW) P.hd P.i).length a v z.1 := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) .phase (by decide) x.2.1.nat x.2.2.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  unfold Lang.marks at hI hA
  dsimp only at hz h2 ⊢
  split at hz
  · cases hz
  rw [← replies_noLeak] at hz
  obtain ⟨hon, l⟩ := h.procs x.1 Q hQ
  split at l
  · rw [(hI l.2.1).reply] at hz; cases List.mem_singleton.1 hz; exact absurd rfl ne
  next P hP =>
  obtain ⟨j, j1, l⟩ := l
  rw [(hA _ l.rep).reply, phase_file l.inv, call_msg] at hz
  cases List.mem_singleton.1 hz
  obtain ⟨s1, s2, s3, s4, s5, c, ψ, s6, s7, s8, s9⟩ := phase_says l.inv h2 ha rfl ne j.1
  have ef : j.2 = _ := l.face.resolve_right fun z => s1 z.1
  obtain ⟨m, rp, r1, r2⟩ := k c Q P (by rw [replyOf, j1, Option.bind_some, ef]; exact s6) hQ hP
  obtain ⟨rid, r3⟩ := Option.isSome_iff_exists.1 s3
  obtain ⟨-, a2, a3, a4, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P l.started.inv
  obtain ⟨-, c2, c3, c4, -, c6, -⟩ := call_keeps (o := opsOf Ω E) l.inv .phase x.2.1.nat []
  obtain ⟨-, e2, e3, e4, -, -, e7, -, -, -, -, -, -, -, -, -, -, -, -, e20, -⟩ := r2.same
  rw [a2, a4] at s5
  exact ⟨P, rid, _, ⟨hon, l.started, a2 ▸ s2, ⟨l.said.1, l.rid rid r3⟩, s4, _, m, rfl, rp, ψ, r1, e2.trans (c2.trans a2), e3.trans (c3.trans a3),
    e7.trans ((c6 s3).trans r3), e4.trans (c4.trans a4), e20 ▸ s7, s8, s9⟩, s5⟩
theorem heard_ne (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {x y} (hy : heardOf (oracleOf Ω E pad) code w x = some y) :
    y.2.2 ≠ [] := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) .phase (by decide) x.2.1.nat x.2.2.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  unfold Lang.marks at hI hA
  have l := (h.procs x.1 Q hQ).2
  dsimp only
  split at l
  · rw [any_fault (fault_noLeak (hI l.2.1).fault), if_neg Bool.false_ne_true, ← replies_noLeak, (hI l.2.1).reply]; nofun
  · obtain ⟨j, -, l⟩ := l
    rw [any_fault (fault_noLeak (hA _ l.rep).fault), if_neg Bool.false_ne_true, ← replies_noLeak, (hA _ l.rep).reply]; nofun
theorem batch_head (h : Started U W Ω b Q P) (kb : P.hd.kind = .batch) : let r := Q.run
    P.hd = ⟨.batch, r.2.2.2.getD 64 0, r.2.1, toFin (setOf r.2.2.2), r.2.1, P.hd.kh, r.2.2.2.getD 65 0, r.2.2.2.getD 66 0⟩ ∧
      ∃ y, P.name = some y ∧ bytesOf y = r.2.2.2.take 64 := by
  have he := h.kind.2.1 kb
  obtain ⟨file, _, ht, -, hf⟩ := h.task
  simp only [taskOf, he] at ht
  obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.1 ht).2)
  simp only [Proc.run, he, ← e1, ← e2]
  exact ⟨trivial, _, rfl, (hf x hx).1⟩
theorem yAt_take {x y : Bytes} {n k : Nat} (h : x.take (64 * n) = y.take (64 * n)) (hk : k < n) : yAt x (64 * k) = yAt y (64 * k) :=
  funext fun i => by
    have e : (x.take (64 * n))[64 * k + i.val]? = (y.take (64 * n))[64 * k + i.val]? := by rw [h]
    have := i.isLt
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at e
    simp only [yAt, List.getD_eq_getElem?_getD, e]
theorem Spoke.same (g : Good Ω b) (f : RFit (setup W hW) t' es) (h : Spoke W (setup W hW) Ω b t' es Q P rid p a v)
    (h' : Spoke W (setup W hW) Ω b t' es Q' P' rid' p a v') {r ns} (i : Q.In W Q.who r ns) (i' : Q'.In W Q'.who r ns) : P.hd = P'.hd ∧ rid = rid' := by
  obtain ⟨a1, y, a2, a3⟩ := batch_head h.started h.batch
  obtain ⟨c1, y', c2, c3⟩ := batch_head h'.started h'.batch
  rw [i.2.1] at a1 a3; rw [i'.2.1] at c1 c3
  have en : P.name = P'.name := by rw [a2, c2, bytesOf_inj (a3.trans c3.symm)]
  obtain ⟨_, -, -, rp, _, r1, r2, r3, -⟩ := h.sent
  obtain ⟨_, -, -, rq, _, q1, q2, q3, -⟩ := h'.sent
  have ek := f.1 rp (List.mem_of_getElem? r1) rq (List.mem_of_getElem? q1) (r2 ▸ h.batch) (q2 ▸ h'.batch) (r3.trans (en.trans q3.symm))
  rw [r2, q2] at ek
  have eh : P.hd = P'.hd := a1.trans (ek ▸ c1.symm)
  obtain ⟨p1, c, j1, -, -, -, x, j2, rfl⟩ := h.joined
  obtain ⟨p2, c', k1, -, -, -, x', k2, rfl⟩ := h'.joined
  obtain ⟨-, er, d, d1, d2⟩ := i
  obtain ⟨-, -, d', d3, d4⟩ := i'
  cases j1.symm.trans (find_prefix p1 d1); cases k1.symm.trans (find_prefix p2 d3)
  have len := congrArg List.length ((facts hW h.hon h.started).places_eq h.started.inv)
  rw [List.length_map, er] at len
  rw [g.ro _ _ j2, g.ro _ _ k2, ← eh, ← en, show noncesIn (setup W hW) P.hd c.inp = noncesIn (setup W hW) P.hd c'.inp from
    List.map_congr_left fun k m => yAt_take (d2.trans d4.symm) (len ▸ List.mem_range.1 m)]
  exact ⟨rfl, rfl⟩
theorem ofNat_old (i : Fin 128) : Fin.ofNat 256 i.val = oldId i := Fin.ext (Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide)))
theorem aligns (g : Good Ω b) (f : RFit (setup W hW) t' es) (nd : (es.map (·.1)).Nodup) {l : List (Proc Lang.Store × Bytes × List (Bytes × Bytes))}
    (k : ∀ y ∈ l, y.2.1.take 2 = [p, a] → ∀ z ∈ y.2.2, z.1 ≠ [] →
      ∃ P rid v, Spoke W (setup W hW) Ω b t' es y.1 P rid p a v ∧ Starts (mates (setup W hW) P.hd P.i).length a v z.1) (r ns) :
    Aligns W l r ns p a := by
  by_cases ex : ∃ y ∈ l, y.1.In W y.1.who r ns ∧ y.2.1.take 2 = [p, a] ∧ ∃ z ∈ y.2.2, z.1 ≠ []
  case neg => exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const .., fun y m a1 a2 z a3 a4 => absurd ⟨y, m, a1, a2, z, a3, a4⟩ ex⟩
  obtain ⟨y₀, m₀, i₀, t₀, z₀, x₀, n₀⟩ := ex
  obtain ⟨P₀, rid₀, v₀, h₀, -⟩ := k y₀ m₀ t₀ z₀ x₀ n₀
  have F := facts hW h₀.hon h₀.started
  obtain ⟨n, fam, x, o1, o2⟩ := f.2 nd P₀.hd rid₀ p a
  have eH : holders r.2.2.2 = P₀.hd.W.map (·.val) := by rw [← i₀.2.1, F.run.2.2.2.2]; exact (F.sign h₀.batch).1
  have ef : ((setup W hW).par P₀.hd).f = (W r.2.1).f := by
    show ((setup W hW).com P₀.hd.desc).f = _
    rw [F.com_eq, i₀.2.1]; simp only [Cmt.f, cmtOf]; omega
  refine ⟨n, fam, x, fun t => ef ▸ (o1 t).subset fun j m => ?_, fun y m i t2 z mz nz => ?_⟩
  · obtain ⟨i, m0, rfl⟩ := List.mem_map.1 m
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m0
    rw [eH] at m1
    obtain ⟨q, m3, rfl⟩ := List.mem_map.1 m1
    rw [ofNat_old]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem m3, by rw [F.honest (by rw [idOf_old, i₀.2.1]; exact of_decide_eq_true m2)]; rfl⟩
  obtain ⟨P, rid, v, h, u, rest, st⟩ := k y m t2 z mz nz
  obtain ⟨eh, rfl⟩ := h.same g f h₀ i i₀
  obtain ⟨e, e1, rfl, rp, φ, r1, r2, -, r4, r5, r6, r7, r8⟩ := h.sent
  obtain ⟨c1, c2⟩ := o2 P.i _ ⟨e, e1, h.ne, rp, φ, r1, r2.trans eh, r4, r5, r6, r7, r8, rfl⟩
  have c3 := (List.mem_filter.1 c1).1
  obtain ⟨q, q1, q2⟩ := List.mem_map.1 c3
  have ew : y.1.who.2 = q.val := by rw [(facts hW h.hon h.started).who, ← q2, idOf_old]
  rw [ew, eH, ofNat_old, q2]
  refine ⟨List.mem_map_of_mem q1, u, rest, ?_⟩
  dsimp only
  split
  · next a1 =>
    rw [if_pos a1] at st c2
    have ln := length_filter_ne (h₀.started.inv.ok.S_sorted.imp fun z => Fin.ne_of_lt z) c3
    have l2 : ((setup W hW).par P₀.hd).S.length = P₀.hd.W.length := List.length_map ..
    rw [← c2, List.length_map, st.2, eh, mates]
    exact ⟨st.1, by omega⟩
  · next a1 =>
    rw [if_neg a1] at st c2
    have ln := congrArg List.length c2
    have := List.length_pos_iff.2 h.ne
    rw [List.length_take, tab, List.length_map, List.length_range] at ln
    obtain rfl : n = 1 := by omega
    rw [st, c2]; rfl
end Threshold.Moulin
