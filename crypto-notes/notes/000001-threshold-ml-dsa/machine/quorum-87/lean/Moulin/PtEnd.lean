import Moulin.AFit
import Moulin.PtRedDef
import Moulin.PtSpec
import Moulin.PtColl
import Model.PH.FitS
/-! From the fit in the model to the parts in the game. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {u L : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow} {t t' : RWorld K} {b b' : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {es : List (Nat × Nat × Vec)} {Q : Proc Lang.Store} {P : SP} {rid : Y} {p j : Nat}
  {zs : List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec)}

theorem gives_all {X A α : Type} {O : X → A} {p : α → Prop} {T : Prog X A α} (h : SK.All p T) {a : α} (g : Gives O T a) : p a := by
  induction T with
  | ret x => exact g ▸ h
  | ask q k ih => exact ih _ (h _) g
  | coin d k ih => exact g.elim
theorem replay_all : ∀ l, SK.All (fun es => es.map (·.1) = l.map (·.1)) (replay (K := K) l)
  | [] => rfl
  | x :: l => fun _ => (replay_all l).bind fun _ h => congrArg (x.1 :: ·) h
theorem zip_mem {α β : Type} {f : α → Nat} {g : β → Nat} : ∀ {l : List α} {m : List β}, m.map g = l.map f → (m.map g).Nodup →
    ∀ {x y}, x ∈ l → y ∈ m → g y = f x → (x, y) ∈ l.zip m
  | [], _, _, _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, _, _, _, h, _ => nomatch h
  | a :: l, c :: m, e, n, x, y, hx, hy, q => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self
    · exact absurd (List.mem_map.2 ⟨y, hy, q.trans e1.symm⟩) n1
    · exact absurd (show g y ∈ m.map g from e2 ▸ List.mem_map.2 ⟨x, hx, q.symm⟩) n1
    · exact List.mem_cons_of_mem _ (zip_mem e2 n2 hx hy q)
/-- Process, try, replies and stream of a last call. -/
noncomputable def triedP (O : Lang.Oracle) (code : Entry → Lang.Proc) (w : World Lang.Store) (x : Try) :=
  (heardOf O code w x.call).map fun y => (y.1, x, y.2.2, flatY [O (.shake256, partPt x.2.2.2.1 x.2.2.2.2 0, 0), O (.shake256, partPt x.2.2.2.1 x.2.2.2.2 1, 0)])
theorem triesP_gives (O : Lang.Oracle) (code : Entry → Lang.Proc) :
    ∀ o, Gives O (tries (codeMachine code) w .phase (fun j x => [partPt j x 0, partPt j x 1]) o) (o.filterMap (triedP O code w))
  | [] => rfl
  | x :: o => by
    rw [tries, List.filterMap_cons, triedP, heardOf, Try.call]
    cases w.procs[x.1]? with
    | none => exact triesP_gives O code o
    | some Q =>
      refine (Lang.events_gives ..).bind (Gives.bind (x := [O (.shake256, partPt x.2.2.2.1 x.2.2.2.2 0, 0), O (.shake256, partPt x.2.2.2.1 x.2.2.2.2 1, 0)]) ?_ ((triesP_gives O code o).map _))
      first | exact rfl | (show _ = _; rfl)
theorem triesP_budget {σ : Type} (m : Machine XQ σ) (w : World σ) {C : Nat} (h : ∀ e s x, Prog.Budget (fun _ => 1) (m.exec e s x) C) :
    ∀ o, Prog.Budget (fun _ => 1) (tries m w .phase (fun j x => [partPt j x 0, partPt j x 1]) o) ((C + 2) * o.length)
  | [] => trivial
  | x :: o => by
    rw [tries, List.length_cons, Nat.mul_succ, Nat.add_comm, Nat.add_assoc]
    cases w.procs[x.1]? with
    | none => exact (triesP_budget m w h o).mono (by omega)
    | some P => exact (h ..).bind fun _ => Prog.Budget.bind (n := 2) ⟨Nat.le_succ 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩ fun _ => Orc.budget_map (triesP_budget m w h o) _
/-- The tried point, and that of the true key. -/
noncomputable def pairOf (s : Shadow) (t : RWorld K) (x : Try) : Option (Bytes × Bytes) :=
  if (x.2.2.2.1 = 1 ∨ x.2.2.2.1 = 2) ∧ x.2.2.2.2.length = 10 then ((s.ix.getD x.1 none).bind fun i => t.procs[i.1]?).map fun rp =>
    (partPt x.2.2.2.1 x.2.2.2.2 0, partPt x.2.2.2.1 (keyO rp.out (x.2.1.nat.headD 0) (x.2.2.2.1 - 1) 0) 0) else none
noncomputable def pairsOf (r : (Played × RWorld K) × BK) : List (Bytes × Bytes) := (r.1.1.2.1.take 128).filterMap (pairOf r.1.1.2.2 r.1.2)
theorem pairs_ok (a) : (pairsOf a).length ≤ 128 ∧ ∀ x ∈ pairsOf a, ∃ j u v, (j = 1 ∨ j = 2) ∧ u.length = 10 ∧ v.length = 10 ∧
    x = (partPt j u 0, partPt j v 0) :=
  ⟨Nat.le_trans (List.length_filterMap_le ..) (List.length_take_le ..), fun x m => by
    obtain ⟨y, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨rp, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, _, _, c.1, c.2, by simp only [keyO, tab, List.length_map, List.length_range], rfl⟩⟩
theorem run_sizes (hon : Honest W Q.who) (h : Started (setup W hW) W Ω b Q P) (kb : P.hd.kind = .batch) :
    holders Q.run.2.2.2 = P.hd.W.map (·.val) ∧ ((setup W hW).par P.hd).f = (W Q.run.2.1).f := by
  have F := facts hW hon h
  refine ⟨by rw [F.run.2.2.2.2]; exact (F.sign kb).1, ?_⟩
  show ((setup W hW).com P.hd.desc).f = _
  rw [F.com_eq]; simp only [Cmt.f, cmtOf]; omega
/-- v is the first value of part j of place i. -/
def Heads (U : Setup) (t : RWorld K) (zs : List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec)) (hd : E2E.Head) (rid : Y) (p j : Nat)
    (i : Place) (v : List FP) : Prop := ∃ e ∈ zs, e.2.2.2.p ≠ [] ∧ ∃ P φ cs, t.procs[e.1.1]? = some P ∧
    P.hd = hd ∧ P.rid = some rid ∧ P.i = i ∧ P.cs = some cs ∧ P.phases[e.1.2.1]? = some φ ∧ phNo φ.I = p ∧ φ.r = 3 ∧ j < (nonces φ.I).length ∧
    v = (partOf ((U.par hd).partySlot i) P.out φ.I ((U.par hd).opens cs φ.I e.1.2.2.1.x.com.ents) j).take 1
attribute [local irreducible] partOf keyO partPt in
theorem part_tried (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {x y} (hy : triedP (oracleOf Ω E pad) code w x = some y)
    (k : ∀ c Q P, replyOf (setup W hW) s x.call = some c → w.procs[x.1]? = some Q → gs.getD x.1 none = some P →
      ((c.1, c.2.1, (lastRes (setup W hW) E Ω Q P x.2.1).1.ent) ∈ es ∧ (c, c.1, c.2.1, (lastRes (setup W hW) E Ω Q P x.2.1).1.ent) ∈ zs) ∧
        ∃ rp, t'.procs[c.1]? = some rp ∧ Box (setup W hW) b' rp (lastRes (setup W hW) E Ω Q P x.2.1).2.1)
    (nc : ∀ v, pairOf s t' x = some v → ¬ SameHead v (Ω (.h v.1)).y (Ω (.h v.2)).y) (hj : j = 1 ∨ j = 2) (e1 : y.2.1.2.2.2.1 = j)
    (e2 : y.2.1.2.2.2.2.length = 10) (h2 : y.2.1.2.1.nat.take 2 = [p, 2]) {z} (hz : z ∈ y.2.2.1) {a}
    (ha : a = lenP (1 + 10 * (3 * (holders y.1.run.2.2.2).length - 3 * (W y.1.run.2.1).f - 2))) (ln : (j + 1) * (a + 192) + 5376 * wholes y.2.1.2.1.nat ≤ z.1.length + 64) :
    ∃ P rid e v u, Spoke W (setup W hW) Ω b t' es y.1 P rid p 2 e ∧ Heads (setup W hW) t' zs P.hd rid p j P.i [v] ∧
      let r := List.zipWith (· ^^^ ·) (z.1.drop (j * (a + 64) - 64)) y.2.2.2
      (r.take 64 = .replicate 64 0 → (r.drop 64).take 9 = encP [v, u]) := by
  obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 hy'
  obtain ⟨hI, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) .phase (by decide) x.2.1.nat x.2.2.1.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  unfold Lang.marks at hI hA
  dsimp only [Try.call] at hz h2 e1 e2 ha hQ ln ⊢
  split at hz
  · cases hz
  rw [← replies_noLeak] at hz
  obtain ⟨hon, l⟩ := h.procs x.1 Q hQ
  split at l
  · rw [(hI l.2.1).reply] at hz; cases List.mem_singleton.1 hz
    rcases hj with rfl | rfl <;> simp only [List.length_nil] at ln <;> omega
  next P hP =>
  obtain ⟨i, j1, l⟩ := l
  rw [(hA _ l.rep).reply, phase_file l.inv, call_msg] at hz
  cases List.mem_singleton.1 hz
  obtain ⟨-, a2, a3, a4, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P l.started.inv
  obtain ⟨s1, s2, s3, s4, c, ψ, cs, v, u, s6, s7, s8, s9, s10, s11, s12, s13⟩ := part_says l.inv (few_after _ l.started.inv l.started.fresh.1 _) h2 hj rfl (fun kb => by
    obtain ⟨z1, z2⟩ := run_sizes hon l.started (a2 ▸ kb)
    rw [ha, a2, z1, z2, List.length_map]; exact congrArg (fun n => lenP (1 + 10 * (3 * n - _ - 2))) (List.length_map ..).symm) ln i.1
  have ef : i.2 = _ := l.face.resolve_right fun z => s1 z.1
  have ro : replyOf (setup W hW) s x.call = some c := by rw [replyOf, Try.call, j1, Option.bind_some, ef]; exact s6
  obtain ⟨m, rp, r1, r2⟩ := k c Q P ro hQ hP
  obtain ⟨rid, r3⟩ := Option.isSome_iff_exists.1 s3
  obtain ⟨-, c2, c3, c4, -, c6, -⟩ := call_keeps (o := opsOf Ω E) l.inv .phase x.2.1.nat []
  obtain ⟨-, b2, b3, b4, -, -, b7, -, -, -, -, -, -, b14, b15, -, -, -, -, b20, -⟩ := r2.same
  rw [a2, a4] at s12
  refine ⟨P, rid, _, v, u, ⟨hon, l.started, a2 ▸ s2, ⟨l.said.1, l.rid rid r3⟩, s4, _, m.1, rfl, rp, ψ, r1, b2.trans (c2.trans a2),
    b3.trans (c3.trans a3), b7.trans ((c6 s3).trans r3), b4.trans (c4.trans a4), b20 ▸ s7, s8, s9⟩, ⟨_, m.2, s4, rp, ψ, cs, r1, b2.trans (c2.trans a2),
    b7.trans ((c6 s3).trans r3), b4.trans (c4.trans a4), b14.trans s10, b20 ▸ s7, s8, s9, s11, by rw [b15]; exact s12.symm⟩, fun z => ?_⟩
  have hp0 : x.2.1.nat.headD 0 = p := by rw [← List.take_append_drop 2 x.2.1.nat, h2]; rfl
  have no := nc _ (by rw [pairOf, if_pos ⟨e1 ▸ hj, e2⟩, j1, Option.bind_some, ← (cmds_one s6 (0, 0)).1, r1, Option.map_some])
  have hl : ∀ c, (partPt x.2.2.2.1 x.2.2.2.2 c).length ≠ 64 := fun c => by
    unfold partPt
    rw [List.length_append, List.length_cons, six, length_flat (n := 5) fun _ _ => by simp only [tab, List.length_map, List.length_range], e2, List.length_singleton]
    decide
  rw [(tied Ω hE hp).H _ (hl 0), (tied Ω hE hp).H _ (hl 1), e1] at z ⊢
  rw [hp0, b15, e1] at no
  have q := Classical.byContradiction fun n => no ⟨n, (s13 _ _).1 z⟩
  exact (s13 _ _).2 (congrArg _ q) (congrArg _ (part_next q))
theorem parts_fit (g : Good Ω b) (f : RPart (setup W hW) t' zs) (nd : (zs.map (·.1.1)).Nodup) {l : List (Proc Lang.Store × Try × List (Bytes × Bytes) × Bytes)}
    (k : ∀ y ∈ l, y.2.1.2.2.2.1 = j → y.2.1.2.2.2.2.length = 10 → y.2.1.2.1.nat.take 2 = [p, 2] → ∀ z ∈ y.2.2.1, ∀ a,
      a = lenP (1 + 10 * (3 * (holders y.1.run.2.2.2).length - 3 * (W y.1.run.2.1).f - 2)) → (j + 1) * (a + 192) + 5376 * wholes y.2.1.2.1.nat ≤ z.1.length + 64 →
      ∃ P rid e v u, Spoke W (setup W hW) Ω b t' (es ++ es) y.1 P rid p 2 e ∧ Heads (setup W hW) t' zs P.hd rid p j P.i [v] ∧
        let r := List.zipWith (· ^^^ ·) (z.1.drop (j * (a + 64) - 64)) y.2.2.2
        (r.take 64 = .replicate 64 0 → (r.drop 64).take 9 = encP [v, u])) (r ns) : Parts W l r ns p j := by
  unfold Parts
  dsimp only
  generalize ha : lenP _ = a
  by_cases ex : ∃ y ∈ l, y.1.In W y.1.who r ns ∧ y.2.1.2.2.2.1 = j ∧ y.2.1.2.2.2.2.length = 10 ∧ y.2.1.2.1.nat.take 2 = [p, 2] ∧
    ∃ z ∈ y.2.2.1, (j + 1) * (a + 192) + 5376 * wholes y.2.1.2.1.nat ≤ z.1.length + 64
  case neg => exact ⟨fun _ => 0, 0, Fit.const .., fun y m a1 a2 a3 a4 z a5 a6 => absurd ⟨y, m, a1, a2, a3, a4, z, a5, a6⟩ ex⟩
  obtain ⟨y₀, m₀, i₀, t₁, t₂, t₃, z₀, x₀, n₀⟩ := ex
  obtain ⟨P₀, rid₀, e₀, -, -, h₀, -⟩ := k y₀ m₀ t₁ t₂ t₃ z₀ x₀ a (by rw [i₀.2.1, ha]) n₀
  have F := facts hW h₀.hon h₀.started
  have rf : RFit (setup W hW) t' (es ++ es) := ⟨f.1, fun n => by
    obtain ⟨e, m, -⟩ := h₀.sent
    have m := List.mem_map_of_mem (f := (·.1)) ((List.mem_append.1 m).elim id id)
    rw [List.map_append] at n
    exact absurd rfl ((List.nodup_append.1 n).2.2 _ m _ m)⟩
  obtain ⟨n, fam, x, o1, o2⟩ := f.2 nd P₀.hd rid₀ p j
  obtain ⟨eH, ef⟩ := run_sizes h₀.hon h₀.started h₀.batch
  rw [i₀.2.1] at eH ef
  refine ⟨fam 0, x 0, ef ▸ (o1 0).subset fun j m => ?_, fun y m i u1 u2 u3 z mz nz zz => ?_⟩
  · obtain ⟨i, m0, rfl⟩ := List.mem_map.1 m
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m0
    rw [eH] at m1
    obtain ⟨q, m3, rfl⟩ := List.mem_map.1 m1
    rw [ofNat_old]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem m3, by rw [F.honest (by rw [idOf_old, i₀.2.1]; exact of_decide_eq_true m2)]; rfl⟩
  obtain ⟨P, rid, e, v, u, h, hd, st⟩ := k y m u1 u2 u3 z mz a (by rw [i.2.1, ha]) nz
  obtain ⟨eh, rfl⟩ := h.same g rf h₀ i i₀
  obtain ⟨c1, c2⟩ := o2 P.i _ (eh ▸ hd)
  obtain ⟨q, q1, q2⟩ := List.mem_map.1 (List.mem_filter.1 c1).1
  have ew : y.1.who.2 = q.val := by rw [(facts hW h.hon h.started).who, ← q2, idOf_old]
  rw [ew, eH, ofNat_old, q2]
  have ln := congrArg List.length c2
  rw [tab, List.length_map, List.length_range] at ln
  obtain rfl : 1 = n := ln
  exact ⟨List.mem_map_of_mem q1, u, by rw [st zz, (List.cons.inj c2).1]⟩
end Threshold.Moulin
