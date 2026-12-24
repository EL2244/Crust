import Adaptive.AlRedDef
import Adaptive.JLast
import Moulin.PtEnd
import Model.SKC.Rids
/-! Last replies in the game with adaptive corruption, read at the family of claimed parties. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AS Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat} {Z : Size}

theorem upC_eq {α : Type} (T : RC α) : upC T = upA T := by
  induction T with
  | ret a => rfl
  | coin d k ih => simp only [upC, upA, ih]
  | ask q k ih => simp only [upC, upA]; exact congrArg _ (funext fun a => by cases a <;> first | exact ih _ | rfl)
theorem advLate_bind {α β γ : Type} (W : Num → Com) (A : AdvA (Cmd XQ) α) (f : α → Shade → β) (g : β → RCA γ) :
    (fun E => (advLate code room W A (fun _ _ o x => .ret (f o x)) E).bind g) = advLate code room W A fun _ _ o x => g (f o x) := by
  funext E
  simp only [advLate, Prog.bind, Orc.bind_bind]
/-- Processes with numbers outside the family count for nothing. -/
def inFam (t : RWorld K) : RWorld K :=
  { t with procs := t.procs.map fun P => if 2 ^ 64 ≤ P.hd.desc then { P with hd := { P.hd with kind := .keygen }, phases := [] } else P }
theorem inFam_get {t : RWorld K} {n k : Nat} {P φ} (a : (inFam t).procs[n]? = some P) (c : P.phases[k]? = some φ) :
    t.procs[n]? = some P ∧ P.hd.desc < 2 ^ 64 := by
  obtain ⟨Q, a', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ a)
  split at c
  · cases c
  · next e => rw [if_neg e]; exact ⟨a', by omega⟩
theorem inFam_key {t : RWorld K} (h : OneKey t) : OneKey (inFam t) := by
  have k : ∀ P ∈ (inFam t).procs, P.hd.kind = .batch → P ∈ t.procs := fun P m c => by
    obtain ⟨Q, a, rfl⟩ := List.mem_map.1 m
    split at c
    · cases c
    · next e => rw [if_neg e]; exact a
  exact fun P a Q c d e => h P (k P a d) Q (k Q c e) d e
theorem onLine_up {R R' : Par} {F F' : Place → List FP → Prop} (h : OnLine R F) (e : R'.f = R.f)
    (k : ∀ j l, F' j l → F j l ∧ (j ∈ R.hon R.S → j ∈ R'.hon R'.S)) : OnLine R' F' := by
  obtain ⟨n, fam, y, a, c⟩ := h
  obtain ⟨q, hq⟩ := axiomOfChoice a
  refine ⟨n, fun t j => q t (ptP j), y, fun t => ⟨q t, e ▸ (hq t).1, fun _ _ => rfl, (hq t).2.2⟩, fun j l m => ?_⟩
  obtain ⟨c1, c2⟩ := c j l (k j l m).1
  exact ⟨(k j l m).2 c1, c2.trans (congrArg (tab n) (funext fun t => (hq t).2.1 j c1))⟩
theorem others_stay (U cap np) (s : RWorld K) (h t y sum lk) :
    SK.All (fun r => ∀ n, n ≠ h → r.2.procs[n]? = s.procs[n]?) (rctrl U cap E np false s (.phase h t y sum lk)) :=
  SKC.pk_phase (s := s.wake (.phase h t y sum lk)) (p := fun r => ∀ n, n ≠ h → r.procs[n]? = s.procs[n]?) np false (fun _ _ => rfl)
    (fun _ _ c => List.getElem?_set_ne (Ne.symm c)) t y sum lk
theorem replay_playA {U : Setup} {c g} : ∀ (l : Replies) (z : ZA K) (b : BK) {es t' b'}, z.U = U.recor c g → (l.map (·.1)).Nodup →
    (∀ y ∈ l, ∃ p, z.s.procs[y.1]?.map (·.p) = some p ∧ ¬ Cor z.U p) → Gives Ω (playR codec Z.lim U E (replay l) z.s b) ((es, t'), b') →
    Gives Ω (playA Z E (upA (replay l)) z b) ((es, moved z t' []), b')
  | [], _, _, _, _, _, _, _, _, a => by cases a; rfl
  | y :: l, z, b, es, t', b', e, nd, st, a => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨r, t₁, b₁, g1, g2⟩ := play_ask a
    obtain ⟨p, p1, p2⟩ := st y List.mem_cons_self
    refine Passes.ask (pass_of (q := .phase y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) trivial (fun _ k => Option.some.inj (k.symm.trans p1)) p2 ?_) g1 ?_
    · rw [e, rctrl_recor _ _ _ _ _ _ (fun _ _ _ _ _ k => by cases k) fun _ _ _ k => by cases k]; rfl
    obtain ⟨es₁, t₂, b₂, g3, g4⟩ := play_bind g2
    cases g4
    exact upA_then (replay_playA l (moved z t₁ []) b₁ e n2 (fun d m => by
      show ∃ p, t₁.procs[d.1]?.map (·.p) = some p ∧ _
      rw [Ty.all_gives (others_stay ..) g1 d.1 fun k => n1 (List.mem_map.2 ⟨d, m, k⟩)]
      exact st d (List.mem_cons_of_mem _ m)) g3) rfl

variable (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
include h
theorem RelA.stand {α τ : Type} (t : τ) (f : α → Nat) (l : List α) : x.stand f l = State.stand (x.W, w, t) f l :=
  List.filter_congr fun a _ => by
    rw [h.rel.shadow.2.2.2, List.getElem?_map]
    cases w.procs[f a]? <;> rfl
theorem RelA.hon_up {hd : E2E.Head} (d : hd.desc < 2 ^ 64) {j} (m : j ∈ (z.U.par hd).hon (z.U.par hd).S) :
    j ∈ ((setup x.W0 h0).par hd).hon ((setup x.W0 h0).par hd).S := by
  obtain ⟨m1, m2⟩ := List.mem_filter.1 m
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m1
  refine List.mem_filter.2 ⟨m1, ?_⟩
  have a := h.partySlots.cor ⟨_, d⟩ i
  have a0 := h.partySlots.cor0 ⟨_, d⟩ i
  have k := h.partySlots.com0 ⟨_, d⟩
  rw [PA.par_C_old] at m2 ⊢
  rw [← show (z.U.less z.gone).com hd.desc = _ from k]
  change (!(decide (i.val < (z.U.com hd.desc).N) && (decide ((hd.desc, i) ∉ z.gone) && (z.U.com hd.desc).cor i))) = true
  unfold Cmt.bad at m2
  revert m2
  cases decide (i.val < (z.U.com hd.desc).N) <;> cases (z.U.com hd.desc).cor i <;> simp
theorem RelA.fit_up {t es} (f : RFit z.U t es) : RFit (setup x.W0 h0) (inFam t) es := by
  obtain ⟨c, g, e⟩ := h.partySlots.typ
  refine ⟨inFam_key f.1, fun nd hd rid p a => onLine_up (f.2 nd hd rid p a) (by rw [e]; rfl) ?_⟩
  rintro j l ⟨y, y1, y2, P, φ, a1, rfl, a2, a3, a4, a5⟩
  exact ⟨⟨y, y1, y2, P, φ, (inFam_get a1 a4).1, rfl, a2, a3, a4, a5⟩, h.hon_up (inFam_get a1 a4).2⟩
theorem RelA.part_up {t zs} (f : RPart z.U t zs) : RPart (setup x.W0 h0) (inFam t) zs := by
  obtain ⟨c, g, e⟩ := h.partySlots.typ
  refine ⟨inFam_key f.1, fun nd hd rid p a => onLine_up (f.2 nd hd rid p a) (by rw [e]; rfl) ?_⟩
  rintro j l ⟨y, y1, y2, P, φ, cs, a1, rfl, a2, a3, a6, a4, a5⟩
  exact ⟨⟨y, y1, y2, P, φ, cs, (inFam_get a1 a4).1, rfl, a2, a3, a6, a4, by rw [e]; exact a5⟩, h.hon_up (inFam_get a1 a4).2⟩
/-- The last replies, and what stands after them. -/
theorem RelA.replayed (o : List (Nat × Octets × Octets)) (nd : (o.map (·.1)).Nodup) (st : ∀ y ∈ o, w.procs[y.1]?.any (Honest x.W ·.who)) :
    ∃ es t' b', Gives Ω (playA Z E (upA (replay (x.replies o))) z b) ((es, moved z t' []), b') ∧ (¬ Coll b'.1.ro → ¬ w.NoGood x.W → BorneA z.U t') ∧
      (es.map (·.1)).Nodup ∧ es.map (·.1) = (x.replies o).map (·.1) ∧
      ∀ y ∈ o, ∀ c Q P, replyOf (setup x.W0 h0) x.s y = some c → w.procs[y.1]? = some Q → gs.getD y.1 none = some P →
        (c.1, c.2.1, (lastRes (setup x.W0 h0) E Ω Q P y.2.1).1.ent) ∈ es ∧
          ∃ rp, (inFam (muted z.U t')).procs[c.1]? = some rp ∧ Box (setup x.W0 h0) b' rp (lastRes (setup x.W0 h0) E Ω Q P y.2.1).2.1 := by
  obtain ⟨es, t', b', g, e, lg, ne, -, k⟩ := replay_gives (L := Z.lim) h.rel o nd (.refl b) h.rel.good fun _ _ _ _ => rfl
  have sh := gives_all (SR.Ft.all_fst _ (SR.Ft.all_fst _ (replay_all _) _) _) g
  dsimp only at sh
  obtain ⟨c, hc, eu⟩ := h.partySlots.typ
  have hon : ∀ y ∈ o, ∀ Q, w.procs[y.1]? = some Q → Honest x.W Q.who := fun y m Q a => by
    have := st y m; rw [a] at this; exact of_decide_eq_true this
  rw [Shade.replies, setupOf_eq h0]
  refine ⟨es, t', b', replay_playA _ z b eu (sh ▸ ne) (fun d m => ?_) g, fun n nb => borneA (borne_of_log (h.borne
    (fun ⟨_, _, _, _, q1, q2, q⟩ => n ⟨_, _, _, _, e.ro _ _ q1, e.ro _ _ q2, q⟩) nb) lg), ne, sh, fun y m d Q P z1 z2 z3 => ?_⟩
  · obtain ⟨y, m1, m2⟩ := List.mem_filterMap.1 m
    obtain ⟨j, j1, j2⟩ := replyOf_ix m2
    obtain ⟨Q, a, -⟩ := Option.any_eq_true _ _ |>.1 (st y m1)
    exact j2 ▸ h.owner (P := blankP Q) (by rw [h.rel.shadow.2.2.2, List.getElem?_map, a]; rfl) j1 fun p q => by
      rw [a] at q; cases q; exact hon y m1 Q a
  obtain ⟨k1, rp, k2, k3⟩ := k y m d Q P z1 z2 z3
  refine ⟨k1, rp, ?_, k3⟩
  obtain ⟨h1, l⟩ := h.rel.procs y.1 Q z2
  rw [z3] at l
  obtain ⟨j, -, l⟩ := l
  obtain ⟨a1, a2, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P l.started.inv
  obtain ⟨c1, c2, -⟩ := call_keeps (o := opsOf Ω E) l.inv .phase y.2.1.nat []
  have e1 : ¬ Cor z.U rp.p := by rw [k3.same.1.trans (c1.trans a1), l.started.who.1]; exact h.partySlots.free h.kept.fit (hon y m Q z2)
  have e2 : ¬ 2 ^ 64 ≤ rp.hd.desc := by
    rw [k3.same.2.1.trans (c2.trans a2), ← (facts h0 h1 l.started).run.2.1]; exact Nat.not_le.2 (Fin.isLt _)
  simp only [inFam, muted, List.getElem?_map, k2, Option.map_some, if_neg e1, if_neg e2]
theorem RelA.good_sub (r : Run) : ∀ j ∈ good x.W r, j ∈ good x.W0 r := fun j m => by
  obtain ⟨i, m0, rfl⟩ := List.mem_map.1 m
  obtain ⟨m1, m2⟩ := List.mem_filter.1 m0
  exact List.mem_map_of_mem (List.mem_filter.2 ⟨m1, decide_eq_true (h.kept.sub _ (of_decide_eq_true m2))⟩)
theorem RelA.aligns_down {l : List (Proc Lang.Store × Bytes × List (Bytes × Bytes))} {r ns p a} (k : Aligns x.W0 l r ns p a) : Aligns x.W l r ns p a := by
  obtain ⟨n, fam, y, k1, k2⟩ := k
  have g := h.good_sub r
  rw [h.kept.like] at g ⊢
  exact ⟨n, fam, y, fun t => (k1 t).subset g, k2⟩
theorem RelA.parts_down {l : List (Proc Lang.Store × Try × List (Bytes × Bytes) × Bytes)} {r ns p j} (k : Parts x.W0 l r ns p j) :
    Parts x.W l r ns p j := by
  obtain ⟨fam, y, k1, k2⟩ := k
  have g := h.good_sub r
  rw [h.kept.like] at g ⊢
  exact ⟨fam, y, k1.subset g, k2⟩
end Threshold.Moulin
