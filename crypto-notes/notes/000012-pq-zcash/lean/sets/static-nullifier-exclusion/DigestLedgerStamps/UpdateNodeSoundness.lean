import DigestLedgerStamps.LevelGadgets
import CellSpec.KeyedHashChunks
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows.SharedGadgets
open TowerField RowChecker Leaf Cell
variable [X : Ctx] (P : Cell.Par)
structure PR where
  (t lf : Kv)
  m : D3
  (s r0 r1 r2 : D Kv)
  (x0 x1 : Wv → XW)
instance : Inhabited PR := ⟨⟨default, default, default, default, default, default, default, fun _ => ⟨0, default, fun _ => default⟩, fun _ => ⟨0, default, fun _ => default⟩⟩⟩
instance : Inhabited UW := ⟨⟨fun _ => Z, fun _ => Z, fun _ => ⟨0, default, fun _ => default⟩⟩⟩
def PR.Ok (c d : Nat) (r : PR) (w : Wv) : Prop := (∀ len fl, okf len fl (r.lf.e w ^^^ 0x100000000000000) → r.s.e w = cmp (r.t.e w) len fl (r.m.1.e w) ((r.m.2.1.e w).l ++ (r.m.2.2.e w).l)) ∧ InsW P c d (r.r0.e w) (r.m.2.1.e w) (r.r1.e w) (r.x0 w) ∧ InsW P c d (r.r1.e w) (r.m.2.2.e w) (r.r2.e w) (r.x1 w)
def pairG (c d : Nat) : G PR fun r w => c + d ≤ 85 → 0 < d → r.Ok P c d w := do
  let t ← nw; let lf ← nw; let m ← nd3; let ⟨s, hs⟩ ← block t (lf ^^^ ck 0x100000000000000) m.1 m.2.1 m.2.2; let r0 ← nd; let ⟨a, ha⟩ ← uG P c d r0 m.2.1; let ⟨b, hb⟩ ← uG P c d a.1 m.2.2
  pure ⟨⟨t, lf, m, s.1, r0, a.1, b.1, a.2, b.2⟩, by sp; exact fun x y => ⟨by simpa only [e_xor, e_ck] using hs.1, ha x y, hb x y⟩⟩
/-- block q of kd is the hash call of pair q -/
def givenCP (c d per : Nat) (v : Nat → PR) : CP fun w => ∀ q < per, (v q).Ok P c d w := fun q t len fl k m =>
  if h : q < per ∧ okf len fl (n64 (fl <<< 32 + len) ^^^ 0x100000000000000) then do
    let x := v q; let ⟨a⟩ ← eqk x.t (ck (n64 t)); let ⟨b⟩ ← eqk x.lf (ck (n64 (fl <<< 32 + len))); let ⟨e⟩ ← eqd x.m.1 k; let ⟨f⟩ ← eqd x.m.2.1 (lD m); let ⟨g⟩ ← eqd x.m.2.2 (lD (m.drop 4))
    pure ⟨x.s, by sp; intro p; rw [e_ck] at a b; rw [(p q h.1).1 len fl (by rw [b]; exact h.2), a, e, f, g, e_lD, e_lD, ev_drop, ← cmp8]⟩
  else throw "kd block"
def itemG (c d per : Nat) (v : Nat → PR) : G (D Kv × (Wv → UW)) fun r w => 0 < per → (∀ q < per, (v q).Ok P c d w) → U P c d (2 * per) (r.1.e w) (r.2 w) := do
  let key := fun i => if i % 2 = 1 then (v (i / 2)).m.2.2 else (v (i / 2)).m.2.1
  let ⟨s, hs⟩ ← KHwG (givenCP P c d per v) (cd (kd P "kd")) ((List.range (2 * per)).flatMap fun i => (key i).l)
  let ⟨l2⟩ ← allC _ (fun q => eqd (v q).r2 (v (q + 1)).r0) (per - 1)
  let ⟨o, ho⟩ ← HG P "st" ([ck (n64 (2 * per + 2 ^ 32 * c))] ++ (v 0).r0.l ++ (v (per - 1)).r2.l ++ s.l)
  pure ⟨(o, fun w => ⟨fun i => if i % 2 = 1 then (v (i / 2)).r1.e w else if i = 0 then (v 0).r0.e w else (v (i / 2 - 1)).r2.e w,
      fun i => if i % 2 = 1 then (v (i / 2)).m.2.2.e w else (v (i / 2)).m.2.1.e w, fun i => if i % 2 = 1 then (v (i / 2)).x1 w else (v (i / 2)).x0 w⟩), by
    sp; intro hp ok; have hs := hs ok; simp only [key, ev_flat, ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, apply_ite (fun x : D Kv => x.e w)] at hs ho
    refine ⟨?_, fun i hi => ?_⟩ <;> dsimp only
    · rw [ho, hs, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), show 2 * per / 2 - 1 = per - 1 by omega]; rfl
    · have o := ok (i / 2) (by omega); by_cases e : i % 2 = 1
      · rw [if_pos e, if_pos e, if_pos e, if_neg (by omega), if_neg (by omega), show (i + 1) / 2 - 1 = i / 2 by omega]; exact o.2.2
      · rw [if_neg e, if_neg e, if_neg e, if_pos (show (i + 1) % 2 = 1 by omega), show (i + 1) / 2 = i / 2 by omega]; split
        · next z => subst z; exact o.2.1
        · rw [l2 _ (by omega), show i / 2 - 1 + 1 = i / 2 by omega]; exact o.2.1⟩
/-- np pairs, ni items; jump (first block of a pair) and ix (pair of item and position) are untrusted -/
def itemsG (c d per np ni : Nat) (jump : Nat → Nat → Nat) (ix : Nat → Nat → Nat) (outs : Nat → Nat) : G (Nat → Wv → UW) fun r w =>
    ∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (r it w) :=
  if hp : c + d ≤ 85 ∧ 0 < d ∧ 0 < per ∧ 0 < np then do
    let ⟨g, hg⟩ ← each _ (fun s => do modify fun t => { t with nh := jump s t.nh }; pairG P c d) np
    modify fun t => { t with nh := jump np t.nh }
    let ⟨o, ho⟩ ← each (α := Wv → UW) (fun it u w => U P c d (2 * per) ((vd (outs it)).e w) (u w)) (fun it => do
      let ⟨r, h⟩ ← itemG P c d per fun q => g (ix it q % np); let ⟨e⟩ ← eqd r.1 (vd (outs it))
      pure ⟨r.2, fun w hw => by
        have e : r.1.e w = _ := e w hw
        show U P c d (2 * per) _ _; rw [← e]; exact h w hw hp.2.2.1 fun q _ => hg w hw _ (Nat.mod_lt _ hp.2.2.2) hp.1 hp.2.1⟩) ni
    pure ⟨o, ho⟩
  else throw "shape"
omit X in
/-- an H_sn tree of height at most n over the given leaves -/
def Tr (ni : Nat) (lf : Nat → Dg) : Nat → Dg → Prop
  | 0, x => ∃ it < ni, x = lf it
  | n+1, x => ∃ a b, Tr ni lf n a ∧ Tr ni lf n b ∧ (x = a ∨ x = Hsn P a b)
omit X in
/-- the public words of an update node: H_agg([id, 1], reg, root, (0, m0)), id, level 1; m0 is the dumped constant -/
def Head (ni lg id nz : Nat) (m0 : List K) (lf : Nat → Dg) (y : Nat → K) (reg root : Dg) : Prop := Tr P ni lf lg root ∧
  (⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hagg P ([n64 id, 1] ++ reg.l ++ root.l ++ (List.replicate nz 0 ++ m0)) ∧ y 5 = n64 id ∧ y 6 = 1 ∧ y 7 = 0
def headG (ni lg id nz : Nat) (m0 : List K) (outs : Nat → Nat) : G (D Kv × D Kv) fun r w => 0 < ni → Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (X.o + j)) (r.1.e w) (r.2.e w) := do
  let ⟨s, hs⟩ ← fold (fun n (s : Nat → D Kv) w => n ≤ lg → ∀ i < 2 ^ (lg - n), Tr P ni (fun it => (vd (outs it)).e w) n ((s i).e w)) (fun i => vd (outs (min i (ni - 1)))) (fun n s => do
    let ⟨t, ht⟩ ← each (fun i (x : D Kv) w => x.e w = (s (2 * i)).e w ∨ x.e w = Hsn P ((s (2 * i)).e w) ((s (2 * i + 1)).e w)) (fun i => do
      let b ← bit; let ⟨j, hj⟩ ← HG P "st" ((s (2 * i)).l ++ (s (2 * i + 1)).l); let ⟨x, hx⟩ ← seld b (s (2 * i)) j
      pure ⟨x, by sp; rw [hx, hj]; split; exacts [.inr rfl, .inl rfl]⟩) (2 ^ (lg - (n + 1)))
    pure ⟨t, fun w hw ih hn i hi => by
      have e : 2 ^ (lg - n) = 2 * 2 ^ (lg - (n + 1)) := by rw [show lg - n = lg - (n + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      exact ⟨_, _, ih (by omega) _ (by omega), ih (by omega) _ (by omega), ht w hw i hi⟩⟩) lg
  let k ← nd; let ⟨d, hd⟩ ← KHwG newCP (cd (kd P "agg")) ([ck (n64 id), ck 1] ++ k.l ++ (s 0).l ++ (List.replicate nz 0 ++ m0).map ck)
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) d; let ⟨u5⟩ ← eqk (vr (X.o + 5)) (ck (n64 id)); let ⟨u6⟩ ← eqk (vr (X.o + 6)) (ck 1); let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  pure ⟨(k, s 0), by
    sp; intro hn; have hd := hd trivial
    have e : ∀ l : List K, ev w (l.map ck) = l := fun l => by induction l <;> simp_all
    simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e, e_vr] at hd u5 u6 u7; rw [hd] at u1; simp only [vd, D.e, e_vr] at u1
    exact ⟨hs (fun _ i _ => ⟨_, by omega, rfl⟩) (by omega) 0 (by simp), u1, u5, u6, u7⟩⟩
def nodeU (c d per np ni : Nat) (jump ix : Nat → Nat → Nat) (outs : Nat → Nat) (lg id nz : Nat) (m0 : List K) : G ((Nat → Wv → UW) × D Kv × D Kv) fun r w =>
    (∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (r.1 it w)) ∧ (0 < ni → Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (X.o + j)) (r.2.1.e w) (r.2.2.e w)) := do
  let ⟨a, ha⟩ ← itemsG P c d per np ni jump ix outs; let ⟨b, hb⟩ ← headG P ni lg id nz m0 outs; pure ⟨(a, b), fun w hw => ⟨ha w hw, hb w hw⟩⟩
omit X
def checkN (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (c d per np ni : Nat) (jump ix : Nat → Nat → Nat) (outs : Nat → Nat) (lg id nz : Nat) (m0 : List K) :
    Except String (((Nat → Wv → UW) × D Kv × D Kv) × Leaf.St) :=
  ((@nodeU ⟨o, zb, cap, R, cols, find, fun _ => True, false⟩ P c d per np ni jump ix outs lg id nz m0).run ⟨0, zb + 1, zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
/-- The whole update node: its public words name an H_sn tree whose leaves are H_U values of facts U with extracted witnesses. -/
theorem unode_sound {o zb cap g cols find c d per np ni jump ix outs lg id nz m0 ex s} (h : checkN P o zb cap (tableK g) cols find c d per np ni jump ix outs lg id nz m0 = .ok (ex, s)) (hn : 0 < ni)
    (w : Wv) (hw : ValidW o zb cap g w) : (∀ it < ni, U P c d (2 * per) ((vd (outs it)).e w) (ex.1 it w)) ∧ Head P ni lg id nz m0 (fun it => (vd (outs it)).e w) (fun j => w (o + j)) (ex.2.1.e w) (ex.2.2.e w) := by
  unfold checkN at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r => cases h; have := r.1.2 w ⟨hw.1, hw.bk, tableK_holds hw.2.2, fun _ _ _ => trivial⟩; exact ⟨this.1, this.2 hn⟩
def checkU (o zb cap : Nat) (R : Array RowChecker.Row) (cols : Array Nat) (find : RowChecker.Row → Nat) (c d per np ni : Nat) (jump ix : Nat → Nat → Nat) (outs : Nat → Nat) : Except String ((Nat → Wv → UW) × Leaf.St) :=
  ((@itemsG ⟨o, zb, cap, R, cols, find, fun _ => True, false⟩ P c d per np ni jump ix outs).run ⟨0, zb + 1, zb, .replicate R.size false⟩).map fun r => (r.1.1, r.2)
/-- If the checker accepts the dumped glue, then in every valid witness the four words at outs it are H_U of a fact U whose witness is computed from w. -/
theorem upd_sound {o zb cap g cols find c d per np ni jump ix outs ex s} (h : checkU P o zb cap (tableK g) cols find c d per np ni jump ix outs = .ok (ex, s)) (w : Wv) (hw : ValidW o zb cap g w) :
    ∀ it < ni, U P c d (2 * per) ⟨w (outs it), w (outs it + 1), w (outs it + 2), w (outs it + 3)⟩ (ex it w) := by
  unfold checkU at h; generalize StateT.run _ _ = r at h; cases r with
  | error => cases h
  | ok r => cases h; intro it hi; simpa only [vd, D.e, e_vr] using r.1.2 w ⟨hw.1, hw.bk, tableK_holds hw.2.2, fun _ _ _ => trivial⟩ it hi
end ClearedLeafRows.SharedGadgets
#print axioms ClearedLeafRows.SharedGadgets.upd_sound
#print axioms ClearedLeafRows.SharedGadgets.unode_sound
