import CellCircuit.CellFrame
import TowerProofs.FingerprintLemma
/-! The cell circuit in the ideal-cipher model: gates in the log give the item. -/
namespace TowerProofs.BlakeCipher
open TowerField Rows
open Leaf hiding Out
def mkIn (t lf : K) (k p q : Dg) : In := ⟨cvI k, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩, cvI p, cvI q⟩
/-- the calls of a log of single calls -/
def LgOf (L : Log In Out) : Calls := fun t lf k p q lo hi => ∃ y, L (mkIn t lf k p q, y) ∧ outp (cvI k) y = ⟨cvI lo, cvI hi⟩
def c33 (t : K) (k lam : Dg) (j : K) : In := mkIn t (n64 (33 + 2 ^ 32 * 27)) k lam ⟨j, 0, 0, 0⟩
/-- the mask of nf as an oracle program -/
def nfP (nk rcm bl lam : Dg) : OP In Out SealedCell.Mask := .ask (c33 0 nk lam 0) fun a => .ask (c33 0 rcm lam 1) fun b => .ask (c33 0 bl lam 2) fun c =>
  let k := Cell.xorD (Cell.xorD (cvD (low a)) (cvD (low b))) (cvD (low c))
  .ask (c33 0 k lam 3) fun d => .ask (c33 1 k lam 3) fun e => .ret (cvD (low d), cvD (outp (cvI k) d).hi, cvD (low e))
variable {L : Log In Out} {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → LgOf L t lf k p q lo hi)
theorem of_drop (m : List K) : cvI (ofL (m.drop 4)) = .of (m.getD · 0) 4 := by simp [cvI, ofL, Rows.D.of, List.getD]
include hL
theorem c1_ask {len fl k m lo hi} (h : C1 Lg 0 len fl k m lo hi) : ∃ y, L (call (cvI k) 0 len fl (.of (m.getD · 0) 0) (.of (m.getD · 0) 4), y) ∧ low y = cvI lo :=
  (hL _ _ _ _ _ _ _ h).imp fun _ x => ⟨of_drop m ▸ x.1, congrArg Out.lo x.2⟩
theorem kr_runs {nb} : ∀ n f c m d, KR Lg nb n f c m d → (cv (chunk true 0 nb true n f (cvI c) m)).Runs L (cvI d)
  | 0, _, _, _, _, ⟨_, h⟩ => have ⟨_, a, b⟩ := c1_ask hL h; .ask a (b ▸ .ret)
  | n + 1, _, _, _, _, ⟨_, _, h, r⟩ => have ⟨_, a, b⟩ := c1_ask hL h; .ask a (by have := kr_runs n _ _ _ _ r; rw [← b] at this; exact this)
omit hL in
theorem tree_small {k key t rt} {m : List K} (l : m.length ≤ 128) : ∀ h, tree k key h t rt m = tree k key 0 t rt m
  | 0 => rfl
  | h + 1 => (if_pos (l.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))).trans (tree_small l h)
theorem nf_runs {a b c d s} (h : Leaf.NF Lg a b c d s) : (nfP a b c d).Runs L s := by
  obtain ⟨k0, k1, k2, ⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, h3, _, h4⟩ := h
  obtain ⟨y0, a0, b0⟩ := hL _ _ _ _ _ _ _ h0; obtain ⟨y1, a1, b1⟩ := hL _ _ _ _ _ _ _ h1; obtain ⟨y2, a2, b2⟩ := hL _ _ _ _ _ _ _ h2
  obtain ⟨y3, a3, b3⟩ := hL _ _ _ _ _ _ _ h3; obtain ⟨y4, a4, b4⟩ := hL _ _ _ _ _ _ _ h4
  have lo : ∀ {k y u v}, outp k y = ⟨cvI u, v⟩ → cvD (low y) = u := fun e => congrArg (fun o => cvD o.lo) e
  refine .ask a0 (.ask a1 (.ask a2 ?_))
  simp only [lo b0, lo b1, lo b2]
  refine .ask a3 (.ask a4 ?_)
  rw [lo b3, lo b4, b3]; exact .ret
omit hL
theorem runs_run {A C α : Type} {L : A × C → Prop} {g : A → C} (hh : ∀ e, L e → g e.1 = e.2) {p : OP A C α} {a} (r : p.Runs L a) : p.run g = a ∧ ∀ e ∈ p.calls g, L e := by
  induction r with
  | ret => exact ⟨rfl, nofun⟩
  | ask m _ ih => have := hh _ m; simp only at this; simp only [OP.run, OP.calls, this]; exact ⟨ih.1, List.forall_mem_cons.mpr ⟨m, ih.2⟩⟩
variable {π : Par} (H : HP π) {G : Type} (P : Cell.Par) (Vf : (G → Prop) → Dg → Dg → (ℕ → K) → Prop) (par : (In → Cell π) → SealedCell.Par)
/-- the ledger's modes with the cell's nf mask, Com map, alg and depth -/
noncomputable abbrev cellModes : Modes (sig π) G := H.modes (fun a b c d => lift π (nfP a b c d)) (hankD P) Vf P.alg P.depth par
variable {H P Vf par} {key : String → Dg} {Γ : Gd} {h : In → Cell π} {B : Log In (Cell π)} {Iss : G → Prop}
theorem cell_law (hk : ∀ d ∈ Leaf.names, H.dn d = none ∧ H.kf d = true ∧ H.key d = cvI (key d)) (hh : ∀ e, B e → h e.1 = e.2)
    (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → LgOf (prim π B) t lf k p q lo hi) (hV : ∀ k m s, Γ.Sat (BK Lg) k m s → Vf Iss k m s) :
    Leaf.Law P key Γ Lg ((cellModes H P Vf par).env h Iss) ((cellModes H P Vf par).Q h B) where
  kh d m y n l r := by
    obtain ⟨a, b, c⟩ := hk d n
    have r : (H.prog (d, m)).Runs (prim π B) (cvI y) := by simp only [HP.prog, a, b, c]; rw [b3, tree_small l 32]; exact kr_runs hL _ _ _ _ _ r
    have := runs_run hh ((runs_lift π (p := (H.prog (d, m)).bind fun d => .ret (cvD d)) (a := y)).mpr (OP.runs_bind.mpr ⟨_, r, .ret⟩))
    exact ⟨⟨by show H.dom _; simp only [HP.dom, a]; omega, this.2⟩, this.1.symm⟩
  nf _ _ _ _ _ r := (runs_run hh ((runs_lift π).mpr (nf_runs hL r))).1.symm
  T := rfl
  vf := hV
  alg := rfl
  depth := rfl
/-- Cfg.Item with the header words free: the circuit does not fix reg -/
def ItemF (c : Cfg) (E : SealedCell.Env) (Q : SealedCell.Qy → Prop) (y : Dg) : Prop := ∃ (hd : List K) (e : Dg), hd.length = c.hd.length ∧ Cfg.Is E Q c.ag (SealedCell.aggM hd e) y ∧ SealedCell.ObjE E Q c.r e
theorem ItemF.fact {c E Q} (J : SealedCell.Inj E Q) {e y : Dg} (t : ItemF c E Q y) (i : Cfg.Is E Q c.ag (SealedCell.aggM c.hd e) y) : SealedCell.ObjE E Q c.r e := by
  obtain ⟨hd, e', l, a, b⟩ := t; cases (SealedCell.l_inj (List.append_inj (by simpa only [SealedCell.aggM, List.append_assoc] using J.inj a.1 i.1 rfl (a.2.symm.trans i.2)) (by simp [l])).2).1; exact b
theorem item_of {o zb cap g cols find lg jm a} {c : Cfg} (ck : check ⟨o, zb, cap, tableK g, cols, find, P, key, Γ⟩ c.r lg jm = .ok a) (hr : c.r ≤ 16) (ag : c.ag = "agg") (hd : c.hd.length = 6)
    {E Q w} (l : Leaf.Law P key Γ Lg E Q) (s : Sat Lg o zb cap g w) : ItemF c E Q (d4 w (o + 1)) := by
  obtain ⟨⟨reg, e, i, ob⟩, -⟩ := e_sound ck hr l s
  exact ⟨[n64 P.id, 0] ++ reg.l, e, by rw [hd]; rfl, by rw [ag]; exact i, ob⟩
/-! The leaf relation with call gates: words w, and for each block its final state and certificate. -/
variable {Cert : Type}
def blkIn (z : ℕ → K) : In := mkIn (z 166) (z 167 &&& 0xff000000ff) (d4 z 176) (d4 z 168) (d4 z 172)
def cellGates (zb cap : ℕ) (w : (ℕ → K) × (ℕ → Out × Cert)) : List ((In × Out) × Cert) :=
  ((List.range' zb (cap - zb)).filter fun b => (RowChecker.blk w.1 b 167).getLsbD 56).map fun b => ((blkIn (RowChecker.blk w.1 b), (w.2 b).1), (w.2 b).2)
/-- no oracle and no BLAKE3 round: feed-forward, selector and adder rows, glue rows, public words -/
def cellValid (o zb cap : ℕ) (g : TowerField.Glue) (x : Dg) (w : (ℕ → K) × (ℕ → Out × Cert)) : Prop := w.1 o = 1#64 ∧ d4 w.1 (o + 1) = x ∧ g.Sat w.1 ∧ ∀ b, zb ≤ b → b < cap →
  let z := RowChecker.blk w.1 b; let y := outp (cvI (d4 z 176)) (w.2 b).1
  ((z 167).getLsbD 56 → d4 z 184 = cvD y.lo ∧ ((z 167).getLsbD 63 → d4 z 180 = cvD y.hi)) ∧ Block.SelRel z ∧ Block.AluRel z
/-- the signature row on issued calls -/
def rowVf (Γ : Gd) (Iss : (In × Out) × Cert → Prop) : Dg → Dg → (ℕ → K) → Prop := Γ.Sat (BK (LgOf fun g => ∃ c, Iss (g, c)))
theorem lg_mono {L L' : Log In Out} (s : ∀ g, L g → L' g) (t lf k p q lo hi) (h : LgOf L t lf k p q lo hi) : LgOf L' t lf k p q lo hi := h.imp fun _ x => ⟨s _ x.1, x.2⟩
theorem valid_sat {o zb cap g x w} {Iss : (In × Out) × Cert → Prop} (v : cellValid o zb cap g x w) (gs : ∀ u ∈ cellGates zb cap w, Iss u) :
    Sat (LgOf fun g => ∃ c, Iss (g, c)) o zb cap g w.1 := by
  refine ⟨v.1, fun b p q => ?_, v.2.2.1⟩
  have k := v.2.2.2 b p q
  have m := fun on => gs _ (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨p, by omega⟩, on⟩, rfl⟩)
  generalize RowChecker.blk w.1 b = z at k m
  refine ⟨fun on => ⟨_, ⟨(w.2 b).1, ⟨(w.2 b).2, m on⟩, ?_⟩, (k.1 on).2⟩, k.2⟩
  rw [(k.1 on).1]; generalize outp _ _ = y; rfl
/-- Hyp.leafRows for the built cell -/
theorem leaf_rows {o zb cap g cols find lg jm a} {c : Cfg} (ck : check ⟨o, zb, cap, tableK g, cols, find, P, key, Γ⟩ c.r lg jm = .ok a) (hr : c.r ≤ 16) (ag : c.ag = "agg") (hd : c.hd.length = 6)
    (hk : ∀ d ∈ Leaf.names, H.dn d = none ∧ H.kf d = true ∧ H.key d = cvI (key d)) {Iss : (In × Out) × Cert → Prop} (hh : ∀ e, B e → h e.1 = e.2)
    (is : ∀ g, Iss g → ∃ e, B e ∧ Shows π e g.1) {x w} (v : cellValid o zb cap g x w) (gs : ∀ u ∈ cellGates zb cap w, Iss u) :
    ItemF c ((cellModes H P (rowVf Γ) par).env h Iss) ((cellModes H P (rowVf (Cert := Cert) Γ) par).Q h B) x := by
  rw [← v.2.1]
  exact item_of ck hr ag hd (cell_law hk hh (lg_mono fun g ⟨c, x⟩ => is (g, c) x) fun _ _ _ => id) (valid_sat v gs)
#print axioms leaf_rows
end TowerProofs.BlakeCipher
