import QuantumJoin.PinLedgerSystem
import QuantumJoin.GateRowSystem
import QuantumJoin.ScriptedRun
import QuantumJoin.KeyCallBits
import QuantumLedger.DepositSpend
/-! The ledger with pins on a toy run: a deposit, then a spend of its change. A bit of the program's state and the first history digest
decides whether the spend is the approved one or shows the name of the other output in its dummy slot (a valid word, a charge with Ref). -/
open Finset hiding dens
open Classical Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace LedgerJoin.SpendWitness
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par BindingLedger.RealWidths FlatLedger.PaymentProof LedgerJoin.GateIop
  LedgerJoin.PinRoute BindingLedger.Spend
def ks (b : Bool) : B4 := bif b then ![1, 0, 1, 0] else ![0, 1, 1, 1]
/-- The 16 witnesses that four bits select. -/
def cand (a : Mx) (s : B4) : (D.par a).Wit := { w a (s 0 == 1) with cap := if s = ks (s 0 == 1) then 1 else 0 }
theorem cand_ks (a b) : cand a (ks b) = w a b := by
  have : (ks b 0 == 1) = b := by cases b <;> decide
  simp only [cand, this, if_true]; rfl
/-- The other 14 words are refused, and so are all 16 on the form that shows a foreign name. -/
theorem refused {a c b s} (h : Rel (LB a c b).x (q a c b) (cand a s)) : (∃ b, s = ks b) ∧ (c = false ∨ b = true) := by
  have e : s = ks (s 0 == 1) := by_contra fun n => absurd (h.fee.trans_eq (if_neg n)) (by decide : ¬ 1 ≤ 0)
  refine ⟨⟨_, e⟩, ?_⟩
  cases c; · exact .inl rfl
  cases b; swap; · exact .inr rfl
  have := h.y0 0 two_pos
  rw [e, cand_ks, show (P a).ix (LB a true false).x.f.l = 0 from ixl a false] at this
  generalize (s 0 == 1) = b at this
  cases b
  · cases (nyc a true false 0 two_pos).eq (nyc a false false 0 two_pos) (congrArg (P a).name this)
  · cases (nyc a true false 0 two_pos).eq (nyc a false true 0 two_pos) (congrArg (P a).name this)
/-- The digest before, ports, 128 top nodes, two children, a message, a column. -/
structure Pay where
  up : BitVec 512 := 0
  po : Option Bool
  top : Fin 128 → BitVec 512 := fun _ => 0
  kids : BitVec 512 × BitVec 512 := (0, 0)
  vec : Vec := 0
  col : Q.Col := 0
instance : Fintype Pay := @Fintype.ofFinite _ (Finite.of_injective (fun p => (p.up, p.po, p.top, p.kids, p.vec, p.col))
  fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by cases e; rfl)
instance : Nonempty Pay := ⟨{ po := none }⟩
abbrev Ms := Sb 8 (KeyRoute.wid Pay)
def bin (a : Pay) : Ms := ⟨nb (KeyRoute.wid Pay) (Fintype.equivFin Pay a), by rw [nb, bl_len]; omega⟩
theorem bin_inj : Function.Injective bin := fun a b e => by
  have k : ∀ a, (Fintype.equivFin Pay a).1 < 2 ^ KeyRoute.wid Pay := fun a => by
    rw [KeyRoute.wid_def]; exact (Fintype.equivFin Pay a).2.trans_le (Nat.le_pow_clog one_lt_two _)
  have := (on_inj _ _ _).1 ((bl_inj _ _).1 (congrArg Subtype.val e))
  rw [Nat.mod_eq_of_lt (k a), Nat.mod_eq_of_lt (k b)] at this
  exact (Fintype.equivFin Pay).injective (Fin.ext this)
def de : Ms → Pay := Function.invFun bin
theorem de_en (x : Pay) : de (bin x) = x := Function.leftInverse_invFun bin_inj x
def hh (s : Ms) : BitVec 512 := win 512 0 (D.H s.1)
def bits6 (i : ℕ) : ℕ := if i = 0 then 19 else if i < 5 then 18 else 20
variable [Grind] (Lk : Type) [Fintype Lk] [Nonempty Lk]
def T : Types6 Unit (B4 → Prop) Ms (BitVec 512) Lk 1 where
  R _ := R
  word _ := ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩
  place := plc
  cell _ _ s u := cel ((), u, s.castSucc)
  layout _ _ s u z h := by
    unfold plc at h; split_ifs at h; cases h
    exact Function.partialInv_left cel_inj _
  bits := Grind.bits
  bits_le := Grind.le
  msg _ s := ofV (de s).vec
  col _ s := (de s).col
  d0 := 0
  lk0 := Classical.arbitrary _
  m0 := Classical.arbitrary _
  up s := (de s).up
  top s p := (de s).top ⟨p / 512, by omega⟩
  kid p i s := if p.1 / 2 ^ (9 - i) % 2 = 0 then (de s).kids.1 else (de s).kids.2
def S : System D Unit (B4 → Prop) (Option Bool) (Option Bool) Lk (KeyRoute.wid Pay) 1 where
  ht x := l x.isNone
  fo := id
  f0 := none
  ty _ := ()
  form a x := f a (x.getD false) x.isNone
  ports a s := q a ((de s).po.getD false) (de s).po.isNone
  table a x p s := Rel x p (cand a s)
  read a _ y := cand a (b4 y)
  secrets a _ z := (cand a fun u => z 0 0 (u.castLE (by omega))).omega
  d := 416
  T := T Lk
theorem circuits : (S Lk).Circuits := fun a _ _ _ y _ _ _ r => ⟨(sound r).1, congrArg (fun s => (cand a s).omega) (funext fun u =>
  Eq.symm (((sound r).2 _).trans (by rw [cp, dif_pos ⟨rfl, u.2⟩]; rfl)))⟩
abbrev Cell := (S Lk).Cell Unit
def cn (v : Cell Lk) : Q.Chal := (T Lk).fam.draw () (v.1, v.2.1)
def tb (a : Mx) (y : Option Bool) : B4 → Prop := (S Lk).table a (LB a (y.getD false) y.isNone).x (q a (y.getD false) y.isNone)
def node (b : Bool) : ℕ → ℕ → Ms
  | 0, p => bin { po := none, col := Q.colAt (orc (ks b)) p }
  | d + 1, p => bin { po := none, kids := (hh (node b d (2 * p)), hh (node b d (2 * p + 1))) }
def m0 (y : Option Bool) : Ms := bin { po := y, top := fun j => hh (node y.isNone 9 j) }
def hm (y : Option Bool) (v : Cell Lk) (ρ : ℕ → Cell Lk) : ℕ → Ms
  | 0 => m0 y
  | i + 1 => bin { up := hh (hm y v ρ i), po := y, vec := toV (ans (tb Lk ((S Lk).mx v) y) (ks y.isNone) (fun j => cn Lk (ρ j)) i) }
theorem hm_loc (y v) {ρ ρ' : ℕ → Cell Lk} : ∀ i, (∀ j < i, ρ j = ρ' j) → hm Lk y v ρ i = hm Lk y v ρ' i
  | 0, _ => rfl
  | i + 1, e => by rw [hm, hm, hm_loc y v i fun j hj => e j (by omega), ans_loc _ _ i fun j hj => congrArg (cn Lk) (e j (by omega))]
theorem po_m0 (a y) : (S Lk).ports a (m0 y) = q a (y.getD false) y.isNone :=
  congrArg (fun s : Pay => q a (s.po.getD false) s.po.isNone) (de_en _)
theorem top_m0 (y) (p : Fin 65536) : (T Lk).top (m0 y) p = hh (node y.isNone 9 (p / 512)) := by
  show (de (m0 y)).top _ = _
  rw [m0, de_en]
theorem up_hm (y v ρ i) : (T Lk).up (hm Lk y v ρ (i + 1)) = hh (hm Lk y v ρ i) := by
  show (de (hm Lk y v ρ (i + 1))).up = _
  rw [hm, de_en]
theorem msg_hm (y v ρ i) : (T Lk).msg () (hm Lk y v ρ (i + 1)) = ans (tb Lk ((S Lk).mx v) y) (ks y.isNone) (fun j => cn Lk (ρ j)) i := by
  show ofV (de (hm Lk y v ρ (i + 1))).vec = _
  rw [hm, de_en]; exact of_to _ _ _ _
theorem kid_node (b) (p : Fin 65536) {j} (hj : j < 9) :
    (T Lk).kid p (j + 1) (node b (9 - j) (p / 2 ^ (9 - j))) = hh (node b (9 - (j + 1)) (p / 2 ^ (9 - (j + 1)))) := by
  show (if p.1 / 2 ^ (9 - (j + 1)) % 2 = 0 then (de (node b (9 - j) (p / 2 ^ (9 - j)))).kids.1
    else (de (node b (9 - j) (p / 2 ^ (9 - j)))).kids.2) = _
  rw [show 9 - j = 9 - (j + 1) + 1 by omega, node, de_en, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize p.1 / 2 ^ (9 - (j + 1)) = n
  split_ifs
  exacts [by rw [show 2 * (n / 2) = n by omega], by rw [show 2 * (n / 2) + 1 = n by omega]]
theorem col_node (b p) : (T Lk).col () (node b 0 p) = Q.colAt (orc (ks b)) p := by
  show (de (node b 0 p)).col = _
  rw [node, de_en]
attribute [local irreducible] node m0
theorem none_of {A B : Type} {h : A → B} {l} (n : TapeTheorems.NoColl h l) : TapeTheorems.search h l = none :=
  List.find?_eq_none.mpr fun y hy c =>
    have m := List.mem_product.mp (show (y.1, y.2) ∈ _ from hy)
    (of_decide_eq_true c).1 (n _ m.1 _ m.2 (of_decide_eq_true c).2)
theorem nos {a C} (h : All a C) : TapeTheorems.search (fun s : Ms => cutTo 456 (win 512 0 (D.H s.1)))
    (C.map fun c => put (enc D.pid c)) = none := none_of fun s hs s' hs' e => by
  obtain ⟨y, hc, rfl⟩ := List.mem_map.mp hs
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs'
  have v : ∀ c ∈ C, (put (m := 8) (n := KeyRoute.wid Pay) (enc D.pid c)).1 = enc D.pid c := fun c hc => put_val (enc_len D a c (h.rng c hc))
  have e := congrArg (BitVec.setWidth 456) e
  simp only [cutTo, v y hc, v d hd, BitVec.setWidth_setWidth_of_le _ (by omega : 456 ≤ 512), BitVec.setWidth_eq] at e
  rw [h.nc y hc d hd e]
theorem not_false (a c) : ¬ (V a c).Fls := fun ⟨u, hu, n⟩ => by
  obtain ⟨c, b, rfl⟩ := its a c u hu
  exact n ⟨_, lb a _ c b ▸ val a c b⟩
theorem calm (a c) : ¬ Col (P a).cut (V a c).wide ∧ ¬ Col (P a).bits (V a c).short :=
  ⟨fun ⟨x, hx, y, hy, _, _, ne, e⟩ => ne ((wide a c).nc x hx y hy e), fun ⟨x, hx, y, hy, _, _, ne, e⟩ => ne (short a c x hx y hy e)⟩
variable {Lk} {Y W : Type} [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y] [LinearOrder (Fin 4 × Y × Option Bool)]
  [DecidableEq (Point 4 Y (Option Bool) Lk Unit)] (bit : W → Y → Bool) (y0 : Y)
  (𝒯 : Two W (Fin 4 × Y × Option Bool) Y (Point 4 Y (Option Bool) Lk Unit) (Cell Lk))
variable (Lk) in
def pn : Script W Y (Option Bool) (Option Bool) Ms (Cell Lk) 0 65536 9 :=
  ⟨y0, id, none, fun w y => some (bit w y), fun _ => hm Lk, fun _ y v _ _ => hm_loc Lk y v, fun y p i => node y.isNone (9 - i.1) (p.1 / 2 ^ (9 - i.1))⟩
variable (Lk) in
abbrev Wl := (S Lk).T.wallet (Mx × Unit)
def hd (s : Ms) : BitVec 512 := cutTo 416 (win 512 0 (D.H s.1))
variable (W Y Lk) in
abbrev Ws := Script.Ws W Y GF ((S Lk).T.Rest (Mx × Unit)) 1 5
def ent (x : Ws Lk Y W) (a : Fin 4) : Entry 4 (Option Bool) Lk :=
  ⟨(pn Lk bit y0).bl x a, a, ((pn Lk bit y0).rc (Wl Lk) hd x a).ds, ((pn Lk bit y0).rc (Wl Lk) hd x a).lk⟩
abbrev rp := (pn Lk bit y0).rp (Wl Lk) hd
def bitOf (x : Ws Lk Y W) : Bool := bit x.1 (at' x.2.2 0)
/-- The run with a verdict acc in place of a block proof. Entries determine their first messages. -/
def run0 (acc : Ws Lk Y W → (Point 4 Y (Option Bool) Lk Unit → Cell Lk) → Prop) :
    Attack (Ws Lk Y W) Unit Unit (S Lk) (chain4 0 Y _) () 0 0 (Script.β 5 𝒯.q) (Script.β 5 𝒯.q) where
  past := ⟨fun l _ => .ret (l.map m0), fun _ _ _ _ => le_rfl⟩
  𝒯 := (pn Lk bit y0).run (Wl Lk) hd 𝒯
  f := (pn Lk bit y0).fl (Wl Lk) hd 𝒯
  out x := ⟨[ent bit y0 x 0, ent bit y0 x 1], (pn Lk bit y0).zs x, fun a => ⟨2, [], 1, fun _ => Spend.A a, (V a false).lg, (V a false).named, []⟩⟩
  bd z b := (pn Lk bit y0).bd z b.1.1
  Pf := (rp bit y0).native _ 𝒯.plainFl acc (Classical.arbitrary _)
/-- No block proof: the validator checks the bodies. -/
abbrev attack := run0 bit y0 𝒯 fun x g => (run0 bit y0 𝒯 fun _ _ => True).Bodies ((x, fun _ => none), g)
theorem blk : (attack bit y0 𝒯).block.Ok 0 :=
  have o : (attack bit y0 𝒯).Pf.Ok 0 := (rp bit y0).native_ok (β := Script.β 5 𝒯.q) 𝒯.plainFl _ _ le_rfl (Nat.cast_nonneg _)
    ((Nat.one_le_cast.2 Fintype.card_pos).trans_eq (one_mul _).symm)
  ⟨o.ϵ0, o.steps, o.bud, o.shown, o.ne, o.zero, o.sub, o.dens, o.len, o.tr, fun _ a _ _ => a.2⟩
variable {acc : Ws Lk Y W → (Point 4 Y (Option Bool) Lk Unit → Cell Lk) → Prop}
theorem items (a b) : ((run0 bit y0 𝒯 acc).firsts b).map ((S Lk).item a) = (V a (bitOf bit b.1.1)).items := by
  show [(_, (S Lk).ports a (m0 _)), (_, (S Lk).ports a (m0 _))] = _
  rw [po_m0, po_m0]; rfl
theorem vw (b) : (run0 bit y0 𝒯 acc).run.view () b = V _ (bitOf bit b.1.1) := congrArg (Out.view _) (items bit y0 𝒯 _ b)
theorem parts_some {a} (l n) (y : Option Bool) (h : ∀ b ∈ l, (S Lk).ht b.1 < ((S Lk).form a y).l) :
    (S Lk).parts (N := 4) (some (⟨l, n⟩, y), a) = (l, y, True) := by
  rw [System.parts, Option.filter_some_pos (by
    refine decide_eq_true ⟨h, Spend.l y.isNone, ?_⟩
    cases y
    exacts [(clean a false).valid.each _ List.mem_cons_self, (clean a _).valid.each _ (List.mem_cons_of_mem _ List.mem_cons_self)])]; rfl
/-- Completeness of the compiled proof; on a false statement the same prover passes when one coin is 0. -/
theorem check {z y v} {ρ ρ' : ℕ → Cell Lk} (e : ∀ i ≤ 5, ρ' i = ρ i) (i : (run0 bit y0 𝒯 acc).sys.inst z (m0 y) = tb Lk ((S Lk).mx v) y)
    (g : tb Lk ((S Lk).mx v) y (ks y.isNone) ∨ (cn Lk (ρ 0)).u (ix none) = 0) :
    (run0 bit y0 𝒯 acc).sys.cmp.Check z (fun i => hd (hm Lk y v ρ i)) ρ' ⟨hm Lk y v ρ, (pn Lk bit y0).path y⟩ := by
  refine ⟨fun _ _ => rfl, fun i _ => (up_hm Lk _ _ ρ i).symm, fun p _ j hj => ?_, ?_⟩
  · rcases j with _ | j
    · exact (top_m0 Lk y p).symm
    · simp only [Cmp.chains, Chains.dig, pf, Fin.val_last]
      have j0 : j < 9 + 1 := by omega
      exact (congrArg _ (dif_pos hj)).trans (Eq.symm ((congrArg _ (dif_pos j0)).trans (kid_node Lk y.isNone p (j := j) (by omega))))
  · show (Wl Lk).ver () ((run0 bit y0 𝒯 acc).sys.inst z (m0 y)) _ _ ρ' _
    rw [i]
    simp (disch := omega) only [Wallet.ver, Wallet.hist, e]
    show Q.V _ [(cn Lk (ρ 4), (T Lk).msg () _), (cn Lk (ρ 3), (T Lk).msg () _), (cn Lk (ρ 2), (T Lk).msg () _),
      (cn Lk (ρ 1), (T Lk).msg () _), (cn Lk (ρ 0), (T Lk).msg () _)] (cn Lk (ρ 5)) _
    rw [msg_hm _ _ _ _ 4, msg_hm _ _ _ _ 3, msg_hm _ _ _ _ 2, msg_hm _ _ _ _ 1, msg_hm _ _ _ _ 0]
    refine accept (fun j => cn Lk (ρ j)) g _ fun p hp => ?_
    refine (congrArg ((T Lk).col _) (dif_pos (show p < 65536 from hp))).trans ((col_node Lk _ (p / 2 ^ 0)).trans ?_)
    rw [pow_zero, Nat.div_one]
/-- The verdict. -/
def Acc (x : Ws Lk Y W) (g : Point 4 Y (Option Bool) Lk Unit → Cell Lk) : Prop := (attack bit y0 𝒯).Native x g ∧ (attack bit y0 𝒯).Pf.acc x g
theorem accepted {x : Ws Lk Y W} (H g) (hw : x.2 = (rp bit y0).run H g x.1) (z : Script.Ground (Wl Lk) x)
    (t : bitOf bit x = false ∨ (cn Lk (Script.coins x 1 0)).u (ix none) = 0) : Acc bit y0 𝒯 x g := by
  obtain ⟨a, b⟩ := (pn Lk bit y0).listed (Wl Lk) hd H g hw z
  obtain ⟨m, -, c⟩ := (pn Lk bit y0).tape (Wl Lk) hd H g hw
  have cl := clean ((S Lk).mx (g (.inr ()))) (bitOf bit x)
  refine ⟨⟨a, b, fun e he => ?_, cl.valid, cl.tr, cl.approved, cl.fits⟩, fun e he => ?_, by rw [items]; exact cl.tie⟩
  · rcases List.mem_pair.1 he with rfl | rfl <;> refine ⟨by simp [ent, run0], fun j e' h => ?_⟩ <;>
      rcases j with _ | _ | j <;> cases h
    exacts [(by decide : 0 < 0 ↔ 0 < 0), (by decide : 1 < 0 ↔ 1 < 0), (by decide : 0 < 1 ↔ 0 < 1), (by decide : 1 < 1 ↔ 1 < 1)]
  · rcases List.mem_pair.1 he with rfl | rfl
    · refine ⟨check bit y0 𝒯 (y := none) (c 0 (by decide)).1 ?_ (.inl ((congrArg (Rel _ _) (cand_ks _ true)).mpr (rel _ true))), rfl⟩
      show (S Lk).table _ ((S Lk).lab _ ((S Lk).parts (some (⟨[], by decide⟩, none), _)) _).x _ = _
      rw [parts_some _ _ _ fun _ h => absurd h List.not_mem_nil, po_m0, m]; rfl
    · refine ⟨check bit y0 𝒯 (y := some (bitOf bit x)) (c 1 (by decide)).1 ?_ (t.imp_left fun e => by
        rw [e]; exact (congrArg (Rel _ _) (cand_ks _ false)).mpr (rel _ false)), rfl⟩
      show (S Lk).table _ ((S Lk).lab _ ((S Lk).parts (some (⟨[(none, m0 none)], by decide⟩, some (bitOf bit x)), _)) _).x _ = _
      rw [parts_some _ _ _ (List.forall_mem_singleton.2 one_pos), po_m0, m]; rfl
/-- With bit 0 the run is accepted whenever the grinding bits are zero. -/
theorem honest : (attack (fun _ _ => false) y0 𝒯).𝒯.Pr (fun x g => Script.Ground (Wl Lk) x ∧ ¬ Acc (fun _ _ => false) y0 𝒯 x g) = 0 :=
  Script.pr_zero _ _ _ _ fun H g _ h => h.2 (accepted _ y0 𝒯 H g rfl h.1 (.inl rfl))
/-- With no grinding it is always accepted. -/
theorem sure (h : Grind.bits = 0) : (attack (fun _ _ => false) y0 𝒯).𝒯.Pr (Acc (fun _ _ => false) y0 𝒯) = 1 :=
  Script.pr_one _ _ _ _ fun H g _ => accepted _ y0 𝒯 H g rfl (fun _ _ i _ => (S Lk).T.ok_all _ (congrFun h i) _) (.inl rfl)
/-- With positive chance the run is accepted, Dev holds and a charge has Ref, though no transaction is false. -/
theorem wins (s) {y} (h : ∀ w, bit w y = true) : 0 < (attack bit y0 𝒯).𝒯.Pr fun x g => Acc bit y0 𝒯 x g ∧
    ((attack bit y0 𝒯).named ((S Lk).mx (g (.inr ()))) x).Three ∧
    ((attack bit y0 𝒯).named ((S Lk).mx (g (.inr ()))) x).Flag s (V _ (bitOf bit x)).items := by
  obtain ⟨a, bd⟩ : ∃ a, (D.par a).Bind := by_contra fun n => by
    have := bind_share D
    rw [BindingLedger.share, @filter_true_of_mem _ _ (_) _ fun a _ => not_exists.1 n a, card_univ, div_self (by simp)] at this
    norm_num at this
  let c : (S Lk).T.fam.Draws := Classical.arbitrary _
  let v : Cell Lk := (0, fun t => (((c t).1.1, 0), (c t).2), fun _ => false, Classical.arbitrary _, a, ())
  refine Script.pr_pos _ _ _ _ (fun _ => y) (fun _ => v) fun w => ?_
  obtain ⟨-, z, t⟩ := (pn Lk bit y0).tape (Wl Lk) hd (fun _ => y) (fun _ => v) (w := (w, (rp bit y0).run (fun _ => y) (fun _ => v) w)) rfl
  refine ⟨accepted _ y0 𝒯 _ _ rfl (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S Lk).T.ok_zero _ _ _ _ _ i)
    (.inr (by rw [show Script.coins _ 1 0 = v from ((t 1 (by decide)).1 0 (by decide)).symm]; rfl)), ?_⟩
  have z : bitOf bit (w, (rp bit y0).run (fun _ => y) (fun _ => v) w) = true := (congrArg (bit w) z).trans (h w)
  generalize (w, (rp bit y0).run (fun _ => y) (fun _ => v) w) = x at z
  have sh : Shows (f a (bitOf bit x) false) 0 (op _ true 1) := by rw [z]; exact ⟨two_pos, 0, by norm_num, .inl rfl⟩
  have m : ∀ {α : Type} {a b : α}, b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨.inr (.inr ⟨_, m, _, m, congrArg (P _).tid rfl, .inr (.inr (.inr (.inr ⟨_, m, 0, two_pos, .inr ⟨sh, nofun⟩⟩)))⟩),
    (Out.evB (O := (attack bit y0 𝒯).named a x) (items := (V a (bitOf bit x)).items) rfl bd (clean a _) (fun c => by
      replace c : (V a (bitOf bit x)).Clr [] [] := c
      rw [View.Clr, List.append_nil, List.append_nil] at c; exact c.elim (calm _ _).1 (calm _ _).2) s
      (((attack bit y0 𝒯).out0 a x).names_tidy.choose_spec.1.2 ⟨[(1, 0, _, none)], one_le_two, 1, 0, _, none, _, List.mem_cons_self, m, rfl,
        .inl ⟨_, m, congrArg (P _).tid rfl, sh, nofun⟩⟩)).resolve_left (not_false _ _)⟩
/-- On the labels that occur, no two calls collide. -/
theorem clab {u b} (h : (attack bit y0 𝒯).sys.data.occ u b) (s) : All u.2.2.2 ((S Lk).lab u.2.2.2 ((S Lk).parts u.2.2) s).calls := by
  obtain ⟨⟨k, -⟩, z⟩ := h
  obtain ⟨a, ha, -, c⟩ := (pn Lk bit y0).sel (hd := hd) (S := (attack bit y0 𝒯).sys) (fun _ => rfl) k
  have e := ((congrArg ((attack bit y0 𝒯).sys.data.lab · b) c).trans
    (Tr.eval_bind _ ((chain4 0 Y _).walk a ((pn Lk bit y0).zs b.1.1 a)) _)).symm.trans z
  have n := (chain4 0 Y (Option Bool)).walk_len (lk (fun x => x.1.1) b.1.2) a ((pn Lk bit y0).zs b.1.1 a)
  unfold System.parts
  rcases m : Option.filter _ u.2.2.1 with _ | ⟨⟨hs, _⟩, y⟩
  · exact app (chs _ false true) nofun
  obtain ⟨m, t⟩ := Option.filter_eq_some_iff.1 m
  rcases i : ((chain4 0 Y (Option Bool)).walk a ((pn Lk bit y0).zs b.1.1 a)).eval (lk (fun x => x.1.1) b.1.2) with _ | l' <;> rw [i] at e
  · cases (congrArg Prod.fst e).trans m
  replace e : fit (l'.zip (l'.map m0)) ((pn Lk bit y0).bl b.1.1 a) = _ := (congrArg Prod.fst e).trans m
  unfold fit at e; split_ifs at e; cases e
  have n := n _ i
  rcases a with ⟨_ | _ | _, _⟩
  · obtain rfl := List.length_eq_zero_iff.1 n
    exact app (chs _ false true) nofun
  · obtain ⟨_ | k, rfl⟩ := List.length_eq_one_iff.1 n
    · have i : (S Lk).item u.2.2.2 (none, m0 none) = it _ false true := congrArg (Prod.mk _) (po_m0 Lk _ none)
      show All _ (hcalls (chain [(S Lk).item _ _]) _ ++ cmCalls [(S Lk).item _ _])
      rw [i]; exact app (chs _ true false) (ccm _ (List.forall_mem_singleton.2 ⟨_, _, rfl⟩))
    · exact absurd ((of_decide_eq_true t).1 _ List.mem_cons_self) (lt_irrefl 1)
  · exact absurd ha (by simp)
theorem ccand (a s z p) : All a ((cand a s).calls ((S Lk).lab a z p).x.f) := cw a _ _ _
theorem nob {u b b'} (tb) (h : (attack bit y0 𝒯).sys.data.occ u b') : ¬ (attack bit y0 𝒯).sys.data.CoB u tb b := fun k => k.1 <|
  (congrArg (fun y : Option (_ × _) => (y.getD (u.2.1, u.2.1)).1 = (y.getD (u.2.1, u.2.1)).2)
    (nos (app (ccand _ _ _ _) (clab bit y0 𝒯 h _)))).mpr rfl
theorem nob' {ψ τ γ Φ s u b b'} (tb) (o : (attack bit y0 𝒯).sys.data.occ u b') :
    ¬ ((attack bit y0 𝒯).charge ψ τ γ Φ (circuits Lk) s).inst.M.CoB u tb b := fun c => by
  by_cases h : ∃ χ, ((attack bit y0 𝒯).named _ b.1.1).Charged s ((attack bit y0 𝒯).run.pos () b.1.1 · = u.1)
      (((attack bit y0 𝒯).led (circuits Lk)).led.lbl u) χ
  · obtain ⟨_, _, n, _, _, m, -, -, e, r⟩ := h.choose_spec
    have k : All u.2.2.2 h.choose.calls := by
      obtain ⟨m, rfl⟩ := ((attack bit y0 𝒯).out0 u.2.2.2 b.1.1).names_tidy.choose_spec.2 _ m
      obtain ⟨j, hj, rfl⟩ := cnamed _ false n m
      obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.mp e
      have := r.f
      rw [← e] at this ⊢
      exact app (List.forall_mem_cons.2 ⟨.inl (.inr ⟨j, hj, _, this, rfl⟩), cop _ j hj⟩) nofun
    exact c.1 ((congrArg (fun y => Prod.fst y = Prod.snd y) ((dif_pos h).trans (congrArg (fun y : Option (_ × _) => y.getD (u.2.1, u.2.1))
      (nos (app (app (ccand _ _ ((S Lk).parts u.2.2) u.2.1) k) (clab bit y0 𝒯 o u.2.1)))))).mpr rfl)
  · exact c.1 ((congrArg (fun y => Prod.fst y = Prod.snd y) (dif_neg h)).mpr rfl)
omit [Grind] in
/-- With the base set's grinding bits the round error is 1.2 · 2^-114. -/
theorem thresholds : ∃ J n C, Thresholds bits6 (fun i => if i < 5 then 1 / 2 ^ 97 else 1 / 2 ^ 98) (fun i => if i = 0 then 4.1 else if i < 5 then 1.1 else 19)
    (1.2 / 2 ^ 114) 19 ⟨29, 1 / 10, 65536, 128, J, n, C⟩ := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 29) (ζ := 1 / 10) (N := 65536) (N' := 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, n, C, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fp, by simp [sum_range_succ]; norm_num, le_rfl, le_rfl⟩ <;>
    interval_cases i <;> norm_num [eps6, bits6]
omit [Grind] in
theorem thresholds0 : ∃ J n C, Thresholds 0 (fun i => if i < 5 then 1 / 2 ^ 97 else 1 / 2 ^ 98) (fun i => if i = 0 then 4.1 else if i < 5 then 1.1 else 19)
    (1.2 / 2 ^ 94) 19 ⟨29, 1 / 10, 65536, 128, J, n, C⟩ :=
  let ⟨J, n, C, t⟩ := thresholds
  ⟨J, n, C, { t with err := fun i hi => by interval_cases i <;> norm_num }⟩
/-- The second bound of Theorem A1 applied: all hypotheses hold and all gaps are 0, after any program with one query to each oracle a step. -/
theorem bound (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) {τ γ e J n C} (t : Thresholds Grind.bits τ γ e 19 ⟨29, 1 / 10, 65536, 128, J, n, C⟩) :
    (attack bit y0 𝒯).𝒯.Pr (fun x g => Acc bit y0 𝒯 x g ∧ ((attack bit y0 𝒯).named ((S Lk).mx (g (.inr ()))) x).Three) ≤
      1 / 2 ^ 57 + 2.5 * ((2 * 𝒯.q + 7) ^ 2 * e) + 640 * ((𝒯.q + 13) ^ 3 / Fintype.card Y) := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GF
  have ep := fun e1 a b => ep_lin (ν := 29) (e1 := e1) (e2 := 3 / 5) (δ := 1 / 2 ^ 40) a b (by norm_num) (by norm_num)
    (by norm_num) one_pos 1
  obtain ⟨R, hP, pν, p1, p2, pδ, pm, pC, -⟩ := ep (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨R', hP', pν', p1', p2', pδ', pm', pC', -⟩ := ep (13 / 25) (by norm_num) (by norm_num)
  have B : Compiled.Bud 4 (attack bit y0 𝒯).f := (pn Lk bit y0).bud _ _ _ h1
  have one := (pn Lk bit y0).one_val (S := (attack bit y0 𝒯).sys) fun _ _ => rfl
  have o := Attack.use_ok B hψ t
  have := Attack.second (circuits Lk) B hψ t (blk bit y0 𝒯) (P := R) (P' := R') (y := 4) (y' := 4)
    ⟨hP, pν, by rw [p2]; norm_num, pC.ge, by norm_num [pδ], by norm_num, by norm_num [pm]⟩
    ((pn Lk bit y0).entry_zero 𝒯 (hd := hd) (S := (attack bit y0 𝒯).sys) (fun _ => rfl) (fun _ _ => rfl) ((attack bit y0 𝒯).use ψ _).std _ rfl o.std.diag _)
    (advRun_zero _ (fun _ => o.inst) (by norm_num) (by norm_num) hP pν (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _)
      fun _ _ tb _ h _ _ => nob bit y0 𝒯 tb (pj_support h).choose_spec.2) false
    ⟨hP', pν', by rw [p2']; norm_num, pC'.ge, by norm_num [pδ'], by norm_num, by norm_num [pm']⟩ (by rw [p1, p1']; norm_num)
    (advRun_zero _ (fun _ => Attack.charge_ok (circuits Lk) B hψ t false) (by norm_num) (by norm_num) hP' pν'
      (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _) fun _ _ tb _ h _ _ =>
        have h := (pj_support h).choose_spec.2
        nob' bit y0 𝒯 tb ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)
  rw [Run.colω, Run.col254, Run.pr, Run.pr, Fintype.sum_unique, Fintype.sum_unique,
    pj_false fun b => by rw [vw]; exact (calm _ _).1, pj_false fun b => by rw [vw]; exact (calm _ _).2] at this
  refine this.trans ?_
  have q : (0 : ℝ) ≤ 𝒯.q := Nat.cast_nonneg _
  have y : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have l : (Script.β 5 𝒯.q).Lam ^ 2 ≤ (2 * 𝒯.q + 7) ^ 2 := by
    have : √(((0 + (2 * 5 + 3) : ℕ) : ℝ) + ((0 + 4) * (5 + 1) : ℕ)) ≤ 7 := Real.sqrt_le_iff.2 (by norm_num)
    exact pow_le_pow_left₀ (by unfold Bg.Lam Script.β; positivity) (by simp only [Bg.Lam, Script.β]; linarith) 2
  have e0 := (Attack.use_ok B hψ t).e0
  replace l := mul_le_mul_of_nonneg_right l e0
  have l0 := mul_nonneg (sq_nonneg (2 * 𝒯.q + 7 : ℝ)) e0
  have r : (Script.β 5 𝒯.q).res (1 + 0) (Fintype.card Y) = 16 * ((𝒯.q + 13) ^ 3 / Fintype.card Y) := by
    simp [Bg.res, Script.β]; ring
  have k : kap (Script.β 5 𝒯.q) 0 (Fintype.card Y) 0 ≤ 4 * ((𝒯.q + 13) ^ 3 / Fintype.card Y) := by
    rw [← mul_div_assoc, show kap (Script.β 5 𝒯.q) 0 (Fintype.card Y) 0 = (2 * (𝒯.q + 13) + 32 / 9 * (𝒯.q + 13) ^ 3) / Fintype.card Y by
      simp [kap, Bg.res, Script.β]]
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg q 2, pow_nonneg q 3]) y.le
  have z : (0 : ℝ) ≤ (𝒯.q + 13) ^ 3 / Fintype.card Y := by positivity
  simp only [QueryEngine.Num.Psi, QueryEngine.Num.main, QueryEngine.Num.ph, QueryEngine.Num.a, Attack.num, p1, p2, p2', pC, pC', pδ, pδ', pm, pm', pν, pν', r]
  generalize (𝒯.q + 13 : ℝ) ^ 3 / Fintype.card Y = y at k z ⊢
  generalize (2 * 𝒯.q + 7 : ℝ) ^ 2 * e = u at l l0 ⊢
  generalize (Script.β 5 𝒯.q).Lam ^ 2 * e = v at l ⊢
  norm_num
  linarith
end LedgerJoin.SpendWitness
