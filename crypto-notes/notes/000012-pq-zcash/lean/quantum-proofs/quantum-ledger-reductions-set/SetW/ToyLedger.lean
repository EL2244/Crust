import SetW.SafetyBound
import SetW.HonestProver
import QuantumJoin.ScriptedRun
import QuantumJoin.KeyCallBits
import QuantumEngine.VanishingGapsFlat
import FlatLedger.RealWidthSpend
/-! Set W's wallet proof on a toy ledger: a deposit, then a spend of its change in epoch 1. A bit of the program's state and
the first history digest decides whether the spend is the approved one or pays a fee above its cap, and above the pool. H is the toy hash of RealWidthSpend, and cm has 60 bytes. -/
open Finset hiding dens
open Classical Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
noncomputable section
namespace SetW.Spend
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout FlatLedger.PaymentProof LedgerJoin
  LedgerJoin.KeyRoute FlatLedger.SpendWidths
attribute [local instance 2000] bytes60
irreducible_def L : ℕ := code Z (sw 2 (w true)) + code Z (sw 2 (w false))
abbrev S0 := keyCall Z L
def fm' (c b : Bool) : P.Form := { f b with fee := bif c && !b then 13 else 1 }
def prt (b : Bool) : P.Ports × Bv 512 × S0.Ce := (q b, S0.tg (kb b) (q b).ν, S0.cx (S0.enc (sw 2 (w b))) (S0.pad (kb b) (q b).ν))
def V' (c : Bool) : View P := { V with items := [(⟨0, fm' false true⟩, q true), (⟨33280, fm' c false⟩, q false)] }
theorem V0 : V' false = V := rfl
theorem pr' (c b) : pre (V' c).ch (l b) = pre V.ch (l b) := by
  rw [← V0]; cases b <;> simp [V', View.ch, pre, l]
theorem tg_inj {y y' ν} (e : S0.tg y ν = S0.tg y' ν) : y = y' := funext fun i => by
  have k : ∀ y, ex (H1 (KeyRoute.stIn y ν)) (58 + i) = y i := fun y => by
    have := i.2
    rw [H1_def, ex_res (by omega), cat, if_neg (by omega), cat, if_neg (by omega), cat, if_neg (by omega), KeyRoute.stIn, lane_str,
      if_pos (by omega), FlatLedger.Gate.OneCallLayout.blk.eq_1, cat, if_pos (by omega), show 58 + i.1 - 1 - 56 - 1 = i by omega]
    exact dif_pos i.2
  rw [← k y, ← k y']; exact congrArg (ex · _) e
theorem one_key {K : KV S0} {o y y'} (h : K.key 0 o y) (h' : K.key 0 o y') : y = y' := by
  cases o; exacts [Eq.trans h (Eq.symm h'), tg_inj (Eq.trans (Eq.symm h) h')]
def LB (c b : Bool) (t : Prop) (p : Bool := b) : Label S0 := Ledger.lab V.ch (fm' c b) (prt p) t
theorem lab_eq {ch c b} (p t) (h : pre ch (l b) = pre V.ch (l b)) : Ledger.lab ch (fm' c b) (prt p) t = LB c b t p := by
  simp only [LB, Ledger.lab, stmt, show (fm' c b).l = l b from rfl, h]
theorem wits (b) : FlatLedger.Par.Rel (LB false b True).x (q b) (w b) ∧ (w b).Rng (f b) := by
  obtain ⟨x, y⟩ := List.forall₂_cons.1 toyS.2.2.1
  cases b; exacts [(List.forall₂_cons.1 y).1, x]
theorem key_clause_holds (c b t) : KeyClause (LB c b t) (w b) (kb b) := by
  rw [KeyClause, show (LB c b t).x.f.sd.n = 2 from fn b]
  refine ⟨rfl, ⟨fun y hy => ?_, lt_of_le_of_lt ?_ Nat.lt_two_pow_self⟩, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := (wits b).2 i (fn b ▸ List.mem_range.1 hi)
    exact ⟨this.1, this.2.1⟩
  · rw [L_def]; cases b <;> omega
abbrev All (C : List Cl) : Prop := ∀ c ∈ C, Can c
theorem app {C D} (a : All C) (b : All D) : All (C ++ D) := fun c h => (List.mem_append.1 h).elim (a c) (b c)
theorem cw' (c b t) (p : Bool := b) : All ((w b).calls (LB c b t p).x.f ++ (LB c b t p).calls) := app (cw b) (cv b)
theorem opened {c b t y x} (h : opener (LB c b t) y = some x) : All (x.calls (LB c b t).x.f) := by
  obtain ⟨-, -, k, s⟩ := opener_some h
  obtain rfl := tg_inj (k.1.symm.trans (key_clause_holds c b t).1)
  exact fun z hz => cw' c b t b z (s _ (key_clause_holds c b t) hz)
theorem nw {C} (h : All C) : ¬ Col (fm Z) P.cut C ∧ ¬ Col (fm Z) id C :=
  ⟨fun ⟨a, ha, b, hb, _, _, ne, e⟩ => ne ((h a ha).eq (h b hb) fun i hi => congrFun e ⟨i + 1, show i + 1 < 480 by omega⟩),
    fun ⟨a, ha, b, hb, _, _, ne, e⟩ => ne ((h a ha).eq (h b hb) fun i _ => congrArg (ex · _) e)⟩
theorem pays (b) : Pays (pub (LB false b True)) (w b, kb b) := ⟨(wits b).1, (wits b).2, key_clause_holds false b True⟩
theorem spends : ((w false).ins 1).real = true ∧ ((w false).op 1).cm = (fm' false true).cm0 := ⟨rfl, rfl⟩
theorem no_key (y) : ¬ ValidKey (LB true false True) y := fun ⟨x, k, r⟩ => by
  obtain rfl := tg_inj (k.1.symm.trans (key_clause_holds true false True).1)
  exact absurd (r.fee.trans_eq (congrArg (·.1.2.2.2.2.2.1) (yields k (key_clause_holds true false True)))) (by decide : ¬ 13 ≤ 1)
theorem clean' (c) : (V' c).Clean ∧ (V' c).Rng (fm Z) := by
  have ok : ∀ x ∈ (V' c).ch, x.Ok := fun x h => by
    rcases List.mem_pair.mp h with rfl | rfl
    exacts [mok true, { mok false with fee0 := by cases c <;> decide, fee1 := by cases c <;> decide }]
  refine ⟨⟨⟨by simp [V', View.ch], by simp [V', V, View.ch], ok, valid.names, fun t => ?_⟩, ⟨clean.tr.once, fun x h v => ?_⟩,
    fun x h => ?_, clean.approved⟩, fun x h => form_fmt Z (ok x h), toyS.2.1.log, toyS.2.1.named⟩
  · refine le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by simp [V', View.ch, fm', fn])
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [List.cons_ne_nil _ _, absurd (show (0 : ℤ) < 0 from v) (by decide)]
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [tie true, ⟨(tie false).1, (tie false).2, (tie false).3⟩]
theorem wide' (c) : All (V' c).wide := by
  have k : All V.wide := fun z h => call z (List.mem_append_left _ h)
  refine app (app (app (fun z h => ?_) fun z h => k z ?_) fun z h => k z ?_) fun z h => k z (List.mem_append_right _ h)
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    have : ∃ b, x.f.l = l b := by rcases List.mem_pair.mp hx with rfl | rfl; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨b, e⟩ := this
    rw [e, vcalls, pr'] at h; exact cv b z h
  exacts [List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)), List.mem_append_left _ (List.mem_append_right _ h)]
theorem dev : Dev (V' true).A (V' true).lg (V' true).ch (V' true).named :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, congrArg P.tid rfl,
    .inr (.inl (by decide : 1 < 13))⟩
/-- That fee is more than the pool holds. -/
theorem sup : Sup (V' true).ch [] := ⟨List.nodup_nil, nofun, by decide⟩

/-! The wallet proof -/
/-- lax: the circuits do not test the statement. -/
class Mode where
  lax : Prop
variable [Mode] [Grind]
abbrev ok' (b : Bool) (u : Label S0) : Prop := Mode.lax ∨ Pays u (w b, kb b)
abbrev R (b : Bool) := rows (ok' b) fun _ => bt b
abbrev Vec := (Fin 16384 → G32) × (Fin 16384 → GK) × (Fin 1664 → GK) × (Fin 1664 → GK) × (Fin 16384 → GB)
abbrev Cl := (Option (Fin 16 ⊕ Option (Fin 20)) → GB) × (Fin 2 → GB)
/-- The digest before, ports, 62 top nodes, two children, a message, a column. -/
structure Pay where
  up : Bv 512 := 0
  po : Bool
  top : Fin 62 → Bv 512 := 0
  kids : Bv 512 × Bv 512 := 0
  vec : Vec := 0
  col : Cl := 0
instance : Fintype Pay := @Fintype.ofFinite _ (Finite.of_injective (fun p => (p.up, p.po, p.top, p.kids, p.vec, p.col))
  fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by cases e; rfl)
instance : Nonempty Pay := ⟨{ po := true }⟩
abbrev Ms := Str (wid Pay)
def hh (s : Ms) : Bv 512 := Z.H s.1
def de : Ms → Pay := Function.invFun bin
theorem de_en (x : Pay) : de (bin x) = x := Function.leftInverse_invFun bin_inj x
def toV {b} (m : (R b).par7.Msg) : Vec := (toFn _ m.g, toFn _ m.p, m.v, m.v0, toFn _ m.z)
def ofV (b) (v : Vec) : (R b).par7.Msg := ⟨ofFn _ v.1, ofFn _ v.2.1, v.2.2.1, v.2.2.2.1, ofFn _ v.2.2.2.2⟩
variable (Lk : Type) [Fintype Lk] [Nonempty Lk]
def T : Types Bool (Label S0) Ms (Bv 512) Lk (P.Wit × Bv 256) where
  R := R
  mon b := ((R b).mon_exist.1 (by simp)).choose
  basis := ⟨fun i => Polynomial.X ^ i, fun i => degree_X_pow i⟩
  key _ := ⟨.inl, Sum.inl_injective⟩
  msg b s := ofV b (de s).vec
  col _ s := (de s).col
  read b y := (w b, fun n => y (cel (⟨n / 16, by omega⟩, ⟨n % 16, by omega⟩)) 16)
  d0 := 0
  lk0 := Classical.arbitrary _
  m0 := Classical.arbitrary _
  up s := (de s).up
  top s p := (de s).top ⟨p / 1024, by omega⟩
  kid p i s := if p.1 / 2 ^ (10 - i) % 2 = 0 then (de s).kids.1 else (de s).kids.2
  grind := Grind.bits
  grind_le := Grind.le
def S : System Z S0 Bool (Option Bool) (Option Bool) Lk (wid Pay) where
  tg _ _ := rfl
  ht x := l x.isNone
  fo := id
  form x := fm' (x.getD false) x.isNone
  f0 := fm' false true
  ports s := prt (de s).po
  ty f := f.l == 0
  T := T Lk
theorem circuits [h : Fact (¬ Mode.lax)] : (S Lk).Circuits := fun u y _ r => by
  obtain ⟨a, b⟩ := rows_sound _ _ r
  exact (congrArg (fun k => Pays u (_, k)) (funext fun n => b _)).mpr (a.resolve_left h.out)
abbrev sev (b : Bool) := (T Lk).fam.S b
def orc (b : Bool) : (R b).par7.Orc := ((sev Lk b).hon_ok (H := (R b).hid7) (rows_met _ _ (.inr (pays b)))).2.some.1
theorem hon (b) : (sev Lk b).Hon (R b).hid7 (wt _ _) (orc Lk b) := ((sev Lk b).hon_ok (H := (R b).hid7) (rows_met _ _ (.inr (pays b)))).2.some.2
abbrev Cell := (S Lk).Cell Unit
def cn (b : Bool) (v : Cell Lk) : (sev Lk b).Chal := (T Lk).fam.draw b (v.1, v.2.1)
def an (b : Bool) (ρ : ℕ → Cell Lk) := ans (sev Lk b) (pub (LB false b True)) (orc Lk b) fun j => cn Lk b (ρ j)
def node (b : Bool) : ℕ → ℕ → Ms
  | 0, p => bin { po := b, col := (R b).par7.colAt (orc Lk b) p }
  | d + 1, p => bin { po := b, kids := (hh (node b d (2 * p)), hh (node b d (2 * p + 1))) }
def hm (b : Bool) (ρ : ℕ → Cell Lk) : ℕ → Ms
  | 0 => bin { po := b, top := fun j => hh (node Lk b 10 j) }
  | i + 1 => bin { up := hh (hm b ρ i), po := b, vec := toV (b := b) (an Lk b ρ i) }
theorem top_hm (b ρ) (p : Fin 63488) : (T Lk).top (hm Lk b ρ 0) p = hh (node Lk b 10 (p / 1024)) := by
  show (de (hm Lk b ρ 0)).top _ = _
  rw [hm, de_en]
theorem up_hm (b ρ i) : (T Lk).up (hm Lk b ρ (i + 1)) = hh (hm Lk b ρ i) := by
  show (de (hm Lk b ρ (i + 1))).up = _
  rw [hm, de_en]
theorem po_hm (b ρ) : (S Lk).ports (hm Lk b ρ 0) = prt b := congrArg (fun s : Pay => prt s.po) (de_en _)
theorem kid_node (b) (p : Fin 63488) {j} (hj : j < 10) :
    (T Lk).kid p (j + 1) (node Lk b (10 - j) (p / 2 ^ (10 - j))) = hh (node Lk b (10 - (j + 1)) (p / 2 ^ (10 - (j + 1)))) := by
  show (if p.1 / 2 ^ (10 - (j + 1)) % 2 = 0 then (de (node Lk b (10 - j) (p / 2 ^ (10 - j)))).kids.1
    else (de (node Lk b (10 - j) (p / 2 ^ (10 - j)))).kids.2) = _
  rw [show 10 - j = 10 - (j + 1) + 1 by omega, node, de_en, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize p.1 / 2 ^ (10 - (j + 1)) = n
  split_ifs
  exacts [by rw [show 2 * (n / 2) = n by omega], by rw [show 2 * (n / 2) + 1 = n by omega]]
theorem col_node (b p) : (T Lk).col b (node Lk b 0 p) = (R b).par7.colAt (orc Lk b) p := by
  show (de (node Lk b 0 p)).col = _
  rw [node, de_en]
theorem hm_loc (b) {ρ ρ' : ℕ → Cell Lk} : ∀ i, (∀ j < i, ρ j = ρ' j) → hm Lk b ρ i = hm Lk b ρ' i
  | 0, _ => rfl
  | i + 1, e => by rw [hm, hm, hm_loc b i fun j hj => e j (by omega),
      show an Lk b ρ i = an Lk b ρ' i from ans_loc _ _ _ i fun j hj => congrArg (cn Lk b) (e j (by omega))]
theorem msg_hm (b ρ i) : (T Lk).msg b (hm Lk b ρ (i + 1)) = an Lk b ρ i := by
  obtain ⟨x, y, z⟩ := ans_deg (S := sev Lk b) (rows_met (ok' b) _ (.inr (pays b))) (hon Lk b) (fun j => cn Lk b (ρ j)) 16384 (by show 8 * 1664 + 1679 ≤ _; norm_num)
    (fun i => by have := ((R b).card_le i).2; show 5 * (#((R b).D i) - 1) < _; omega) (by show 8 * 1664 + 128 * 8 ≤ _; norm_num) i
  show ofV b (de (bin _)).vec = _
  rw [de_en]
  simp only [ofV, toV, an, ofFn_comp_toFn_eq_id_of_natDegree_lt x, ofFn_comp_toFn_eq_id_of_natDegree_lt y,
    ofFn_comp_toFn_eq_id_of_natDegree_lt z]
  rfl
end SetW.Spend
