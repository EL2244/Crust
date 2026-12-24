import SetW.ToyLedger
import SetW.ReadVariant
/-! The run on the toy ledger: all hypotheses of Theorem E(a) hold, with no block proof and all gaps 0. -/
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
namespace SetW.Spend
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout FlatLedger.PaymentProof LedgerJoin
  LedgerJoin.KeyRoute FlatLedger.SpendWidths
attribute [local instance 2000] bytes60
section
variable [Mode] [Grind] {N : ℕ} {Lk Y W : Type} [Fintype W] [Fintype Lk] [Nonempty Lk] [Fintype Y] [DecidableEq Y] [Nonempty Y] [LinearOrder (Fin (N + 4) × Y × Option Bool)]
  [DecidableEq (Point (N + 4) 6 Y (Option Bool) Lk Unit)] (bit : W → Y → Bool) (y0 : Y)
attribute [local irreducible] node hm
variable (N Lk) in
def pn : Script W Y (Option Bool) (Option Bool) Ms (Cell Lk) N 63488 10 where
  y0 := y0
  fo := id
  first := none
  pick w y := some (bit w y)
  msg _ y _ := hm Lk y.isNone
  loc _ _ _ _ _ := hm_loc Lk _
  path y p i := node Lk y.isNone (10 - i.1) (p.1 / 2 ^ (10 - i.1))
variable (Lk) in
abbrev Lg := (S Lk).ledger Unit
def hd (s : Ms) : Bv 512 := res 512 (ex (res 472 (ex (Z.H s.1))))
variable (W Y Lk) in
abbrev Ws := Script.Ws W Y GB ((S Lk).T.Rest Unit) 16 6
variable (N) in
def ent (x : Ws Lk Y W) (a : Fin (N + 4)) : Entry (N + 4) 6 (Option Bool) (Bv 512) Lk :=
  ⟨(pn N Lk bit y0).bl x a, a, ((pn N Lk bit y0).rc (Lg Lk).A hd x a).ds, ((pn N Lk bit y0).rc (Lg Lk).A hd x a).lk⟩
variable (N) in
def out (x : Ws Lk Y W) : Output Z (N + 4) 6 (Option Bool) Lk Y := ⟨[ent N bit y0 x 0, ent N bit y0 x 1], (pn N Lk bit y0).zs x, V⟩
def bd (z : Point (N + 4) 6 Y (Option Bool) Lk Unit) (b : B2 (Ws Lk Y W) (Fin (N + 4) × Y × Option Bool) Y (Point (N + 4) 6 Y (Option Bool) Lk Unit) (Cell Lk)) :=
  (pn N Lk bit y0).bd z b.1.1
variable (N) in
abbrev sys := (Lg Lk).sys (chain4 N Y _) (out N bit y0) (bd bit y0)
variable (N) in
abbrev rp := (pn N Lk bit y0).rp (Lg Lk).A hd
def bitOf (x : Ws Lk Y W) : Bool := bit x.1 (at' x.2.2 0)
theorem parts0 (n) : (Lg Lk).parts (N := N + 4) (some (⟨[], n⟩, none)) = ([], fm' false true, True) := by
  rw [Ledger.parts, Option.filter_some_pos (by exact decide_eq_true ⟨nofun, _, (clean' false).1.valid.each _ List.mem_cons_self⟩)]; rfl
theorem parts1 (n c) : (Lg Lk).parts (N := N + 4) (some (⟨[none], n⟩, some c)) = ([⟨0, fm' false true⟩], fm' c false, True) := by
  rw [Ledger.parts, Option.filter_some_pos (by exact decide_eq_true ⟨List.forall_mem_singleton.2 (by decide : 0 < 33280), _,
    (clean' c).1.valid.each _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)]; rfl
theorem pre1' : pre [(⟨0, fm' false true⟩ : P.Mined)] (l false) = pre V.ch (l false) := by
  rw [← V0]; simp [V', View.ch, pre, l]
/-- Completeness of the compiled proof; on a false statement the same prover passes when one coin is 0. -/
theorem check {z c b t} {ρ ρ' : ℕ → Cell Lk} (e : ∀ i ≤ 6, ρ' i = ρ i) (p : ((Lg Lk).parts z).2.1 = fm' c b)
    (i : (Lg Lk).lbl z (hm Lk b ρ 0) = LB c b t) (g : ok' b (pub (LB c b t)) ∨ (cn Lk b (ρ 1)).2.2.u (ix none) = 0) {y : Option Bool}
    (hy : y.isNone = b) : (sys N bit y0).cmp.Check z (fun i => hd (hm Lk b ρ i)) ρ' ⟨hm Lk b ρ, (pn N Lk bit y0).path y⟩ := by
  subst hy
  refine ⟨fun _ _ => rfl, fun i _ => (up_hm Lk _ ρ i).symm, fun q _ j hj => ?_, ?_⟩
  · rcases j with _ | j
    · exact (top_hm Lk _ ρ q).symm
    · simp only [Cmp.chains, Chains.dig, pf, Fin.val_last]
      have j0 : j < 10 + 1 := by omega
      exact (congrArg _ (dif_pos hj)).trans (Eq.symm ((congrArg _ (dif_pos j0)).trans (kid_node Lk y.isNone q (j := j) (by omega))))
  · have ty : (sys N bit y0).ty z = y.isNone := (congrArg (S Lk).ty p).trans (by cases y <;> rfl)
    show (Lg Lk).A.ver ((sys N bit y0).ty z) (pub ((Lg Lk).lbl z _)) _ _ ρ' _
    rw [ty, i]
    simp (disch := omega) only [Wallet.ver, Wallet.hist, e]
    show (sev Lk _).V _ [(cn Lk _ (ρ 5), (T Lk).msg _ _), (cn Lk _ (ρ 4), (T Lk).msg _ _), (cn Lk _ (ρ 3), (T Lk).msg _ _),
      (cn Lk _ (ρ 2), (T Lk).msg _ _), (cn Lk _ (ρ 1), (T Lk).msg _ _), (cn Lk _ (ρ 0), (T Lk).msg _ _)] (cn Lk _ (ρ 6)) _
    rw [msg_hm _ _ _ 5, msg_hm _ _ _ 4, msg_hm _ _ _ 3, msg_hm _ _ _ 2, msg_hm _ _ _ 1, msg_hm _ _ _ 0]
    refine accept (S := sev Lk y.isNone) (X' := pub (LB c y.isNone t)) (rows_met (ok' _) _ (.inr (pays _)))
      (hon Lk _) (fun j => cn Lk _ (ρ j)) rfl
      (sum_congr rfl fun ι _ => ?_) _ fun q hq => ?_
    · rcases ι with _ | ι
      · rcases g with g | g
        · exact congrArg _ ((if_pos g).trans (if_pos (.inr (pays _))).symm)
        · have : (R y.isNone).par7.lam (cn Lk _ (ρ 1)).2.2.u none = 0 := by simp [Par.lam, g]
          exact (mul_eq_zero_of_left this _).trans (mul_eq_zero_of_left this _).symm
      · rfl
    · refine (congrArg ((T Lk).col _) (dif_pos (show q < 63488 from hq))).trans ((col_node Lk _ (q / 2 ^ 0)).trans ?_)
      rw [pow_zero, Nat.div_one]; rfl
variable (x : Ws Lk Y W) (D : DB (Fin (N + 4) × Y × Option Bool) Y) (g : Point (N + 4) 6 Y (Option Bool) Lk Unit → Cell Lk)
theorem pts (a) : (Lg Lk).pts (out N bit y0) (bd bit y0) ((x, D), g) (ent N bit y0 x a) = prt ((pn N Lk bit y0).bl x a).isNone :=
  po_hm Lk _ _
theorem kvV : ((Lg Lk).kv (out N bit y0) (bd bit y0) ((x, D), g)).V = V' (bitOf bit x) := by
  simp only [Ledger.kv, Ledger.kv0, out, List.map_cons, List.map_nil]
  rw [show (Lg Lk).pts (fun x => _) _ _ _ = _ from pts bit y0 x D g 0, show (Lg Lk).pts (fun x => _) _ _ _ = _ from pts bit y0 x D g 1]; rfl
theorem mine0 : (Lg Lk).lbl ((Lg Lk).mine (out N bit y0 x) (ent N bit y0 x 0)) (hm Lk true (Script.coins x 0) 0) = LB false true True := by
  rw [Ledger.lbl, show (Lg Lk).mine _ _ = some (⟨[], Nat.zero_le _⟩, none) from rfl, parts0]
  exact (congrArg (Ledger.lab _ _ · _) (po_hm Lk _ _)).trans (lab_eq _ _ pre0.symm)
theorem mine1 : (Lg Lk).lbl ((Lg Lk).mine (out N bit y0 x) (ent N bit y0 x 1)) (hm Lk false (Script.coins x 1) 0) = LB (bitOf bit x) false True := by
  rw [Ledger.lbl, show (Lg Lk).mine _ _ = some (⟨[none], Nat.le_add_left 1 (N + 3)⟩, some (bitOf bit x)) from rfl, parts1]
  exact (congrArg (Ledger.lab _ _ · _) (po_hm Lk _ _)).trans (lab_eq _ _ pre1')
/-- The verdict of a validator that checks the bodies itself. -/
def Acc : Prop := (Lg Lk).Native (chain4 N Y _) 4 ((rp N bit y0).log x) (out N bit y0 x) g ∧
  (Lg Lk).Bodies (chain4 N Y _) (out N bit y0) (bd bit y0) ((x, fun _ => none), g)
theorem acc (H) (hw : x.2 = (rp N bit y0).run H g x.1) (z : Script.Ground (Lg Lk).A x)
    (t : (Mode.lax ∨ bitOf bit x = false) ∨ (cn Lk false (Script.coins x 1 1)).2.2.u (ix none) = 0) : Acc bit y0 x g := by
  obtain ⟨a, b⟩ := (pn N Lk bit y0).listed (Lg Lk).A hd H g hw z
  obtain ⟨-, -, c⟩ := (pn N Lk bit y0).tape (Lg Lk).A hd H g hw
  obtain ⟨cl, rg⟩ := clean' (bitOf bit x)
  refine ⟨⟨a, b, fun e he => ?_, ?_, ?_, cl.valid, cl.tr, fun z hz => ⟨cl.approved z hz, rg.log z hz⟩, rg.named⟩, fun e he => ?_⟩
  · rcases List.mem_pair.1 he with rfl | rfl
    exacts [⟨Nat.zero_le _, ((pr' (bitOf bit x) true).trans pre0).symm⟩, ⟨one_le_two, by
      show List.take 1 (V' (bitOf bit x)).ch = pre (V' (bitOf bit x)).ch (l false)
      rw [pr', pre1]; rfl⟩]
  · exact List.nodup_cons.2 ⟨fun h => absurd (congrArg (·.t) (List.mem_singleton.1 h)) (by decide : ¬ 0 = 33280), List.nodup_singleton _⟩
  · show ((V' (bitOf bit x)).ch.map _).sum ≤ 4
    simp [V', View.ch, fm', FlatLedger.SpendWidths.fn]
  · rcases List.mem_pair.1 he with rfl | rfl <;> rw [pts]
    · exact ⟨check bit y0 (c 0 two_pos).1 (congrArg (·.2.1) (parts0 (Nat.zero_le _))) (mine0 bit y0 x) (.inl (.inr (pays true))) rfl,
        cl.tie _ List.mem_cons_self⟩
    · exact ⟨check bit y0 (c 1 one_lt_two).1 (congrArg (·.2.1) (parts1 (Nat.le_add_left 1 (N + 3)) _)) (mine1 bit y0 x)
        (t.imp_left fun e => e.imp_right fun e => by rw [e]; exact pays false) rfl, cl.tie _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
variable (N) in
abbrev kv := (Lg Lk).kv (out N bit y0) (bd bit y0)
variable (b : B2 (Ws Lk Y W) (Fin (N + 4) × Y × Option Bool) Y (Point (N + 4) 6 Y (Option Bool) Lk Unit) (Cell Lk))
theorem labels {u} (h : u ∈ (kv N bit y0 b).V.items) : ∃ c a, (kv N bit y0 b).label u = LB c a True := by
  obtain ⟨⟨x, D⟩, g⟩ := b
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  have k : (kv N bit y0 ((x, D), g)).ex ((Lg Lk).mined e.bl, ((Lg Lk).pts (out N bit y0) (bd bit y0) ((x, D), g) e).1) =
      ((Lg Lk).pts (out N bit y0) (bd bit y0) ((x, D), g) e).2 := by
    simp only [Ledger.kv, Ledger.kv0, out]
    rcases List.mem_pair.mp he with rfl | rfl
    · rw [List.find?_cons_of_pos (by exact decide_eq_true rfl)]; rfl
    · rw [List.find?_cons_of_neg (by exact fun c => absurd (congrArg (·.t) (of_decide_eq_true c)) (by decide : ¬ 0 = 33280)),
        List.find?_cons_of_pos (by exact decide_eq_true rfl)]; rfl
  rw [KV.label, k, kvV]
  rcases List.mem_pair.mp he with rfl | rfl <;> rw [pts]
  exacts [⟨false, true, lab_eq _ _ (pr' _ _)⟩, ⟨_, false, lab_eq _ _ (pr' _ _)⟩]
theorem cc {o} (y) (ho : ∀ u ∈ o, u ∈ (kv N bit y0 b).V.items) : All ((kv N bit y0 b).calls o y) := by
  rcases o with _ | u
  · exact nofun
  obtain ⟨c, a, e⟩ := labels bit y0 b (ho u rfl)
  show All ((opener ((kv N bit y0 b).label u) y).elim [] (·.calls ((kv N bit y0 b).label u).x.f))
  rw [e]
  rcases h : opener (LB c a True) y with _ | z
  exacts [nofun, opened h]
/-- The labels that occur. -/
theorem occ {u b} (h : (sys (Lk := Lk) N bit y0).data.occ u b) : ∃ c a t ch, (Lg Lk).parts u.2.2 = (ch, fm' c a, t) ∧ pre ch (l a) = pre V.ch (l a) := by
  obtain ⟨⟨s, -⟩, z⟩ := h
  obtain ⟨a, ha, -, c⟩ := (pn N Lk bit y0).sel (hd := hd) (S := sys N bit y0) (fun _ => rfl) s
  unfold Ledger.parts
  rcases e : Option.filter _ u.2.2 with _ | ⟨⟨hs, n⟩, k⟩
  · exact ⟨false, true, False, [], rfl, pre0.symm⟩
  obtain ⟨m, t⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨l', i, f⟩ := Option.bind_eq_some_iff.1 (((congrArg ((sys N bit y0).data.lab · b) c).trans
    (Tr.eval_bind _ ((chain4 N Y _).walk a ((pn N Lk bit y0).zs b.1.1 a)) _)).symm.trans (z.trans m))
  have n := (chain4 N Y _).walk_len _ _ _ _ i
  replace f : fit l' ((pn N Lk bit y0).bl b.1.1 a) = _ := f
  unfold fit at f; split_ifs at f; cases f
  rcases a with ⟨_ | _ | _, _⟩
  · obtain rfl := List.length_eq_zero_iff.1 n
    exact ⟨false, true, True, [], rfl, pre0.symm⟩
  · obtain ⟨_ | k, rfl⟩ := List.length_eq_one_iff.1 n
    exacts [⟨_, false, True, _, rfl, pre1'⟩, absurd ((of_decide_eq_true t).1 _ List.mem_cons_self) (lt_irrefl 33280)]
  · exact absurd ha (by simp)
theorem none_of {A B : Type} {h : A → B} {l} (n : TapeTheorems.NoColl h l) : TapeTheorems.search h l = none :=
  List.find?_eq_none.mpr fun y hy c =>
    have m := List.mem_product.mp (show (y.1, y.2) ∈ _ from hy)
    (of_decide_eq_true c).1 (n _ m.1 _ m.2 (of_decide_eq_true c).2)
theorem no_twin {y y' ν} (e : hh (put (stIn y ν)) = hh (put (stIn y' ν))) : y = y' := by
  have v : ∀ y ν, (put (m := wid Pay) (stIn y ν)).1 = stIn y ν := fun y ν => put_val (by rw [stIn, str_len]; norm_num)
  rw [hh, hh, v, v] at e
  exact tg_inj e
theorem no_pair {C : List FlatLedger.Gate.OneCallLayout.Cl} (a : All C) : TapeTheorems.search hh (C.map fun c => put (enc Z.pid c)) = none := by
  have v : ∀ c, Can c → (put (m := wid Pay) (enc Z.pid c)).1 = enc 0 c := fun c h => put_val (show (enc 0 c).length ≤ _ by rw [h.1, str_len]; omega)
  refine none_of fun s hs s' hs' e => ?_
  obtain ⟨c1, h1, rfl⟩ := List.mem_map.mp hs
  obtain ⟨c2, h2, rfl⟩ := List.mem_map.mp hs'
  rw [hh, hh, v c1 (a _ h1), v c2 (a _ h2)] at e
  rw [(a _ h1).eq (a _ h2) fun i _ => congrArg (ex · _) e]
theorem dec_eq (z f m ρ) : ((sys (Lk := Lk) N bit y0).data.dec z f m ρ).1 = w ((S Lk).ty ((Lg Lk).parts z).2.1) := rfl
instance : Nonempty (Pair (N + 4)) := ⟨⟨(0, 1), one_pos⟩⟩
theorem quiet {u b} (h : (sys (Lk := Lk) N bit y0).data.occ u b) (f m ρ) : TapeTheorems.search hh
    ((((sys N bit y0).data.dec u.2.2 f m ρ).1.calls ((Lg Lk).lbl u.2.2 u.2.1).x.f ++ ((Lg Lk).lbl u.2.2 u.2.1).calls).map
      fun c => put (enc Z.pid c)) = none := by
  obtain ⟨c, a, t, ch, e, p⟩ := occ bit y0 h
  have d := dec_eq bit y0 u.2.2 f m ρ
  rw [e, show (S Lk).ty (fm' c a) = a by cases a <;> rfl] at d
  have i : (Lg Lk).lbl u.2.2 u.2.1 = LB c a t (de u.2.1).po := by unfold Ledger.lbl; rw [e]; exact lab_eq _ _ p
  refine no_pair ?_
  rw [i, d]; exact cw' c a t _
/-- The decider's program meets no collision. -/
theorem no_coll [Fact (¬ Mode.lax)] {j m'} (hj hm) {u b} (h : (sys (Lk := Lk) N bit y0).data.occ u b) (f m ρ k) : ¬ (sys N bit y0).data.Coll (sys N bit y0).data.h
    (((((Lg Lk).led (chain4 N Y _) (out N bit y0) (bd bit y0) ((circuits Lk).correct Unit)).seek (j := j) (m' := m') hj hm).brk u
      ((sys N bit y0).data.dec u.2.2 f m ρ)).out k) :=
  Ledger.seek_quiet (fun _ : Unit => Lg Lk) _ (fun _ => out N bit y0) (fun _ => bd bit y0) () _ hj hm u _ k (fun _ _ _ => no_twin) (quiet bit y0 h f m ρ)
variable (𝒯 : Two W (Fin (N + 4) × Y × Option Bool) Y (Point (N + 4) 6 Y (Option Bool) Lk Unit) (Cell Lk))
abbrev run := (pn N Lk bit y0).run (Lg Lk).A hd 𝒯
/-- No block proof: the validator checks the bodies. -/
def Pf : Seal (run bit y0 𝒯) (fun x => x.1.1) 0 (Script.β 6 𝒯.q N) := (rp N bit y0).native _ 𝒯.plainFl
  (fun x g => (Lg Lk).Bodies (chain4 N Y _) (out N bit y0) (bd bit y0) ((x, fun _ => none), g)) (Classical.arbitrary _)
theorem blk : ((Lg Lk).block (chain4 N Y _) (out N bit y0) (bd bit y0) 4 (Pf bit y0 𝒯)).Ok 0 :=
  have o : (Pf bit y0 𝒯).Ok 0 := (rp N bit y0).native_ok (β := Script.β 6 𝒯.q N) 𝒯.plainFl _ _ le_rfl (Nat.cast_nonneg _) 
    ((Nat.one_le_cast.2 Fintype.card_pos).trans_eq (one_mul _).symm)
  ⟨o.ϵ0, o.steps, o.bud, o.shown, o.ne, o.zero, o.sub, o.dens, o.len, o.tr, fun _ a _ _ => a.2⟩
theorem fin0 {An : Type} [Fintype An] {v fl} {y : ℝ} (hy : 4 ≤ y) (h : ∀ κ z, ¬ fl κ z) :
    Finder (An := An) (fun _ : Unit => 1) (fun _ => run bit y0 𝒯) v fl y 1 0 :=
  ⟨one_pos, by rw [div_le_iff₀ (by linarith)]; norm_num; linarith,
    (sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => if_neg (h _ _))).le⟩
/-- The finders of Lev never succeed. -/
theorem finders (j m') {Γ β} (P : Seal (run bit y0 𝒯) (fun x => x.1.1) Γ β) :
    (Ledger.run (fun _ : Unit => Lg Lk) (chain4 N Y _) (fun _ => out N bit y0) (fun _ => bd bit y0) 4 fun _ => P).Finders (fun _ => 1) j m' ⟨0, 1, 1, 1, 1, N + 2, 1, N + 2, 0, 0, 0, 0⟩ := by
  have W : ∀ b, All (kv (Lk := Lk) N bit y0 b).V.wide := fun b => kvV bit y0 b.1.1 b.1.2 b.2 ▸ wide' _
  have it : ∀ b (i : ℕ) y, All ((kv (Lk := Lk) N bit y0 b).calls (kv N bit y0 b).V.items[i]? y) := fun b i y =>
    cc _ _ _ _ fun _ h => List.mem_of_getElem? h
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨fin0 bit y0 𝒯 (by push_cast; linarith) fun _ z h => h.2.2 (one_key h.2.1 h.1), fin0 bit y0 𝒯 (by norm_num) fun _ z => (nw (app (app (W _)
      (cc _ _ _ _ fun u hu => ?_)) (cc _ _ _ _ fun u hu => ?_))).1, fin0 bit y0 𝒯 (by push_cast; nlinarith) fun _ z =>
      (nw (app (app (W _) (it _ _ _)) (it _ _ _))).2, by show _ ≤ 2 * (N + 2); omega, by push_cast; nlinarith, fin0 bit y0 𝒯 (by norm_num) fun _ z => (nw (app (app (W _) fun c h =>
      (List.mem_flatMap.1 h).elim fun _ h => it _ _ _ c h.2) (it _ _ _))).2⟩
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 (List.mem_of_getElem? hz)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    exact hy
  · obtain ⟨_, -, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨_, -, hu⟩ := Option.bind_eq_some_iff.1 hu
    exact List.mem_of_find?_eq_some hu
theorem no_short : LedgerJoin.Run.pr (fun _ : Unit => 1) (fun _ => run bit y0 𝒯)
    (fun _ b => Col (fm Z) (par Z).bits (kv N bit y0 b).V.short) = 0 := by
  rw [LedgerJoin.Run.pr, Fintype.sum_unique, pj_false fun b h => by
    rw [show (kv N bit y0 b).V = _ from kvV bit y0 b.1.1 b.1.2 b.2] at h
    obtain ⟨a, ha, b, hb, _, _, ne, e⟩ := h
    exact ne (s1 a ha b hb e)]; simp
/-- With bit 0 the run is accepted whenever the grinding bits are zero. -/
theorem honest : (run (fun _ _ => false) y0 𝒯).Pr (fun x g => Script.Ground (Lg Lk).A x ∧ ¬ Acc (fun _ _ => false) y0 x g) = 0 :=
  Script.pr_zero _ _ _ _ fun H g _ h => h.2 (acc _ y0 _ g H rfl h.1 (.inl (.inr rfl)))
theorem ground (h : Grind.bits = 0) (x : Ws Lk Y W) : Script.Ground (Lg Lk).A x :=
  fun _ _ i _ => (S Lk).T.ok_all _ (congrFun h i) _
/-- With no grinding it is always accepted. -/
theorem sure (h : Grind.bits = 0) : (run (fun _ _ => false) y0 𝒯).Pr (Acc (fun _ _ => false) y0) = 1 :=
  Script.pr_one _ _ _ _ fun H g _ => acc _ y0 _ g H rfl (ground h _) (.inl (.inr rfl))
/-- With bit 1 the run is accepted with positive chance, and Wins holds, through Dev. -/
theorem wins {y} (h : ∀ w, bit w y = true) : 0 < (run bit y0 𝒯).Pr fun x g => Acc bit y0 x g ∧ (Lg Lk).Wins (out N bit y0 x) := by
  let c : (S Lk).T.fam.Draws := Classical.arbitrary _
  let v : Cell Lk := (0, fun t => ((c t).1, (c t).2.1, ((c t).2.2.1.1, 0), (c t).2.2.2), fun _ => false, Classical.arbitrary _, ())
  refine Script.pr_pos _ _ _ _ (fun _ => y) (fun _ => v) fun w => ?_
  obtain ⟨-, z, t⟩ := (pn N Lk bit y0).tape (Lg Lk).A hd (fun _ => y) (fun _ => v) (w := (w, (rp N bit y0).run (fun _ => y) (fun _ => v) w)) rfl
  refine ⟨acc _ y0 _ _ _ rfl (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S Lk).T.ok_zero Unit _ _ _ _ i)
    (.inr (by rw [show Script.coins _ 1 1 = v from ((t 1 one_lt_two).1 1 (by decide)).symm]; rfl)), .inr (.inr ?_)⟩
  have := dev
  rwa [← show bitOf bit (w, (rp N bit y0).run (fun _ => y) (fun _ => v) w) = true from (congrArg (bit w) z).trans (h w)] at this
/-- With circuits that do not test the statement, the overpaying spend is accepted whenever the grinding bits are zero, and gives Sup and Dev. -/
theorem broken (h : Mode.lax) : (run (fun _ _ => true) y0 𝒯).Pr (fun x g => Script.Ground (Lg Lk).A x ∧
    ¬ (Acc (fun _ _ => true) y0 x g ∧ Sup ((Lg Lk).chain (out N (fun _ _ => true) y0 x)) [] ∧
      Dev V.A V.lg ((Lg Lk).chain (out N (fun _ _ => true) y0 x)) V.named)) = 0 :=
  Script.pr_zero _ _ _ _ fun H g _ k => k.2 ⟨acc _ y0 _ g H rfl k.1 (.inl (.inl h)), sup, dev⟩
/-- The run as an attack. -/
def attack : Attack (Ws Lk Y W) Unit Unit (S Lk) (chain4 N Y _) 0 (Script.β 6 𝒯.q N) (Script.β 6 𝒯.q N) :=
  ⟨run bit y0 𝒯, (pn N Lk bit y0).fl (Lg Lk).A hd 𝒯, out N bit y0, bd bit y0, Pf bit y0 𝒯⟩
variable [Fact (¬ Mode.lax)]
theorem games {j m'} (hj hm) {y x e cb P Q} (E : Energy eps (den Grind.bits) 6 63488 62 y x e cb P Q) :
    (attack bit y0 𝒯).Games (circuits Lk) (j := j) (m' := m') hj hm x e P Q 0 0 0 0 := by
  have o := Ledger.energy_ok (T := fun _ : Unit => Lg Lk) (C := chain4 N Y _) (out := fun _ => out N bit y0) (bd := fun _ => bd bit y0)
    (f := fun _ => (attack bit y0 𝒯).f) (den := den Grind.bits) (fun _ => (S Lk).T.errors Unit) (fun _ i _ => (S Lk).T.density Unit i) E ()
  obtain ⟨a, b⟩ := flat_zero o E.cut (by norm_num) (fun _ _ _ _ _ _ _ _ _ => congrFun ((pn N Lk bit y0).one_val (S := sys N bit y0) (fun _ _ => rfl) _ _ _) _)
    fun u f m ρ k h => no_coll bit y0 hj hm (pj_support h).choose_spec.2 f m ρ k
  exact ⟨(pn N Lk bit y0).entry_zero 𝒯 (hd := hd) (S := sys N bit y0) (fun _ => rfl) (fun _ _ => rfl) _
    (Ledger.energy (fun _ : Unit => Lg Lk) (chain4 N Y _) (fun _ => out N bit y0) (fun _ => bd bit y0) (fun _ => (attack bit y0 𝒯).f) eps (den Grind.bits) x e P Q ()).ops
    rfl o.diag _,
    by rw [Fintype.sum_unique, one_mul]; exact (abs_eq_zero.2 a).le, by rw [Fintype.sum_unique, one_mul]; exact b.le⟩
theorem big (n : ℕ) : ∃ m : ℕ, (n : ℝ) ≤ 2 * m ^ 2 := ⟨n, by exact_mod_cast (by nlinarith : n ≤ 2 * n ^ 2)⟩
theorem terms (q n : ℕ) (n0 : 0 < n) : (Script.β 6 q).Lam ^ 2 ≤ (2 * q + 7) ^ 2 ∧ (Script.β 6 q).res 1 n = 16 * ((q + 15) ^ 3 / n) ∧
    kap (Script.β 6 q) 0 n 0 ≤ 4 * ((q + 15) ^ 3 / n) := by
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have : √(((0 + (2 * 6 + 3) : ℕ) : ℝ) + ((0 + 4) * (6 + 1) : ℕ)) ≤ 7 := Real.sqrt_le_iff.2 (by norm_num)
  refine ⟨pow_le_pow_left₀ (by unfold Bg.Lam Script.β; positivity) (by simp only [Bg.Lam, Script.β]; linarith) 2,
    by simp [Bg.res, Script.β]; ring, ?_⟩
  rw [← mul_div_assoc, show kap (Script.β 6 q) 0 n 0 = (2 * (q + 15) + 32 / 9 * (q + 15) ^ 3) / n by simp [kap, Bg.res, Script.β]]
  exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg q0 2, pow_nonneg q0 3]) (Nat.cast_nonneg _)
omit [LinearOrder (Fin (N + 4) × Y × Option Bool)] [DecidableEq (Point (N + 4) 6 Y (Option Bool) Lk Unit)] in
theorem budget {q : ℕ} (h : q ≤ 2 ^ 63) (hN : N + 4 = 2 ^ 38) : Budget (Script.β 6 q N) := by
  have : (q : ℝ) ≤ 2 ^ 63 := by exact_mod_cast h
  exact ⟨by simpa [Script.β], by simp only [Script.β, hN]; norm_num, by simp only [Script.β]; omega, by simp only [Script.β]; omega⟩
omit [Fact (¬ Mode.lax)] in
variable (Lk) in
def layout : Layout (S Lk) where
  cell _ j u := cel (j, u)
  entry := 16
  place _ j u := by
    show Option.map _ (Option.map _ (Function.partialInv cel (cel (j, u)))) = _
    rw [Function.partialInv_left cel_inj]; rfl
  key _ y j u := congrArg (fun c => y (cel c) 16) (Prod.ext (Fin.ext (by simp [finProdFinEquiv]; omega)) (Fin.ext (by simp [finProdFinEquiv])))
omit [Fact (¬ Mode.lax)] in
theorem gamesR {ψ} (hψ : ψ ≠ 1) {y x e cb P Q} (E : Energy eps (den Grind.bits) 6 63488 62 y x e cb P Q) (R : Extra eps (den Grind.bits) 5 (2 ^ 16) (N + 4) y x e P Q) :
    (attack bit y0 𝒯).GamesR (layout Lk) ψ x e P Q 0 0 0 0 :=
  Attack.GamesR.zero hψ E R ((pn N Lk bit y0).entry_zero 𝒯 (hd := hd) (S := sys N bit y0) (fun _ => rfl) (fun _ _ => rfl)
    ((attack bit y0 𝒯).energyR ψ _ _ P Q).S ((attack bit y0 𝒯).energyR ψ _ _ P Q).ops rfl (Attack.okR (l := layout Lk) hψ E R).ok.diag _)
    ((pn N Lk bit y0).one_val (S := sys N bit y0) fun _ _ => rfl) fun u _ _ _ h k => k.1 ((congrArg (fun y : Option (_ × _) =>
      (y.getD (u.2.1, u.2.1)).1 = (y.getD (u.2.1, u.2.1)).2) (quiet bit y0 h _ _ _)).mpr rfl)
theorem at_size (hb : Grind.bits = bits) (hN : N + 4 = 2 ^ 38) (hq : 𝒯.q ≤ 2 ^ 63) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) :
    Compiled.Bud (N + 4) (attack bit y0 𝒯).f ∧ Budget (Script.β 6 𝒯.q N) ∧ (attack bit y0 𝒯).Block 4 0 ∧
    (∀ j m', (attack bit y0 𝒯).Finders 4 j m' ⟨0, 1, 1, 1, 1, N + 2, 1, N + 2, 0, 0, 0, 0⟩) ∧
    (∀ j m' hj hm P Q, Chosen 227023 P Q → (attack bit y0 𝒯).Games (circuits Lk) (j := j) (m' := m') hj hm (2 ^ 116) (0.934 / 2 ^ 130) P Q 0 0 0 0) ∧
    ∀ ψ ≠ 1, ∀ P Q, ChosenR 358955 P Q → (attack bit y0 𝒯).GamesR (layout Lk) ψ (2 ^ 117) (0.8 / 2 ^ 130) P Q 0 0 0 0 :=
  ⟨(pn N Lk bit y0).bud _ _ _ h1, budget hq hN, blk bit y0 𝒯, fun _ _ => finders bit y0 𝒯 _ _ _,
    fun _ _ hj hm _ _ h => games bit y0 𝒯 hj hm (hb ▸ h.energy (y := 2 ^ 38) (by norm_num) le_rfl (by norm_num)),
    fun _ hψ _ _ h => gamesR bit y0 𝒯 hψ (hb ▸ h.energy (y := 2 ^ 38 * 2.5) (by norm_num)) (hb ▸ h.extra (by rw [hN]; norm_num))⟩
/-- A block proof with one round: it passes if the bodies pass, or if the 256 raw bits of its challenge are zero. -/
def sealed : Attack (Ws Lk Y W) Unit Unit (S Lk) (chain4 N Y _) 0 (Script.β 6 𝒯.q N) (Script.β 6 𝒯.q N) :=
  { attack bit y0 𝒯 with
    Pf := { Pf bit y0 𝒯 with
      𝒵 := {.inr ()}, shows := fun _ _ => True, ok0 := fun _ => univ, Bad := fun _ _ => univ.filter fun v => v.1 = 0
      acc := fun x g => (Pf bit y0 𝒯).acc x g ∨ (g (.inr ())).1 = 0 } }
theorem sealed_ok (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (sealed bit y0 𝒯).Block 4 (1 / 2 ^ 256) :=
  have o := blk bit y0 𝒯
  ⟨by norm_num, o.steps, (rp N bit y0).bud (𝒯.plain_bud _ h1), fun _ => (Nat.cast_le.2 (card_filter_le _ _)).trans (show (((1 : ℕ) : ℝ)) ≤ ((N + 4) * (6 + 1) : ℕ) from Nat.cast_le.2 (by omega)),
    fun _ => univ_nonempty, fun _ => (one_mul _).ge, fun _ _ => subset_univ _, fun _ _ => by
      have : #{v : Cell Lk | v.1 = 0} ≤ Fintype.card ((S Lk).T.Rest Unit) :=
        card_le_card_of_injOn (·.2) (fun _ _ => mem_univ _) fun a ha b hb e => Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) e
      refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_fun, cdB, Fintype.card_fin]; push_cast; ring,
    o.len, o.tr, fun b a _ n => a.2.resolve_right fun z => n _ (mem_singleton_self _) trivial (mem_filter.2 ⟨mem_univ _, z⟩)⟩
theorem sealed_wins : (attack bit y0 𝒯).wins 4 ≤ (sealed bit y0 𝒯).wins 4 := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_) (by positivity)
  split_ifs with a b
  exacts [le_rfl, absurd ⟨⟨a.1.1, .inl a.1.2⟩, a.2⟩ b, by positivity, le_rfl]
theorem sealed_at_size (hb : Grind.bits = bits) (hN : N + 4 = 2 ^ 38) (hq : 𝒯.q ≤ 2 ^ 63) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) :
    Compiled.Bud (N + 4) (sealed bit y0 𝒯).f ∧ (sealed bit y0 𝒯).short = 0 ∧
    (∀ j m', (sealed bit y0 𝒯).Finders 4 j m' ⟨0, 1, 1, 1, 1, N + 2, 1, N + 2, 0, 0, 0, 0⟩) ∧
    (∀ j m' hj hm P Q, Chosen 227023 P Q → (sealed bit y0 𝒯).Games (circuits Lk) (j := j) (m' := m') hj hm (2 ^ 116) (0.934 / 2 ^ 130) P Q 0 0 0 0) ∧
    (∀ ψ ≠ 1, ∀ P Q, ChosenR 358955 P Q → (sealed bit y0 𝒯).GamesR (layout Lk) ψ (2 ^ 117) (0.8 / 2 ^ 130) P Q 0 0 0 0) ∧
    ∀ y, (∀ w, bit w y = true) → 0 < (sealed bit y0 𝒯).wins 4 := by
  obtain ⟨a, -, -, -, e, f⟩ := at_size bit y0 𝒯 hb hN hq h1
  have s := no_short bit y0 𝒯
  rw [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at s
  exact ⟨a, s, fun _ _ => finders bit y0 𝒯 _ _ _, e, fun ψ hψ P Q h => let k := f ψ hψ P Q h; ⟨k.1, k.2, k.3⟩,
    fun _ h => (wins bit y0 𝒯 h).trans_le (sealed_wins bit y0 𝒯)⟩
end
variable [Mode] [Grind] [Fact (¬ Mode.lax)] {Lk Y W : Type} [Fintype W] [Fintype Lk] [Nonempty Lk] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [LinearOrder (Fin 4 × Y × Option Bool)] [DecidableEq (Point 4 6 Y (Option Bool) Lk Unit)] (bit : W → Y → Bool) (y0 : Y)
  (𝒯 : Two W (Fin 4 × Y × Option Bool) Y (Point 4 6 Y (Option Bool) Lk Unit) (Cell Lk))
/-- Theorem E(a) applied, after any program with one coin query and one name query a step. -/
theorem bound (hb : Grind.bits = bits) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (attack (N := 0) bit y0 𝒯).wins 4 ≤
    1.4 * (2 * 𝒯.q + 7) ^ 2 / 2 ^ 130 + 150 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) + 1 / 2 ^ 73 := by
  obtain ⟨P, Q, h⟩ := chosen one_pos
  have E := h.energy (y := (4 : ℕ)) (by norm_num) le_rfl (by norm_num)
  rw [← hb] at E
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  have b := Attack.bound (A := attack (N := 0) bit y0 𝒯) ((pn 0 Lk bit y0).bud _ _ _ h1) (blk (N := 0) bit y0 𝒯) (finders (N := 0) bit y0 𝒯 _ _ _) E (games (N := 0) bit y0 𝒯 tq_ex hm E)
  have s : (attack (N := 0) bit y0 𝒯).short = 0 := by
    have := no_short (N := 0) bit y0 𝒯
    rwa [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  obtain ⟨l, r, k⟩ := terms 𝒯.q (Fintype.card Y) Fintype.card_pos
  have z : (0 : ℝ) ≤ (𝒯.q + 15) ^ 3 / Fintype.card Y := by positivity
  obtain ⟨this, n⟩ := h.weights (y := (4 : ℕ)) (by norm_num) (by norm_num) 4 (B := 1.0274 * ((Script.β 6 𝒯.q).Lam ^ 2 * (0.934 / 2 ^ 130) +
    6 * (Script.β 6 𝒯.q).res 1 (Fintype.card Y))) (by rw [r]; positivity) le_rfl le_rfl le_rfl le_rfl
  rw [s, show LevPar.value _ 4 4 = 0 by simp [LevPar.value, Lv]] at b
  rw [r] at this b
  nlinarith [sq_nonneg (2 * 𝒯.q + 7 : ℝ)]
/-- The read variant, on the same run, at any round error e. -/
theorem bound_at (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) {P Q e} (h : ChosenR 2 P Q) (E : Energy eps (den Grind.bits) 6 63488 62 20 (2 ^ 117) e 8 P Q)
    (R : Extra eps (den Grind.bits) 5 (2 ^ 16) 4 20 (2 ^ 117) e P Q) (e0 : 0 ≤ e) : (attack (N := 0) bit y0 𝒯).wins 4 ≤
    1.4 * ((2 * 𝒯.q + 7) ^ 2 * e) + 180 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) + 1 / 2 ^ 42 := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GB
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  have b := Attack.bound_read (A := attack (N := 0) bit y0 𝒯) (l := layout Lk) (circuits Lk) tq_ex hm ((pn 0 Lk bit y0).bud _ _ _ h1) (blk (N := 0) bit y0 𝒯)
    (finders (N := 0) bit y0 𝒯 _ _ _) hψ E R (gamesR (N := 0) bit y0 𝒯 hψ E R)
  have s : (attack (N := 0) bit y0 𝒯).short = 0 := by
    have := no_short (N := 0) bit y0 𝒯
    rwa [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  obtain ⟨l, r, k⟩ := terms 𝒯.q (Fintype.card Y) Fintype.card_pos
  have z : (0 : ℝ) ≤ (𝒯.q + 15) ^ 3 / Fintype.card Y := by positivity
  obtain ⟨this, n⟩ := h.weights (y := 20) (by norm_num) (by norm_num) (by norm_num) 4 (B := 1.0274 * ((Script.β 6 𝒯.q).Lam ^ 2 * e +
    8 * (Script.β 6 𝒯.q).res 1 (Fintype.card Y))) (by rw [r]; positivity) le_rfl le_rfl le_rfl le_rfl
  rw [s, show LevPar.value _ 4 4 = 0 by simp [LevPar.value, Lv]] at b
  rw [r] at this b
  linarith [mul_le_mul_of_nonneg_right l e0, mul_nonneg (sq_nonneg (2 * 𝒯.q + 7 : ℝ)) e0]
theorem bound_read (hb : Grind.bits = bits) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (attack (N := 0) bit y0 𝒯).wins 4 ≤
    1.4 * ((2 * 𝒯.q + 7) ^ 2 * (0.8 / 2 ^ 130)) + 180 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) + 1 / 2 ^ 42 :=
  let ⟨_, _, c⟩ := chosenR two_pos
  bound_at bit y0 𝒯 h1 c (hb ▸ c.energy (by norm_num)) (hb ▸ c.extra (by norm_num)) (by norm_num)
theorem bound_plain (hb : Grind.bits = 0) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (attack (N := 0) bit y0 𝒯).wins 4 ≤
    1.4 * ((2 * 𝒯.q + 7) ^ 2 * (0.8 / 2 ^ 110)) + 180 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) + 1 / 2 ^ 42 :=
  let ⟨_, _, c⟩ := chosenR two_pos
  have p := c.plain (y := 20) (N := 4) (by norm_num) (by norm_num)
  bound_at bit y0 𝒯 h1 c (hb ▸ p.1) (hb ▸ p.2) (by norm_num)
omit [Fact (¬ Mode.lax)] in
/-- With lax circuits and no grinding, the other hypotheses of the read variant hold as in bound_plain, and the attacker always wins. -/
theorem needed (lax : Mode.lax) (hb : Grind.bits = 0) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) {P Q} (h : ChosenR 2 P Q) {ψ} (hψ : ψ ≠ 1) (j m') :
    let A := attack (N := 0) (fun _ _ => true) y0 𝒯
    Compiled.Bud 4 A.f ∧ A.Block 4 0 ∧ A.Finders 4 j m' ⟨0, 1, 1, 1, 1, 2, 1, 2, 0, 0, 0, 0⟩ ∧ A.short = 0 ∧
    Energy eps (den Grind.bits) 6 63488 62 20 (2 ^ 117) (0.8 / 2 ^ 110) 8 P Q ∧ Extra eps (den Grind.bits) 5 (2 ^ 16) 4 20 (2 ^ 117) (0.8 / 2 ^ 110) P Q ∧
    A.GamesR (layout Lk) ψ (2 ^ 117) (0.8 / 2 ^ 110) P Q 0 0 0 0 ∧ A.wins 4 = 1 := by
  have p := h.plain (y := 20) (N := 4) (by norm_num) (by norm_num)
  rw [← hb] at p
  have s := no_short (N := 0) (fun _ _ => true) y0 𝒯
  rw [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at s
  exact ⟨(pn 0 Lk _ y0).bud _ _ _ h1, blk (N := 0) _ y0 𝒯, finders (N := 0) _ y0 𝒯 _ _ _, s, p.1, p.2, gamesR (N := 0) _ y0 𝒯 hψ p.1 p.2,
    Script.pr_one _ _ _ _ fun H g _ => ⟨acc _ y0 _ g H rfl (ground hb _) (.inl (.inl lax)), .inl ⟨[], List.nil_subset _, sup⟩⟩⟩
/-- Theorem A2 by Theorem D, on the same run. -/
theorem bound_nested (hb : Grind.bits = bits) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (attack (N := 0) bit y0 𝒯).wins 4 ≤
    5 * (2 * 𝒯.q + 7) ^ 2 / 2 ^ 128 + 80 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 14) (ζ := 1 / 10) (N := 63488) (N' := 62) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  have B : Compiled.Bud 4 (attack (N := 0) bit y0 𝒯).f := (pn 0 Lk bit y0).bud _ _ _ h1
  have hγ : ∀ i ≤ 6, 1 + eps i / (1 / 2 ^ 110) ≤ 2 := fun i hi => by interval_cases i <;> norm_num [eps]
  have he : ∀ i ≤ 6, 2 * (1 / 2 ^ 110 * dens (Lg Lk).A.ok i) ≤ 2 / 2 ^ 128 := fun i _ => by
    rw [show dens (Lg Lk).A.ok i = _ from (S Lk).T.density Unit i, show (S Lk).T.grind = bits from hb, bits]; split_ifs <;> norm_num
  have o := (sys 0 bit y0).use_ok ((S Lk).T.errors Unit) B (ψ := 1) (τ := fun _ => 1 / 2 ^ 110) (o := False) (γ := fun _ => 2) (cb := 2) (η := 0)
    (Φ := ⟨14, 1 / 10, 63488, 62, _, n, C⟩) (fun _ _ => by norm_num) (by simpa using hγ) he (fun _ _ => le_rfl) False.elim (fun _ _ => rfl) le_rfl fp
    (by norm_num) (by norm_num) (by norm_num)
  have b := Ledger.nested_bound (π := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) (fun _ => (circuits Lk).correct Unit)
    (fun _ => (S Lk).T.errors Unit) (fun _ => B) (fun _ => blk (N := 0) bit y0 𝒯) tq_ex hm (finders (N := 0) bit y0 𝒯 _ _ _) (τ := fun _ => 1 / 2 ^ 110) (γ := fun _ => 2)
    (Φ := ⟨14, 1 / 10, 63488, 62, _, n, C⟩) (a := 1) (fun _ _ => by norm_num) hγ (fun _ => he) (fun _ _ => le_rfl) fp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num)
    ((pn 0 Lk bit y0).entry_zero 𝒯 (hd := hd) (S := sys 0 bit y0) (fun _ => rfl) (fun _ _ => rfl) ((sys 0 bit y0).use _ 1 _ False).std _ rfl o.std.diag _)
    (advK_zero _ _ (fun _ => o.inst) (by norm_num) m' tq_ex
      (fun _ _ _ _ _ _ _ _ _ _ => congrFun ((pn 0 Lk bit y0).one_val (S := sys 0 bit y0) (fun _ _ => rfl) _ _ _) _)
      (fun _ u _ _ h _ _ k => k.1 ((congrArg (fun y : Option (_ × _) => (y.getD (u.2.1, u.2.1)).1 = (y.getD (u.2.1, u.2.1)).2)
        (quiet (N := 0) bit y0 (pj_support h).choose_spec.2 _ _ _)).mpr rfl)) fun _ _ _ _ _ a b => tg_inj (Eq.trans a.symm b))
  rw [show LedgerJoin.Run.pr (fun _ : Unit => 1) (fun _ => (attack (N := 0) bit y0 𝒯).𝒯) _ = _ from no_short (N := 0) bit y0 𝒯, Fintype.sum_unique, one_mul, show LevPar.value _ 4 4 = 0 by simp [LevPar.value, Lv]] at b
  obtain ⟨l, r, k⟩ := terms 𝒯.q (Fintype.card Y) Fintype.card_pos
  refine b.trans ?_
  simp only [NumK.bound, NumK.a, r]
  have z : (0 : ℝ) ≤ (𝒯.q + 15) ^ 3 / Fintype.card Y := by positivity
  generalize (𝒯.q + 15 : ℝ) ^ 3 / Fintype.card Y = y at k z ⊢
  norm_num
  linarith [sq_nonneg (2 * 𝒯.q + 7 : ℝ)]
theorem bound_sealed (hb : Grind.bits = bits) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (sealed (N := 0) bit y0 𝒯).wins 4 ≤
    1.5 * (2 * 𝒯.q + 7) ^ 2 / 2 ^ 130 + 150 * ((𝒯.q + 15) ^ 3 / Fintype.card Y) + 1 / 2 ^ 73 := by
  obtain ⟨P, Q, h⟩ := chosen one_pos
  have E := h.energy (y := (4 : ℕ)) (by norm_num) le_rfl (by norm_num)
  rw [← hb] at E
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  have b := Attack.bound (A := sealed (N := 0) bit y0 𝒯) (c := circuits Lk) ((pn 0 Lk bit y0).bud _ _ _ h1) (sealed_ok (N := 0) bit y0 𝒯 h1) (finders (N := 0) bit y0 𝒯 _ _ _) E (games (N := 0) bit y0 𝒯 tq_ex hm E)
  have s : (sealed (N := 0) bit y0 𝒯).short = 0 := by
    have := no_short (N := 0) bit y0 𝒯
    rwa [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  obtain ⟨l, r, k⟩ := terms 𝒯.q (Fintype.card Y) Fintype.card_pos
  have e : kap (Script.β 6 𝒯.q) 0 (Fintype.card Y) (1 / 2 ^ 256) =
      (Script.β 6 𝒯.q).Lam ^ 2 * (1 / 2 ^ 256) + kap (Script.β 6 𝒯.q) 0 (Fintype.card Y) 0 := by
    simp only [kap, Bg.res, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 256)]
    ring
  have z : (0 : ℝ) ≤ (𝒯.q + 15) ^ 3 / Fintype.card Y := by positivity
  obtain ⟨this, n⟩ := h.weights (y := (4 : ℕ)) (by norm_num) (by norm_num) 4 (B := 1.0274 * ((Script.β 6 𝒯.q).Lam ^ 2 * (0.934 / 2 ^ 130) +
    6 * (Script.β 6 𝒯.q).res 1 (Fintype.card Y))) (by rw [r]; positivity) le_rfl le_rfl le_rfl le_rfl
  rw [s, e, show LevPar.value _ 4 4 = 0 by simp [LevPar.value, Lv]] at b
  rw [r] at this b
  nlinarith [sq_nonneg (2 * 𝒯.q + 7 : ℝ)]
end SetW.Spend
