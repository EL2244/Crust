import HashSignerSecurity.PublicCells
import HashSignerSecurity.BinomialMeans
/-! The finite types, the split of a digest, and the signature scheme as an abstract signer. -/
open Classical
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds
open ChainSigSet (bitsOf)
open WordSigSet (L lo draw zb cut flat_inj)
noncomputable instance : Fintype K := .ofEquiv _ BitVec.equivFin.toEquiv.symm
theorem card_K : Fintype.card K = 2 ^ 64 := (Fintype.ofEquiv_card _).trans (Fintype.card_fin _)
def join : L K × K ≃ Dg := ⟨fun r => ⟨r.1.1, r.1.2.1, r.1.2.2, r.2⟩, fun y => (lo y, y.d), fun _ => rfl, fun _ => rfl⟩
noncomputable instance : Fintype Dg := .ofEquiv _ join
theorem card_L : Fintype.card (L K) = 2 ^ 192 := by simp [card_K]
theorem card_D : Fintype.card Dg = 2 ^ 256 := (Fintype.ofEquiv_card _).trans (by simp [card_K])
/-- the words of one chunk after the first block -/
abbrev Pt := {w : List K // w.length ≤ 120}
def pt (w : List K) : Pt := ⟨w.take 120, List.length_take_le ..⟩
noncomputable instance : Fintype Pt := (List.finite_length_le K 120).fintype
variable (c : Cf) (S : WordSigSet.Set) [F : Fact (Fit S)]
abbrev AdF := {T // ok S T}
abbrev ScF := {s // ok S (leafA s)}
theorem pt_enc {T M} (o : ok S T) (n : M.length = (kids S T).length) : (pt (enc c T M)).1 = enc c T M := List.take_of_length_le (dec_enc F.out o n).2.1
noncomputable instance : Fintype (AdF S) := .ofInjective (fun T => pt (enc realC T.1 ((kids S T.1).map fun _ => (0, 0, 0)))) fun T U e => Subtype.ext <| by
  have := congrArg (dec realC S ·.1) e
  simpa only [pt_enc realC S T.2 (List.length_map _), pt_enc realC S U.2 (List.length_map _), (dec_enc F.out T.2 (List.length_map _)).1, (dec_enc F.out U.2 (List.length_map _)).1] using this
noncomputable instance : Fintype (ScF S) := .ofInjective (fun s => (⟨_, s.2⟩ : AdF S)) fun ⟨s, _⟩ ⟨t, _⟩ e => by cases s <;> cases t <;> cases congrArg Subtype.val e <;> rfl
abbrev Dig := K × (Fin S.k → Fin S.a → Bool)
abbrev Zs := (Fin (256 - S.k * S.a) → Bool) × L K
def sp (y : Out) : Dig S × Zs S := let f := (draw S y).2; ((y.1.a, fun i j => f.getD (i * S.a + j) false), (fun n => f.getD (S.k * S.a + n) false, y.2.b, y.2.c, y.2.d))
theorem sp_bij : Function.Bijective (sp S) := by
  have := F.out.fb; have := F.out.a
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩
  · simp only [sp, Prod.mk.injEq] at e
    have b : ∀ {x y}, bitsOf x = bitsOf y → x = y := fun e => BitVec.eq_of_getLsbD_eq fun i h => by simpa [bitsOf, h] using congrArg (·[i]?) e
    have l : ∀ x y, (bitsOf x).length = (bitsOf y).length := by simp [bitsOf]
    have f : (draw S x).2 = (draw S y).2 := List.ext_getElem (by simp [draw_len F.out]) fun n p q => by
      rw [List.getElem_eq_getD false, List.getElem_eq_getD false]; rw [(draw_len F.out x).2] at p
      by_cases h : n < S.k * S.a
      · have := congrFun (congrFun e.1.2 ⟨n / S.a, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩) ⟨n % S.a, Nat.mod_lt _ (by omega)⟩
        rwa [Nat.div_add_mod'] at this
      · have := congrFun e.2.1 ⟨n - S.k * S.a, by omega⟩
        rwa [Nat.add_sub_cancel' (by omega)] at this
    have f := List.append_inj f (l ..); have g := List.append_inj f.2 (l ..); have h := List.append_inj g.2 (l ..)
    exact Prod.ext (D.ext e.1.1 (b f.1) (b g.1) (b h.1)) (D.ext (b (List.append_inj h.2 (l ..)).1) e.2.2.1 e.2.2.2.1 e.2.2.2.2)
  · simp only [Fintype.card_prod, card_D, card_K, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm S.a]; exact congrArg (2 ^ ·) (by omega)
noncomputable def spE : Out ≃ Dig S × Zs S := .ofBijective _ (sp_bij S)
def ixb (D : Dig S) : List Bool := (bitsOf D.1).take S.hs.sum
def lvD (D : Dig S) (i : ℕ) : List Bool := if h : i < S.k then List.ofFn (D.2 ⟨i, h⟩) else []
def zeroZ (z : Zs S) : Prop := ∀ n, n.1 < S.z → z.1 n = false
theorem lv_sp (y) {i} (h : i < S.k) : lv S.a (draw S y).2 i = lvD S (sp S y).1 i := by
  have := F.out.fb; have := (draw_len F.out y).2; have := Nat.mul_le_mul_right S.a h; rw [Nat.succ_mul] at this
  rw [lvD, dif_pos h]; exact List.ext_getElem (by simp [lv]; omega) fun j p q => by simp at q; simp [lv, sp, List.getElem?_eq_getElem (show i * S.a + j < (draw S y).2.length by omega)]
theorem zero_sp (y) : zero S y = decide (zeroZ S (sp S y).2) := by
  have := F.out.fb; have := (draw_len F.out y).2
  rw [Bool.eq_iff_iff, decide_eq_true_eq, zero, List.all_eq_true, List.forall_mem_iff_forall_getElem]
  simp only [zb, zeroZ, sp, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, Bool.not_eq_true']
  simp only [List.getElem_eq_getD false]
  exact ⟨fun h n a => h n (by omega), fun h n a => h ⟨n, by omega⟩ (by simp; omega)⟩
abbrev ty (U : Type) : Ty := ⟨U, Dg, Dg, Dg, Fin (2 ^ 16), Dg, L K, K, Pt, AdF S, ScF S, L K, Dg, Dig S, Zs S⟩
def valC : AdF S ⊕ ScF S → Ce := Sum.map Subtype.val Subtype.val
def liftC : (x : Ce) → okC S x → AdF S ⊕ ScF S | .inl T, h => .inl ⟨T, h⟩ | .inr s, h => .inr ⟨s, h⟩
def kidsF (T : AdF S) : List (AdF S ⊕ ScF S) := (kids S T.1).attach.map fun x => liftC S x.1 ((kid_cases x.2).2.1 F.out T.2)
noncomputable def code (T : Addr) : AdF S := if h : ok S T then ⟨T, h⟩ else ⟨top S, ok_top F.out⟩
noncomputable def ext (Z : ScF S → L K) (s : Sc) : L K := if h : ok S (leafA s) then Z ⟨s, h⟩ else (0, 0, 0)
def tp (T : Fin (2 ^ 16) → L K) (t : K) : L K × K := (T (.ofNat _ (t.toNat / 256)), (t &&& 255) <<< (32 : ℕ))
variable {S}
theorem kidsF_val (T) : (kidsF S T).map (valC S) = kids S T.1 := by
  have : ∀ x h, valC S (liftC S x h) = x := fun x _ => by cases x <;> rfl
  simp only [kidsF, List.map_map, Function.comp_def, this]; exact List.attach_map_subtype_val _
omit F in
theorem valC_inj : Function.Injective (valC S) := Function.Injective.sumMap Subtype.val_injective Subtype.val_injective
theorem mem_kidsF {T x} : x ∈ kidsF S T ↔ valC S x ∈ kids S T.1 := by rw [← kidsF_val, List.mem_map_of_injective valC_inj]
theorem kidsF_one {T x} (h : kids S T.1 = [valC S x]) : kidsF S T = [x] := List.map_injective_iff.2 valC_inj (by rw [kidsF_val, h]; rfl)
theorem code_ok {T} (h : ok S T) : code S T = ⟨T, h⟩ := dif_pos h
theorem pub_code {V : Addr → Dg} {T} (h : ¬ hid S V (.inl T)) : ¬ hid S V (.inl (code S T).1) := by unfold code; split; exact h; exact id
theorem up_ch {V l b i p} (o : ok S (.ch l b i p)) (h : dgt S V l b i ≤ p) : ∃ x ∈ kidsF S ⟨_, o⟩, hid S V (valC S x) ∧ ∀ s, x = .inr s → ¬ ∃ ib i b, s.1 = .fs ib i b := by
  obtain ⟨x, m, e⟩ := List.mem_map.1 (show xc l b i (p + 1) ∈ (kidsF S ⟨_, o⟩).map (valC S) by rw [kidsF_val]; exact .head _)
  refine ⟨x, m, e ▸ (hid_xc o.2.2.2).2 (by omega), ?_⟩
  rintro s rfl ⟨_, _, _, z⟩; unfold xc at e; split at e <;> simp [valC, z] at e
variable (S) in
noncomputable def abs (U : Type) : AbsDig (ty S U) where
  tr := lo
  kids := kidsF S
  rank T := rank S T.1
  rank_lt _ _ h := (kid_cases (mem_kidsF.1 h)).1 _ rfl
  top := ⟨top S, ok_top F.out⟩
  hid V x := hid S (V ∘ code S) (valC S x)
  hit V T := hit S (V ∘ code S) T.1
  isF s := ∃ ib i b, s.1 = .fs ib i b
  sel D := {s | ∃ i < S.k, s.1 = .fs (ixb S D) i (lvD S D i)}
  leaf s := ⟨_, s.2⟩
  zero := zeroZ S
  pick T f := (ChainSigSet.grind (fun t => decide (zeroZ S (f (tp T t)))) (2 ^ 24) 0).map (tp T)
  pick_own _ _ _ h := have ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; ⟨_, congrArg (·.1) e.symm⟩
  pick_congr T f g h := by rw [show (fun t => decide (zeroZ S (f (tp T t)))) = fun t => decide (zeroZ S (g (tp T t))) from funext fun t => by rw [tp, h]]
  sel_F _ _ h := have ⟨_, _, e⟩ := h; ⟨_, _, _, e⟩
  leaf_kids := by rintro ⟨s, _⟩ ⟨_, _, _, rfl⟩; exact kidsF_one rfl
  hid_F := by rintro _ ⟨s, _⟩ ⟨_, _, _, rfl⟩; trivial
  hid_single V T x a b := kidsF_one (by rcases (kid_cases (mem_kidsF.1 a)).2.2 _ b with ⟨_, _, _, _, e, f⟩ | ⟨_, _, _, e, f⟩ <;> rw [e, f] <;> rfl)
  hid_up := by
    rintro V ⟨_ | _ | _ | _ | _ | _, o⟩ h <;> first | exact up_ch o (Nat.le_of_lt h.1) | exact h.elim
  hid_congr V V' h := by
    have := (gs_congr (V := V ∘ code S) (V' := V' ∘ code S) fun T a => h _ (pub_code a)).2
    funext x; rcases valC S x with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [hid, this]
  hit_congr V V' T h n := by
    have a : ∀ T, ¬ hid S (V ∘ code S) (.inl T) → (V' ∘ code S) T = (V ∘ code S) T := fun T a => h _ (pub_code a)
    have b := a _ n; have d := fun l b t => a (.dg l b t) id
    funext o; revert b; rcases T.1 with _ | _ | _ | _ | _ | _ <;> intro b <;> simp only [hit, b, d, gs_congr a]
  top_open V x a b := by rcases (kid_cases (mem_kidsF.1 a)).2.2 _ b with ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;> cases e
  hit_top V o := by
    have : (V ∘ code S) (top S) = V ⟨_, ok_top F.out⟩ := congrArg V (code_ok _)
    exact ⟨fun h => (h.1 rfl).trans this, fun h => ⟨fun _ => h.trans this.symm, congrArg lo (h.trans this.symm)⟩⟩
  hit_edge := by
    rintro V ⟨T, o⟩ x y a b
    rcases (kid_cases (mem_kidsF.1 a)).2.2 _ b with ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;> cases e <;> simp [hit, top, code_ok o]
theorem msg_val {U} (V Z) (T : AdF S) : (abs S U).msg V Z T = ms S (V ∘ code S) (ext S Z) T.1 := by
  rw [ms, ← kidsF_val, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | inl T => exact congrArg (fun T => lo (V T)) (code_ok T.2).symm
  | inr s => exact (show ext S Z s.1 = Z s from dif_pos s.2).symm
theorem kids_len {U} (T : AdF S) : ((abs S U).kids T).length = (kids S T.1).length := by rw [← kidsF_val, List.length_map]; rfl
variable (S) in
def mkF (T : AdF S) (M : List (L K)) : Pt := pt (enc c T.1 M)
theorem mk_inj {U} : MkInj (abs S U) (mkF c S) := fun T M M' a b e => by
  have e := congrArg (·.1) e; simp only [mkF, pt_enc c S T.2 (a.trans (kids_len T)), pt_enc c S T.2 (b.trans (kids_len T))] at e
  exact flat_inj (List.append_cancel_right (List.cons.inj (List.cons.inj e).2).2)
omit F in
/-- f and r together name the point -/
theorem pr_fib {Ω A B : Type} [Fintype Ω] [Fintype B] (f : Ω → A) (r : Ω → B) (h : ∀ x y, f x = f y → r x = r y → x = y) (a) : pr (fun x => f x = a) ≤ crd B / crd Ω := by
  rw [pr_card]; refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn r (fun _ _ => Finset.mem_univ _) fun x p y q => h x y ?_)) (Nat.cast_nonneg _)
  exact (Finset.mem_filter.1 p).2.trans (Finset.mem_filter.1 q).2.symm
omit F in
theorem pr_lo (x) : pr (fun o : Dg => lo o = x) ≤ 1 / crd (L K) :=
  (pr_fib lo (·.d) (fun _ _ a b => join.symm.injective (Prod.ext a b)) x).trans (by simp only [crd, card_K, card_L, card_D]; norm_num)
theorem pr_cut (x) : pr (fun o : Dg => cut S.v o = x) ≤ 1 / 2 ^ (2 * (S.v - 1)) := by
  have := F.out.v
  refine (pr_fib (cut S.v) (fun o => ((fun n : Fin (64 - 2 * (S.v - 65)) => o.c.getLsbD (2 * (S.v - 65) + n)), o.d)) (fun x y a b => ?_) x).trans (le_of_eq ?_)
  · simp only [cut, D.mk.injEq, Prod.mk.injEq] at a b
    have m : ∀ i < S.v - 65, (WordSigSet.mk S.v).getLsbD i = true := fun i h => by simp [WordSigSet.mk, n64, BitVec.getLsbD_ofNat, h]; omega
    refine D.ext a.1 a.2.1 (BitVec.eq_of_getLsbD_eq fun i h => ?_) b.2
    by_cases p : i < S.v - 65
    · simpa [m i p] using congrArg (·.getLsbD i) a.2.2.1
    · by_cases q : i < 2 * (S.v - 65)
      · simpa [m (i - (S.v - 65)) (by omega), Nat.add_sub_cancel' (Nat.le_of_not_lt p)] using congrArg (·.getLsbD (i - (S.v - 65))) a.2.2.2
      · simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt q)] using congrFun b.1 ⟨i - 2 * (S.v - 65), by omega⟩
  · simp only [crd, Fintype.card_prod, card_K, card_D, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num, ← pow_add, ← pow_add, show 64 - 2 * (S.v - 65) + 64 + 2 * (S.v - 1) = 256 by omega]; norm_num
theorem pr_hit (V T) : pr (hit S V T) ≤ max (1 / crd (L K)) (1 / 2 ^ (2 * (S.v - 1))) := by
  rcases T with _ | _ | _ | ⟨l, b, t⟩ | _ | _
  all_goals try exact ((pr_mono fun o h => h.2).trans (pr_lo _)).trans (le_max_left _ _)
  exact ((pr_mono fun o ⟨_, a, h⟩ => by rw [a]; exact h).trans (pr_cut (cut S.v (V (.dg l b ((gs S V l b).getD t)))))).trans (le_max_right _ _)
theorem pr_zero : pr (zeroZ S) ≤ 1 / 2 ^ S.z := by
  have := F.out.fb
  refine (pr_mono fun z h => ?_).trans ((pr_fib (fun z : Zs S => fun n : Fin S.z => z.1 ⟨n, by omega⟩) (fun z => ((fun n : Fin (256 - S.k * S.a - S.z) => z.1 ⟨S.z + n, by omega⟩), z.2)) (fun x y a b => ?_) fun _ => false).trans (le_of_eq ?_))
  · exact funext fun n => h _ n.2
  · refine Prod.ext (funext fun n => ?_) (congrArg (·.2) b)
    by_cases p : n.1 < S.z
    · exact congrFun a ⟨n, p⟩
    · simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt p)] using congrFun (congrArg (·.1) b) ⟨n - S.z, by omega⟩
  · simp only [crd, Fintype.card_prod (Fin _ → Bool), Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
end QuantumVerifier
