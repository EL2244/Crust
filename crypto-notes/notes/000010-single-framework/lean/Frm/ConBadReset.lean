import Frm.ConBadOne
import Frm.ConFinal
namespace Frm.Con.Bad
open Skel Skel.Dist Comp Classical Frm.Lss Lean.Grind Frm.Sig
open Frm.Mod (smul)

section
variable {Pt In N Im Rep Msg Sh Pb HX HY : Type} (L : LPrg Pt In N Im Rep Msg Sh Pb HX HY) (P : Pol Pt) (D : Dist (Pb × (Pt → Sh)))
  (uY : List HY)
abbrev ZQ (Pt In Rep HX : Type) := (Pt × Nat) ⊕ ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX))
abbrev ZC (Pt In Im Msg Sh Pb Rep HY : Type) := Unit ⊕ (LA Im Msg ⊕ (Option (Pb ⊕ Sh) ⊕ TC Pt In Rep HY))
noncomputable def clear (s : PS Pt In N Rep) (i : Pt) (a : Nat) : PS Pt In N Rep :=
  put s i ((s i).1, { (s i).2 with run := put (s i).2.run a none })
/-- The parties of real, with one more call: the adversary makes party i forget that its slot a is in use. -/
noncomputable def resettable : Res (SH Pt In HX) (SB Pb HY) (ZQ Pt In Rep HX) (ZC Pt In Im Msg Sh Pb Rep HY) where
  σ := RS Pt In N Rep Sh Pb HX HY
  init := (real L P D uY).init
  hon := (real L P D uY).hon
  adv s q := match q with
    | .inl (i, a) => .pure (.inl (), (clear s.1 i a, s.2))
    | .inr q => ((real L P D uY).adv s q).map fun r => (.inr r.1, r.2)
noncomputable def zS : Step (RS Pt In N Rep Sh Pb HX HY) (SH Pt In HX ⊕ ZQ Pt In Rep HX) (SB Pb HY ⊕ ZC Pt In Im Msg Sh Pb Rep HY) :=
  (resettable L P D uY).sys.step
theorem z_hon (u q G) : (zS L P D uY u (.inl q)).E G = ((real L P D uY).hon u q).E fun r => G (.inl r.1, r.2) :=
  sys_inl (resettable L P D uY) u q G
theorem z_adv (u q G) : (zS L P D uY u (.inr (.inr q))).E G = ((real L P D uY).adv u q).E fun r => G (.inr (.inr r.1), r.2) :=
  (sys_inr (resettable L P D uY) u _ G).trans (E_map (fun r : _ × RS Pt In N Rep Sh Pb HX HY => ((.inr r.1 : ZC Pt In Im Msg Sh Pb Rep HY), r.2))
    ((real L P D uY).adv u q) fun r => G (.inr r.1, r.2))
theorem z_reset (u i a G) : (zS L P D uY u (.inr (.inl (i, a)))).E G = G (.inr (.inl ()), (clear u.1 i a, u.2)) :=
  (sys_inr (resettable L P D uY) u _ G).trans (E_pure _ _)
theorem z_hash (s dl lg τ x G) : (zS L P D uY (s, (dl, (lg, τ))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (s, (dl, (lg, r.2)))) :=
  (z_hon _ _ _ _ _ _ _).trans ((r_hash L P D uY s dl _ x _).trans ((lo_R uY P _ _ _ _).trans (E_call _ _ _ _)))
theorem z_show (s k g lo j G) (c : P.cor j = true) : (zS L P D uY (s, ((some k, g), lo)) (.inr (.inr (.inr (.inl (.show j)))))).E G =
    G (.inr (.inr (.inr (.inl (some (.inr (k.2 j)))))), (s, ((some k, g), lo))) := by
  refine (z_adv _ _ _ _ _ _ _).trans ((r_deal L P D uY s _ lo _ _).trans ((E_pure _ _).trans ?_))
  simp only [c, if_true]; rfl
end

variable {K X Y In HX HY Pt : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (uY : List HY)
  (b : Y → List Pt → In → (Pt → Y × Y) → HX) (lam : List Pt → Pt → K)
abbrev ZT (Pt In X Y HX HY : Type) := Prog (SH Pt In HX ⊕ ZQ Pt In (Pt → Y × Y) HX)
  (SB Y HY ⊕ ZC Pt In (Y × Y) X X Y (Pt → Y × Y) HY) (Pt × In × Y × X)
/-- Read both hash values, get the answer of i on slot 0, and reset the slot. -/
def answer (i : Pt) (W : List Pt) (y : Y) (B : Pt → Y × Y) (m : In) (k : K → K → X → ZT Pt In X Y HX HY) : ZT Pt In X Y HX HY :=
  .ask (.inl (.hash (b y W m B))) fun h => match h with
    | .inl (.y h) => .ask (.inl (.hash (S.enc y (joint W B (S.chal h)) m))) fun g =>
      .ask (.inr (.inr (.inl (i, .begin 0 W m B)))) fun z => .ask (.inr (.inl (i, 0))) fun _ => match g, z with
        | .inl (.y g), .inr (.inr (.inl (.msg (some z)))) => k (S.chal h) (S.chal g) z
        | _, _ => Prog.fail
    | _ => Prog.fail
/-- Add the weighted shares of the corrupt parties in the list. -/
def gather (W : List Pt) : List Pt → (X → ZT Pt In X Y HX HY) → ZT Pt In X Y HX HY
  | [], k => k 0
  | j :: l, k => .ask (.inr (.inr (.inr (.inl (.show j))))) fun a => match a with
    | .inr (.inr (.inr (.inl (some (.inr x))))) => gather W l fun t => k (smul (lam W j) x + t)
    | _ => Prog.fail
/-- Sign m with the key x and the nonce 0. -/
def signWith (i : Pt) (y : Y) (m : In) (x : X) : ZT Pt In X Y HX HY :=
  .ask (.inl (.hash (S.enc y 0 m))) fun g => match g with | .inl (.y g) => .ret (i, m, 0, smul (S.chal g) x) | _ => Prog.fail
/-- Three answers of i on one slot give its weighted share, and with the shares of the corrupt members C the key, which then signs m. -/
def harvest (i : Pt) (C : List Pt) (m₁ m₂ m₃ m : In) (y : Y) (r : Y × Y) : ZT Pt In X Y HX HY :=
  answer S b i (i :: C) y (fun _ => r) m₁ fun ρ₁ c₁ z₁ => answer S b i (i :: C) y (fun _ => r) m₂ fun ρ₂ c₂ z₂ =>
  answer S b i (i :: C) y (fun _ => r) m₃ fun ρ₃ c₃ z₃ => gather lam (i :: C) C fun t =>
    signWith S i y m (solve3 (det3 ρ₁ ρ₂ ρ₃ c₁ c₂ c₃)⁻¹ ρ₁ ρ₂ ρ₃ z₁ z₂ z₃ + t)
def thrice (i : Pt) (C : List Pt) (m₁ m₂ m₃ m : In) : ZT Pt In X Y HX HY :=
  .ask (.inr (.inr (.inr (.inl .start)))) fun _ => .ask (.inr (.inr (.inr (.inl (.give i))))) fun _ =>
  .ask (.inl (.approve (i, m₁, none))) fun _ => .ask (.inl (.approve (i, m₂, none))) fun _ => .ask (.inl (.approve (i, m₃, none))) fun _ =>
  .ask (.inr (.inr (.inr (.inl .pub)))) fun y => .ask (.inr (.inr (.inl (i, .draw 0)))) fun r => match y, r with
    | .inr (.inr (.inr (.inl (some (.inl y))))), .inr (.inr (.inl (.img r))) => harvest S b lam i C m₁ m₂ m₃ m y r
    | _, _ => Prog.fail

variable (P : Pol Pt) (D : Dist (Y × (Pt → X)))
noncomputable def val (T : ZT Pt In X Y HX HY) (l : List (Appr Pt In)) (u : RS Pt In (X × X) (Pt → Y × Y) X Y HX HY) : Rat :=
  (((T.via Frm.note l).bind (Ev.last P true fun y => S.vf (Pt := Pt) (.key y))).run (zS (frost2 S b lam) P D uY) u).E won
def Ready (s : PS Pt In (X × X) (Pt → Y × Y)) (i : Pt) (l : List (Appr Pt In)) (n : X × X) : Prop :=
  (s i).1 = l ∧ (s i).2.slot 0 = some n ∧ (s i).2.run 0 = none

theorem answer_val {i W m l n s lg τ} {k : Y × (Pt → X)} (ci : P.cor i = false) (ok : P.ok W) (hi : i ∈ W) (ha : Approved l i W m)
    (r : Ready s i l n) (T) (V : HY → HY → Table HX HY → Rat)
    (hV : ∀ h g s' lg' τ', Ready s' i l n → V h g τ' ≤ val S uY b lam P D (T (S.chal h) (S.chal g)
      (n.1 + smul (S.chal h) n.2 + smul (S.chal g) (smul (lam W i) (k.2 i)))) l (s', ((some k, [i]), (lg', τ')))) :
    ((lazy uY τ (b k.1 W m fun _ => (S.φ n.1, S.φ n.2))).E fun h =>
      (lazy uY h.2 (S.enc k.1 (joint W (fun _ => (S.φ n.1, S.φ n.2)) (S.chal h.1)) m)).E fun g => V h.1 g.1 g.2) ≤
      val S uY b lam P D (answer S b i W k.1 (fun _ => (S.φ n.1, S.φ n.2)) m T) l (s, ((some k, [i]), (lg, τ))) := by
  refine le2 rfl ((E_ask _ _ _ _ _).trans (z_hash _ _ _ _ _ _ _ _ _ _)) (E_mono_supp fun h hh => ?_)
  refine le2 rfl ((E_ask _ _ _ _ _).trans (z_hash _ _ _ _ _ _ _ _ _ _)) (E_mono_supp fun g hg => ?_)
  refine le2 rfl ((E_ask _ _ _ _ _).trans ((z_adv _ _ _ _ _ _ _).trans ((r_act _ P D uY s (some k, [i]) _ i _ (k.1, k.2 i) _ (by simp [ci])
    (if_pos List.mem_cons_self)).trans ((act_begin S uY b lam P ((lazy_keep hg).2 _ _ (lazy_keep hh).1) r.2.1 r.2.2 ok hi (r.1 ▸ ha) rfl _).trans
      ((E_lazy_some (lazy_keep hg).1 _).trans ((E_ask _ _ _ _ _).trans (z_reset _ _ _ _ _ _ _ _))))))) ?_
  simp only [← Mod.mul_smul] at hV
  exact hV h.1 g.1 _ _ _ ⟨by simp only [clear, put_self, r.1], by simp only [clear, put_self, r.2.1], by simp only [clear, put_self]⟩
theorem gather_val {W C l s g lo} {k : Y × (Pt → X)} (hC : ∀ j ∈ C, P.cor j = true) (T) :
    val S uY b lam P D (gather lam W C T) l (s, ((some k, g), lo)) =
      val S uY b lam P D (T (msum K C fun j => smul (lam W j) (k.2 j))) l (s, ((some k, g), lo)) := by
  induction C generalizing T with
  | nil => rfl
  | cons j C ih =>
    exact (E_ask _ _ _ _ _).trans ((z_show _ _ _ _ _ _ _ _ _ _ (hC j List.mem_cons_self)).trans
      (ih (fun j h => hC j (List.mem_cons_of_mem _ h)) _))
theorem sign_val (hY : uY ≠ []) {i m l s lg τ x} {k : Y × (Pt → X)} (e : k.1 = S.φ x) (n : ¬ P.Signed true l m) :
    val S uY b lam P D (signWith S i k.1 m x) l (s, ((some k, [i]), (lg, τ))) = 1 := by
  refine (E_ask _ _ _ _ _).trans ((z_hash _ _ _ _ _ _ _ _ _ _).trans ((E_congr_supp fun g hg => ?_).trans (lazy_one uY hY τ (S.enc k.1 0 m))))
  refine (E_ask _ _ _ _ _).trans ((z_hon _ _ _ _ _ _ _).trans ((r_key _ P D uY _ _ _ _ _).trans ?_))
  rw [show held (some k, [i]) i = some (k.1, k.2 i) from if_pos List.mem_cons_self]
  refine (congrArg (fun T => (Prog.run _ T _).E _) (if_neg n)).trans ?_
  refine (vf_run S uY (fun τ => (_, (_, (_, τ)))) (z_hash _ P D uY _ _ _) _ _ _ _).trans ((E_lazy_some (lazy_keep hg).1 _).trans (ind_of ?_))
  show S.φ (smul (S.chal g.1) x) = 0 + smul (S.chal g.1) k.1
  rw [Sig.phi_smul, e, Mod.zero_add (K := K)]

theorem lazy_fresh {τ : Table HX HY} {x z : HX} {r} (h : (lazy uY τ x).Supp r) (e : look τ z = none) (n : x ≠ z) : look r.2 z = none := by
  unfold lazy at h
  split at h
  · rw [supp_pure h]; exact e
  · obtain ⟨y, -, rfl⟩ := supp_map h; simp only [look, if_neg n, e]
theorem miss (hY : uY ≠ []) {p : Rat} (hp : ∀ c : K, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ p) {τ : Table HX HY} {x : HX}
    (e : look τ x = none) (a : Rat) (c : K) {f} (hf : ∀ r, (lazy uY τ x).Supp r → a - ind (decide (S.chal r.1 = c)) ≤ f r) :
    a - p ≤ (lazy uY τ x).E f := by
  refine Rat.le_trans ?_ (E_mono_supp hf)
  rw [E_lazy_none e, E_sub, E_const, mass_unif hY]
  have := hp c; unfold Pr at this; grind
theorem floor (hY : uY ≠ []) {τ : Table HX HY} {x : HX} {a : Rat} {f} (hf : ∀ r, (lazy uY τ x).Supp r → a ≤ f r) : a ≤ (lazy uY τ x).E f := by
  refine Rat.le_trans (le_of_eq' ?_) (E_mono_supp hf)
  have := lazy_one uY hY τ x
  rw [E_const, show (lazy uY τ x).mass = 1 from this, Rat.one_mul]
theorem det_cases (ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ : K) : 1 - ind (decide (ρ₂ = ρ₁)) - ind (decide (c₃ = c₁ + (ρ₃ - ρ₁) * (c₂ - c₁) * (ρ₂ - ρ₁)⁻¹)) ≤
    ind (decide (det3 ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ ≠ 0)) := by
  by_cases a : ρ₂ = ρ₁ <;> by_cases e : c₃ = c₁ + (ρ₃ - ρ₁) * (c₂ - c₁) * (ρ₂ - ρ₁)⁻¹ <;> by_cases d : det3 ρ₁ ρ₂ ρ₃ c₁ c₂ c₃ ≠ 0 <;>
    simp only [a, e, d, ind, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> try grind
  all_goals (exfalso; unfold det3 at d; have := Field.mul_inv_cancel (show ρ₂ - ρ₁ ≠ 0 by grind); grind)

theorem harvest_val {i : Pt} {C : List Pt} {m₁ m₂ m₃ m : In} {p : Rat} {k : Y × (Pt → X)} {d : X × X} {s lg} (hY : uY ≠ [])
    (hk : k.1 = S.φ (msum K (i :: C) fun j => smul (lam (i :: C) j) (k.2 j)))
    (ok : P.ok (i :: C)) (ci : P.cor i = false) (hC : ∀ j ∈ C, P.cor j = true) (hh : ∀ W, P.ok W → ∃ k ∈ W, P.cor k = false)
    (n : [m₁, m₂, m₃, m].Nodup) (hp : ∀ c : K, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ p)
    (ie : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → m = m') (ib : ∀ y W B m m', b y W m B = b y W m' B → m = m')
    (sep : ∀ y W B m r m', b y W m B ≠ S.enc y r m')
    (r : Ready s i [(i, m₃, none), (i, m₂, none), (i, m₁, none)] d) :
    1 - 2 * p ≤ val S uY b lam P D (harvest S b lam i C m₁ m₂ m₃ m k.1 (S.φ d.1, S.φ d.2))
      [(i, m₃, none), (i, m₂, none), (i, m₁, none)] (s, ((some k, [i]), (lg, []))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at n
  have ns : ¬ P.Signed true [(i, m₃, none), (i, m₂, none), (i, m₁, none)] m := fun ⟨W, o, g⟩ => by
    obtain ⟨k, hk, ck⟩ := hh W o; have := g k hk ck; simp [Approved] at this; grind
  rw [msum_cons] at hk
  let pb := fun m => b k.1 (i :: C) m fun _ => (S.φ d.1, S.φ d.2)
  let pe := fun (h : HY) m => S.enc k.1 (joint (i :: C) (fun _ => (S.φ d.1, S.φ d.2)) (S.chal h)) m
  refine Rat.le_trans ?_ (answer_val S uY b lam P D (n := d) (l := [(i, m₃, none), (i, m₂, none), (i, m₁, none)]) ci ok List.mem_cons_self
    (.inl (by simp)) r _
    (fun h₁ g₁ τ₁ => (lazy uY τ₁ (pb m₂)).E fun h₂ => (lazy uY h₂.2 (pe h₂.1 m₂)).E fun g₂ => (lazy uY g₂.2 (pb m₃)).E fun h₃ =>
      (lazy uY h₃.2 (pe h₃.1 m₃)).E fun g₃ =>
        ind (decide (det3 (S.chal h₁) (S.chal h₂.1) (S.chal h₃.1) (S.chal g₁) (S.chal g₂.1) (S.chal g₃.1) ≠ 0)))
    fun h₁ g₁ s₁ _ τ₁ r₁ => answer_val S uY b lam P D ci ok List.mem_cons_self (.inl (by simp)) r₁ _
      (fun h₂ g₂ τ₂ => (lazy uY τ₂ (pb m₃)).E fun h₃ => (lazy uY h₃.2 (pe h₃.1 m₃)).E fun g₃ =>
        ind (decide (det3 (S.chal h₁) (S.chal h₂) (S.chal h₃.1) (S.chal g₁) (S.chal g₂) (S.chal g₃.1) ≠ 0)))
      fun h₂ g₂ s₂ _ τ₂ r₂ => answer_val S uY b lam P D ci ok List.mem_cons_self (.inl (by simp)) r₂ _
        (fun h₃ g₃ _ => ind (decide (det3 (S.chal h₁) (S.chal h₂) (S.chal h₃) (S.chal g₁) (S.chal g₂) (S.chal g₃) ≠ 0)))
        fun h₃ g₃ s₃ _ τ₃ r₃ => ?_)
  · refine floor uY hY fun h₁ a₁ => floor uY hY fun g₁ e₁ => ?_
    rw [show 1 - 2 * p = 1 - p - p by grind]
    refine miss S uY hY hp (lazy_fresh uY e₁ (lazy_fresh uY a₁ rfl fun z => n.1.1 (ib _ _ _ _ _ z)) (sep _ _ _ _ _ _).symm) _
      (S.chal h₁.1) fun h₂ a₂ => floor uY hY fun g₂ e₂ => floor uY hY fun h₃ a₃ => ?_
    rw [show ∀ x : Rat, 1 - p - x = 1 - x - p by grind]
    exact miss S uY hY hp (lazy_fresh uY a₃ (lazy_fresh uY e₂ (lazy_fresh uY a₂ (lazy_fresh uY e₁ (lazy_fresh uY a₁ rfl (sep _ _ _ _ _ _))
      fun z => n.1.2.1 (ie _ _ _ _ _ z)) (sep _ _ _ _ _ _)) fun z => n.2.1.1 (ie _ _ _ _ _ z)) (sep _ _ _ _ _ _)) _ _
      fun g₃ _ => det_cases _ _ _ _ _ _
  · rw [gather_val S uY b lam P D hC]
    by_cases z : det3 (S.chal h₁) (S.chal h₂) (S.chal h₃) (S.chal g₁) (S.chal g₂) (S.chal g₃) ≠ 0
    · rw [three_answers _ _ _ (by have := Field.mul_inv_cancel z; grind), sign_val S uY b lam P D hY hk ns]
      exact ind_le_one _
    · rw [decide_eq_false z]; exact E_nonneg _ fun _ => ind_nonneg _

/-- **A reset breaks FROST2.** If the adversary can reset one slot of the one honest member of an allowed set, it forges on an
input that no party approved, except with probability 2p, where p bounds the chance of each challenge. -/
theorem reset_forges {i : Pt} {C : List Pt} {m₁ m₂ m₃ m : In} {p : Rat} (hX : S.uX ≠ []) (hY : uY ≠ []) (hm : D.mass = 1)
    (hD : ∀ k, D.Supp k → k.1 = S.φ (msum K (i :: C) fun j => smul (lam (i :: C) j) (k.2 j)))
    (ok : P.ok (i :: C)) (ci : P.cor i = false) (hC : ∀ j ∈ C, P.cor j = true) (hh : ∀ W, P.ok W → ∃ k ∈ W, P.cor k = false)
    (n : [m₁, m₂, m₃, m].Nodup) (hp : ∀ c : K, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ p)
    (ie : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → m = m') (ib : ∀ y W B m m', b y W m B = b y W m' B → m = m')
    (sep : ∀ y W B m r m', b y W m B ≠ S.enc y r m') :
    1 - 2 * p ≤ forge P true (fun y => S.vf (Pt := Pt) (.key y)) (resettable (frost2 S b lam) P D uY) (thrice S b lam i C m₁ m₂ m₃ m) := by
  unfold forge Pr
  rw [Ev.game_last]
  refine le2 rfl ((E_out _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))))))) ?_
  show _ ≤ val S uY b lam P D (thrice S b lam i C m₁ m₂ m₃ m) [] (fun _ => ([], {}), ((none, []), ([], [])))
  refine le2 (show _ = D.E fun _ => 1 - 2 * p by rw [E_const, hm, Rat.one_mul]) ((E_ask _ _ _ _ _).trans ((z_adv _ _ _ _ _ _ _).trans
    ((r_deal _ P D uY _ (none, []) _ .start _).trans
      (E_map (fun k => ((none : Option (Y ⊕ X)), ((some k, []) : DS Pt Y X))) D _)))) (E_mono_supp fun k hk => ?_)
  refine le2 rfl ((E_ask _ _ _ _ _).trans ((z_adv _ _ _ _ _ _ _).trans ((r_deal _ P D uY _ (some k, []) _ (.give i) _).trans (E_pure _ _)))) ?_
  iterate 3 (refine le2 rfl ((E_ask _ _ _ _ _).trans ((z_hon _ _ _ _ _ _ _).trans (r_appr _ P D uY _ _ _ _ _))) ?_; dsimp only)
  refine le2 rfl ((E_ask _ _ _ _ _).trans ((z_adv _ _ _ _ _ _ _).trans ((r_deal _ P D uY _ (some k, [i]) _ .pub _).trans (E_pure _ _)))) ?_
  refine le2 (show _ = (frost2 S b lam).law.E fun _ => 1 - 2 * p by
      rw [E_const, show (frost2 S b lam).law.mass = 1 from law_mass S b lam hX, Rat.one_mul])
    ((E_ask _ _ _ _ _).trans ((z_adv _ _ _ _ _ _ _).trans ((r_act _ P D uY _ (some k, [i]) _ i _ (k.1, k.2 i) _ (by simp [ci])
      (if_pos List.mem_cons_self)).trans (act_draw uY _ P (by simp only [put_self]) _ _)))) (E_mono _ fun d => ?_)
  exact harvest_val S uY b lam P D hY (hD k hk) ok ci hC hh n hp ie ib sep
    ⟨by simp only [put_self], by simp only [put_self], by simp only [put_self]⟩

end Frm.Con.Bad
