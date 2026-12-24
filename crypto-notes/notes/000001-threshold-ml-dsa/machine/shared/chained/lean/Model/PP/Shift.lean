import Model.PP.Lay
import Model.PE.OnW
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open E2E.PE (Amt Sh Quiet mem_hon)

section Deal
variable {F : Type} [Field F]
/-- The amount on the stream of dealer a for receiver b in dealing ι: value number n moves by the polynomial δ n. -/
def dAmt (pt : Id → F) (G H0 : List Id) (u : Nat → Id → F) (wd : Nat) (δ : Nat → F → F) (a b : Id) (ι : Nat) : F :=
  if b ∈ G then spread H0 u (fun k => δ (wd * ι + k) (pt b)) a else 0
variable {pt : Id → F} {S G H0 : List Id} {u : Nat → Id → F} {dg wd N : Nat} {δ : Nat → F → F}
theorem dAmt_zero {C : Id → Bool} (hH : ∀ a ∈ H0, C a = false) (hz : ∀ n, ∀ b ∈ G, C b = true → δ n (pt b) = 0) {a b : Id}
    (x : C a = true ∨ C b = true) (ι : Nat) : dAmt pt G H0 u wd δ a b ι = 0 := by
  unfold dAmt; split
  · rename_i hb
    rcases x with x | x
    · exact spread_out (H := H0) (fun _ y => y) u _ fun y => by rw [hH a y] at x; cases x
    · exact spread_zero H0 u (fun _ _ => hz _ b hb x) a
  · rfl
variable (hG : Distinct pt G) (ho : ∀ ι, Open G (openSet G dg ι) dg) (hδ : ∀ n, IsPoly (dg + 1) (δ n))
  {st st' : Id → Id → Nat → F} {i : Id} (hs : ∀ a b ι, ι < N → a = i ∨ b = i → st' a b ι = st a b ι + dAmt pt G H0 u wd δ a b ι)
include hG ho hδ hs
theorem dealPoly_sh {ι : Nat} (hι : ι < N) (x : F) : dealPoly pt G (openSet G dg ι) i (fun j => st' i j ι) x
    = dealPoly pt G (openSet G dg ι) i (fun j => st i j ι) x + spread H0 u (fun k => δ (wd * ι + k) x) i := by
  rw [show (fun j => st' i j ι) = fun j => st i j ι + if j ∈ G then spread H0 u (fun k => δ (wd * ι + k) (pt j)) i else 0 from
    funext fun j => hs i j ι hι (.inl rfl)]
  exact dealPoly_move hG (ho ι) i _ (D := fun x => spread H0 u (fun k => δ (wd * ι + k) x) i)
    (spread_isPoly H0 u (fun _ _ => hδ _) i) x
theorem corrs_sh {cnt : Nat} (hc : Index.cdiv cnt wd ≤ N) : corrs pt G dg wd cnt st' i = corrs pt G dg wd cnt st i := by
  unfold corrs
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun j _ => List.map_congr_left fun ι hι => ?_)
  have m := List.mem_filter.1 hι
  have l : ι < N := Nat.lt_of_lt_of_le (List.mem_range.1 m.1) hc
  have hj : j ∈ G := (ho ι).sub (corrSet_sub _ _ _ (of_decide_eq_true m.2))
  show dealPoly pt G _ i (fun j => st' i j ι) (pt j) - st' i j ι = dealPoly pt G _ i (fun j => st i j ι) (pt j) - st i j ι
  rw [dealPoly_sh hG ho hδ hs l, hs i j ι l (.inl rfl), dAmt, if_pos hj]; grind
theorem pshare_sh (hS : S.Nodup) (h0 : H0.Nodup) (hs0 : H0 ⊆ S) (hu : VInv pt H0 u) (hw : H0.length = wd) (hp : 0 < wd)
    (iS : i ∈ S) (iG : i ∈ G) (cnt : Nat) (got : List F) {n : Nat} (hn : n / wd < N) :
    pshare pt S G dg wd cnt st' got i n = pshare pt S G dg wd cnt st got i n + δ n (pt i) := by
  have e := spread_sum hS h0 hs0 hu (fun k => δ (wd * (n / wd) + k) (pt i)) (h := n % wd) (by rw [hw]; exact Nat.mod_lt _ hp)
  rw [lsum_split_at hS iS, Nat.div_add_mod] at e
  unfold pshare Packed.share
  show pt i ^ _ * dealPoly pt G _ i (fun j => st' i j (n / wd)) (pt i) + lsum _ (fun a => pt a ^ _ * st' a i (n / wd)) + _
    = pt i ^ _ * dealPoly pt G _ i (fun j => st i j (n / wd)) (pt i) + lsum _ (fun a => pt a ^ _ * st a i (n / wd)) + _ + _
  rw [dealPoly_sh hG ho hδ hs hn, ← e, lsum_congr (g := fun a => pt a ^ (n % wd) * st a i (n / wd) +
    pt a ^ (n % wd) * spread H0 u (fun k => δ (wd * (n / wd) + k) (pt i)) a) fun a _ => by
      rw [hs a i _ hn (.inr rfl), dAmt, if_pos iG]; grind, lsum_add]
  grind
end Deal

section
variable (R : Par)
/-- wd honest dealers, and an inverse of their Vandermonde matrix. -/
def HW : List Id := (R.hon R.places).take R.task.wd
noncomputable def vin {F : Type} [Field F] (pt : Id → F) : Nat → Id → F :=
  if h : ∃ u, VInv pt (HW R) u then choose h else fun _ _ => 0
/-- The polynomial with the values z on the honest places and 0 on the others. -/
noncomputable def extP (z : Id → FP) : FP → FP := (R.lay []).X.ext (R.hon R.places) z
/-- Moves of the values of deals 0 and 1, of the honest values of the masks, and amounts on show pads. -/
noncomputable def amtP (δS δW : Nat → FP → FP) (Δz : Nat → Id → FP) (pd : Fin 34 → Id → Id → Nat → FP) : Amt FP := fun l a b n =>
  if n < 2 ^ 22 then match l with
    | .inl (false, false) => dAmt ptP R.places (HW R) (vin R ptP) R.task.wd δS a b n
    | .inl (false, true) => dAmt ptP R.S (HW R) (vin R ptP) R.task.wd δW a b n
    | .inl (true, false) => dAmt ptP R.places (HW R) (vin R ptP) R.task.wd (fun m => extP R (Δz m)) a b n
    | .inl (true, true) => 0
    | .inr x => pd x a b n
  else 0
noncomputable def amtQ (δQ : Nat → Fq → Fq) : Amt Fq := fun l a b n =>
  if n < 2 ^ 22 ∧ l = .point true then dAmt ptQ R.S (HW R) (vin R ptQ) R.task.wd δQ a b n else 0
def toA (δS δW : Nat → FP → FP) : A R.task → Nat → FP → FP
  | .inl x, k => δS (R.task.wd * x + k) | .inr x, k => δW (R.task.wd * x + k)
structure AdmP (δS δW : Nat → FP → FP) (Δz : Nat → Id → FP) : Prop where
  pS : ∀ n, IsPoly (R.task.fb + 1) (δS n)
  pW : ∀ n, IsPoly (R.f + 1) (δW n)
  zS : ∀ n, ∀ b ∈ R.places, R.C b = true → δS n (ptP b) = 0
  zW : ∀ n, ∀ b ∈ R.S, R.C b = true → δW n (ptP b) = 0
  tgt : ∀ (d : D R.task) k, k < R.task.wd → ∀ g, g < R.kap →
    (R.lay []).X.slotSum (R.hon R.places) (Δz (R.task.wd * d + k)) g = (R.lay []).X.T d g fun a => toA R δS δW a k

variable {R} (h : R.Ok) (k : R.pk)
include h k
theorem HW_facts : (HW R).Nodup ∧ HW R ⊆ R.hon R.places ∧ (HW R).length = R.task.wd ∧ ∀ a ∈ HW R, R.C a = false :=
  ⟨((pl_nodup h k).filter _).sublist (List.take_sublist _ _), List.take_subset _ _,
    by unfold HW; rw [List.length_take]; have := hon_sizes h k; omega,
    fun a x => (mem_hon.1 (List.take_subset _ _ x)).2⟩
omit h k in
theorem hon_sub {l : List Id} : R.hon l ⊆ l := fun _ x => (mem_hon.1 x).1
theorem vin_spec {F : Type} [Field F] {pt : Id → F} (hd : Distinct pt R.places) : VInv pt (HW R) (vin R pt) := by
  have e := exists_vinv (hd.subset (HW_facts h k).1 fun _ x => hon_sub ((HW_facts h k).2.1 x))
  unfold vin; rw [dif_pos e]; exact choose_spec e
theorem G_inr (cs : List Common) (x) : (R.lay cs).X.G (.inr x) = R.S := by
  show R.places.take R.task.w = R.S
  rw [(task_eq h k).2.2.2.2, take_w]
theorem extP_pt (z : Id → FP) {j : Id} (hj : j ∈ R.places) : extP R z (ptP j) = if j ∈ R.hon R.places then z j else 0 :=
  Sys.ext_pt (X_ok h k []) _ z hj
omit h k in
theorem slotSum_eq (H : List Id) (z : Id → FP) (g : Nat) :
    (R.lay []).X.slotSum H z g = lsum H fun j => lag ptP R.places j (slP g) * z j := rfl
theorem slot_fill (x : Nat → FP) {g : Nat} (hg : g < R.kap) :
    (R.lay []).X.slotSum (R.hon R.places) ((R.lay []).X.fill (R.hon R.places) x) g = x g := by
  have nH : (R.hon R.places).Nodup := (pl_nodup h k).filter _
  have κ := (task_eq h k).2.2.1
  refine Sys.slotSum_fill (X_ok h k []) nH hon_sub ?_ _ (show g < R.task.κ by rw [κ]; exact hg)
  have l := length_filter_not_mem (pl_nodup h k) nH hon_sub
  have := hon_len' h k (pl_nodup h k) fun _ x => x
  have := fb_eq h k
  show (R.places.filter _).length + R.task.κ ≤ R.places.length
  omega

variable {δS δW : Nat → FP → FP} {Δz : Nat → Id → FP} {pd : Fin 34 → Id → Id → Nat → FP} (hA : AdmP R δS δW Δz)
include hA
theorem amtP_quiet (hp : ∀ x a b n, R.C a = true ∨ R.C b = true → pd x a b n = 0) : Quiet R.C (amtP R δS δW Δz pd) := by
  intro l a b n x
  unfold amtP
  split
  · have y : R.C a = true ∨ R.C b = true := by rcases x with x | x | x; exact .inl x; exact .inr x; omega
    have H := (HW_facts h k).2.2.2
    split
    · exact dAmt_zero H hA.zS y n
    · exact dAmt_zero H hA.zW y n
    · exact dAmt_zero H (fun m b hb hc => by
        rw [extP_pt h k _ hb, if_neg fun z => by rw [(mem_hon.1 z).2] at hc; cases hc]) y n
    · rfl
    · exact hp _ a b n y
  · rfl
theorem adm : Sys.Adm (R.lay []).X (R.hon R.places) (HW R).length (toA R δS δW) fun d k => Δz (R.task.wd * d + k) := by
  rw [(HW_facts h k).2.2.1]
  have nc : ∀ {j}, j ∈ R.places → j ∉ R.hon R.places → R.C j = true := fun hj hn => by
    cases e : R.C _; exact absurd (mem_hon.2 ⟨hj, e⟩) hn; rfl
  refine ⟨fun a y _ => ?_, fun a y _ j hj hn => ?_, fun d y hy g hg => hA.tgt d y hy g ((task_eq h k).2.2.1 ▸ hg)⟩
  · cases a with
    | inl x => exact hA.pS _
    | inr x => show IsPoly (R.task.f + 1) _; rw [(task_eq h k).2.1]; exact hA.pW _
  · cases a with
    | inl x => exact hA.zS _ j hj (nc hj hn)
    | inr x => rw [G_inr h k] at hj; exact hA.zW _ j hj (nc (S_sub hj) hn)

variable {v v' : View} {i : Id} (hs : Sh PE.IsDeal i (amtP R δS δW Δz pd) v.s.p v'.s.p)
include hs
theorem sh_at (l : Bool × Bool) {a b : Id} {n : Nat} (x : a = i ∨ b = i) :
    v'.s.p (.inl l) a b n = v.s.p (.inl l) a b n + amtP R δS δW Δz pd (.inl l) a b n := by
  rw [hs _ ⟨l, rfl⟩, if_pos x]
theorem p_at0 (a b : Id) (ι : Nat) (hι : ι < 2 ^ 22) (x : a = i ∨ b = i) : v'.s.p (.point false) a b ι
    = v.s.p (.point false) a b ι + dAmt ptP R.places (HW R) (vin R ptP) R.task.wd δS a b ι := by
  have := sh_at h k hA hs (false, false) (n := ι) x
  simp only [amtP, if_pos hι] at this; exact this
theorem p_at1 (a b : Id) (ι : Nat) (hι : ι < 2 ^ 22) (x : a = i ∨ b = i) : v'.s.p (.point true) a b ι
    = v.s.p (.point true) a b ι + dAmt ptP R.S (HW R) (vin R ptP) R.task.wd δW a b ι := by
  have := sh_at h k hA hs (false, true) (n := ι) x
  simp only [amtP, if_pos hι] at this; exact this
theorem onS_sh (hi : i ∈ R.places) (tr : List Reply) {n : Nat} (hn : n < nS R.task + 8) :
    R.onS v' i tr n = R.onS v i tr n + match Layout.srcN R.task n with | some m => δS m (ptP i) | none => 0 := by
  have b := bounds h k
  have W := HW_facts h k
  cases e : Layout.srcN R.task n with
  | none => simp only [Par.onS, e]; grind
  | some m =>
    have hm : m < R.task.n0 := by
      have := n0_eq R.task
      unfold Layout.srcN Lay.base at e
      split at e
      · cases e; omega
      · split at e <;> cases e; omega
    simp only [Par.onS, e]
    exact pshare_sh (N := 2 ^ 22) (sepP h k).party (openS h k) hA.pS (p_at0 h k hA hs) (pl_nodup h k) W.1
      (fun _ x => hon_sub (W.2.1 x)) (vin_spec h k (sepP h k).party) W.2.2.1 R.task.wd_pos hi hi _ _
      (Nat.lt_of_le_of_lt (Nat.div_le_self m _) (by omega))
theorem onW_sh (hi : i ∈ R.S) (tr : List Reply) {n : Nat} (hn : n < nW R.task + 8) :
    R.onW v' i tr n = R.onW v i tr n + match Layout.srcWN R.task n with | some m => δW m (ptP i) | none => 0 := by
  have b := bounds h k
  have W := HW_facts h k
  cases e : Layout.srcWN R.task n with
  | none => simp only [PE.onW_none e]; grind
  | some m =>
    have hm : m < R.task.n1 := by
      have := Layout.baseW_eq (T := R.task)
      unfold Layout.srcWN at e
      split at e
      · cases e; omega
      · split at e <;> cases e; omega
    simp only [PE.onW_some e]
    exact pshare_sh (N := 2 ^ 22) ((sepP h k).party.subset (PE.S_nodup h) S_sub) (openW h k) hA.pW (p_at1 h k hA hs) (pl_nodup h k) W.1
      (fun _ x => hon_sub (W.2.1 x)) (vin_spec h k (sepP h k).party) W.2.2.1 R.task.wd_pos (S_sub hi) hi _ _
      (Nat.lt_of_le_of_lt (Nat.div_le_self m _) (by omega))
theorem onW_if (hi : i ∈ R.S) (tr : List Reply) {n : Nat} (hn : n < nW R.task + 8) :
    R.onW v' i tr n = R.onW v i tr n +
      if n < baseW R.task then δW n (ptP i) else if n < nW R.task then 0 else δW (baseW R.task + (n - nW R.task)) (ptP i) := by
  have := onW_sh h k hA hs hi tr hn
  by_cases c1 : n < baseW R.task
  · rw [show Layout.srcWN R.task n = some n from if_pos c1] at this; rw [if_pos c1]; exact this
  · by_cases c2 : n < nW R.task
    · rw [show Layout.srcWN R.task n = none from (if_neg c1).trans (if_pos c2)] at this; rw [if_neg c1, if_pos c2]; exact this
    · rw [show Layout.srcWN R.task n = some _ from (if_neg c1).trans (if_neg c2)] at this; rw [if_neg c1, if_neg c2]; exact this
theorem strms_sh {a b : Id} (x : a = i ∨ b = i) :
    let w := Sys.plus (R.strms v) ((R.lay []).X.move (R.hon R.places) (HW R) (vin R ptP) (toA R δS δW) fun d k => Δz (R.task.wd * d + k))
    (∀ y, (R.strms v').1 y a b = w.1 y a b) ∧ ∀ d, (R.strms v').2 d a b = w.2 d a b := by
  have bd := bounds h k
  have cd : ∀ n, Index.cdiv n R.task.wd ≤ n := fun n => cdiv_le_of_le_mul R.task.wd_pos (Nat.le_mul_of_pos_left _ R.task.wd_pos)
  refine ⟨fun y => ?_, fun d => ?_⟩
  · cases y with
    | inl y =>
      have l : y.val < 2 ^ 22 := by have := y.2; have := cd R.task.n0; unfold a0 at *; omega
      have := sh_at h k hA hs (false, false) (n := y) x
      simp only [amtP, if_pos l] at this; exact this
    | inr y =>
      have l : y.val < 2 ^ 22 := by have := y.2; have := cd R.task.n1; unfold a1 at *; omega
      have := sh_at h k hA hs (false, true) (n := y) x
      simp only [amtP, if_pos l] at this
      simp only [Sys.plus, Sys.move, G_inr h k]; exact this
  · have l : d.val < 2 ^ 22 := by have := d.2; omega
    have := sh_at h k hA hs (true, false) (n := d) x
    simp only [amtP, if_pos l] at this; exact this
theorem zp_sh (d : D R.task) :
    let w := Sys.plus (R.strms v) ((R.lay []).X.move (R.hon R.places) (HW R) (vin R ptP) (toA R δS δW) fun d k => Δz (R.task.wd * d + k))
    (R.lay []).X.dp (R.strms v') i = (R.lay []).X.dp w i ∧ (R.lay []).X.zp (R.strms v') d i = (R.lay []).X.zp w d i := by
  intro w
  have e1 : (R.lay []).X.dp (R.strms v') i = (R.lay []).X.dp w i := funext fun y => by
    unfold Sys.dp; rw [show (R.strms v').1 y i = w.1 y i from funext fun j => (strms_sh h k hA hs (.inl rfl)).1 y]
  refine ⟨e1, ?_⟩
  unfold Sys.zp; rw [e1, show (R.strms v').2 d i = w.2 d i from funext fun j => (strms_sh h k hA hs (.inl rfl)).2 d]
theorem offs_sh (hi : i ∈ R.places) (d : D R.task) {g : Nat} (hg : g < R.kap) :
    (R.lay []).X.offs (R.strms v') d i g = (R.lay []).X.offs (R.strms v) d i g := by
  have X := X_ok h k []
  have A := adm h k hA
  have n : (R.hon R.places).Nodup := (pl_nodup h k).filter _
  unfold Sys.offs
  rw [(zp_sh h k hA hs d).1, (zp_sh h k hA hs d).2, Sys.zp_move X n hon_sub A _ d hi, Sys.tgt_move X A,
    Sys.spread_tgt X n hon_sub A d (show g < R.task.κ by rw [(task_eq h k).2.2.1]; exact hg)]
  grind
theorem zAt_sh (hi : i ∈ R.hon R.places) {n : Nat} (hn : n < R.task.wd * nD R.task) : R.zAt v' i n = R.zAt v i n + Δz n i := by
  have W := HW_facts h k
  have l : n / R.task.wd < nD R.task := div_lt_of_lt_mul' hn
  have e := Sys.zsh_move (H := R.hon R.places) (u := vin R ptP) (X_ok h k []) ((pl_nodup h k).filter _) hon_sub W.1 W.2.1
    (vin_spec h k (sepP h k).party) (adm h k hA)
    (R.strms v) (D0 R.task (n / R.task.wd)) (h := n % R.task.wd) (by rw [W.2.2.1]; exact Nat.mod_lt _ R.task.wd_pos) hi
  rw [Layout.D0_val l, Nat.div_add_mod] at e
  unfold Par.zAt
  rw [← e]
  unfold Sys.zsh
  exact lsum_congr fun a _ => by rw [(zp_sh h k hA hs _).2, (strms_sh h k hA hs (a := a) (.inr rfl)).2]
theorem pDeal_p (hi : i ∈ R.places) : (R.pDeal v' i).p = (R.pDeal v i).p := by
  have bd := bounds h k
  have cd : ∀ n, Index.cdiv n R.task.wd ≤ n := fun n => cdiv_le_of_le_mul R.task.wd_pos (Nat.le_mul_of_pos_left _ R.task.wd_pos)
  unfold Par.pDeal
  simp only
  rw [corrs_sh (N := 2 ^ 22) (sepP h k).party (openS h k) hA.pS (p_at0 h k hA hs) (Nat.le_trans (cd _) bd.1),
    corrs_sh (N := 2 ^ 22) ((sepP h k).party.subset (PE.S_nodup h) S_sub) (openW h k) hA.pW (p_at1 h k hA hs) (Nat.le_trans (cd _) bd.2.1)]
  refine congrArg (HAppend.hAppend _) (congrArg (fun F => List.flatMap F _) (funext fun d => ?_))
  exact List.map_congr_left fun g hg => offs_sh h k hA hs hi d (by have := List.mem_range.1 hg; omega)
end

section
variable {R : Par} (h : R.Ok) (k : R.pk) {δQ : Nat → Fq → Fq}
include h k
theorem amtQ_quiet (hz : ∀ n, ∀ b ∈ R.S, R.C b = true → δQ n (ptQ b) = 0) : Quiet R.C (amtQ R δQ) := by
  intro l a b n x
  unfold amtQ
  split
  · rename_i c
    exact dAmt_zero (HW_facts h k).2.2.2 hz (by rcases x with x | x | x; exact .inl x; exact .inr x; omega) n
  · rfl
variable (hp : ∀ n, IsPoly (R.f + 1) (δQ n)) {v v' : View} {i : Id} (hs : Sh PE.IsDeal i (amtQ R δQ) v.s.q v'.s.q)
include hp hs
theorem q_at (a b : Id) (ι : Nat) (hι : ι < 2 ^ 22) (x : a = i ∨ b = i) : v'.s.q (.point true) a b ι
    = v.s.q (.point true) a b ι + dAmt ptQ R.S (HW R) (vin R ptQ) R.task.wd δQ a b ι := by
  rw [hs (.point true) ⟨(false, true), rfl⟩ a b ι, if_pos x, amtQ, if_pos ⟨hι, rfl⟩]
theorem onQ_sh (hi : i ∈ R.S) (tr : List Reply) {n : Nat} (hn : n < R.task.n2) :
    R.onQ v' i tr n = R.onQ v i tr n + δQ n (ptQ i) :=
  have W := HW_facts h k
  pshare_sh (N := 2 ^ 22) ((distQ h k).subset (PE.S_nodup h) S_sub) (openW h k) hp (q_at h k hp hs) (pl_nodup h k) W.1
    (fun _ x => hon_sub (W.2.1 x)) (vin_spec h k (distQ h k)) W.2.2.1 R.task.wd_pos (S_sub hi) hi _ _
    (Nat.lt_of_le_of_lt (Nat.div_le_self n _) (by have := bounds h k; omega))
theorem pDeal_q : (R.pDeal v' i).q = (R.pDeal v i).q :=
  corrs_sh (N := 2 ^ 22) ((distQ h k).subset (PE.S_nodup h) S_sub) (openW h k) hp (q_at h k hp hs)
    (Nat.le_trans (cdiv_le_of_le_mul R.task.wd_pos (Nat.le_mul_of_pos_left _ R.task.wd_pos)) (bounds h k).2.2.1)
end

end E2E.PP
