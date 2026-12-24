import RobustTables.Proof.Rate.Plan
import RobustTables.Proof.Sound.Paths

/-! # The values of a gauge under a fixed hash -/
noncomputable section
namespace RobustTables.Rate.Values
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {α β : Type} (H : Bytes → Out) (key : Key) (V : Vault p) (G : Toss × Listing p × ℕ → Plus)

/-- The values of all calls, with the shifts `G`. -/
def ev : (z : Look p) → z.Val
  | .hash z => H z | .shift κ l i => G (κ, l, i) | .nonce a => V.nonces a | .kit κ => V.kits κ | .coin n => V.coins n
/-- The function holds the shifts that were drawn. -/
def Ext : Prop := ∀ x y, V.shifts x = some y → G x = y
variable {H key V G}

theorem one {z : Look p} {r} {U : Vault p} (h : (r, U) ∈ (fixed (V := fun _ => Out) H (reads z V)).support) :
    (∀ G, ev H U G = ev H V G) ∧ (∀ x y, V.shifts x = some y → U.shifts x = some y) ∧ ∀ G, Ext U G → r = ev H V G z := by
  cases z with
  | shift κ l i =>
    simp only [reads, mem_fixed_sample, Vault.answer, lookUp] at h
    obtain ⟨⟨y, T⟩, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
    cases e
    refine ⟨fun G => funext fun z => by cases z <;> rfl, ?_⟩
    cases e : V.shifts (κ, l, i) with
    | none =>
      rw [e] at hy
      obtain ⟨w, -, e'⟩ := (PMF.mem_support_map_iff ..).1 hy
      cases e'
      refine ⟨fun x w hx => ?_, fun G g => (g (κ, l, i) _ (by simp)).symm⟩
      have ne : x ≠ (κ, l, i) := by rintro rfl; rw [e] at hx; cases hx
      simpa [ne] using hx
    | some w =>
      rw [e] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨fun _ _ h => h, fun G g => (g _ _ e).symm⟩
  | hash z =>
    simp only [reads, mem_fixed_map, mem_fixed_call, exists_eq_left] at h
    cases h; exact ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
  | _ => cases mem_fixed_pure.1 h; exact ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
theorem of_path {c : Reader p α} {a} {U : Vault p} (h : Path (fun z s r t => (r, t) ∈ (fixed (V := fun _ => Out) H (reads z s)).support) c V a U) :
    (∀ x y, V.shifts x = some y → U.shifts x = some y) ∧ ∀ G, Ext U G → a ∈ (fixed (ev H V G) c).support := by
  induction c generalizing V with
  | ret b => obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ _ h => h, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := h
    exact ⟨(ih x h).1, fun G g => (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (ih x h).2 G g⟩⟩
  | ask z k ih =>
    obtain ⟨r, W, s, h⟩ := h
    obtain ⟨a₁, a₂, a₃⟩ := one s
    obtain ⟨b₁, b₂⟩ := ih r h
    refine ⟨fun x y e => b₁ x y (a₂ x y e), fun G g => ?_⟩
    have := b₂ G g
    rw [a₁, a₃ G fun x y e => g x y (b₁ x y e)] at this
    exact this
/-- A value that code reads from the vault is a value under some function for the shifts. -/
theorem of_reads {c : Reader p α} {a} (h : a ∈ (fixed (V := fun _ => Out) H (Prod.fst <$> c.serve reads V)).support) :
    ∃ G, Ext V G ∧ a ∈ (fixed (ev H V G) c).support := by
  obtain ⟨r, hr, rfl⟩ := mem_fixed_map.1 h
  obtain ⟨a, b⟩ := of_path (mem_fixed_serve.1 hr)
  have g : Ext r.2 fun x => (r.2.shifts x).getD 0 := fun x y e => by simp only [e, Option.getD_some]
  exact ⟨_, fun x y e => g x y (a x y e), b _ g⟩

/-! ## The walk and the gap -/
variable (H key V G) (l : Listing p)
/-- The pick at position `i`. -/
def pk (i : ℕ) (x : Position) : Option Chal := firstAdmitted (chalAt H key l x (G (V.coins l.coin, l, i)))
def wv : List Position → ℕ → ℝ≥0∞
  | [], _ => 1
  | x :: rest, i => (pk H key V G l i x).elim 1 fun c =>
      if V.Passes key x c then worth p key.2 (V.nonces x.attempt).x else worth p key.2 (V.nonces x.attempt).x + wv rest (i + 1)
def gv : List Position → ℕ → ℝ≥0∞
  | [], _ => 0
  | x :: rest, i => (pk H key V G l i x).elim 1 fun _ => gv rest (i + 1)
abbrev mu : Bytes := take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg))
variable {H key V G l}
theorem mem_see {z : Look p} {r} : r ∈ (fixed (ev H V G) (see z)).support ↔ r = ev H V G z := mem_fixed_call
theorem mem_pick {i x c} (h : c ∈ (fixed (ev H V G) (pickAt key.1.2 l (V.coins l.coin) (mu H key l) i x.commit)).support) : c = pk H key V G l i x := by
  obtain ⟨y, hy, h⟩ := mem_fixed_bind.1 h
  obtain rfl := mem_see.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_fixed_map.1 h
  refine congrArg firstAdmitted (funext fun j => ?_)
  obtain ⟨a, ha, e⟩ := mem_fixed_map.1 (mem_fixed_each.1 hv j)
  obtain ⟨b, hb, ha⟩ := mem_fixed_bind.1 ha
  obtain rfl := mem_see.1 hb
  obtain ⟨b, hb, ha⟩ := mem_fixed_bind.1 ha
  obtain rfl := mem_see.1 hb
  rw [e, mem_fixed_pure.1 ha]
  simp only [chalAt, hashAt, MoulinCores.commitment, ev]
theorem mem_walk {xs i t} (h : t ∈ (fixed (ev H V G) (walk key l (V.coins l.coin) (mu H key l) xs i)).support) : t = wv H key V G l xs i := by
  induction xs generalizing i t with
  | nil => exact mem_fixed_pure.1 h
  | cons x rest ih =>
    rw [walk] at h
    obtain ⟨n, hn, h⟩ := mem_fixed_bind.1 h
    obtain rfl : n = V.nonces x.attempt := mem_see.1 hn
    obtain ⟨c, hc, h⟩ := mem_fixed_bind.1 h
    rw [wv, ← mem_pick hc]
    cases c with
    | none => exact mem_fixed_pure.1 h
    | some c =>
      simp only [Option.elim] at h ⊢
      obtain ⟨φ, hφ, h⟩ := mem_fixed_bind.1 h
      obtain rfl : φ = V.kits x.kit := mem_see.1 hφ
      by_cases e : V.Passes key x c
      · rw [if_pos e]; erw [if_pos e] at h; exact mem_fixed_pure.1 h
      · rw [if_neg e]; erw [if_neg e] at h
        obtain ⟨u, hu, rfl⟩ := mem_fixed_map.1 h
        rw [ih hu]
theorem mem_gap {xs i t} (h : t ∈ (fixed (ev H V G) (gap key l (V.coins l.coin) (mu H key l) xs i)).support) : t = gv H key V G l xs i := by
  induction xs generalizing i t with
  | nil => exact mem_fixed_pure.1 h
  | cons x rest ih =>
    simp only [gap, mem_fixed_bind] at h
    obtain ⟨c, hc, h⟩ := h
    rw [gv, ← mem_pick hc]
    cases c with
    | none => exact mem_fixed_pure.1 h
    | some c => exact ih h
theorem mem_onList {f : Toss → Bytes → Reader p β} {t} (h : t ∈ (fixed (ev H V G) (onList key l f)).support) :
    t ∈ (fixed (ev H V G) (f (V.coins l.coin) (mu H key l))).support := by
  obtain ⟨κ, hκ, h⟩ := mem_fixed_bind.1 h
  obtain rfl : κ = V.coins l.coin := mem_see.1 hκ
  obtain ⟨m, hm, h⟩ := mem_fixed_bind.1 h
  obtain ⟨a, ha, hm⟩ := mem_fixed_bind.1 hm
  obtain rfl : a = H key.pub.pk.encode := mem_see.1 ha
  obtain ⟨b, hb, hm⟩ := mem_fixed_bind.1 hm
  obtain rfl : b = H _ := mem_see.1 hb
  rwa [mem_fixed_pure.1 hm] at h

/-! ## The sum -/
theorem eq_map {f : α → β} {l : List α} {v : List β} (h : List.Forall₂ (fun b a => a = f b) l v) : v = l.map f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [a, ih]; rfl
theorem mem_total {Γ : Gauge p} {Q : ℕ} {S : Finset Name} {L : Finset (Listing p)} (hS : #S ≤ Q) (hL : #L ≤ Q) {f : Listing p → ℝ≥0∞}
    (hf : ∀ l, ∀ t ∈ (fixed (ev H V G) (Γ.val l)).support, t = f l) {t} (h : t ∈ (fixed (ev H V G) (Γ.total Q S L)).support) :
    t = ∑ a ∈ S, Γ.cost (V.nonces a).x + Γ.a * (Q - #S : ℕ) + ∑ l ∈ L, f l + Γ.b * (Q - #L : ℕ) := by
  rw [Gauge.total, dif_pos ⟨S.finite_toSet, L.finite_toSet, by simpa using hS, by simpa using hL⟩] at h
  simp only [mem_fixed_bind, mem_fixed_pure, mem_fixed_mapM, mem_fixed_map, Finset.finite_toSet_toFinset, Set.ncard_coe_finset] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  rw [eq_map (f := fun a => Γ.cost (V.nonces a).x) (hu.imp fun a _ ⟨n, hn, e⟩ => by rw [e, mem_see.1 hn]; rfl), eq_map (hv.imp fun l a e => hf l a e),
    Finset.sum_map_toList, Finset.sum_map_toList]

/-! ## Bounds on the walk -/
/-- The costs of the attempts at some positions. -/
def costs (key : Key) (V : Vault p) (xs : List Position) : ℝ≥0∞ := (xs.map fun x => 1 - worth p key.2 (V.nonces x.attempt).x).sum
variable (hw : ∀ x, worth p key.2 x ≤ 1)
include hw
/-- After `r` refusals. -/
theorem after_refusals {xs : List Position} {i r : ℕ} (hr : r ≤ xs.length)
    (h : ∀ k < r, ∀ x ∈ xs[k]?, ∃ c, pk H key V G l (i + k) x = some c ∧ ¬ V.Passes key x c) : (r : ℝ≥0∞) + 1 ≤ costs key V xs + wv H key V G l xs i := by
  induction xs generalizing i r with
  | nil => obtain rfl : r = 0 := by simpa using hr
           simp [costs, wv]
  | cons x rest ih =>
    have one := tsub_add_cancel_of_le (hw (V.nonces x.attempt).x)
    simp only [costs, List.map_cons, List.sum_cons, wv]
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      cases pk H key V G l i x with
      | none => exact le_add_self
      | some c =>
        simp only [Option.elim]
        split_ifs
        · rw [add_right_comm, one]; exact le_self_add
        · rw [add_add_add_comm, one]; exact le_self_add
    | succ r =>
      obtain ⟨c, e, n⟩ := h 0 (Nat.succ_pos _) x rfl
      rw [add_zero] at e
      have := ih (i := i + 1) (r := r) (by simpa using hr) fun k hk y hy => by
        simpa only [add_assoc, add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk) y hy
      simp only [e, Option.elim, if_neg n]
      rw [add_add_add_comm, one, Nat.cast_succ, add_comm _ (1 : ℝ≥0∞)]
      exact add_le_add_right this _
/-- After `r` refusals and a pass. -/
theorem after_pass {xs : List Position} {i r : ℕ} {x c} (hx : xs[r]? = some x) (hc : pk H key V G l (i + r) x = some c) (hp : V.Passes key x c)
    (h : ∀ k < r, ∀ x ∈ xs[k]?, ∃ c, pk H key V G l (i + k) x = some c ∧ ¬ V.Passes key x c) :
    (r : ℝ≥0∞) + 1 ≤ costs key V (xs.take (r + 1)) + wv H key V G l xs i := by
  induction xs generalizing i r with
  | nil => cases hx
  | cons y rest ih =>
    have one := tsub_add_cancel_of_le (hw (V.nonces y.attempt).x)
    simp only [costs, List.take_succ_cons, List.map_cons, List.sum_cons, wv]
    cases r with
    | zero =>
      cases hx
      rw [add_zero] at hc
      simp only [hc, Option.elim, if_pos hp, List.take_zero, List.map_nil, List.sum_nil, add_zero, one, Nat.cast_zero, zero_add, le_refl]
    | succ r =>
      obtain ⟨d, e, n⟩ := h 0 (Nat.succ_pos _) y rfl
      rw [add_zero] at e
      have := ih (i := i + 1) (r := r) hx (by simpa only [add_assoc, add_comm 1 r] using hc) fun k hk y hy => by
        simpa only [add_assoc, add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk) y hy
      simp only [e, Option.elim, if_neg n]
      rw [add_add_add_comm, one, Nat.cast_succ, add_comm _ (1 : ℝ≥0∞)]
      exact add_le_add_right this _
omit hw in
theorem gap_one {xs : List Position} {i r : ℕ} {x} (hx : xs[r]? = some x) (hc : pk H key V G l (i + r) x = none) : gv H key V G l xs i = 1 := by
  induction xs generalizing i r with
  | nil => cases hx
  | cons y rest ih =>
    rw [gv]
    cases r with
    | zero => cases hx; rw [add_zero] at hc; rw [hc]; rfl
    | succ r =>
      cases pk H key V G l i y with
      | none => rfl
      | some _ => exact ih hx (by simpa only [add_assoc, add_comm 1 r] using hc)

end RobustTables.Rate.Values
