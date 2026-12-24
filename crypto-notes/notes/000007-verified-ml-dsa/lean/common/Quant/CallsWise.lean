import Quant.Calls
import Quant.Wise
import Target.IdealA
/-! A family with k uses of a table sees it only through its values at 2k points. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist Classical Target
variable {X Y α J V ι : Type} {R : Reg X Y} {u : List (J → V)} {d e k : Nat} {f g : (J → V) → Rat}

/-- Of low degree on the tables in u. -/
def Near (u : List (J → V)) (d : Nat) (f : (J → V) → Rat) : Prop := ∃ g, Deg d g ∧ ∀ T ∈ u, f T = g T
theorem Near.const (c : Rat) : Near u d fun _ => c := ⟨_, .const d c, fun _ _ => rfl⟩
theorem Near.more (h : Near u d f) (l : d ≤ e) : Near u e f := h.imp fun _ h => ⟨h.1.more l, h.2⟩
theorem Near.congr (h : Near u d f) (c : ∀ T ∈ u, g T = f T) : Near u d g := h.imp fun _ h => ⟨h.1, fun T m => (c T m).trans (h.2 T m)⟩
theorem Near.mul (h : Near u d f) (h' : Near u e g) : Near u (d + e) fun T => f T * g T :=
  have ⟨_, a, b⟩ := h
  have ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun T m => _root_.congr (congrArg _ (b T m)) (b' T m)⟩
theorem Near.smul (c : Rat) (h : Near u d f) : Near u d fun T => c * f T := ((Near.const (d := 0) c).mul h).more (by omega)
theorem Near.lsum (l : List ι) {φ : ι → (J → V) → Rat} (h : ∀ i ∈ l, Near u d (φ i)) : Near u d fun T => lsum l (φ · T) := by
  induction l with
  | nil => exact .const 0
  | cons i l ih =>
    obtain ⟨_, a, b⟩ := h i List.mem_cons_self
    obtain ⟨_, a', b'⟩ := ih fun j m => h j (List.mem_cons_of_mem _ m)
    exact ⟨_, a.add a', fun T m => _root_.congr (congrArg _ (b T m)) (b' T m)⟩
theorem Near.E (D : Dist ι) {φ : ι → (J → V) → Rat} (h : ∀ i, D.Supp i → Near u d (φ i)) : Near u d fun T => D.E (φ · T) :=
  Near.lsum D.atoms (φ := fun p T => p.2 * φ p.1 T) fun p m => by
    by_cases z : p.2 = 0
    · exact (Near.const 0).congr fun _ _ => by rw [z, Rat.zero_mul]
    · exact (h p.1 ⟨p.2, m, Rat.lt_of_le_of_ne (D.nn p m) (Ne.symm z)⟩).smul _
theorem Near.read (x : J) {φ : V → (J → V) → Rat} (h : ∀ s, Near u d (φ s)) : Near u (d + 1) fun T => φ (T x) T := by
  obtain ⟨w, n, c⟩ := exists_cover (u.map (· x))
  refine (Near.lsum w (φ := fun s T => if T x = s then φ s T else 0) fun s _ => ?_).congr fun T m =>
    (lsum_ite_eq n (c _ (List.mem_map.2 ⟨T, m, rfl⟩)) (φ · T)).symm
  obtain ⟨_, a, b⟩ := h s
  exact ⟨_, a.pin x s, fun T m => by dsimp only; rw [b T m]⟩

theorem Calls.near [i : DecidableEq J] [DecidableEq X] (h : X → Y) (p : α → Rat) {F : (J → V) → QP R X Y α} (c : Calls k F)
    {Ψ : (J → V) → R.V} (hΨ : ∀ b, Near u d (Ψ · b)) : Near u (2 * d + 2 * k) fun T => ev h p (F T) (Ψ T) := by
  induction c generalizing d Ψ with
  | ret x =>
    exact (((Near.lsum R.uB fun b _ => (hΨ b).mul (hΨ b)).smul (p x)).more (by omega)).congr fun _ _ => Rat.mul_comm ..
  | ask x _ ih => exact ih (h x) hΨ
  | coin D _ ih => exact Near.E D fun b hb => ih b hb hΨ
  | meas I _ ih =>
    exact Near.lsum I.l fun o _ => ih o (Ψ := fun T => R.app (I.M o) (Ψ T)) fun b => Near.lsum R.uB fun c _ => (hΨ c).smul _
  | qry w _ ih => exact ih (Ψ := fun T => R.orc (over w h) (Ψ T)) fun b => hΨ _
  | more _ l ih => exact (ih hΨ).more (by omega)
  | @read k j F _ ih =>
    refine ((Near.read j (φ := fun s T => ev h p (F (setAt T j s)) (Ψ T)) fun s => ih s hΨ).more (by omega)).congr fun T _ => ?_
    rw [show setAt T j (T j) = T from funext fun z => by unfold setAt; split <;> simp [*]]
  | call a σ z _ ih =>
    refine ((ih (d := d + 1) (Ψ := fun T b => Ψ T (σ (T (a b)) b)) fun b =>
      Near.read (a b) (φ := fun s T => Ψ T (σ s b)) fun s => hΨ _).more (by omega)).congr fun T _ => ?_
    exact Id.ev_perm (fun b => by rw [(z _ b).1, (z _ b).2]) ..
/-- **Laws of tables that agree on 2k points at a time give the same chance.** -/
theorem Calls.wise [DecidableEq J] [DecidableEq X] {uY : List Y} (hY : Full uY) {F : (J → V) → QP R X Y Bool} (c : Calls k F)
    {D D' : Dist (J → V)} (w : Wise (2 * k) D D') : val uY [] (.coin D F) = val uY [] (.coin D' F) := by
  obtain ⟨zs, hn, hp, -, v⟩ := exists_cov hY (.coin (unif [D, D']) fun E => .coin E F : QP R X Y Bool) []
  have half : (0 : Rat) < (([D, D'].length : Nat) : Rat)⁻¹ := by show (0 : Rat) < ((2 : Nat) : Rat)⁻¹; decide +kernel
  rw [val_eq' hY R.y0 hn hp _ (v D ⟨_, List.mem_cons_self, half⟩), val_eq' hY R.y0 hn hp _ (v D' ⟨_, .tail _ List.mem_cons_self, half⟩)]
  refine E_congr _ fun h => ?_
  obtain ⟨g, a, b⟩ := c.near (u := (D.atoms ++ D'.atoms).map (·.1)) (d := 0) (over [] h) ind (Ψ := fun _ => R.v0) fun _ => .const _
  have e := w.deg a [] (by simp)
  simp only [List.all_nil, ind_true, Rat.one_mul] at e
  exact (E_congr_supp fun T ⟨x, m, _⟩ => b T (List.mem_map.2 ⟨_, List.mem_append_left _ m, rfl⟩)).trans
    (e.trans (E_congr_supp fun T ⟨x, m, _⟩ => b T (List.mem_map.2 ⟨_, List.mem_append_right _ m, rfl⟩)).symm)
end MlDsa.Quant
