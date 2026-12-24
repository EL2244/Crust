import Rime.Counted.Proof.Answers.ShaRun
import Rime.Counted.Proof.Answers.Typed
import Rime.Counted.Proof.Library.Answers.BitsShelf
open Cost Rime.Counted.Library.Tables Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 11000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Common Cost.Circuit.Lazy
open Cost.Flat
open Cost.Circuit
open Rime
open Common (Bytes Prog unif)
open Rime.Shake (spot)
open Cost.Data (code)

abbrev ownC : Code := .comp (.keep 2) strC
abbrev Place := Fin 6 × Fin 5
def places : List Place := (List.finRange 6).flatMap fun r => (List.finRange 5).map (r, ·)
def mark (p : Place) : ℕ := p.2 + 256 * p.1 + 65536
def keptAt (p : Place) : List Bool := [true, true, true, false] ++ (nth p.1 ++ nth p.2)
abbrev viewC (p : List Bool) : Code := .comp (pathC p) .snd
abbrev markC : Code := .ite (by' .shr strC 273) (.num 0)
  (.ite (ap .eq (by' .low strC 256) (by' .low (viewC [false, false, false]) 256)) (by' .low (by' .shr strC 256) 17) (.num 0))
def chainC : List Place → Code | [] => .comp ownC .snd | p :: l => .ite (by' .eq .fst (mark p)) (.comp (viewC (keptAt p)) .snd) (chainC l)
def patchC : Code := .comp (chainC places) (.pair markC .id)
variable {x : Caps} {Q' : Type} {R' : Q' → Type} {v : Val} {rho : Key} {P : Wide.Patch}
def fatX (r : Option Key) (P : Wide.Patch) (y : Bytes) : Low x R' Wide.Stream :=
  if h : ∃ p, spot p = y ∧ r = some p.1 then pure (P h.choose.2.1 h.choose.2.2) else .ask (.inr (.xof y)) .ret
theorem fat_xof {I' α' : Type} (X : Chain x I' R' α') [Merges x X.V] (at₀ s y) : fat x X at₀ s (.inl y) = fatX (at₀ s.1) s.2 y := rfl
theorem fatX_none (y : Bytes) : fatX (x := x) (R' := R') none P y = .ask (.inr (.xof y)) .ret := dif_neg fun ⟨_, _, h⟩ => nomatch h
def Kept (rho : Key) (P : Wide.Patch) (v : Val) : Prop := v.get [false, false, false] = num (pb rho) ∧ ∀ p : Place, v.get (keptAt p) = num (pb (P p.1 p.2))
theorem list_get {α : Type} [Data α] {p : List Bool} : ∀ (l : List α) (j) (h : j < l.length), (code l).get (nth j ++ p) = (code l[j]).get p
  | _ :: _, 0, _ => rfl | _ :: l, j + 1, h => list_get l j (by simpa using h)
theorem fn_at {α : Type} [Data α] {n : ℕ} {p : List Bool} (f : Fin n → α) (j : Fin n) : (code (List.ofFn f)).get (nth j ++ p) = (code (f j)).get p := by
  rw [list_get _ j (by simp), List.getElem_ofFn]
theorem patch_get (P : Wide.Patch) (p : Place) : (code P).get (nth p.1 ++ nth p.2) = num (pb (P p.1 p.2)) :=
  (fn_at P p.1).trans (by have := (fn_at (p := []) (P p.1) p.2).trans (pb_get _); rwa [List.append_nil] at this)
theorem LatView.kept {d s b} (h : LatView x d s b P v) : Kept d.rho₀ P v := by
  obtain ⟨i, j, l, t₁, t₂, t₃, h1, -, -, -, rfl⟩ := h
  exact ⟨data_get (gid := none) (g := 0) (y := 0) (T := 0) (i := 3) h1 ⟨le_rfl, by decide, by decide⟩, fun p => by rw [keptAt, get_append]; exact patch_get P p⟩
theorem mark_lt (p : Place) : 65536 ≤ mark p ∧ mark p < 2 ^ 17 := by have := p.1.2; have := p.2.2; unfold mark; omega
theorem pack_spot (p : Place) : pack (spot (rho, p)) = body rho.bytes + mark p * 2 ^ 256 := by
  have := p.1.2; have := p.2.2
  rw [spot, pack_append, bytes_length]
  simp only [pack, mark, List.map, List.cons_append, List.nil_append, Nat.ofDigits, Fin.val_ofNat, Nat.cast_id]; omega
def markOf (rho : Key) (y : ℕ) : ℕ := if y / 2 ^ 273 = 0 then if y % 2 ^ 256 = pb rho % 2 ^ 256 then y / 2 ^ 256 % 2 ^ 17 else 0 else 0
theorem markOf_eq {y : Bytes} (p : Place) : markOf rho (pack y) = mark p ↔ spot (rho, p) = y := by
  have b : body rho.bytes < 2 ^ 256 := lit_ok (m := 32) (bytes_length _)
  have e : pb rho % 2 ^ 256 = body rho.bytes := by rw [pb_eq]; omega
  have := mark_lt p
  rw [← show pack (spot (rho, p)) = pack y ↔ _ from ⟨Library.Programs.Ans.pack_inj, congrArg _⟩, pack_spot, markOf, e]
  generalize pack y = u; generalize body rho.bytes = r at *; generalize mark p = m at *
  split_ifs <;> omega
theorem mark_inj {p q : Place} (h : mark p = mark q) : p = q := by
  have := p.2.2; have := q.2.2; unfold mark at h; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem places_all (p : Place) : p ∈ places := List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, List.mem_map_of_mem (List.mem_finRange _)⟩
theorem kept_len (p : Place) : (keptAt p).length ≤ 15 := by have := p.1.2; have := p.2.2; simp only [keptAt, nth, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

theorem perms_xof : perms x 0 .all = 8 := (rfl : _ = (10753 + 1344 - 2) / 1344).trans (by norm_num)
theorem piece_xof (y : Bytes) : pieceOf x.L (.xof y) = Library.Tables.bytesOf := rfl
theorem bytes_code {n : ℕ} (b : B n) : Library.Tables.bytesOf (code b) = b := by rw [code_pb]; exact bytesAt_pb b

section
variable [Data Q'] [∀ z, Data (R' z)] {D : Val → PMF ℤ} {π : Prices} {i : ℕ} {θ : Ghost x}
theorem own_run (y : Bytes) : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 0) (code y))) v) (.ask (.inr (.xof y)) .ret : Low x R' Wide.Stream)
    (sized (2 ^ 23)) ownC (10760 + 2 * (code y).size + π.g * (((code y).size - 1) / 1088 + 8)) := by
  have c : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (code y) (.ask (.inr (.xof y)) .ret : Low x R' Wide.Stream) (sized (2 ^ 23)) (.keep 2)
      (10752 + 2 * (code y).size + π.g * (((code y).size - 1) / 1088 + 8)) := by
    refine ⟨.ask rfl fun a w hw => .ret ?_⟩
    obtain ⟨rfl, h⟩ := hw
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have : pieceOf x.L (.xof y) (code b) = b := (congrFun (piece_xof y) _).trans (bytes_code b)
    have f : (port x R' D π i θ).fee (.inr (.xof y)) = π.g * (((code y).size - 1) / 1088 + perms x 0 .all) := rfl
    rw [this, f, perms_xof]; exact ⟨⟨rfl, by rw [code_pb, Val.size, pb_size]; decide⟩, by change 10752 + 2 * (code y).size + _ ≤ _; omega⟩
  exact (ex_from (To.now (c := strC) (j := 5) rfl) c).mono (fun _ _ => id) (by omega)
theorem to_mark {E : Library} (h : Kept rho P v) (y : ℕ) : To E (pair (pair (num 0) (pair (num 0) (num y))) v) markC (num (markOf rho y)) (4 * y.size + 1000) := by
  have Y : To E (pair (pair (num 0) (pair (num 0) (num y))) v) strC (num y) 5 := .now rfl
  have r := (to_snd (E := E) (x := pair (num 0) (pair (num 0) (num y)))).comp (to_path [false, false, false] v)
  rw [h.1] at r
  have s : Nat.size 273 = 9 ∧ Nat.size 256 = 9 ∧ Nat.size 17 = 5 := by decide +kernel
  have lo (a : ℕ) : (a % 2 ^ 256).size ≤ 256 := Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have := lo y; have := lo (pb rho); have := pb_size rho; have := Nat.size_le_size (Nat.div_le_self y (2 ^ 256))
  have t := (Y.low (.lit 256)).eq (r.low (.lit 256))
  simp only [List.length_cons, List.length_nil] at t
  unfold markOf; split_ifs with c e
  · rw [if_pos e] at t; exact (To.no (c ▸ Y.shr (.lit 273)) (t.yes (by simp) ((Y.shr (.lit 256)).low (.lit 17)))).le (by omega)
  · rw [if_neg e] at t; exact (To.no (c ▸ Y.shr (.lit 273)) (t.no (.lit 0))).le (by simp only [Nat.size_zero]; omega)
  · exact (To.yes (Y.shr (.lit 273)) (fun q => c (num.inj q)) (.lit 0)).le (by simp only [Nat.size_zero]; omega)
theorem chain_run (h : Kept rho P v) (y : Bytes) : ∀ l : List Place, (∀ p, spot (rho, p) = y → p ∈ l) →
    _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (num (markOf rho (pack y))) (pair (pair (num 0) (pair (num 0) (code y))) v)) (fatX (some rho) P y) (sized (2 ^ 23))
                  (chainC l) (58 * l.length + 10762 + 2 * (code y).size + π.g * (((code y).size - 1) / 1088 + 8))
  | [], e => by
    rw [fatX, dif_neg fun ⟨p, h1, h2⟩ => by cases h2; exact nomatch e p.2 h1]
    exact (ex_from to_snd (own_run y)).mono (fun _ _ => id) (by omega)
  | p :: l, e => by
    have m : (markOf rho (pack y)).size ≤ 17 := Nat.size_le.2 (by unfold markOf; split_ifs <;> omega)
    have k : (mark p).size ≤ 17 := Nat.size_le.2 (mark_lt p).2
    have t := (to_fst (E := library x D π i) (x := num (markOf rho (pack y))) (y := pair (pair (num 0) (pair (num 0) (code y))) v)).eq (.lit (mark p))
    by_cases c : spot (rho, p) = y
    · have q : ∃ q, spot q = y ∧ some rho = some q.1 := ⟨_, c, rfl⟩
      have : q.choose.2 = p := mark_inj (((markOf_eq _).2 ((congrArg (fun r => spot (r, q.choose.2)) (Option.some.inj q.choose_spec.2)).trans q.choose_spec.1)).symm.trans ((markOf_eq p).2 c))
      rw [fatX, dif_pos q, this]; rw [if_pos ((markOf_eq p).2 c)] at t
      have g := (to_snd (E := library x D π i) (x := num (markOf rho (pack y)))).comp ((to_snd (x := pair (num 0) (pair (num 0) (code y)))).comp (to_path (keptAt p) v))
      rw [h.2] at g; have := kept_len p
      exact (ex_if t one_ne_zero (ex_of g ⟨(code_pb _).symm, by rw [Val.size, pb_size]; decide⟩)).mono (fun _ _ => id) (by simp only [List.length_cons]; omega)
    · rw [if_neg fun q => c ((markOf_eq p).1 q)] at t
      exact (ex_else t (chain_run h y l fun q hq => (List.mem_cons.1 (e q hq)).resolve_left fun u => c (u ▸ hq))).mono (fun _ _ => id)
        (by simp only [List.length_cons]; omega)
theorem patch_run (h : Kept rho P v) (y : Bytes) : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 0) (code y))) v) (fatX (some rho) P y)
    (sized (2 ^ 23)) patchC (13600 + 6 * (code y).size + π.g * (((code y).size - 1) / 1088 + 8)) :=
  (ex_from ((to_mark h (pack y)).pair (.now (j := 1) rfl)) (chain_run h y places fun p _ => places_all p)).mono (fun _ _ => id)
    (by change _ + (58 * 30 + _ + 2 * ((pack y).size + 1) + _) + 1 ≤ _ + 6 * ((pack y).size + 1) + _; omega)
end

variable {i a g w : ℕ} {V : Shape → Prop}
theorem pz_own : Pz (lends x i) a g ownC (In 0 w V) (Reg 10753 10753) 10753 fun n => w + w / 2 ^ 64 + 13 + n + spent g (max (w + 1) 3) 1344 10753 n :=
  (Rz.after gp_str (pz_called (j := some 2) (ρ := 1344) (W := 10753) (by omega) (fun _ => rfl) fun t u => ⟨u.whole.1, u.whole.2, rfl, fun _ => ⟨rfl, rfl⟩⟩)).le le_rfl
    fun _ => ⟨by omega, le_rfl⟩
theorem gp_mark' {L : Lent} {m : ℕ} (h : m < 2 ^ 17) (h' : m ≠ 0) {T} : Gp L a g (by' .eq .fst m) (Nd (Num 17 0) T) (Num 1 0) 49 := by
  have eq := (gp_eq (L := L) (a := a) (g := g) (p := 17) (q := 17) (s := 0) (s' := 17) (by decide)).from (P' := Nd _ (Is m)) fun _ y =>
    y.mono (fun _ => id) fun _ => is_num (Nat.size_le.2 h)
  refine ((gp_fst.with gp_num).then (eq.narrow fun t o p q => ?_)).gp fun _ => by omega
  rcases p.2.1 with ⟨n, e1, n1, -⟩ | ⟨j, -, -, e1⟩
  · rw [lay_known (m := n) ⟨p.1, e1, p.2.2⟩ q, Nat.size_eq_zero.1 (Nat.le_zero.1 n1)]; simp only [Op.run, num.injEq]; rw [if_neg h'.symm]; exact num_zero
  · rw [lay_wired p (.inl (by rw [e1]; rfl))] at q; unfold wired at q; cases q; exact .inr ⟨1, le_rfl, le_rfl, rfl⟩
theorem gp_view {L : Lent} {j} (φ : Shape) (p : List Bool) {n k : ℕ} (e : sub φ p = nought) (h : v.get p = num n) (hn : n.size ≤ k) :
    Gp L a g (viewC p) (In j w (· = φ.fill v)) (Num k k) (2 * p.length + 3) :=
  ((gp_snd.then (gp_path p _ (firm_fill φ v))).into fun _ q => .inl ⟨n, by rw [q, walk_fill, e, h]; rfl, hn, hn⟩).gp fun _ => by omega
theorem gp_markC {L : Lent} (h : Kept rho P v) : Gp L a g markC (In 0 w (· = (latForm x).fill v)) (Num 17 0) (w + 5 * (w / 2 ^ 62) + 1000) := by
  have r := gp_by (gp_view (L := L) (a := a) (g := g) (w := w) (j := 0) (latForm x) _ rfl h.1 (pb_size rho).le) (gt_lowBy (i := 256))
  have s : Nat.size 256 = 9 := by decide +kernel
  have t := ((str_low gp_str (k := 256) (by decide)).with r).then (gp_eq (by decide))
  have u := (lp_ite t ((num_low (k := 17) (str_shr gp_str (k := 256) (by decide)) (by decide) (Nat.sub_le ..)).into (Q' := Num 17 0) fun _ y =>
    y.mono (min_le_right ..) le_rfl) gp_zero).gp (n := 930 + 3 * (w / 2 ^ 62)) fun d => by
      have := cut_most d (max 17 0 + 1); simp only [List.length_cons, List.length_nil]; omega
  exact ((lp_ite (str_shr gp_str (k := 273) (by decide)) gp_zero (u.into (Q' := Num 17 0) fun _ y => y.mono le_rfl (by simp))).into fun _ y => y.mono le_rfl (by simp)).gp
    fun d => by have := cut_most d (max 0 17 + 1); omega
theorem pz_chain (h : Kept rho P v) : ∀ l : List Place, Pz (lends x i) a g (chainC l) (Nd (Num 17 0) (In 0 w (· = (latForm x).fill v))) (Num 10753 0) 10753
    fun n => w + w / 2 ^ 64 + 15 + n + spent g (max (w + 1) 3) 1344 10753 n + l.length * (94 + n)
  | [] => ((Rz.after gp_snd pz_own).into fun _ => Reg.num).le le_rfl fun _ => ⟨by omega, le_rfl⟩
  | p :: l => by
    have := kept_len p
    have k := gp_snd.then (P := Nd (Num 17 0) _) (gp_view (L := lends x i) (a := a) (g := g) (w := w) (j := 0) (latForm x) (keptAt p) rfl (h.2 p) (pb_size _).le)
    exact ((rz_ite (gp_mark' (mark_lt p).2 (by have := (mark_lt p).1; omega)).pz k.pz (pz_chain h l) (by decide)).into fun _ y => y.mono le_rfl (by simp)).le le_rfl
      fun n => ⟨by simp only [List.length_cons, Nat.add_mul]; omega, by simp⟩
def ownTier : Tier := ⟨1360, 0, 0, 1, 1344, 0, 1⟩
def patchTier : Tier := ⟨45600, 0, 0, 1, 41664, 0, 1⟩
theorem own_lay : ∃ Φ, Pz (lends x i) a g ownC (In 0 w V) (Reg 10753 10753) 10753 Φ ∧ ∀ k p, k ≤ 1344 * p + 3 → (min k 10753 + 1344 - 2) / 1344 ≤ p →
    Φ k ≤ 2 * w + g * (w / 1088) + ownTier.at a g (p - 1) := ⟨_, pz_own, fun k p h1 h2 => by
  have s := spent_le (g := g) (z := max (w + 1) 3) h2
  rw [show (max (w + 1) 3 - 1) / 1088 = w / 1088 by omega, Nat.mul_add, Nat.mul_add] at s
  simp only [Tier.at, ownTier, Nat.add_mul, Nat.zero_mul, Nat.one_mul]; omega⟩
theorem patch_lay (h : Kept rho P v) : ∃ Φ, Pz (lends x i) a g patchC (In 0 w (· = (latForm x).fill v)) (Num 10753 0) 10753 Φ ∧
    ∀ k p, k ≤ 1344 * p + 3 → (min k 10753 + 1344 - 2) / 1344 ≤ p → Φ k ≤ 3 * w + g * (w / 1088) + patchTier.at a g (p - 1) :=
  ⟨_, Rz.after ((gp_markC h).with gp_id) (pz_chain h places), fun k p h1 h2 => by
    have s := spent_le (g := g) (z := max (w + 1) 3) h2
    rw [show (max (w + 1) 3 - 1) / 1088 = w / 1088 by omega, Nat.mul_add, Nat.mul_add] at s
    simp only [Tier.at, patchTier, Nat.add_mul, Nat.zero_mul, Nat.one_mul, show places.length = 30 from rfl]; omega⟩

theorem patch_size : patchC.size ≤ 2200 := by decide +kernel
instance plain_path {m} : ∀ {p}, _root_.Cost.Plain m (pathC p) 0
  | [] => inferInstanceAs (_root_.Cost.Plain m .id 0)
  | true :: p => have := plain_path (m := m) (p := p); inferInstanceAs (_root_.Cost.Plain m (.comp _ .snd) (0 + 0))
  | false :: p => have := plain_path (m := m) (p := p); inferInstanceAs (_root_.Cost.Plain m (.comp _ .fst) (0 + 0))
theorem own_plain (m) : _root_.Cost.Plain m ownC 1 := inferInstanceAs (_root_.Cost.Plain m _ _)
theorem chain_plain (m) : ∀ l, _root_.Cost.Plain m (chainC l) 1
  | [] => by unfold chainC; exact inferInstanceAs (_root_.Cost.Plain m _ _) | p :: l => by have := chain_plain m l; unfold chainC; exact inferInstanceAs (_root_.Cost.Plain m _ _)
theorem patch_plain (m) : _root_.Cost.Plain m patchC 1 := by have := chain_plain m places; unfold patchC; exact inferInstanceAs (_root_.Cost.Plain m _ _)
end Rime.Counted.Answers
