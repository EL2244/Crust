import Aggregate.Kernel.Proof.BytesRead

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

variable (D : Dat) (A : Aux) (s : Side)

theorem rowK'_eq (base : ℕ) (rest : Ents) (k : ℕ) : ∀ n, rowK' D base rest k n =
    (rowList k n).map (fun e => (base + e.1, valAt D e.2)) ++ rest := by
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro n
    show (base + (n &&& 63), valK D (n >>> 6 &&& 16383)) :: rowK' D base rest k (n >>> 20) = _
    rw [ih, valK_eq]; rfl

theorem rowsK_eq (rest : Ents) (k : ℕ) : ∀ base g, rowsK D rest k base g = (List.range k).flatMap (fun r =>
    (rowEnts D (g >>> (16 * r) &&& 65535)).map fun e => (base + 64 * r + e.1, valAt D e.2)) ++ rest := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro base g
    cases g with
    | zero => show rest = _; simp [rowEnts]
    | succ g =>
      show @Nat.rec (fun _ => Ents) (rowsK D rest k (base + 64) ((g + 1) >>> 16)) (fun _ _ =>
        rowK' D base (rowsK D rest k (base + 64) ((g + 1) >>> 16)) (getK D.rows ((g + 1) &&& 65535) &&& 255)
          (getK D.rows ((g + 1) &&& 65535) >>> 8)) ((g + 1) &&& 65535) = _
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih, List.append_assoc]
      have e : ∀ r, (g + 1) >>> 16 >>> (16 * r) = (g + 1) >>> (16 * (r + 1)) := fun r => by
        rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm 16]
      simp only [e, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, Nat.succ_eq_add_one, Nat.mul_add 64, Nat.mul_one,
        Nat.add_assoc base, Nat.add_comm 64]
      generalize (g + 1) &&& 65535 = id
      cases id with
      | zero => rfl
      | succ id => rw [rowEnts, if_neg (Nat.succ_ne_zero _), ← rowK'_eq, getK_eq]

theorem matK_eq (w j : ℕ) (rest : Ents) : matK D w j rest = (List.range 32).flatMap (fun r =>
    (rowEnts D (f16 w (16 * (64 * j + r)))).map fun e => (4096 * j + 64 * r + e.1, valAt D e.2)) ++ rest := by
  unfold matK
  dsimp only
  rw [rowsK_eq]
  simp only [Nat.shiftRight_eq, Nat.mul_eq, Nat.pow_eq, show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl]
  refine congrArg (· ++ rest) (List.flatMap_congr fun r hr => ?_)
  have : (w >>> (1024 * j) % 2 ^ 512) >>> (16 * r) &&& 65535 = f16 w (16 * (64 * j + r)) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    show _ = (w >>> (16 * (64 * j + r)) &&& 65535).testBit i
    rw [List.mem_range] at hr
    simp only [show 65535 = 2 ^ 16 - 1 from rfl, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 16
    · rw [decide_eq_true (show 16 * r + i < 512 by omega), show 1024 * j + (16 * r + i) = 16 * (64 * j + r) + i by omega]
      rfl
    · simp [hi]
  rw [this]

theorem entsK_eq (tp : ℕ) : entsK D tp = entsOf D (tplAt D tp) := by
  show matK D (wideK D tp) 0 (matK D (wideK D tp) 1 (matK D (wideK D tp) 2 (matK D (wideK D tp) 3 []))) = _
  rw [matK_eq, matK_eq, matK_eq, matK_eq, wideK_eq, entsOf, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]

theorem eqEnts_eq : ∀ {a b}, eqEnts a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (x, y) :: a, (z, w) :: b, h => by
    obtain ⟨h1, h⟩ := and_rec.1 h
    obtain ⟨h2, h⟩ := and_rec.1 h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqEnts_eq (a := a) (b := b) h]

theorem halfK_eq (c h : ℕ) (es : Ents) : halfK A c h es =
    (es.filter fun e => e.1 / 64 % 64 / 32 = h).map fun e => (e.1 - 2048 * h, nmul c (A.val e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show @Bool.rec (fun _ => Ents) (halfK A c h es) ((e.1 - 2048 * h, nmul c (A.val e.2)) :: halfK A c h es)
      (Nat.beq (e.1 / 64 % 64 / 32) h) = _
    rw [ih, List.filter_cons]
    by_cases q : e.1 / 64 % 64 / 32 = h
    · rw [show Nat.beq (e.1 / 64 % 64 / 32) h = true by rw [Nat.beq_eq]; exact q, if_pos (decide_eq_true q)]; rfl
    · rw [show Nat.beq (e.1 / 64 % 64 / 32) h = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact q,
        if_neg (by simpa using q)]

variable {A s}

theorem tmIs_spec {p r0 sr c0 sc len coef k} (h : tmIs s p r0 sr c0 sc len coef k = true) :
    ∃ id, k id = true ∧ s.full p = ⟨r0, sr, c0, sc, len, coef, 5, entsK s.D id⟩ := by
  unfold tmIs at h
  unfold Side.full fullTm
  generalize s.tm p = t at h
  obtain ⟨id, a, b, c, d, e, g⟩ := t
  simp only [and_rec, Nat.beq_eq, valK_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h
  exact ⟨id, h, by rw [entsK_eq]⟩

theorem same_spec {p r0 sr c0 sc len coef c tp h} (t : tmIs s p r0 sr c0 sc len coef (sameK A s.D c tp h) = true) :
    s.full p = ⟨r0, sr, c0, sc, len, coef, 5, halfK A c h (A.ents tp)⟩ := by
  obtain ⟨id, k, e⟩ := tmIs_spec t
  rw [e, ← eqEnts_eq k]

def encV (v : Limbs) : List ℕ := [v.1, v.2.1, v.2.2.1, v.2.2.2]
def encT (x : ℕ × Ents) : List ℕ := x.1 :: x.2.length :: x.2.flatMap fun e => [e.1, e.2]
def encM (t : Term) : List ℕ := [t.ty, t.tpl, t.r0, t.sr, t.c0, t.sc, t.len, t.coef]

variable (A) in
def ValAt (i : ℕ) (v : Limbs) : Prop :=
  (v.1 < 2 ^ 64 ∧ v.2.1 < 2 ^ 64 ∧ v.2.2.1 < 2 ^ 64 ∧ v.2.2.2 < 2 ^ 64) ∧ pack (valQ v) = A.val i
variable (A) in
def TplAt (i : ℕ) (x : ℕ × Ents) : Prop :=
  x = (A.rb i, A.ents i) ∧ ∀ e ∈ x.2, e.1 < 2 ^ 14 ∧ e.1 / 64 % 64 < 2 ^ x.1 ∧ e.2 < A.V

theorem val_sound : Sound (valStep A) encV fun s v t => t.1 = s.1 + 1 ∧ ValAt A s.1 v := by
  intro i z l s l' h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> try cases h
  obtain ⟨t, e⟩ := pick_some h
  cases e
  rw [and_rec, Nat.beq_eq, Nat.blt_eq] at t
  have t1 : (a ||| b) ||| (c ||| d) < 2 ^ 64 := t.1
  have ha : a < 2 ^ 64 := (Nat.left_le_or.trans Nat.left_le_or).trans_lt t1
  have hb : b < 2 ^ 64 := (Nat.right_le_or.trans Nat.left_le_or).trans_lt t1
  have hc : c < 2 ^ 64 := (Nat.left_le_or.trans Nat.right_le_or).trans_lt t1
  have hd : d < 2 ^ 64 := (Nat.right_le_or.trans Nat.right_le_or).trans_lt t1
  refine ⟨(a, b, c, d), rfl, rfl, ⟨ha, hb, hc, hd⟩, Eq.trans ?_ t.2⟩
  have w : ∀ x, x < 2 ^ 64 → nv x.toUInt64 = x := fun x hx => Nat.mod_eq_of_lt hx
  simp only [pack, valQ, Q.of4, w _ ha, w _ hb, w _ hc, w _ hd]

theorem entsAt_length (k : ℕ) : ∀ n, (entsAt k n).length = k := by
  induction k with
  | zero => intro; rfl
  | succ k ih => intro n; exact congrArg (· + 1) (ih _)

theorem pairsK_spec {top : ℕ} (es : Ents) : ∀ {l l'}, pairsK A top es l = some l' →
    l = (es.flatMap fun e => [e.1, e.2]) ++ l' ∧ ∀ e ∈ es, e.1 < 2 ^ 14 ∧ e.1 / 64 % 64 < top ∧ e.2 < A.V := by
  induction es with
  | nil => intro l l' h; cases h; simp
  | cons e es ih =>
    intro l l' h
    obtain ⟨p, v⟩ := e
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> try cases h
    obtain ⟨t, e⟩ := pick_some h
    simp only [and_rec, Nat.beq_eq, Nat.blt_eq] at t
    obtain ⟨rfl, rfl, t⟩ := t
    obtain ⟨rfl, q⟩ := ih e
    exact ⟨rfl, List.forall_mem_cons.2 ⟨t, q⟩⟩

theorem tpl_sound : Sound (tplStep A) encT fun s x t => t.1 = s.1 + 1 ∧ TplAt A s.1 x := by
  intro i z l s l' h
  rcases l with _ | ⟨rb, _ | ⟨k, l⟩⟩ <;> try cases h
  obtain ⟨t, e⟩ := pick_some h
  rw [and_rec, Nat.beq_eq, Nat.beq_eq] at t
  obtain ⟨rfl, rfl⟩ := t
  have e' : @Option.rec _ (fun _ => Option (St × List ℕ)) none (fun l => some ((i + 1, z), l))
    (pairsK A (2 ^ A.rb i) (A.ents i) l) = some (s, l') := e
  cases q : pairsK A (2 ^ A.rb i) (A.ents i) l <;> rw [q] at e' <;> cases e'
  obtain ⟨rfl, r⟩ := pairsK_spec _ q
  exact ⟨(A.rb i, A.ents i), by rw [encT, show (A.ents i).length = _ from entsAt_length _ _]; rfl, rfl, rfl, r⟩

variable (A) in
noncomputable def oneFull (c row col : ℕ) (e : ℕ × ℕ) : Full :=
  let x := col + e.1 % 64
  let y := 4 * (row + e.1 / 64 % 64) + e.1 / 4096
  ⟨x / 32, 0, y / 64, 0, 1, 1, 5, [(64 * (x % 32) + y % 64, nmul c (A.val e.2))]⟩

variable (A) in
noncomputable def expand (k : ℕ) (t : Term) : List Full :=
  let m := 2 ^ (A.rb t.tpl - 5)
  if k = 0 then [⟨t.r0, t.sr, t.c0, t.sc, t.len, A.val t.coef, 5, halfK A 1 0 (A.ents t.tpl)⟩]
  else if k = 10 then (List.range t.len).flatMap fun i => (A.ents t.tpl).map
    (oneFull A (A.val t.coef) (2 ^ A.rb t.tpl * (t.r0 + t.sr * i)) (64 * (t.c0 + t.sc * i)))
  else if k = 14 then []
  else if 8 ≤ k ∧ k ≤ 13 then (List.range m).map fun h =>
    ⟨m * t.r0 + h, m * t.sr, t.c0, t.sc, t.len, 1, 5, halfK A (A.val t.coef) h (A.ents t.tpl)⟩
  else []

variable (A) in
def Fits (k : ℕ) (t : Term) : Prop :=
  (k = 0 → A.rb t.tpl = 5) ∧
  (k = 10 → ∀ i < t.len, ∀ e ∈ A.ents t.tpl, 64 * (t.c0 + t.sc * i) + e.1 % 64 < 2 ^ 18) ∧
  (k = 14 → t.len = 1 ∧ ∀ e ∈ A.ents t.tpl, 64 * t.c0 + e.1 % 64 = A.y) ∧
  (8 ≤ k → k ≤ 13 → k ≠ 10 → 5 ≤ A.rb t.tpl ∧ 2 ^ A.rb t.tpl * (t.r0 + t.sr * (t.len - 1) + 1) ≤ 2 ^ 18)

variable (s) in
def At (p : ℕ) (l : List Full) (q : ℕ) : Prop := q = p + l.length ∧ l = (List.range' p l.length).map s.full

theorem At.nil {p} : At s p [] p := ⟨rfl, rfl⟩
theorem At.append {p q r a b} (h : At s p a q) (k : At s q b r) : At s p (a ++ b) r := by
  refine ⟨by rw [k.1, h.1, List.length_append, Nat.add_assoc], ?_⟩
  rw [List.length_append, ← List.range'_append_1, List.map_append, ← h.2, ← h.1, ← k.2]
theorem At.one {p x} (h : s.full p = x) : At s p [x] (p + 1) := ⟨rfl, by rw [← h]; rfl⟩

theorem singles_zero {c row col} (es : Ents) : singlesK A s c row col es 0 = 0 := by cases es <;> rfl

theorem singles_spec {c row col} (es : Ents) : ∀ {p q}, singlesK A s c row col es (p + 1) = q + 1 →
    At s p (es.map (oneFull A c row col)) q ∧ ∀ e ∈ es, col + e.1 % 64 < 2 ^ 18 := by
  induction es with
  | nil => intro p q h; cases h; exact ⟨.nil, nofun⟩
  | cons e es ih =>
    intro p q h
    obtain ⟨t, h⟩ := pick_succ h
    obtain ⟨t1, t2⟩ := and_rec.1 t
    obtain ⟨id, k, f⟩ := tmIs_spec t2
    obtain ⟨a, b⟩ := ih h
    rw [← eqEnts_eq k] at f
    exact ⟨(At.one f).append a, List.forall_mem_cons.2 ⟨Nat.blt_eq ▸ t1, b⟩⟩

theorem runs_zero {c rb tp r0 sr c0 sc} (k : ℕ) : ∀ i, runsK A s c rb tp r0 sr c0 sc k i 0 = 0 := by
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro i
    show runsK A s c rb tp r0 sr c0 sc k (i + 1) (singlesK A s c _ _ _ 0) = 0
    rw [singles_zero, ih]

theorem runs_spec {c rb tp r0 sr c0 sc} (k : ℕ) : ∀ {i p q}, runsK A s c rb tp r0 sr c0 sc k i (p + 1) = q + 1 →
    At s p ((List.range' i k).flatMap fun i => (A.ents tp).map
      (oneFull A c (2 ^ rb * (r0 + sr * i)) (64 * (c0 + sc * i)))) q ∧
    ∀ j ∈ List.range' i k, ∀ e ∈ A.ents tp, 64 * (c0 + sc * j) + e.1 % 64 < 2 ^ 18 := by
  induction k with
  | zero => intro i p q h; cases h; exact ⟨.nil, nofun⟩
  | succ k ih =>
    intro i p q h
    have h' : runsK A s c rb tp r0 sr c0 sc k (i + 1)
      (singlesK A s c (2 ^ rb * (r0 + sr * i)) (64 * (c0 + sc * i)) (A.ents tp) (p + 1)) = q + 1 := h
    cases e : singlesK A s c (2 ^ rb * (r0 + sr * i)) (64 * (c0 + sc * i)) (A.ents tp) (p + 1) with
    | zero => rw [e, runs_zero] at h'; cases h'
    | succ p' =>
      rw [e] at h'
      obtain ⟨a, b⟩ := singles_spec _ e
      obtain ⟨a', b'⟩ := ih h'
      exact ⟨a.append a', List.forall_mem_cons.2 ⟨b, b'⟩⟩

theorem column_spec {c0} (es : Ents) (h : columnK A c0 es = true) : ∀ e ∈ es, 64 * c0 + e.1 % 64 = A.y := by
  induction es with
  | nil => nofun
  | cons e es ih =>
    obtain ⟨a, b⟩ := and_rec.1 h
    exact List.forall_mem_cons.2 ⟨Nat.eq_of_beq_eq_true a, ih b⟩

theorem pick {α : Type} {c : Bool} {x y z : α} (h : @Bool.rec (fun _ => α) y x c = z) :
    c = true ∧ x = z ∨ ¬ c = true ∧ y = z := by
  cases c
  · exact .inr ⟨nofun, h⟩
  · exact .inl ⟨rfl, h⟩

theorem place_spec {k p q} {t : Term}
    (h : placeOf A s k p t.tpl t.r0 t.sr t.c0 t.sc t.len t.coef (A.rb t.tpl) = q + 1) :
    At s p (expand A k t) q ∧ Fits A k t := by
  unfold expand Fits
  rcases pick h with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [Nat.beq_eq] at h0
  · replace h0 : k = 0 := h0
    obtain ⟨t, e⟩ := pick_succ h
    obtain ⟨t1, t2⟩ := and_rec.1 t
    obtain rfl : q = p + 1 := (Nat.succ.inj e).symm
    rw [if_pos h0]
    exact ⟨.one (same_spec t2), fun _ => Nat.eq_of_beq_eq_true t1, by omega, by omega, by omega⟩
  replace h0 : k ≠ 0 := h0
  rw [if_neg h0]
  rcases pick h with ⟨h10, h⟩ | ⟨h10, h⟩ <;> rw [Nat.beq_eq] at h10
  · replace h10 : k = 10 := h10
    obtain ⟨a, b⟩ := runs_spec _ h
    rw [← List.range_eq_range'] at a b
    rw [if_pos h10]
    exact ⟨a, by omega, fun _ i hi => b i (List.mem_range.2 hi), by omega, by omega⟩
  replace h10 : k ≠ 10 := h10
  rw [if_neg h10]
  rcases pick h with ⟨h14, h⟩ | ⟨h14, h⟩ <;> rw [Nat.beq_eq] at h14
  · replace h14 : k = 14 := h14
    obtain ⟨t, e⟩ := pick_succ h
    obtain ⟨t1, t2⟩ := and_rec.1 t
    cases e
    rw [if_pos h14]
    exact ⟨.nil, by omega, by omega, fun _ => ⟨Nat.eq_of_beq_eq_true t1, column_spec _ t2⟩, by omega⟩
  replace h14 : k ≠ 14 := h14
  rw [if_neg h14]
  rcases pick h with ⟨h8, h⟩ | ⟨h8, h⟩ <;> rw [and_rec, Nat.ble_eq, Nat.ble_eq] at h8
  · replace h8 : 8 ≤ k ∧ k ≤ 13 := h8
    rw [if_pos h8]
    obtain ⟨b, h⟩ := pick_succ h
    have b' : 2 ^ A.rb t.tpl * (t.r0 + t.sr * (t.len - 1) + 1) ≤ 2 ^ 18 := Nat.le_of_ble_eq_true b
    rcases pick h with ⟨h5, h⟩ | ⟨-, h⟩
    · have h5 : A.rb t.tpl = 5 := Nat.eq_of_beq_eq_true h5
      obtain ⟨t1, e⟩ := pick_succ h
      obtain rfl : q = p + 1 := (Nat.succ.inj e).symm
      refine ⟨?_, by omega, by omega, by omega, fun _ _ _ => ⟨h5.ge, b'⟩⟩
      rw [h5]
      simpa using At.one (same_spec t1)
    · obtain ⟨t1, e⟩ := pick_succ h
      obtain rfl : q = p + 1 + 1 := (Nat.succ.inj e).symm
      obtain ⟨h6, t1⟩ := and_rec.1 t1
      obtain ⟨t1, t2⟩ := and_rec.1 t1
      have h6 : A.rb t.tpl = 6 := Nat.eq_of_beq_eq_true h6
      refine ⟨?_, by omega, by omega, by omega, fun _ _ _ => ⟨by omega, b'⟩⟩
      rw [h6]
      exact (At.one (same_spec t1)).append (At.one (same_spec t2))
  · replace h8 : ¬ (8 ≤ k ∧ k ≤ 13) := h8
    cases h
    rw [if_neg h8]
    exact ⟨.nil, by omega, by omega, by omega, by omega⟩

variable (A) in
def TermOk (k : ℕ) (t : Term) : Prop :=
  let d := A.dims.getD k (0, 0, 0)
  t.ty = k ∧ t.tpl < A.T ∧ A.rb t.tpl = d.2.2 ∧ t.coef < A.V ∧ t.r0 + t.sr * (t.len - 1) < 2 ^ (d.2.1 - A.rb t.tpl) ∧
    t.c0 + t.sc * (t.len - 1) < 2 ^ (d.1 - 6) ∧ Fits A k t

theorem term_sound {k} : Sound (termStep A s k) encM
    fun a t b => b.1 = a.1 + 1 ∧ TermOk A k t ∧ At s a.2 (expand A k t) b.2 := by
  intro i p l st l' h
  rcases l with _ | ⟨ty, _ | ⟨tp, _ | ⟨r0, _ | ⟨sr, _ | ⟨c0, _ | ⟨sc, _ | ⟨len, _ | ⟨coef, l⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
  obtain ⟨t, e⟩ := pick_some h
  simp only [and_rec, Nat.beq_eq, Nat.blt_eq] at t
  have e' : @Nat.rec (fun _ => Option (St × List ℕ)) none (fun p' _ => some ((i + 1, p'), l))
    (placeOf A s k p tp r0 sr c0 sc len coef (A.rb tp)) = some (st, l') := e
  cases q : placeOf A s k p tp r0 sr c0 sc len coef (A.rb tp) <;> rw [q] at e' <;> cases e'
  obtain ⟨a, b⟩ := place_spec (t := ⟨ty, tp, r0, sr, c0, sc, len, coef⟩) q
  exact ⟨⟨ty, tp, r0, sr, c0, sc, len, coef⟩, rfl, rfl, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, b⟩, a⟩

end Aggregate.Iop.Fidelity.Kernel
