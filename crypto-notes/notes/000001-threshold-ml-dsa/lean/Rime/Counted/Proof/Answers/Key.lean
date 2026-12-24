import Rime.Counted.Proof.Answers.Flag
open Cost Rime.Counted.Library.Tables Rime.Counted.Strings Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
namespace Rime.Counted.Answers
open Classical Cost.Val Function Rime.Keygen
open Rime
open Common (Bytes)
open Rime.Encoding (le16 le64 bytes_length le64_length)
open Cost.Data (code)
variable {x : Caps} {y : Bytes} {n k : ℕ} {σ av hv : ℕ → ℕ} {tv : ℕ → ℕ → ℕ}

theorem body_zero : body (0 : B n).bytes = 0 := by rw [B.bytes, ← Ans.digits_eq]; simp [digits]
theorem flat_cons (a : Key) (l : List Key) : pack (flat (a :: l)) = body a.bytes + pack (flat l) * 2 ^ 256 := by
  rw [show flat (a :: l) = a.bytes ++ flat l from rfl, pack_append, bytes_length]
theorem hole : ∀ (l : List Key) j (h : j < l.length), pack (flat (l.set j 0)) + body l[j].bytes * 2 ^ (256 * j) = pack (flat l)
  | a :: l, 0, _ => by rw [List.set_cons_zero, flat_cons, flat_cons, body_zero]; simp; omega
  | a :: l, j + 1, h => by
    have := hole l j (by simpa using h)
    rw [List.set_cons_succ, flat_cons, flat_cons, ← this, List.getElem_cons_succ, Nat.mul_succ, pow_add]; ring
theorem cat_body {m : ℕ} : ∀ {n : ℕ} (f : Fin n → B m) (t : ℕ → X), (∀ j : Fin n, (t j).val σ av tv = body (f j).bytes) →
    (cat (8 * m) ((List.range n).map t) (.lit 0 0)).val σ av tv = body ((List.ofFn f).flatMap B.bytes)
  | 0, _, _, _ => rfl
  | n + 1, f, t, h => by
    have := cat_body (fun j => f j.succ) (fun j => t (j + 1)) fun j => h j.succ
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.ofFn_succ, List.flatMap_cons, body_append, bytes_length, ← this, ← h 0, Nat.add_comm]; rfl
theorem byte_low {a b i : ℕ} (h : i < k) : (a % 2 ^ (8 * k) + hiV b (8 * k)) / 256 ^ i % 256 = a / 256 ^ i % 256 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  rw [hiV, ← pow8, pow_add, pow_succ' 256 j, mul_comm (b / _), mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
theorem byte_high {a b i : ℕ} (h : k ≤ i) : (a % 2 ^ (8 * k) + hiV b (8 * k)) / 256 ^ i = b / 256 ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
  rw [hiV, pow_add, pow8 k, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]
theorem splice (a : ℕ) (o : B n) : bytesAt n (a % 2 ^ (8 * k) + hiV (pb o) (8 * k)) = fun i => if i.val < k then bytesAt n a i else o i := funext fun i => by
  split_ifs with c
  · exact Fin.ext (byte_low c)
  · rw [← congrFun (bytesAt_pb o) i]; exact congrArg (Fin.ofNat 256) (byte_high (not_lt.1 c))
theorem bytesAt_getD (p : Bytes) (i : Fin n) (h : i.val < p.length) (z) : bytesAt n (pack p) i = p.getD i z := by
  obtain ⟨m, e⟩ : ∃ m, p.length = m := ⟨_, rfl⟩
  obtain ⟨b, rfl⟩ := of_len e
  rw [pb_def]; rw [bytes_length] at h
  exact (congrFun (bytesAt_pb b) ⟨i, h⟩).trans (by simp [B.bytes, h])
theorem splice_bytes {a : ℕ} (p : Bytes) (o : B n) (l : p.length = k) (h : a % 2 ^ (8 * k) = body p) :
    bytesAt n (a % 2 ^ (8 * k) + hiV (pb o) (8 * k)) = fun i : Fin n => p.getD i (o i) := by
  rw [h, ← pack_low, l, splice]
  funext i; split_ifs with c
  exacts [bytesAt_getD p i (l ▸ c) _, (List.getD_eq_default _ _ (by omega)).symm]
theorem cut_eq (o : B n) (h : k ≤ n) : Stream.cut (Whole.stream o) 0 k = bytesAt k (pb o) := funext fun i => by
  have := congrFun (bytesAt_pb o) ⟨i, i.2.trans_le h⟩
  simp only [Stream.cut, Whole.stream, Nat.zero_add, dif_pos (i.2.trans_le h)]; exact this.symm
theorem body_bytesAt (u : ℕ) : body (bytesAt n u).bytes = u % 2 ^ (8 * n) := by
  have := code_bytesAt (Nat.mod_lt u (Nat.two_pow_pos (8 * n))); rw [bytesAt_mod, code_pb, pb_eq] at this; exact Nat.add_right_cancel (num.inj this)
theorem cuts_none {a o} : ∀ {l : List (ℕ × ℕ)}, (∀ c ∈ l, σ c.1 = 0) → lowV σ a l + highV σ o l = o
  | [], _ => Nat.zero_add _ | c :: l, h => by rw [lowV, highV, if_pos (h c (by simp)), if_pos (h c (by simp))]; exact cuts_none fun q hq => h q (by simp [hq])
theorem cuts_one {a o b} : ∀ {l : List (ℕ × ℕ)}, (∃ c ∈ l, σ c.1 ≠ 0) → (∀ c ∈ l, σ c.1 ≠ 0 → c.2 = b) → lowV σ a l + highV σ o l = a % 2 ^ b + hiV o b
  | c :: l, e, h => by
    rw [lowV, highV]; split_ifs with q
    · exact cuts_one (by simpa [q] using e) fun u hu => h u (by simp [hu])
    · rw [h c (by simp) q]
theorem code_four {α β : Type} [_root_.Cost.Data α] [_root_.Cost.Data β] (t : ℕ) (a : α) (m : ℕ) (b : β) : code (t, a, m, b) = pair (num t) (pair (code a) (pair (num m) (code b))) := rfl
theorem key_eq {up P t m} {a : Dig} {b : Bytes} (h1 : σ 44 = t) (h2 : σ 45 = pb a) (h3 : σ 46 = m) (h4 : σ 47 = pack b) : keyV (spec n up P) σ = shownKey t a m b := by
  rw [shownKey, code_four, code_pb, ← h1, ← h2, ← h3, show code b = num (pack b) from rfl, ← h4]; rfl

variable (r : x.ρ ∈ Rime.rows) {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {g T : ℕ} {up sis : Bool}
  (O : Obeys (parted d gid g (short (pack y) 6657) T) (tabled d set) 0 (prog x.ρ.n up sis (pars x)) σ)
include r O
theorem shown_at {a : Key} (h : σ 11 ≠ 0 ∨ σ 19 ≠ 0) (e : σ 18 = body a.bytes) : σ 20 = (Keygen.named (d.box x.T) a).elim 0 (· + 1) := by
  rw [e20 O, if_pos h, e, Nat.mod_eq_of_lt (body_lt' a), tabled, bytesAt_body, Keygen.named]
  change _ = ((d.shown.find? (·.2 = a)).map _).elim 0 _
  cases d.shown.find? _ <;> rfl
theorem key_seed {a sid} (e : x.C.sort y = .h (.pieceKey a sid x.U)) : σ 20 = (Keygen.named (d.box x.T) a).elim 0 (· + 1) := by
  have h := (f11 r O).2 ⟨a, sid, e⟩; have f := key_has _ _ _ ((is_key r).1 e)
  exact shown_at r O (.inl h) (by rw [e18 O, if_pos h, near r O (by have := (cut_facts r).1; omega) f.1, f.2.2.1])
theorem f22 : σ 22 ≠ 0 ↔ ∃ a sid m, x.C.sort y = .h (.pieceKey a sid x.U) ∧ Keygen.named (d.box x.T) a = some m := by
  rw [e22 O, f11 r O]
  refine ⟨fun ⟨⟨a, sid, e⟩, h⟩ => ?_, fun ⟨a, sid, m, e, h⟩ => ⟨⟨a, sid, e⟩, by rw [key_seed r O e, h]; nofun⟩⟩
  rw [key_seed r O e] at h
  cases q : Keygen.named (d.box x.T) a with
  | none => rw [q] at h; exact absurd rfl h
  | some m => exact ⟨a, sid, m, e, q⟩
theorem deal_facts {pid j l} (e : Dealt (x := x) y pid j l) : ∃ h : slot (G := x.G) x.U x.dl j < l.length, σ 0 = pack y ∧ σ 18 = body l[slot (G := x.G) x.U x.dl j].bytes ∧
    σ 20 = (Keygen.named (d.box x.T) l[slot (G := x.G) x.U x.dl j]).elim 0 (· + 1) ∧ ∀ i < x.ρ.n, σ (13 + i) ≠ 0 → (pars x).slot i = slot (G := x.G) x.U x.dl j := by
  have lt : slot (G := x.G) x.U x.dl j < l.length := e.2.2 ▸ List.idxOf_lt_length_of_mem e.2.1
  have c := cut_facts r
  have ll : l.length ≤ most x.ρ.n := e.2.2 ▸ (List.length_filter_le ..).trans (led_most r x.dl)
  have f := deal_has _ _ _ _ ((is_deal r (by omega)).1 e.1)
  have s0 := near r O (by omega) f.1
  have one (i) (hi : i < x.ρ.n) (h : σ (13 + i) ≠ 0) : (pars x).slot i = slot (G := x.G) x.U x.dl j := by
    obtain ⟨p, z, q⟩ := (f13 r O ⟨i, hi⟩).1 h
    have := e.1.symm.trans q.1
    simp only [Ora.h.injEq, Point.dealDigest.injEq] at this
    simp only [pars, partyOf, dif_pos hi, if_pos q.2.1, this.2.2.1]
  have n11 : ¬ σ 11 ≠ 0 := by rw [f11 r O, e.1]; simp
  have s18 : σ 18 = body l[slot (G := x.G) x.U x.dl j].bytes := by
    rw [e18 O, if_neg n11]
    refine picks_one ⟨_, List.mem_map_of_mem (List.mem_range.2 j.2), (f13 r O j).2 ⟨pid, l, e⟩⟩ ?_
    simp only [List.forall_mem_map, List.mem_range, yes_var]
    intro i hi h
    rw [one i hi h, ← flat_slice l _ lt, ← f.2.2.2.2.2.2, slice_shift, ← s0]; rfl
  exact ⟨lt, s0, s18, shown_at r O (.inr ((f19 r O).2 ⟨pid, j, l, e⟩)) s18, one⟩
theorem f21 : σ 21 ≠ 0 ↔ ∃ pid j l m, Dealt (x := x) y pid j l ∧ (l[slot (G := x.G) x.U x.dl j]?).bind (Keygen.named (d.box x.T)) = some m := by
  rw [e21 O, f19 r O]
  refine ⟨fun ⟨⟨pid, j, l, e⟩, h⟩ => ?_, fun ⟨pid, j, l, m, e, h⟩ => ⟨⟨pid, j, l, e⟩, ?_⟩⟩
  all_goals obtain ⟨lt, -, -, q, -⟩ := deal_facts r O e
  · rw [q] at h
    cases u : Keygen.named (d.box x.T) l[slot (G := x.G) x.U x.dl j] with
    | none => rw [u] at h; exact absurd rfl h
    | some m => exact ⟨pid, j, l, m, e, by rw [List.getElem?_eq_getElem lt, Option.bind_some, u]⟩
  · rw [List.getElem?_eq_getElem lt, Option.bind_some] at h; rw [q, h]; nofun
omit r O in
variable (av tv hv) in
def Digs (up : Bool) (P : Pars) (σ : ℕ → ℕ) : Prop := ∀ j < 5, σ (4 + j) = if (up && P.cor j) ∧ σ 2 ≠ 0 then
  hv ((σ 3 + (body (mid j 32) + slice (σ 0) (144 + 32 * j) 32 * 2 ^ 144) * 2 ^ 1088) % 2 ^ 1488) else 0
omit r O in
theorem sig_digs {P} (o : P.Ok n) (σ) : Digs hv up P (sig hv av tv 0 (prog n up sis P) σ) := fun j h => by
  have := sig_at (hv := hv) (av := av) (tv := tv) _ 0 σ (prog_ok (up := up) (sis := sis) o) (4 + j) (by rw [prog_length]; omega)
  have q : (prog n up sis P)[4 + j]'(by rw [prog_length]; omega) = digLine up P j := by interval_cases j <;> rfl
  rw [Nat.zero_add, q, digLine, Line.val] at this
  simp only [X.val, coinAt, val_fld] at this
  exact this.trans (if_congr Iff.rfl rfl rfl)
def digsOf (F : (p : Piece) → p.Ans x.L) (pid : Dig) (c : Party x.G → Key) (j : Party x.G) : Dig :=
  if Honest j then 0 else Stream.cut (Whole.stream (F (.str (x.C.code (.h (.coin pid j (c j))))))) 0 64
def hashOf (F : (p : Piece) → p.Ans x.L) (u : ℕ) : ℕ := pb (n := x.L) (F (.str (bytesAt 186 u).bytes)) % 2 ^ 512
theorem digs_at {F V c} (D : Digs (hashOf F) up (pars x) σ) (h : σ 2 ≠ 0) (e : x.C.sort y = .h (.rho V c)) (j : Party x.G) :
    σ (4 + j) = body (digsOf F (d.pid.getD 0) c j).bytes := by
  have u := ((f2 r O).1 h).1; subst u
  have f := rho_has V c ((is_rho r).1 e)
  have cr : (pars x).cor j ↔ ¬ Honest j := by simp [pars, partyOf, show j.val < x.ρ.n from j.2, Honest]
  rw [D j (j.2.trans_le (row_small r).1), digsOf, Bool.true_and]
  by_cases q : Honest j
  · rw [if_neg fun a => cr.1 a.1 q, if_pos q, body_zero]
  · have p : parted d gid g (short (pack y) 6657) T 5 % 2 ^ 512 = body (d.pid.getD 0).bytes := by
      rw [parted]; cases d.pid
      exacts [by rw [Option.getD_none, body_zero, Option.elim_none, Nat.zero_mod], by rw [Option.getD_some, Option.elim_some, pb_mod (n := 64)]]
    obtain ⟨b, hb⟩ := of_len (coin_has (x := x) (d.pid.getD 0) j (c j) rfl).1
    have key : σ 3 + (body (mid j 32) + slice (σ 0) (144 + 32 * j) 32 * 2 ^ 144) * 2 ^ 1088 = body b.bytes := by
      rw [hb, e3 O, if_pos rfl, p, near r O (cut_facts r).2.1 f.1, f.2.2.2.2.2 j, code_coin]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, body_append, List.length_append, heads, bytes_length, mid_len]; ring
    rw [if_pos ⟨cr.2 q, h⟩, if_neg q, key, Nat.mod_eq_of_lt (body_lt' b), hashOf, bytesAt_body, hb, cut_eq _ (by have := (long_facts r).1; omega), body_bytesAt]
theorem f9 {F V c z} (D : Digs (hashOf F) up (pars x) σ) (h : σ 2 ≠ 0) (e : x.C.sort y = .h (.rho V c)) (t : d.toss = some z) (hh : Honest (G := x.G) x.W.h) :
    σ 9 ≠ 0 ↔ ∀ j, if Honest j then j ≠ x.W.h → c j = z.2.2.1 j else digsOf F (d.pid.getD 0) c j = z.2.2.2 j := by
  have f := rho_has V c ((is_rho r).1 e); have n5 := (row_small r).1
  rw [e9 O, and_iff_right ((f2 r O).1 h).1, and_iff_right h, near r O (cut_facts r).2.1 f.1]
  refine Iff.trans ⟨fun a (j : Party x.G) => a j.val j.2, fun a j hj => a ⟨j, hj⟩⟩ (forall_congr' fun j : Party x.G => ?_)
  have jn : j.val < x.ρ.n := j.2
  have cr : (pars x).cor j ↔ ¬ Honest j := by simp [pars, partyOf, jn, Honest]
  have a1 : parted d gid g (short (pack y) 6657) T (9 + j) = pb (z.2.2.1 j) := by
    have : parted d gid g (short (pack y) 6657) T (9 + j) = d.toss.elim 0 fun z => (List.ofFn z.2.2.1)[j.val]?.elim 0 pb := by
      generalize j.val = i at *; have : i < 5 := by omega
      interval_cases i <;> rw [parted] <;> first | rfl | nofun
    rw [this, t, Option.elim_some, List.getElem?_ofFn, dif_pos j.2, Option.elim_some]
  have a2 : parted d gid g (short (pack y) 6657) T (14 + j) = pb (z.2.2.2 j) := by
    have : parted d gid g (short (pack y) 6657) T (14 + j) = d.toss.elim 0 fun z => (List.ofFn z.2.2.2)[j.val]?.elim 0 pb := by
      generalize j.val = i at *; have : i < 5 := by omega
      interval_cases i <;> rw [parted] <;> first | rfl | nofun
    rw [this, t, Option.elim_some, List.getElem?_ofFn, dif_pos j.2, Option.elim_some]
  rw [a1, a2, pb_mod (n := 32), pb_mod (n := 64), digs_at r O D h e j, f.2.2.2.2.2 j, body_eq', body_eq']
  by_cases q : Honest j
  · rw [if_neg fun a => cr.1 a q, if_pos q]; exact imp_congr_left (not_congr Fin.val_inj)
  · rw [if_pos (cr.2 q), if_neg q]
end Rime.Counted.Answers
