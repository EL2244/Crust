import Cost.Proof.Nilas.Cells
import Cost.Proof.Nilas.Fields
import Common.Tools.Prog
/-! # The handlers inside `toCore`: the protocol's hash and the identity keys -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas.Core
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (tagIs run_tag)
variable {P : Params} {L g γ : ℕ} {v : Val} {c : Code} {m : ℕ}

theorem toll_eq (g n : ℕ) : toll g n = g * (n / 1088 + 61) := by
  unfold toll Oracles.toll; simp only [prices]; norm_num [Nat.add_assoc]
/-- The price at which an upper layer is charged. -/
abbrev dearer (g : ℕ) : ℕ := 3 * g + 2 ^ 14
theorem toll_cover (g n : ℕ) : 2 * toll g (n + 1088) + 12 * n + 2 ^ 13 ≤ toll (dearer g) n := by
  rw [toll_eq, toll_eq, Nat.add_div_right _ (by decide)]
  have : n < 1088 * (n / 1088 + 1) := by omega
  generalize n / 1088 = k at *
  nlinarith
theorem toll_dearer (g n : ℕ) : toll (dearer g) n ≤ 3 * toll g n + 16 * n + 2 ^ 20 := by
  rw [toll_eq, toll_eq]
  have : 1088 * (n / 1088) ≤ n := by omega
  generalize n / 1088 = k at *
  nlinarith
abbrev Lower (P : Params) (L : ℕ) := _root_.Nilas.Low P (stock L)
abbrev LP (P : Params) (L g γ : ℕ) := lowPort P.b L g γ
theorem ask_low (x : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv (stock L).PK P.b) :
    Ex lib 0 (LP P L g γ) (code x) (call (R := Lows P.b L) x) (fun r w => w = code r ∧ w.size ≤ 2 ^ 17) .ask ((code x).size + (LP P L g γ).fee x) :=
  ⟨Sim.ask (J := LP P L g γ) (x := x) rfl fun r u hu => Sim.ret ⟨hu, by change (code x).size + (0 + (LP P L g γ).fee x) ≤ _; omega⟩⟩
abbrev askPriv : Code := .comp .ask (.pair (.num 1) .id)
abbrev askCore : Code := .comp .ask (.pair (.num 0) .id)
theorem priv_ex (z : Priv (stock L).PK P.b) : Ex lib 0 (LP P L g γ) (code z) (priv P (stock L) z) asCode askPriv (toll g (code z).size + (code z).size + 8) :=
  ((ask_low (.inr z)).after (c' := .pair (.num 1) .id) (k := 4) rfl).mono (fun _ _ u => u.1)
    (by change 2 + (code z).size + 1 + toll g (code z).size + 4 + 1 ≤ _; omega)
theorem core_ex (x : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) : Ex lib 0 (LP P L g γ) (code x) (core P (stock L) x) (sized (2 ^ 17)) askCore
    (γ + toll g (code x).size + (code x).size + 8) :=
  ((ask_low (.inl x)).after (c' := .pair (.num 0) .id) (k := 3) rfl).mono (fun _ _ u => u) (by
    have : (LP P L g γ).fee (.inl x) ≤ γ + toll g (code x).size := by
      cases x
      exacts [(toll_mono g ((Nat.le_add_left _ _).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _), le_rfl, le_rfl, le_rfl]
    change 1 + (code x).size + 1 + _ + 3 + 1 ≤ _; omega)
theorem hash_low (y : Bytes) : Ex lib 0 (LP P L g γ) (pair (num 0) (code y)) (core P (stock L) (.hash y)) asCode askCore
    (toll g (code y).size + (code y).size + 10) :=
  ((ask_low (.inl (.hash y))).after (c' := .pair (.num 0) .id) (k := 3) rfl).mono (fun _ _ u => u.1)
    (by change 1 + (1 + (code y).size + 1) + 1 + toll g (code y).size + 3 + 1 ≤ _; omega)

/-- The protocol's hash, with `H` on the left. -/
def onCells (d : Desk P (stock L)) : (x : Bytes ⊕ Point (stock L).PK P.b) → Lower P L (Plain L P.b x)
  | .inl y => core P (stock L) (.hash y) | .inr x => answerG P (stock L) d x
theorem onO_cells (d : Desk P (stock L)) (x) : (onO x).via (onCells d) = answerG P (stock L) d x := by
  cases x <;> exact Common.via_call _ _
theorem via_cells {α : Type} (d : Desk P (stock L)) (p : _root_.Nilas.Code (stock L).PK P.b α) :
    p.via (answerG P (stock L) d) = (p.via onO).via (onCells d) := by
  rw [Cost.via_via]; exact congrArg (Prog.via · p) (funext fun x => (onO_cells d x).symm)
/-- On (the code of a point, the two tables). -/
def pointCode : Code := .ite (tagIs 0) (.comp askCore .fst)
  (.ite (tagIs 2) (.comp (cellRead 7 8 askPriv) (.pair (.comp .snd .fst) (.comp .fst .snd)))
    (.ite (tagIs 5) (.comp (cellRead 9 10 askPriv) (.pair (.comp .snd .fst) (.comp .snd .snd))) (.comp askPriv .fst)))
/-- On (the two tables, the code of a call). -/
def cellsCode : Code := .ite (.comp .fst .snd) (.comp pointCode (.pair (.comp .snd .snd) .fst)) (.comp askCore .snd)
instance : Sized cellsCode 400 := ⟨by decide +kernel⟩
variable {d : Desk P (stock L)} {t t' : Val}
theorem cell_case {X : Type} [Data X] {k : ℕ} {f : Dig × ℕ × Seed → Option (Dig × X)} (h : cells k f t) (y : Dig × ℕ × Seed) {dig pad : ℕ}
    (hd : dig < 16) (hp : pad < 16) {p : Lower P L Dig} {p' : Dig → Lower P L X}
    (e : Ex lib 0 (LP P L g γ) (pair (num dig) (code y)) p asCode askPriv (toll g (pair (num dig) (code y)).size + (pair (num dig) (code y)).size + 8))
    (e' : ∀ dg, let u := pair (num pad) (code (y.1, y.2.1, dg)); Ex lib 0 (LP P L g γ) u (p' dg) asCode askPriv (toll g u.size + u.size + 8)) :
    Ex lib 0 (LP P L g γ) (pair (code y) t) (cellProg f y p p') asCode (cellRead dig pad askPriv) (2 * toll g ((code y).size + 1088) + 6 * (code y).size + 400) := by
  have a : dig.size ≤ 4 := Nat.size_le.2 hd
  have b : pad.size ≤ 4 := Nat.size_le.2 hp
  have s : (code y).size = (code y.1).size + ((code y.2.1).size + (code y.2.2).size + 1) + 1 := rfl
  have o : (code y.2.2).size = 386 := (bytes_size _).trans (by simp)
  refine (cellRead_ex h y (n := toll g ((code y).size + 1088) + (code y).size + 20) (n' := toll g ((code y).size + 1088) + (code y).size + 200)
    (e.mono (fun _ _ => id) ?_) fun dg => (e' dg).mono (fun _ _ => id) ?_).mono (fun _ _ => id) (by omega)
  · have := toll_mono g (show (pair (num dig) (code y)).size ≤ (code y).size + 1088 by simp only [Val.size]; omega)
    simp only [Val.size] at *; omega
  · have := dig_size dg
    have z : (pair (num pad) (code (y.1, y.2.1, dg))).size = pad.size + 1 + ((code y.1).size + ((code y.2.1).size + (code dg).size + 1) + 1) + 1 := rfl
    have := toll_mono g (show (pair (num pad) (code (y.1, y.2.1, dg))).size ≤ (code y).size + 1088 by omega)
    omega
theorem run_left (a u t t' : Val) : run lib (.pair (.comp .snd .fst) (.comp .fst .snd)) (pair (pair a u) (pair t t')) = pure (pair u t, 7) := rfl
theorem run_right (a u t t' : Val) : run lib (.pair (.comp .snd .fst) (.comp .snd .snd)) (pair (pair a u) (pair t t')) = pure (pair u t', 7) := rfl
theorem point_ex (h : cells 23 d.shareCells t) (h' : cells P.b d.nonceCells t') (x : Point (stock L).PK P.b) :
    Ex lib 0 (LP P L g γ) (pair (code x) (pair t t')) (answerG P (stock L) d x) asCode pointCode (2 * toll g ((code x).size + 1088) + 6 * (code x).size + 600) := by
  have pass (j : ℕ) (u : Val) (z : Priv (stock L).PK P.b) (e : code z = pair (num j) u) (h0 : j ≠ 0) (h2 : j ≠ 2) (h5 : j ≠ 5) (hj : j < 8) :
      Ex lib 0 (LP P L g γ) (pair (pair (num j) u) (pair t t')) (priv P (stock L) z) asCode pointCode
        (2 * toll g ((pair (num j) u).size + 1088) + 6 * (pair (num j) u).size + 600) := by
    have a := toll_mono g (show (pair (num j) u).size ≤ (pair (num j) u).size + 1088 by omega)
    have b : j.size ≤ 3 := Nat.size_le.2 hj
    have p := priv_ex (g := g) (γ := γ) z
    rw [e] at p
    exact (ex_zero ((run_tag j 0 u _).trans (by rw [if_neg h0])) (ex_zero ((run_tag j 2 u _).trans (by rw [if_neg h2]))
      (ex_zero ((run_tag j 5 u _).trans (by rw [if_neg h5])) (p.after (c' := .fst) (k := 1) rfl)))).mono (fun _ _ => id)
      (by norm_num [size_log] at *; omega)
  have up (j : ℕ) (u : Val) : u.size ≤ (pair (num j) u).size := by simp only [Val.size]; omega
  cases x with
  | h y =>
    have a := toll_mono g (show (code y).size ≤ 1 + (code y).size + 1 + 1088 by omega)
    exact (ex_pos (run_tag 0 0 _ _) (by simp) ((hash_low y).after (c' := .fst) (k := 1) rfl)).mono (fun _ _ => id)
      (by change _ ≤ 2 * toll g (1 + (code y).size + 1 + 1088) + 6 * (1 + (code y).size + 1) + 600; norm_num at *; omega)
  | list C => exact pass 1 _ (.list C) rfl (by decide) (by decide) (by decide) (by decide)
  | key h S ds s τ => exact pass 3 _ (.key h S ds s τ) rfl (by decide) (by decide) (by decide) (by decide)
  | turn k => exact pass 4 _ (.turn k) rfl (by decide) (by decide) (by decide) (by decide)
  | spin k mu s ds => exact pass 6 _ (.spin k mu s ds) rfl (by decide) (by decide) (by decide) (by decide)
  | share k i op =>
    have r := cell_case (g := g) (γ := γ) h (k, i, op) (dig := 7) (pad := 8) (by decide) (by decide)
      (p' := fun dg => priv P (stock L) (.sharePad k i dg)) (priv_ex (.shareDig k i op)) fun dg => priv_ex (.sharePad k i dg)
    have q : answerG P (stock L) d (.share k i op) = cellProg d.shareCells (k, i, op) (priv P (stock L) (.shareDig k i op))
      fun dg => priv P (stock L) (.sharePad k i dg) := by unfold answerG cellProg; dsimp only; cases d.shareCells (k, i, op) <;> rfl
    have a := up 2 (code (k, i, op)); have := toll_mono g (Nat.add_le_add_right a 1088)
    rw [q]
    exact (ex_zero (run_tag 2 0 _ _) (ex_pos (run_tag 2 2 _ _) (by simp) (r.after (run_left _ _ t t')))).mono
      (fun _ _ => id) (by
        change _ ≤ 2 * toll g ((pair (num 2) (code (k, i, op))).size + 1088) + 6 * (pair (num 2) (code (k, i, op))).size + 600
        conv_lhs => norm_num [size_log]
        omega)
  | nonce k i op =>
    have r := cell_case (g := g) (γ := γ) h' (k, i, op) (dig := 9) (pad := 10) (by decide) (by decide)
      (p' := fun dg => priv P (stock L) (.noncePad k i dg)) (priv_ex (.nonceDig k i op)) fun dg => priv_ex (.noncePad k i dg)
    have q : answerG P (stock L) d (.nonce k i op) = cellProg d.nonceCells (k, i, op) (priv P (stock L) (.nonceDig k i op))
      fun dg => priv P (stock L) (.noncePad k i dg) := by unfold answerG cellProg; dsimp only; cases d.nonceCells (k, i, op) <;> rfl
    have a := up 5 (code (k, i, op)); have := toll_mono g (Nat.add_le_add_right a 1088)
    rw [q]
    exact (ex_zero (run_tag 5 0 _ _) (ex_zero (run_tag 5 2 _ _) (ex_pos (run_tag 5 5 _ _) (by simp)
      (r.after (run_right _ _ t t'))))).mono (fun _ _ => id) (by
        change _ ≤ 2 * toll g ((pair (num 5) (code (k, i, op))).size + 1088) + 6 * (pair (num 5) (code (k, i, op))).size + 600
        conv_lhs => norm_num [size_log]
        omega)
theorem cells_ex (h : cells 23 d.shareCells t) (h' : cells P.b d.nonceCells t') (x : Bytes ⊕ Point (stock L).PK P.b) :
    Ex lib 0 (LP P L g γ) (pair (pair t t') (code x)) (onCells d x) asCode cellsCode (2 * toll g ((code x).size + 1088) + 6 * (code x).size + 700) := by
  cases x with
  | inl y =>
    have a := toll_mono g (show (code y).size ≤ 1 + (code y).size + 1 + 1088 by omega)
    exact (ex_zero (k := 3) rfl ((hash_low y).after (c' := .snd) (k := 1) rfl)).mono (fun _ _ => id)
      (by change _ ≤ 2 * toll g (1 + (code y).size + 1 + 1088) + 6 * (1 + (code y).size + 1) + 700; omega)
  | inr x =>
    have a := toll_mono g (show (code x).size + 1088 ≤ 2 + (code x).size + 1 + 1088 by omega)
    exact (ex_pos (w := num 1) (k := 3) rfl (by simp) ((point_ex h h' x).after (c' := .pair (.comp .snd .snd) .fst) (k := 5) rfl)).mono (fun _ _ => id)
      (by change _ ≤ 2 * toll g (2 + (code x).size + 1 + 1088) + 6 * (2 + (code x).size + 1) + 700; omega)
variable [Ok P]
abbrev PO (P : Params) [Ok P] (L g : ℕ) : Oracles := points L (Ok.b (P := P)).2 g
theorem cells_vias (h : cells 23 d.shareCells t) (h' : cells P.b d.nonceCells t') :
    Vias lib 0 (PO P L (dearer g)).port (LP P L g γ) (pair t t') (onCells d) cellsCode :=
  Vias.of (fun _ _ => nofun) fun x u e => by
    obtain rfl : u = code x := Sum.inl.inj e
    have fit (n : ℕ) : 2 * toll g (n + 1088) + 6 * n + 700 + 7 ≤ toll (dearer g) n := by have := toll_cover g n; omega
    exact ⟨_, cells_ex h h' x, fit _⟩
/-- A program on the protocol's hash, run inside `toCore`. On (its input, the two tables). -/
theorem ex_cells {α : Type} {p : Prog (PO P L (dearer g)).Q (PO P L (dearer g)).R α} {r : Rep α} {n : ℕ} (h : cells 23 d.shareCells t)
    (h' : cells P.b d.nonceCells t') (hp : Ex lib 0 (PO P L (dearer g)).port v p r c n) :
    Ex lib 0 (LP P L g γ) (pair v (pair t t')) (p.via (onCells d)) r (.comp .fst (.serve c (viaHost cellsCode))) (n + 3) :=
  ⟨(Sim.via (cells_vias h h') hp.out).mono fun a z e ⟨y, g, ⟨h3, h4⟩, h5, h6⟩ => ⟨h5 ▸ h3, by omega⟩⟩

/-- The calls of the game's host. -/
def onDesk (d : Desk P (stock L)) : (x : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes) → Lower P L (Asks P.b L x)
  | .inl y => onCells d y
  | .inr y => (d.g.keys[y.1]?).elim (pure none) fun k => (Stock.sign (PO P L 0).hash 55 L k.2.1 k.2.2 y.2).via (onCells d)
omit [Ok P] in
theorem via_two {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via f = f x := Common.via_call _ _
theorem onFull_desk (d : Desk P (stock L)) (x) : (onFull x).via (onDesk d) = answerFull P (stock L) d x := by
  rcases x with x | ⟨p, m⟩
  · exact (Cost.via_via _ _ _).trans ((congrArg (Prog.via · (onO x)) (funext fun y => via_two _ _)).trans (onO_cells d x))
  · refine (via_two _ _).trans ?_
    unfold onDesk answerFull
    dsimp only
    cases d.g.keys[p]? with
    | none => rfl
    | some k =>
      exact (Common.via_sign' ..).trans ((congrArg (Stock.sign · 55 L k.2.1 k.2.2 m) (funext fun y => (via_two _ _).trans (via_two _ _).symm)).trans
        (Common.via_sign' ..).symm)
/-- On ((the two tables, the keys), the code of a call). -/
def deskCode (sign : Code) : Code := .ite (.comp .fst .snd)
  (orElse (ap .get (.comp .snd .fst) (.comp .fst (.comp .snd .snd)))
    (.comp (.comp .fst (.serve sign (viaHost cellsCode))) (.pair (.pair (.comp .snd .snd) (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .fst (.comp .fst .fst))))
    (.num 0))
  (.comp cellsCode (.pair (.comp .fst .fst) (.comp .snd .snd)))
instance {s : Code} {n : ℕ} [h : Sized s n] : Sized (deskCode s) (n + 900) := ⟨by unfold deskCode; exact Sized.out.trans (by norm_num [size_log]; omega)⟩
theorem desk_vias (hs : SignCode) (hL : L < 2 ^ 16) (h : cells 23 d.shareCells t) (h' : cells P.b d.nonceCells t') {u : Val} (hk : keyring d.g.keys u) :
    Vias lib 0 (fullPort P.b L (dearer g) (fun _ => signFee (dearer g) L + 2 ^ 10)) (LP P L g γ) (pair (pair t t') u) (onDesk d) (deskCode (hs L hL).code) :=
  Vias.of (fun _ _ => nofun) fun x w e => by
    obtain rfl : w = code x := Sum.inl.inj e
    rcases x with y | ⟨p, msg⟩
    · exact ⟨_, (ex_zero (k := 3) rfl ((cells_ex h h' y).after (c' := .pair (.comp .fst .fst) (.comp .snd .snd)) (k := 7) rfl)).mono
        (fun r w e => ⟨e, e ▸ (PO P L 0).reply_fits y r⟩) le_rfl, by
          have := toll_cover g (code y).size; change _ ≤ toll (dearer g) (code y).size; omega⟩
    · let v := pair (pair (pair t t') u) (code (.inr (p, msg) : (Bytes ⊕ Point (stock L).PK P.b) ⊕ ℕ × Bytes))
      have a : Ev lib v d.g.keys[p]? (maybe keyPair) (ap .get (.comp .snd .fst) (.comp .fst (.comp .snd .snd))) (2 * (code p).size + 11) :=
        ⟨_, _, rfl, hk.1 p, by change 3 + 5 + 1 + 2 * (code p).size + 1 ≤ _; omega⟩
      have e : (code (p, msg)).size = (code p).size + (code msg).size + 1 := rfl
      have f : toll (dearer g) ((code msg).size + 2 ^ 10) ≤ 2 * toll (dearer g) (code (p, msg)).size := by
        rw [toll_eq, toll_eq, ← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨_, ex_pos (w := num 1) (k := 3) rfl (by simp) (Ex.caseOption (r' := fun r w => w = code (α := Option Sig) r ∧ w.size ≤ 2 ^ 16)
        (fun o : Option ((stock L).PK × (stock L).SK) => o.elim (pure none) fun k => (Stock.sign (PO P L 0).hash 55 L k.2.1 k.2.2 msg).via (onCells d)) a
        (n' := 1) (Ex.pure (h := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩))
        (n'' := signFee (dearer g) L + toll (dearer g) ((code msg).size + 2 ^ 10) + 2 ^ 4 * (code msg).size + 24) fun z => ?_), ?_⟩
      · obtain ⟨k, _, rfl, hz⟩ := z
        exact ((ex_cells h h' ((hs L hL).spec (PO P L (dearer g)) rfl k.2 msg hz)).after (k := 17) rfl).mono (fun _ _ => id) (by
          have e : (PO P L (dearer g)).g = dearer g := rfl
          rw [e]; omega)
      · change _ ≤ signFee (dearer g) L + 2 ^ 10 + 2 * toll (dearer g) (code (p, msg)).size + 2 ^ 5 * (code (p, msg)).size
        omega
end Cost.Nilas.Core
