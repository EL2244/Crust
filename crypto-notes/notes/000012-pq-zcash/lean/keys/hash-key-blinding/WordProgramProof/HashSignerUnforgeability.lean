import WordProgramProof.AbstractUnforgeability
import WordProgramProof.ProfileTest
import WordProgramProof.StoppedColumns
import WordProgramProof.RelationToRows
import WordProgramProof.WitnessLedger
/-! The row's signer on hash calls, and its unforgeability from collisions in the random-function model. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding PT
attribute [local irreducible] instFintypeQ
variable {π : FamilyFormats.Par} {α : Type}
/-- lanes l, tag (kd, 0, i) -/
def pnt (l : List W) (kd i : ℕ) : FamilyFormats.St := fun j => if j.1 = 20 then .ofNat 64 (0x9f * 2 ^ 56 + kd * 2 ^ 32 + i) else l.getD j 0
theorem pnt_tag (k : π.kf = false) (l) {kd i} (a : kd < 256) (b : i < 2 ^ 32) : kind π (pnt l kd i) = kd ∧ ii π (pnt l kd i) = i := by
  simp only [kind, ii, TL, k, pnt, Bool.false_eq_true, if_false, show (20 : Fin 25).1 = 20 from rfl, if_true, BitVec.toNat_ofNat]; omega
theorem pnt_rd {l : List W} (h : l.length = 20) (kd i) : ((List.range 20).map fun n => pnt l kd i (.ofNat 25 n)) = l := List.ext_getElem (by simp [h]) fun n _ m => by
  simp [pnt, Fin.ofNat, Nat.mod_eq_of_lt (show n < 25 by omega), show n ≠ 20 by omega, m]
theorem colH_at {K M C Qq S} [Field K] (F : Fr K M C) (B : PC K Qq M C S) (d x) {i} (h : i < B.w) : (F.colH B d x).getD i 0 = (cmb B.B B.k (F.tb d i)).eval x := (gd_vec _ (by omega)).trans (by rw [if_pos h])
variable (co : List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π))
/-- the prover's tree; after each message the program co (steps, nonce search) turns the last cell into the next -/
def plO : PT Q (Cell0 π) α → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Option (List (List Q) × α))
  | .ret a, h, _ => .ret (some (h, a))
  | .abort, _, _ => .ret none
  | .send m k, h, c => (co (h ++ [m]) c).bind (plO k (h ++ [m]))
  | .coin k, h, c => plO (k c) h c
/-- the cell after the messages h; co [] hashes nodes and cap -/
def stg (f : FamilyFormats.St → Ent π) (h : List (List Q)) : Cell0 π := (h.foldl (fun a m => (a.1 ++ [m], (co (a.1 ++ [m]) a.2).run f)) ([], (co [] default).run f)).2
theorem stg_nil (f) : (co [] default).run f = stg co f [] := rfl
theorem plO_run (f) (p : PT Q (Cell0 π) α) : ∀ h, (plO co p h (stg co f h)).run f = play (stg co f) p h := by
  have : ∀ (h : List (List Q)) (a : _ × Cell0 π), (h.foldl (fun a m => (a.1 ++ [m], (co (a.1 ++ [m]) a.2).run f)) a).1 = a.1 ++ h := fun h => by induction h <;> simp [*]
  induction p with
  | ret | abort => exact fun _ => rfl
  | coin k ih => exact fun h => ih _ h
  | send m k ih => exact fun h => (run_bnd ..).trans (.trans (by rw [stg, stg, List.foldl_append, List.foldl_cons, this]; rfl) (ih _))
theorem plO_log {f} {φ : Ent π → Prop} (k : ∀ v ≠ [], ∀ c D, ∀ e ∈ (ro π).log f (co v c) D, e ∈ D ∨ φ e) (p : PT Q (Cell0 π) α) : ∀ h c D, ∀ e ∈ (ro π).log f (plO co p h c) D, e ∈ D ∨ φ e := by
  induction p with
  | ret | abort => exact fun _ _ _ _ => .inl
  | coin _ ih => exact fun _ _ => ih _ _ _
  | send m _ ih => intro h c D e x; rw [plO, Ideal.log_bnd] at x; exact (ih _ _ _ e x).elim (k _ (by simp) _ _ e) .inr
theorem plO_pub (k : ∀ h c, Pub (co h c)) (p : PT Q (Cell0 π) α) : ∀ h c, Pub (plO co p h c) := by
  induction p with
  | ret | abort => exact fun _ _ => .ret
  | coin _ ih => exact fun _ _ => ih _ _ _
  | send _ _ ih => exact fun _ _ => (k _ _).bind (ih _)
/-- the public calls: no column, no mask, and after the first message no node that co [] did not hash -/
def Calls : Prop := (∀ v c, Pub (co v c)) ∧ ∀ f, ∀ v ≠ [], ∀ c D, ∀ e ∈ (ro π).log f (co v c) D, e ∈ D ∨ kind π e.1 ≠ 3 ∨ e ∈ (ro π).log f (co [] default) ∅
theorem flat_at {n} : ∀ {t} (f : Fin t → List Q), (∀ j, (f j).length = n) → ∀ j : Fin t, ((List.ofFn f).flatten.drop (j * n)).take n = f j
  | t + 1, f, h, j => by
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero => simp [← h 0]
    | succ j => rw [Fin.val_succ, Nat.succ_mul, add_comm, ← List.drop_drop, List.drop_left' (h 0), flat_at _ (fun _ => h _)]
theorem pr_inst {C : Type} (a b : Fintype C) (p : C → Prop) : @pr C a p = @pr C b p := Subsingleton.elim a b ▸ rfl
theorem one {X : Type} [Fintype X] (y : X) {n} (l : 2 ^ n ≤ Fintype.card X) : pr (· = y) ≤ 1 / 2 ^ n := by
  rw [pr_eq, av, sum_ite_eq' univ y, if_pos (mem_univ _)]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
theorem card2 : Fintype.card (Rows.D × Rows.D) = 2 ^ 512 := by rw [Fintype.card_prod, BlakeCipher.card_D, ← pow_add]
/-- F = the key's image; wp = the word program; x = public lanes s, c, c'; y = witness words; nu = public lanes of the mask calls; dec = masks read off M calls; co = all public calls -/
structure Dev (π : Par) (s : Sh) (P : Prog) (Key Tk Rq : Type) (M : ℕ) where
  F : Key → Tk
  lab : Rq → Rows.D
  wp : Rq → Prog
  x : Tk → Rq → ℕ → W
  y : Key → Rq → ℕ → W
  nu : Rq → List W
  dec : (Fin (M + 1) → Bn π) → (F0 π s P 0).Om (C0 π s 0)
  co : Tk → Rq → (Fin (s.t * 2 ^ s.d) → Bn π) → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π)
namespace Dev
variable {s : Sh} {P : Prog} {Key Tk Rq : Type} {M : ℕ} (d : Dev π s P Key Tk Rq M)
/-- released: all messages with the opened columns and the last coin (none = a refusal), and the answers of ALL column calls -/
abbrev Rl (π : Par) (s : Sh) := Option (List (List Q) × (Fin 7 → Q)) × (Fin (s.t * 2 ^ s.d) → Bn π)
noncomputable def hd (a : Key) (r : Rq) (ω : (F0 π s P 0).Om (C0 π s 0)) : Fr.Hd Q := let x := d.x (d.F a) r; (F0 π s (d.wp r) x).mask (C := C0 π s x) (sym (d.y a r)) ω
noncomputable def tree (a : Key) (r : Rq) (ω : (F0 π s P 0).Om (C0 π s 0)) : PT Q (Cell0 π) (Fin 7 → Q) := let x := d.x (d.F a) r; (F0 π s (d.wp r) x).gp ((F0 π s (d.wp r) x).hon (C0 π s x) (d.hd a r ω))
/-- THE SIGNER: masks on a fresh 64-byte secret, one call a column, then the honest prover -/
noncomputable def sgn : Sgn π Key Rq (Rl π s) (fun _ => Fin (M + 1)) (fun _ => Fin (s.t * 2 ^ s.d)) (Rows.D × Rows.D) where
  mp r k i := pnt (k.1.l ++ k.2.l ++ d.nu r) 5 i
  cp a r g j := let x := d.x (d.F a) r; pnt (colB x ((F0 π s (d.wp r) x).colH (C0 π s x) (d.hd a r (d.dec g)) (om cbQ j))) 2 j
  pub a r g h := let c := d.co (d.F a) r h; ((c [] default).bind (plO c (d.tree a r (d.dec g)) [])).bind fun o => .ret (o, h)
noncomputable def sim (f : (ro π).Ω) (e : Tk) (r : Rq) (h : Fin (s.t * 2 ^ s.d) → Bn π) (v : List (List Q) × (Fin 7 → Q)) : ℝ := let x := d.x e r; pr fun τ : (F0 π s (d.wp r) x).Tp (C0 π s x) => play (stg (d.co e r h) ((ro π).ans f)) ((F0 π s (d.wp r) x).gp ((F0 π s (d.wp r) x).sim τ)) [] = some v
structure OK : Prop where
  lab : ∀ e r, ∀ i < 4, d.x e r i = (d.lab r).l.getD i 0
  rel : ∀ a r, (d.wp r).Holds (d.y a r) fun n => d.x (d.F a) r (4 + n)
  dec : Unif d.dec
  co : ∀ e r h, Calls (d.co e r h)
  num : π.kf = false ∧ M < 2 ^ 31 ∧ 3 ≤ s.w ∧ 0 < s.d
attribute [local irreducible] Fr.gp Fr.colH colB Fr.hon Fr.mask Fr.sim cmb play stg
theorem vw_eq (k : d.OK) (f a r g h) : d.sgn.vw f a r g h = let c := d.co (d.F a) r h; ((play (stg c ((ro π).ans f)) (d.tree a r (d.dec g)) [], h), {e ∈ (ro π).log f (c [] default) ∅ | kind π e.1 = 3}) := by
  dsimp only [Sgn.vw, sgn]
  rw [run_bnd, run_bnd, stg_nil, plO_run, Ideal.log_bnd, Ideal.log_bnd, Ideal.log, OP.run]
  exact congrArg _ (Finset.ext fun e => by rw [mf, mf]; exact and_congr_left fun x => ⟨fun m => (plO_log _ ((k.co ..).2 f) _ _ _ _ e m).elim id (·.resolve_left (· x)), fun m => Ideal.sub_log _ _ _ _ m⟩)
variable {d} [Fintype Key] [Nonempty Key] [Fintype Tk]
attribute [local irreducible] pr in
theorem sgn_ok (o : s.ok P = true) (p : ∀ r, (d.wp r).ok = true ∧ s.ok (d.wp r) = true ∧ s.hz (d.wp r) = true) (k : d.OK) : d.sgn.OK d.F d.lab (fun _ z => if h : kind π z = 2 ∧ ii π z < s.t * 2 ^ s.d then .inr ⟨_, h.2⟩ else .inl (.ofNat _ (ii π z)))
    (fun _ l j => ∃ v u, l.1 = some v ∧ (C0 π s 0).ps v.2 u = j) (fun r l j => pnt (colB ((d.lab r).l.getD · 0) ((((l.1.elim [] (·.1)).getLastD []).drop (j / 2 ^ s.d * (s.w + 3))).take (s.w + 3))) 2 j) (1 / 2 ^ 512) (M + 1 + s.t * 2 ^ s.d) := by
  obtain ⟨kf, m, w3, d0⟩ := k.num
  obtain ⟨⟨-, -, w5, -, -, -, -, -, t0, -, -, nn, -⟩, -⟩ := Sh.el o
  have cb : ∀ e r l, colB (d.x e r) l = colB ((d.lab r).l.getD · 0) l := fun e r l => by unfold colB; rw [List.map_congr_left fun i m => k.lab e r i (List.mem_range.1 m)]
  have cq : 2 ^ 512 ≤ Fintype.card (Fin (s.w + 1) → Q) := by rw [Fintype.card_fun, card_Q, Fintype.card_fin, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  have sy : ∀ {a r g j u}, d.sgn.cp a r g j = u → (fun i : Fin (s.w + 1) => (cmb XP s.K0 ((F0 π s (d.wp r) (d.x (d.F a) r)).tb (d.hd a r (d.dec g)) i)).eval (om cbQ j)) =
      fun i : Fin (s.w + 1) => (C0 π s 0).dU ((List.range 20).map fun n => u (.ofNat 25 n)) i := by
    rintro a r g j _ rfl; funext i
    exact ((congrArg ((C0 π s 0).dU · i) (pnt_rd (by simp [colB]) 2 j)).trans ((dU_col _ _ _ (by omega)).trans (colH_at _ (C0 π s (d.x (d.F a) r)) _ _ (show i.1 < s.w + 2 by omega)))).symm
  have hd : ∀ f a r h v q (j : Fin (s.t * 2 ^ s.d)), (∀ u, (C0 π s 0).ps q u ≠ j) → ∀ Z : _ → Prop, pr (fun g => play (stg (d.co (d.F a) r h) ((ro π).ans f)) (d.tree a r (d.dec g)) [] = some (v, q) ∧
      Z fun i : Fin (s.w + 1) => (cmb XP s.K0 ((F0 π s (d.wp r) (d.x (d.F a) r)).tb (d.hd a r (d.dec g)) i)).eval (om cbQ j)) = d.sim f (d.F a) r h (v, q) * pr Z := fun f a r h v q x0 hx Z =>
    (k.dec.pr fun ω => play _ (d.tree a r ω) [] = some (v, q) ∧ Z fun i : Fin (s.w + 1) => (cmb XP s.K0 ((F0 π s (d.wp r) (d.x (d.F a) r)).tb (d.hd a r ω) i)).eval (om cbQ x0)).trans
      ((pr_inst ..).trans ((row_hide (p r).1 (p r).2.1 (p r).2.2 (d.x (d.F a) r) (k.rel a r) (stg (d.co (d.F a) r h) ((ro π).ans f)) v q (x0 := x0) hx Z).trans (congrArg₂ _ (pr_inst ..) (pr_inst ..))))
  have p1 : pr (fun _ : Fin (s.w + 1) → Q => True) = 1 := by rw [pr_eq]; simp [av_const]
  refine ⟨fun _ => by simp, fun r u i => ?_, fun a r g j => ?_, fun a r g h => (((k.co ..).1 _ _).bind (plO_pub _ (k.co ..).1 _ _)).bind fun _ => .ret, fun r i u => ?_, fun a r j u => ?_, fun f a r g h j ⟨v, u, e, x⟩ => ?_, fun f a r h ⟨⟨v, h'⟩, L⟩ j u n => ?_, fun f a b r h e G => ?_⟩
  · have := pnt_tag kf (u.1.l ++ u.2.l ++ d.nu r) (kd := 5) (i := i) (by omega) (by omega)
    exact ⟨this.1, (dif_neg fun x => absurd (this.1.symm.trans x.1) (by omega)).trans (congrArg _ (Fin.ext ((congrArg (· % _) this.2).trans (Nat.mod_eq_of_lt i.2))))⟩
  · have := fun l => pnt_tag kf l (kd := 2) (i := j) (by omega) (by omega)
    exact ⟨⟨(this _).1, by rw [sgn]; dsimp only; rw [cb]; unfold colB; rfl⟩, (dif_pos ⟨(this _).1, (this _).2.trans_lt j.2⟩).trans (congrArg _ (Fin.ext (this _).2))⟩
  · exact (pr_mono fun x e => e ▸ rfl).trans (one (d4 u 0, d4 u 4) card2.ge)
  · refine (pr_mono fun g => sy).trans ?_
    generalize (fun i : Fin (s.w + 1) => (C0 π s 0).dU _ i) = y
    refine (k.dec.pr fun ω => (fun i : Fin (s.w + 1) => (cmb XP s.K0 ((F0 π s (d.wp r) (d.x (d.F a) r)).tb (d.hd a r ω) i)).eval (om cbQ j)) = y).trans_le ?_
    exact ((pr_inst ..).trans (((Fr.col_unif (W := sym (d.y a r)) (ho (p r).1 (p r).2.1 (p r).2.2 (d.x (d.F a) r)) (om cbQ j)).pr (· = y)).trans (pr_inst ..))).trans_le (one _ cq)
  · rw [e]; rw [d.vw_eq k] at e
    obtain ⟨v', e⟩ := Fr.last_hon (v := v.1) (q := v.2) e
    subst x
    rw [Option.elim, e, List.getLastD_concat, show ((C0 π s 0).ps v.2 u).1 / 2 ^ s.d = u from (Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)).trans (by rw [Nat.div_eq_of_lt (Nat.ofBits_lt_two_pow _), zero_add]), ← cb (d.F a)]
    refine congrArg (fun l => pnt (colB _ l) 2 _) (.symm (.trans (flat_at (t := s.t) _ (fun _ => ?_) u) rfl))
    unfold Fr.colH; simp [vec]; rfl
  · simp only [d.vw_eq k, Prod.mk.injEq, and_assoc]
    by_cases c : h = h' ∧ {e ∈ (ro π).log f (d.co (d.F a) r h [] default) ∅ | kind π e.1 = 3} = L; swap
    · simp [← and_assoc (a := h = h'), eq_false c, pr_false]
    rw [eq_true c]
    refine (pr_mono fun g x => And.intro x.1 (sy x.2.2.2)).trans ?_
    generalize (fun i : Fin (s.w + 1) => (C0 π s 0).dU _ i) = y
    cases v with
    | some v =>
      rw [hd f a r h _ _ j (fun u x => n ⟨v, u, rfl, x⟩) (· = y), hd f a r h _ _ j (fun u x => n ⟨v, u, rfl, x⟩) fun _ => True, p1, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right (one _ cq) (pr_nonneg _)
    | none =>
      rw [k.dec.pr fun ω => play _ (d.tree a r ω) [] = none ∧ (fun i : Fin (s.w + 1) => (cmb XP s.K0 ((F0 π s (d.wp r) (d.x (d.F a) r)).tb (d.hd a r ω) i)).eval (om cbQ j)) = y, k.dec.pr fun ω => play _ (d.tree a r ω) [] = none ∧ True, mul_comm (1 / _ : ℝ)]
      exact ((pr_inst ..).trans (row_stop (p r).1 (p r).2.1 (p r).2.2 d0 (d.x (d.F a) r) (k.rel a r) _ j (· = y))).trans_le (mul_le_mul ((pr_inst ..).trans_le (pr_mono fun _ x => ⟨x, trivial⟩)) ((pr_inst ..).trans_le (one _ cq)) (pr_nonneg _) (pr_nonneg _))
  · simp only [d.vw_eq k, ← e]
    refine av_law none (fun | none, n => (n rfl).elim | some v, _ => ?_) fun v => G ((v, h), _)
    obtain ⟨j, n⟩ : ∃ j, ∀ u, (C0 π s 0).ps v.2 u ≠ j := by
      by_contra n; push Not at n
      have : s.t * 2 ^ s.d ≤ s.t := by simpa using Fintype.card_le_of_surjective (α := Fin s.t) (β := Fin (s.t * 2 ^ s.d)) _ n
      have := Nat.one_lt_two_pow d0.ne'; nlinarith
    have x := hd f b r h v.1 _ j n fun _ => True
    have y := hd f a r h v.1 _ j n fun _ => True
    simp only [and_true, ← e] at x y; exact y.trans x.symm
end Dev
open LedgerRules.ChainCircuits LedgerRules.Safe
def dW (d : Rows.D) : W4 := decW ⟨d.a, d.b, d.c, d.d⟩
def wD (x : W4) : Rows.D := let y := encW x; ⟨y.a, y.b, y.c, y.d⟩
/-- a request: s, c, al, the public lanes of the mask calls, anything else that the public calls read (rw) -/
structure Req (X : Type) where
  (s c al : W4)
  nu : List W
  x : X
variable {s : Sh} {P : Prog} {X : Type} {M : ℕ} (net : UInt64) (chid : W4) (n : ℕ)
/-- the row profile's device: ask = two words, c' = step(c; al, H_tk(ask)), the witness = the trace of both calls -/
noncomputable def devE (dec : (Fin (M + 1) → Bn π) → (F0 π s P 0).Om (C0 π s 0)) (co : Rows.D → Req X → (Fin (s.t * 2 ^ s.d) → Bn π) → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π)) : Dev π s P (Rows.D × Rows.D) Rows.D (Req X) M :=
  ⟨fun a => wD (tkOf net chid (dW a.1, dW a.2)), fun r => wD r.s, fun _ => P, fun e r i => if i < 4 then (encW r.s).l.getD i 0 else pubR (encW r.c) (encW (step r.c r.al (dW e))) (i - 4),
    fun a r => P.trace n (tagCv net chid Ttk) (dW a.1) (dW a.2) r.al r.c, Req.nu, dec, co⟩
variable {net chid n}
/-- a second opening of a blinded key is a collision of plain BLAKE3 -/
theorem two_keys {l al al' a a'} (h : l.length < 14) (e : step (cvOf net chid l) al (tkOf net chid a) = step (cvOf net chid l) al' (tkOf net chid a')) (n : a ≠ a') :
    ∃ u ∈ [(tkC a, tkC a'), (blC (l ++ [(al, tkOf net chid a)]), blC (l ++ [(al', tkOf net chid a')]))], u.1 ≠ u.2 ∧ hashT net chid u.1.1 u.1.2 = hashT net chid u.2.1 u.2.2 := by
  by_cases k : tkOf net chid a = tkOf net chid a'
  · exact ⟨_, .head _, fun x => n (by simpa [tkC, Prod.ext_iff] using x), k⟩
  · have c : ∀ b, cvOf net chid (l ++ [b]) = step (cvOf net chid l) b.1 b.2 := fun b => (congrArg (LedgerRules.ChainCircuits.chn _ _) List.flatMap_append).trans (chn_app ..)
    exact ⟨_, .tail _ (.head _), fun x => k (by simpa using congrArg (·.map (·.2)) (prs_inj (List.append_cancel_right (congrArg (·.2) x)))), cv_hash (by simp; omega) (by simp; omega) (by rw [c, c]; exact e)⟩
variable (n) in
def keyE (w : ℕ → W) : Rows.D × Rows.D := (wD (lane w 0 n), wD (lane w 0 (n + 8)))
/-- one format of the device: shape, program, place of the inputs, mask calls less one, reading of the masks, public calls -/
structure DevFormat (π : FamilyFormats.Par) (X : Type) where
  s : Sh
  P : Prog
  (n M : ℕ)
  dec : (Fin (M + 1) → Bn π) → (F0 π s P 0).Om (C0 π s 0)
  co : Rows.D → Req X → (Fin (s.t * 2 ^ s.d) → Bn π) → List (List Q) → Cell0 π → OP FamilyFormats.St (Ent π) (Cell0 π)
variable (net chid) {B : Type} (κ : B → DevFormat π X)
def tkD (a : Rows.D × Rows.D) : Rows.D := wD (tkOf net chid (dW a.1, dW a.2))
def DevFormat.Ok (l : ℕ) (k : DevFormat π X) : Prop := okZ k.s k.P net chid k.n = true ∧ (k.M < 2 ^ 31 ∧ k.M + 1 + k.s.t * 2 ^ k.s.d ≤ l) ∧ Unif k.dec ∧ ∀ e r h, Calls (k.co e r h)
/-- THE DEVICE: one ask under all formats of B; a request names one -/
noncomputable def sgnE := Sgn.sum fun b => (devE net chid (κ b).n (κ b).dec (κ b).co).sgn
variable {net chid κ}
attribute [local irreducible] Sh.body exR Prog.ok Sh.ok Prog.check Prog.full ReferenceVerifier.GeneratorTree.Ok
theorem sgnE_ok {l} (kf : π.kf = false) (h : ∀ b, (κ b).Ok net chid l) : ∃ nm opn pt, (sgnE net chid κ).OK (tkD net chid) (wD ·.2.s) nm opn pt (1 / 2 ^ 512) l := by
  refine Sgn.sum_ok (p := 1 / 2 ^ 512) (lab := fun _ (r : Req X) => wD r.s) (fun b => (devE net chid (κ b).n (κ b).dec (κ b).co).sgn) (by positivity) fun b => ?_
  obtain ⟨t, u, h1, h2⟩ := h b
  simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨t1, t2⟩, -⟩, -⟩, ⟨t3, t6⟩, t7, t8, -⟩ := t
  have := Dev.sgn_ok (d := devE net chid (κ b).n (κ b).dec (κ b).co) t2 (fun _ => ⟨t1, t2, t3⟩) ⟨fun _ _ _ l => if_pos l, fun a r => ?_, h1, h2, kf, u.1, t7, t8⟩
  · exact ⟨_, _, _, this.le u.2⟩
  have := Prog.trace_holds t6 (dW a.1) (dW a.2) r.al r.c
  rw [show step _ _ _ = _ from (rowRel (a := (dW a.1, dW a.2))).1 rfl] at this
  simpa only [devE, show ∀ j, ¬ 4 + j < 4 from fun _ => by omega, if_false, Nat.add_sub_cancel_left, show ∀ x, dW (wD x) = x from fun _ => rfl] using this
theorem rx_head (h : 4 ≤ s.hd) (cid) : (rxOf s P cid).Keyed ∧ (rxOf s P cid).Head := by
  have a : 16 ≤ s.nc := by unfold Sh.nc; omega
  obtain ⟨m, e⟩ : ∃ m, s.ncap = m + 1 := ⟨s.ncap - 1, by unfold Sh.ncap; omega⟩
  have : ∀ l p, KeccakPrograms.hdOk 16 (List.map .cap l ++ .stm 16 :: p) = true := fun l p => by induction l; exacts [rfl, ‹_›]
  exact ⟨fun _ _ _ => exR_key, s0.lanes 1 0 16 false, _, by show s.evs P = _; rw [Sh.evs, Sh.caps, e, List.range_succ_eq_map, List.map_cons, mul_zero, Nat.sub_zero, min_eq_left a]; rfl, rfl, by decide, this _ _⟩
theorem cardE (Q : ℝ) : Fintype.card Rows.D * Q / Fintype.card (Rows.D × Rows.D) = Q / 2 ^ 256 := by
  rw [card2, BlakeCipher.card_D, show 512 = 256 + 256 from rfl]; generalize 256 = b; push_cast; rw [pow_add 2 b b, mul_div_mul_left _ _ (by positivity)]
attribute [local irreducible] pr Rx.dec Sgn.play Sh.evs Sh.cks Unf in
/-- The asks of the devices ι, the secrets k and the function are uniform; A sees every tk, calls, asks for rows in any format, leaks devices.
    Each (s, c, c', rw) that the program KP passes on A's calls decodes to (ask', al') with c' = step(c; al', H_tk(ask')), and ask' is the ask of no shut device that never signed s. -/
theorem row_euf {cid KP ι α} [Fintype ι] (t : okZ s P net chid n = true) (i : (rwOf s P cid).ImplN KP 16) {κ : B → DevFormat (rwOf s P cid).κ X} {l m q Q : ℕ} (o : ∀ b, (κ b).Ok net chid l) {A : _ → GmN _ ι _ _ _ α} (q0 : Q ≤ 2 ^ 130) :
    let R := rxOf s P cid; let G := sgnE net chid κ; let F := tkD net chid; G.Cap F A m q Q →
    pr (fun z : (ι → (Rows.D × Rows.D) × (Fin m → Rows.D × Rows.D)) × (ro R.κ).Ω => ∃ y, (G.play F A z.1).run ((ro R.κ).ans z.2) = some y ∧ ∃ σ c c' ρ : Leaf.Dg, let u := σ.l ++ c.l ++ c'.l ++ ρ.l; R.Pass y.2.2.2 u KP ∧
      let w := R.dec y.2.2.2 ((ro R.κ).log z.2 (G.play F A z.1) ∅) u
      ¬ (decW c' = step (decW c) (lane w 32 n) (tkOf net chid (lane w 0 n, lane w 0 (n + 8))) ∧ Unf (wD ·.2.s) (keyE n) (fun j => (z.1 j).1) y.2.1 y.2.2.1 (wD (decW σ)) w)) ≤
    Q * (1 / 2 ^ (128 + s.x)) + 3 / 4 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (m * (2 * q + m * l) * (1 / 2 ^ 512) + Q / 2 ^ 256) := by
  intro R G F h
  obtain ⟨_, _, _, o⟩ := sgnE_ok rfl o
  simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at t
  exact (pr_mono fun z => .imp fun y => .imp_right fun ⟨σ, c, c', ρ, a, b⟩ => ⟨_, a, mt (.imp_left fun x => rowRel.1 (Prog.check_sound t.1.2 (pub12 σ c c' ρ ▸ x))) b⟩).trans
    ((Sgn.euf (R := R) (keyE n) o (by positivity) i (rx_head t.2.2.2.2 cid) h (by positivity) (row_safeX rfl t.1.1.1.1 t.1.1.1.2 t.1.1.2) q0).trans_eq (by rw [cardE]))
#print axioms two_keys
#print axioms row_euf
end TowerProofs.SlotPrograms
