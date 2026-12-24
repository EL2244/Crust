import Refine.Frazil.Proof.Joined.Key.Calls
import Refine.Frazil.Proof.Keygen.Rounds
/-! # The script of key generation returns -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Batch.Build (Has readyOf)
open Script (Calls)
open Keygen (Factors size formOf)
variable {c c' : Program} {i : ℕ} {p : Profile}

theorem vec_small {α : Type} {l : List α} (h : l.length ≤ 1000) : (Script.vec l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [Script.vec, this]
theorem forall₂_range {β : Type} {R : ℕ → β → Prop} {n : ℕ} {l : List β} (h : List.Forall₂ R (List.range n) l) :
    l.length = n ∧ ∀ k (hk : k < l.length), R k l[k] := by
  obtain ⟨a, b⟩ := List.forall₂_iff_get.1 h
  exact ⟨by simpa using a.symm, fun k hk => by simpa using b k (a ▸ hk) hk⟩
theorem size_le (hp : Loose p) {n k : ℕ} (hn : 25 ≤ n) (hk : k < p.n.val) : size p n k ≤ n := by
  have := Keygen.Proof.size_facts hp hn hk; omega
/-- Three given wires, a piece of an open form, and a kept level. -/
def Three (c : Program) (x : Factors) (a b d r : ℕ) : Prop := Giv c .Large x.val[0] a r ∧ Giv c .Large x.val[1] b r ∧ Giv c .Large x.val[2] d r
def Piece (c : Program) (ring : Ring) (n r : ℕ) (x : Wire × Public) : Prop :=
  Giv c ring x.1 n r ∧ Opened c.plan x.2 ring n (r + 1) ∧ Read c.plan x.1.val
def Step (c : Program) (n r : ℕ) (x : Factors × Wire) : Prop := Three c x.1 n n n r ∧ Kpt c x.2 n (r + 1)
def Trit (c : Program) (n : ℕ) (x : Wire × Wire × Public) : Prop := Src c x.1 n ∧ Kpt c x.2.1 n 1 ∧ Opened c.plan x.2.2 .Large n 2
section
variable (g : Goes c c')
include g
theorem Three.later {x a b d r} (h : Three c x a b d r) : Three c' x a b d r := ⟨h.1.later g, h.2.1.later g, h.2.2.later g⟩
theorem Piece.later {ring n r x} (h : Piece c ring n r x) : Piece c' ring n r x := ⟨h.1.later g, h.2.1.later g, g.grows.read h.2.2⟩
theorem Step.later {n r x} (h : Step c n r x) : Step c' n r x := ⟨h.1.later g, h.2.later g⟩
theorem Trit.later {n x} (h : Trit c n x) : Trit c' n x := ⟨h.1.later g, h.2.1.later g, h.2.2.later g⟩
end
/-- The wires and replies of the layout in the program. -/
structure Laid (p : Profile) (l : Layout) (c : Program) : Prop where
  trits : l.trits.val.length = p.n.val ∧ ∀ k (h : k < l.trits.val.length), Trit c (size p 5632 k) l.trits.val[k]
  bits : Src c l.bits.1 134 ∧ Opened c.plan l.bits.2 .Large 134 1
  moved : l.moved.val.length = p.n.val ∧ ∀ k (h : k < l.moved.val.length), Piece c .Large (size p 2816 k) 2 l.moved.val[k]
  gamma : Three c l.gamma.1 2816 2816 128 2 ∧ Kpt c l.gamma.2 128 3 ∧ Read c.plan (l.gamma.1.val[2]).val
  spread : Giv c .Large l.spread.1.val[0] 256 3 ∧ Giv c .Large l.spread.1.val[1] 1 3 ∧ Kpt c l.spread.2 1 4
  picks : ∀ k < 3, Step c (Keygen.formCount (k + 1)) (k + 1) l.picks.val[k]!
  picked : Three c l.picked.1 6 6 6 4 ∧ Opened c.plan l.picked.2 .Large 6 5
  masked : Piece c .Large 2 5 l.masked
  tests : ∀ k < 6, Step c (Keygen.formCount (k + 6)) (k + 6) l.tests.val[k]!
  verdict : Giv c .Large l.verdict.1.val[0] 1 12 ∧ Giv c .Large l.verdict.1.val[1] 1 12 ∧ Opened c.plan l.verdict.2 .Large 1 13
  rho : Opened c.plan l.rho .Bit 256 14
  t : l.t.val.length = p.n.val ∧ ∀ k (h : k < l.t.val.length), Piece c .Residue (size p 1536 k) 14 l.t.val[k]

/-- The given wires of a layout. -/
def named (l : Layout) : List ℕ := l.moved.val.map (·.1.val) ++ nats l.gamma.1.val ++ nats l.spread.1.val ++ l.picks.val.flatMap (nats ·.1.val) ++
  nats l.picked.1.val ++ [l.masked.1.val] ++ l.tests.val.flatMap (nats ·.1.val) ++ nats l.verdict.1.val ++ l.t.val.map (·.1.val)

variable (E : Engine) (L : Larger) (W : Words64)
include E L W
theorem factors_ok {a b d r} (h : At c i) (hi : i + 3 ≤ 1000) (hk : a ≤ 5632 ∧ b ≤ 5632 ∧ d ≤ 5632) (hr : r ≤ 14) :
    Keygen.factors a b d r c ⦃ x c' => At c' (i + 3) ∧ Go (nats x.val) c c' ∧ Three c' x a b d r ⦄ :=
  then_ok (giv E L W h (by omega) (.inl rfl) hk.1 hr) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (giv E L W h1 (by omega) (.inl rfl) hk.2.1 hr) fun _ _ ⟨h2, g2, x2⟩ =>
      then_ok (giv E L W h2 (by omega) (.inl rfl) hk.2.2 hr) fun _ _ ⟨h3, g3, x3⟩ =>
        .ret ⟨h3, ((g1.trans g2).trans g3).mono (by simp [nats, Array.make]), x1.later (g2.trans g3), x2.later g3, x3⟩
theorem pieces_ok (hp : Loose p) {ring n r} (o : Ours ring) (hn : 25 ≤ n ∧ n ≤ 5632) (hr : r ≤ 14) (h : At c i) (hi : i + 50 ≤ 1000) :
    Keygen.pieces p ring n r c ⦃ x c' => At c' (i + 50) ∧ Go (x.flatMap fun y => [y.1.val]) c c' ∧ x.length = p.n.val ∧
      ∀ k (hk : k < x.length), Piece c' ring (size p n k) r x[k] ⦄ := by
  have := hp.sizes
  refine spec_mono (mapM_ok (fun y => [y.1.val]) 2 _ (fun k x c => Piece c ring (size p n k) r x) (fun g h => h.later g) _ (fun k hk d m hd hm => ?_) h
    (by simp; omega)) fun ⟨_, _⟩ ⟨a, b, e⟩ => ⟨a.mono (by simp; omega), b, forall₂_range e⟩
  have s := size_le hp hn.1 (List.mem_range.1 hk)
  exact then_ok (giv E L W hd (by omega) o (by omega) hr) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (opn_read E W h1 (by omega) _ o (good_linear x1.1) (by omega)) fun _ _ ⟨h2, g2, x2, r2⟩ =>
      .ret ⟨h2, g1.trans g2, x1.later g2, x2, r2 _ (by simp [reads, formWires, Script.linear])⟩
theorem levels_ok (widths : List ℕ) {count r} (hw : ∀ x ∈ widths.zipIdx, count * Keygen.products x.1 ≤ 5632 ∧ r + x.2 ≤ 14) (h : At c i)
    (hi : i + widths.length * 4 ≤ 1000) : Keygen.levels p widths count r c ⦃ y c' => At c' (i + widths.length * 4) ∧ Go (y.flatMap (nats ·.1.val)) c c' ∧
      List.Forall₂ (fun x z => Step c' (count * Keygen.products x.1) (r + x.2) z) widths.zipIdx y ⦄ := by
  refine spec_mono (mapM_ok (nats ·.1.val) 4 _ (fun (x : ℕ × ℕ) z c => Step c (count * Keygen.products x.1) (r + x.2) z) (fun g h => h.later g) _
    (fun x hx d m hd hm => ?_) h (by simpa using hi)) fun ⟨_, _⟩ ⟨a, b, e⟩ => ⟨by simpa using a, b, e⟩
  obtain ⟨s, t⟩ := hw x hx
  exact then_ok (factors_ok E L W hd (by omega) ⟨s, s, s⟩ t) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (kp E W h1 (by omega) _ (good_three x1.1.1 x1.2.1.1 x1.2.2.1) s) fun _ _ ⟨h2, g2, x2, _⟩ =>
      .ret ⟨h2, (g1.trans g2).mono (by simp), x1.later g2, x2⟩
theorem calls_ok (hp : Loose p) (h : At c 0) : Keygen.calls p c ⦃ l c' => At c' 300 ∧ Go (named l) c c' ∧ Laid p l c' ∧
    l.picks.val.length = 3 ∧ l.tests.val.length = 6 ⦄ := by
  have := hp.sizes
  have lg : Ours .Large := .inl rfl
  unfold Keygen.calls
  refine then_ok (mapM_ok (fun _ => []) 3 _ (fun k x c => Trit c (size p 5632 k) x) (fun g h => h.later g) _ (fun k hk d m hd hm => ?_) h (by simp; omega))
    fun trits c1 ⟨h1, g1, x1⟩ => ?_
  · have s := size_le hp (n := 5632) (by norm_num) (List.mem_range.1 hk)
    refine then_ok (src E L W hd (by omega) lg s) fun a _ ⟨h1, g1, x1⟩ => ?_
    refine then_ok (kp E W h1 (by omega) _ (good_product x1.1 x1.1 le_rfl le_rfl) s) fun b _ ⟨h2, g2, x2, _⟩ => ?_
    obtain ⟨r, hr, y, o⟩ := x2
    exact then_ok (opn E W h2 (by omega) _ 0 lg (good_product (t := 1) (g2.live x1.1) y (by omega) hr) s (by omega)) fun _ _ ⟨h3, g3, x3⟩ =>
      .ret ⟨h3, (g1.trans g2).trans g3, Src.later (g2.trans g3) x1, Kpt.later g3 ⟨r, hr, y, o⟩, x3⟩
  have h1 : At c1 75 := h1.mono (by simp; omega)
  refine then_ok (src E L W h1 (by omega) lg (by omega)) fun a c2 ⟨h2, g2, x2⟩ => ?_
  refine then_ok (opn E W h2 (by omega) _ 0 lg (good_product x2.1 x2.1 le_rfl le_rfl) (by omega) (by omega)) fun sq c3 ⟨h3, g3, x3⟩ => ?_
  refine then_ok (pieces_ok E L W hp lg (by omega) (by omega) h3 (by omega)) fun moved c4 ⟨h4, g4, x4⟩ => ?_
  refine then_ok (factors_ok E L W h4 (by omega) (by omega) (by omega)) fun g c5 ⟨h5, g5, x5⟩ => ?_
  refine then_ok (kp E W h5 (by omega) _ (good_star x5.1.1 x5.2.1.1 x5.2.2.1 le_rfl) (by omega)) fun gamma c6 ⟨h6, g6, x6, r6⟩ => ?_
  refine then_ok (giv E L W h6 (by omega) lg (by omega) (by omega)) fun rest c7 ⟨h7, g7, x7⟩ => ?_
  refine then_ok (giv E L W h7 (by omega) lg (by omega) (by omega)) fun zero c8 ⟨h8, g8, x8⟩ => ?_
  refine then_ok (kp E W h8 (by omega) _ (good_star (g8.live x7.1) (g8.live x7.1) x8.1 (by omega)) (by omega)) fun spread c9 ⟨h9, g9, x9, _⟩ => ?_
  refine then_ok (levels_ok E L W _ (by decide) h9 (by simp)) fun picks c10 ⟨h10, g10, x10⟩ => ?_
  refine then_ok (factors_ok E L W h10 (by simp) (by omega) (by omega)) fun last c11 ⟨h11, g11, x11⟩ => ?_
  refine then_ok (opn E W h11 (by simp) _ 0 lg (good_three x11.1.1 x11.2.1.1 x11.2.2.1) (by omega) (by omega)) fun picked c12 ⟨h12, g12, x12⟩ => ?_
  refine then_ok (giv E L W h12 (by simp) lg (by omega) (by omega)) fun sums c13 ⟨h13, g13, x13⟩ => ?_
  refine then_ok (opn_read E W h13 (by simp) _ lg (good_linear x13.1) (by omega)) fun masked c14 ⟨h14, g14, x14, r14⟩ => ?_
  refine then_ok (levels_ok E L W _ (by decide) h14 (by simp)) fun tests c15 ⟨h15, g15, x15⟩ => ?_
  refine then_ok (giv E L W h15 (by simp) lg (by omega) (by omega)) fun b₁ c16 ⟨h16, g16, x16⟩ => ?_
  refine then_ok (giv E L W h16 (by simp) lg (by omega) (by omega)) fun b₂ c17 ⟨h17, g17, x17⟩ => ?_
  refine then_ok (opn E W h17 (by simp) _ 0 lg (good_product (g17.live x16.1) x17.1 le_rfl le_rfl) (by omega) (by omega))
    fun verdict c18 ⟨h18, g18, x18⟩ => ?_
  refine then_ok (src E L W h18 (by simp) (.inr (.inl rfl)) (by omega)) fun coin c19 ⟨h19, g19, x19⟩ => ?_
  refine then_ok (opn E W h19 (by simp) _ 13 (.inr (.inl rfl)) (good_linear x19.1) (by omega) (by omega)) fun rho c20 ⟨h20, g20, x20⟩ => ?_
  refine then_ok (pieces_ok E L W hp (.inr (.inr rfl)) (by omega) (by omega) h20 (by simp)) fun t c21 ⟨h21, g21, x21⟩ => ?_
  have t20 := g21; have t19 := g20.trans t20; have t18 := g19.trans t19; have t17 := g18.trans t18; have t16 := g17.trans t17
  have t15 := g16.trans t16; have t14 := g15.trans t15; have t13 := g14.trans t14; have t12 := g13.trans t13; have t11 := g12.trans t12
  have t10 := g11.trans t11; have t9 := g10.trans t10; have t8 := g9.trans t9; have t7 := g8.trans t8; have t6 := g7.trans t7
  have t5 := g6.trans t6; have t4 := g5.trans t5; have t3 := g4.trans t4; have t2 := g3.trans t3; have t1 := g2.trans t2
  obtain ⟨l1, y1⟩ := forall₂_range x1
  have l10 : picks.length = 3 := x10.length_eq.symm
  have l15 : tests.length = 6 := x15.length_eq.symm
  refine .ret ⟨h21.mono (by simp), (g1.trans t1).mono ?_, ⟨?_, ⟨Src.later t2 x2, Opened.later t3 x3⟩, ?_,
    ⟨x5.later t5, x6.later t6, t6.grows.read (r6 _ (by simp [reads, formWires, Script.star]))⟩, ⟨x7.later t7, x8.later t8, x9.later t9⟩, ?_,
    ⟨x11.later t11, Opened.later t12 x12⟩, ⟨x13.later t13, Opened.later t14 x14, t14.grows.read (r14 _ (by simp [reads, formWires, Script.linear]))⟩, ?_, ⟨x16.later t16, x17.later t17, Opened.later t18 x18⟩,
    Opened.later t20 x20, ?_⟩, by simpa only [vec_small (l := picks) (by omega)], by simpa only [vec_small (l := tests) (by omega)]⟩
  · intro w hw
    simp only [named, vec_small (l := moved) (by omega), vec_small (l := picks) (by omega), vec_small (l := tests) (by omega),
      vec_small (l := t) (by omega)]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, nats, Array.make, List.map_cons, List.map_nil,
      and_false, exists_false, false_or, or_false, @eq_comm _ w, or_assoc] at hw ⊢
    simpa [or_assoc] using hw
  · simp only [vec_small (l := trits) (by omega)]; exact ⟨l1, fun k hk => (y1 k hk).later t1⟩
  · simp only [vec_small (l := moved) (by omega)]; exact ⟨x4.1, fun k hk => (x4.2 k hk).later t4⟩
  · simp only [vec_small (l := picks) (by omega)]
    obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ := x10
    intro k hk
    interval_cases k
    exacts [a0.later t10, a1.later t10, a2.later t10]
  · simp only [vec_small (l := tests) (by omega)]
    obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ := x15
    intro k hk
    interval_cases k
    exacts [a0.later t15, a1.later t15, a2.later t15, a3.later t15, a4.later t15, a5.later t15]
  · simp only [vec_small (l := t) (by omega)]; exact x21

end Refine.Frazil.Joined.Key
