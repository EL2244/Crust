import Refine.Frazil.Proof.Joined.Accept
import Refine.Frazil.Proof.Joined.Key.Plan
/-! # The engine takes the program of key generation -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch.Build (Has readyOf Call)
open Script (Calls)
open Keygen (Factors size formOf wide narrow)
variable {c c' : Program} {i : ℕ} {p : Profile} {α β : Type}

/-- No rule is broken after i calls, all holders prepare, and the program stays in slot 0. -/
def Fine (p : Profile) (c : Program) (i : ℕ) : Prop := At c i ∧ Clean 41 c ∧ Whole p ⟨c, Script.set (everyone p), false, .new _⟩ ∧ c.slot = 0#usize
theorem Fine.mono (h : Fine p c i) {j} (e : i ≤ j) : Fine p c j := ⟨h.1.mono e, h.2⟩
theorem Fine.next (h : Fine p c i) (s : St c' (10000 + 40000 * i + 40000)) (k : Clean 41 c') (g : Still c c') : Fine p c' (i + 1) :=
  ⟨.next s, k, h.2.2.1.later (b' := ⟨c', _, _, _⟩) g.goes rfl, g.slot.trans h.2.2.2⟩
/-- A wire that forms may read after round t. -/
def Ready (c : Program) (ring : Ring) (k t : ℕ) (w : Wire) : Prop := (∃ r ≤ t, Live c w ring k r) ∧ Near c w.val
theorem Ready.later {ring k t w} (g : Still c c') (h : Ready c ring k t w) : Ready c' ring k t w :=
  ⟨h.1.imp fun _ a => ⟨a.1, g.goes.live a.2⟩, g.near h.2⟩
theorem each (j : ℕ) (f : α → Calls β) : ∀ (l : List α) {c i}, (∀ a ∈ l, ∀ d m, Fine p d m → m + j ≤ 1000 → f a d ⦃ _b d' => Fine p d' (m + j) ∧ Still d d' ⦄) →
    Fine p c i → i + l.length * j ≤ 1000 → l.mapM f c ⦃ _out c' => Fine p c' (i + l.length * j) ∧ Still c c' ⦄
  | [], c, i, _, h, _ => .ret ⟨by simpa using h, .refl _ c⟩
  | a :: l, c, i, hs, h, hn => by
    rw [List.mapM_cons]
    simp only [List.length_cons, Nat.add_mul, one_mul] at hn ⊢
    exact then_ok (hs a (by simp) c i h (by omega)) fun b d ⟨h1, g1⟩ =>
      then_ok (each j f l (fun x hx => hs x (by simp [hx])) h1 (by omega)) fun out d' ⟨h2, g2⟩ => .ret ⟨h2.mono (by omega), g1.trans g2⟩
theorem Ours.plain {ring} (o : Ours ring) : ¬ Build.Inner ring ∧ ¬ Build.Binary ring := by
  rcases o with rfl | rfl | rfl <;> simp [Build.Inner, Build.Binary]
/-- An arc of holders may send in slot 0. -/
theorem Fine.sends (h : Fine p c i) (hp : OnAllSets p) (ring : Ring) (a : ℕ) {m : ℕ} {q : Prop} (hm : (if q then 2 else 1) * p.f.val < m ∧ m ≤ p.n.val) :
    Sends c ring (Build.set (arc p a m)) q := by
  have z := hp.sizes
  obtain ⟨w1, w2, w3⟩ := h.2.2.1
  have lt := Proof.arc_lt (p := p) a m
  have v : (Build.set (arc p a m)).val = _ := sval (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : Build.card (Build.set (arc p a m)) = m := by rw [Build.card, v, Proof.card_arc (by omega) hm.2]
  refine ⟨⟨fun x => ?_, ?_, by rw [Build.Panel, e, w1.2.1]; exact hm.1⟩, .inr (by rw [Build.slotOf, h.2.2.2, ite_self])⟩
  · rw [Build.card, x] at e; simp [members] at e; omega
  · rw [Build.Within, w2, w3, v, everyone, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]
/-- So may the panel that holds all holders under a sealed profile. -/
def Panel (p : Profile) (U m : ℕ) : Prop := ∃ a, U = arc p a m ∨ U = widened p (arc p a m)
theorem Fine.panel (h : Fine p c i) (hp : OnAllSets p) (ring : Ring) {U m : ℕ} {q : Prop} (hU : Panel p U m) (hm : (if q then 2 else 1) * p.f.val < m ∧ m ≤ p.n.val) :
    Sends c ring (Build.set U) q := by
  obtain ⟨a, rfl | rfl⟩ := hU
  · exact h.sends hp ring a hm
  unfold widened
  split
  swap
  · exact h.sends hp ring a hm
  obtain ⟨w1, w2, w3⟩ := h.2.2.1
  have e : Build.card (Build.set (everyone p)) = p.n.val := by rw [Build.card]; erw [w3]; exact members_everyone hp
  refine ⟨⟨fun x => ?_, by rw [Build.Within, w2]; exact Nat.and_self _, by rw [Build.Panel, e, w1.2.1]; omega⟩, .inr (by rw [Build.slotOf, h.2.2.2, ite_self])⟩
  rw [Build.card, x] at e; simp [members] at e; omega
/-- A form on wires of one ring. -/
structure Sound (c : Program) (f : Form) (ring : Ring) (k t : ℕ) : Prop where
  good : Good c f ring k t
  fair : Fair 41 c f ring k
  free : ∀ w ∈ reads f, ¬ Own c.plan w
theorem sound_of {f : Form} {ring k t} (o : Ours ring) (k0 : 0 < k) (h0 : formWires f ≠ []) (h1 : f.products.val.length ≤ 1)
    (h2 : ((starWires f).map fun w => (node c.plan w).count.val).sum ≤ 5632) (h3 : ∀ w ∈ formWires f, IsWire c.plan w ring k)
    (h4 : ∀ w ∈ reads f, ∃ x : Wire, x.val = w ∧ ∃ m, Ready c ring m t x) (h5 : ∀ a ∈ f.star, StarOk c.plan ring k a.1.val a.2.val) : Sound c f ring k t := by
  have g := good_of h0 h1 h2 h3 (t := t) fun w m => let ⟨_, e, _, ⟨_, a, l⟩, _⟩ := h4 w m; e ▸ ⟨l.1, l.2.2.trans_le a⟩
  refine ⟨g, ⟨g.names, fun w m => let ⟨_, e, _, r⟩ := h4 w m; e ▸ r.2, ⟨o.plain.1, fun n e => absurd ⟨n, e⟩ o.plain.2, k0⟩, h5⟩, fun w m x => ?_⟩
  obtain ⟨_, rfl, _, ⟨_, _, l⟩, _⟩ := h4 w m
  exact o.plain.2 (l.2.1.2.1 ▸ x.2.1)
theorem Ready.wire {ring k t w} (h : Ready c ring k t w) : IsWire c.plan w.val ring k := h.1.choose_spec.2.2.1
theorem sound_linear {a ring k t} (o : Ours ring) (k0 : 0 < k) (h : Ready c ring k t a) : Sound c (Script.linear a) ring k t :=
  sound_of o k0 (by simp [formWires, Script.linear]) (by simp [Script.linear, nil_val]) (by simp [starWires, Script.linear])
    (by simpa [formWires, Script.linear, nil_val] using h.wire) (by simpa [reads, starWires, formWires, Script.linear, nil_val] using ⟨a, rfl, k, h⟩) nofun
theorem sound_product {a b k t} {d : Option Wire} (k0 : 0 < k) (ha : Ready c .Large k t a) (hb : Ready c .Large k t b) (hd : ∀ x ∈ d, Ready c .Large k t x) :
    Sound c (Script.product a b d) .Large k t := by
  have all (w) (m : w ∈ formWires (Script.product a b d)) : ∃ x : Wire, x.val = w ∧ Ready c .Large k t x := by
    simp [formWires, Script.product, one_val] at m
    rcases m with rfl | rfl | ⟨x, e, rfl⟩
    exacts [⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩, ⟨x, rfl, hd x e⟩]
  exact sound_of (.inl rfl) k0 (by simp [formWires, Script.product, one_val]) (by simp [Script.product, one_val]) (by simp [starWires, Script.product])
    (fun w m => let ⟨_, e, r⟩ := all w m; e ▸ r.wire)
    (fun w m => let ⟨x, e, r⟩ := all w (by simpa [reads, starWires, Script.product] using m); ⟨x, e, k, r⟩) nofun
theorem sound_star {a b d k m t} (k0 : 0 < k ∧ k ≤ 256) (hm : m ≤ 11) (ha : Ready c .Large (256 * m) t a) (hb : Ready c .Large (256 * m) t b)
    (hd : Ready c .Large k t d) : Sound c (Script.star a b d) .Large k t :=
  sound_of (.inl rfl) k0.1 (by simp [formWires, Script.star]) (by simp [Script.star, nil_val])
    (by simp [starWires, Script.star, ha.wire.2.2, hb.wire.2.2]; omega) (by simpa [formWires, Script.star, nil_val] using hd.wire)
    (fun w x => by
      simp [reads, starWires, formWires, Script.star, nil_val] at x
      rcases x with rfl | rfl | rfl
      exacts [⟨d, rfl, _, hd⟩, ⟨a, rfl, _, ha⟩, ⟨b, rfl, _, hb⟩])
    fun x hx => by cases hx; exact ⟨m, hb.wire, .inr ⟨.inr rfl, k0.2, by omega, ha.wire⟩⟩

section
variable (E : Engine) (W : Words64) (hp : OnAllSets p) (h : Fine p c i) (hi : i + 1 ≤ 1000)
include E W h hi
theorem src' {ring k} (o : Ours ring) (hk : 0 < k ∧ k ≤ 5632) (t : ℕ) :
    Script.source ring k c ⦃ w c' => Fine p c' (i + 1) ∧ Still c c' ∧ Ready c' ring k t w ⦄ :=
  spec_mono (source_cl E W h.1 h.2.1 (K := 40000) (o.ok larger) o.plain.1 hk.1 (by have := o.room k; omega) (by omega))
    fun ⟨_, _⟩ ⟨a, b, d, e, _⟩ => ⟨h.next a.1 b d, d, ⟨0, Nat.zero_le _, a.2.2.1⟩, e⟩
theorem giv' {ring k r} (o : Ours ring) (hk : 0 < k ∧ k ≤ 5632) (hr : r ≤ 14) :
    Script.given ring k r c ⦃ w c' => Fine p c' (i + 1) ∧ Still c c' ∧ Ready c' ring k 14 w ⦄ :=
  spec_mono (given_cl E W h.1 h.2.1 (K := 40000) (o.ok larger) o.plain.1 hk.1 (by omega) (by omega) (by omega) (by omega))
    fun ⟨_, _⟩ ⟨a, b, d, e⟩ => ⟨h.next a.1 b d, d, ⟨r, hr, a.2.2.1⟩, e⟩
include hp
theorem kp' {f k t U} (a : Panel p U (2 * p.f.val + 1)) (g : Sound c f .Large k t) (hk : k ≤ 5632) (ht : t ≤ 14) :
    Script.keep f U c ⦃ w c' => Fine p c' (i + 1) ∧ Still c c' ∧ Ready c' .Large k (t + 1) w ⦄ :=
  have := hp.sizes; have := g.good.ready
  spec_mono (keep_cl E W h.1 h.2.1 g.fair (h.panel hp _ a (by split <;> omega)) g.free (by omega) (K := 40000)
    (g.good.price (.inl rfl) hk (by omega)) (by omega)) fun ⟨_, _⟩ ⟨a, b, d, e⟩ => ⟨h.next a.1 b d, d, ⟨_, by omega, a.2.2.1⟩, e⟩
theorem opn' {f ring k t U} (m : ℕ) (a : Panel p U m) (after : ℕ) (o : Ours ring) (g : Sound c f ring k t) (hk : k ≤ 5632) (ht : t ≤ 14) (ha : after ≤ 13)
    (hm : m = 2 * p.f.val + 1 ∨ m = p.f.val + 1 ∧ f.products.val = [] ∧ f.star = none) :
    Script.opens f U after c ⦃ _u c' => Fine p c' (i + 1) ∧ Still c c' ∧ c'.plan.lines.val ≠ [] ⦄ :=
  have := hp.sizes; have := g.good.ready
  spec_mono (opens_cl E W h.1 h.2.1 g.fair (h.panel hp _ a (by rcases hm with rfl | ⟨rfl, x, y⟩ <;> [split; simp [x, y]] <;> omega))
    (fun w m x => absurd x (g.free w m)) (by omega) (K := 40000) (g.good.price o hk ha) (by omega)) fun ⟨_, _⟩ ⟨a, b, d, e⟩ => ⟨h.next a.1 b d, d, e⟩
end

variable (E : Engine) (W : Words64) (hp : OnAllSets p)
include E W
theorem factors_cl {a b d r} (h : Fine p c i) (hi : i + 3 ≤ 1000) (hk : (0 < a ∧ a ≤ 5632) ∧ (0 < b ∧ b ≤ 5632) ∧ 0 < d ∧ d ≤ 5632) (hr : r ≤ 14) :
    Keygen.factors a b d r c ⦃ x c' => Fine p c' (i + 3) ∧ Still c c' ∧
      Ready c' .Large a 14 x.val[0] ∧ Ready c' .Large b 14 x.val[1] ∧ Ready c' .Large d 14 x.val[2] ⦄ :=
  then_ok (giv' E W h (by omega) (.inl rfl) hk.1 hr) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (giv' E W h1 (by omega) (.inl rfl) hk.2.1 hr) fun _ _ ⟨h2, g2, x2⟩ =>
      then_ok (giv' E W h2 (by omega) (.inl rfl) hk.2.2 hr) fun _ _ ⟨h3, g3, x3⟩ =>
        .ret ⟨h3, (g1.trans g2).trans g3, x1.later (g2.trans g3), x2.later g3, x3⟩
include hp
omit E W in
theorem size_pos {n k : ℕ} (hn : 25 ≤ n ∧ n ≤ 5632) (hk : k ∈ List.range p.n.val) : 0 < size p n k ∧ size p n k ≤ 5632 := by
  have := Keygen.Proof.size_facts hp hn.1 (List.mem_range.1 hk); omega
theorem pieces_cl {ring n r} (o : Ours ring) (hn : 25 ≤ n ∧ n ≤ 5632) (hr : r ≤ 14) (h : Fine p c i) (hi : i + 50 ≤ 1000) :
    Keygen.pieces p ring n r c ⦃ _x c' => Fine p c' (i + 50) ∧ Still c c' ⦄ := by
  have := hp.sizes
  refine spec_mono (each 2 _ _ (fun k hk d m hd hm => ?_) h (by simp; omega)) fun ⟨_, _⟩ ⟨a, b⟩ => ⟨a.mono (by simp; omega), b⟩
  have s := size_pos hp hn hk
  exact then_ok (giv' E W hd (by omega) o s hr) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (opn' E W hp h1 (by omega) _ ⟨_, .inl rfl⟩ 0 o (sound_linear o s.1 x1) s.2 le_rfl (by omega) (.inr ⟨rfl, nil_val, rfl⟩)) fun _ _ ⟨h2, g2, _⟩ =>
      .ret ⟨h2, g1.trans g2⟩
theorem levels_cl (widths : List ℕ) {count r} (hw : ∀ x ∈ widths.zipIdx, (0 < count * Keygen.products x.1 ∧ count * Keygen.products x.1 ≤ 5632) ∧ r + x.2 ≤ 14)
    (h : Fine p c i) (hi : i + widths.length * 4 ≤ 1000) :
    Keygen.levels p widths count r c ⦃ _y c' => Fine p c' (i + widths.length * 4) ∧ Still c c' ⦄ := by
  unfold Keygen.levels
  refine spec_mono (each 4 _ _ (fun x hx d m hd hm => ?_) h (by simpa using hi)) fun ⟨_, _⟩ ⟨a, b⟩ => ⟨by simpa using a, b⟩
  obtain ⟨s, t⟩ := hw x hx
  exact then_ok (factors_cl E W hd (by omega) ⟨s, s, s⟩ t) fun _ _ ⟨h1, g1, x1⟩ =>
    then_ok (kp' E W hp h1 (by omega) ⟨_, .inr rfl⟩ (sound_product s.1 x1.1 x1.2.1 (by simpa using x1.2.2)) s.2 le_rfl) fun _ _ ⟨h2, g2, _⟩ => .ret ⟨h2, g1.trans g2⟩
theorem calls_cl (h : Fine p c 0) : Keygen.calls p c ⦃ _l c' => Fine p c' 300 ∧ Still c c' ∧ c'.plan.lines.val ≠ [] ⦄ := by
  have := hp.sizes
  have lg : Ours .Large := .inl rfl
  have bit : Ours .Bit := .inr (.inl rfl)
  unfold Keygen.calls
  refine then_ok (each 3 _ _ (fun k hk d m hd hm => ?_) h (by simp; omega)) fun trits c1 ⟨h1, g1⟩ => ?_
  · have s := size_pos hp (n := 5632) (by norm_num) hk
    refine then_ok (src' E W hd (by omega) lg s 0) fun a _ ⟨h1, g1, x1⟩ => ?_
    refine then_ok (kp' E W hp h1 (by omega) ⟨_, .inl rfl⟩ (sound_product s.1 x1 x1 nofun) s.2 (by omega)) fun b _ ⟨h2, g2, x2⟩ => ?_
    exact then_ok (opn' E W hp h2 (by omega) _ ⟨_, .inl rfl⟩ 0 lg (sound_product s.1 (Ready.later g2 ⟨x1.1.imp fun _ y => ⟨by omega, y.2⟩, x1.2⟩) x2 nofun) s.2
      (by omega) (by omega) (.inl rfl)) fun _ _ ⟨h3, g3, _⟩ => .ret ⟨h3, (g1.trans g2).trans g3⟩
  have h1 : Fine p c1 75 := h1.mono (by simp; omega)
  refine then_ok (src' E W h1 (by omega) lg (by omega) 0) fun a c2 ⟨h2, g2, x2⟩ => ?_
  refine then_ok (opn' E W hp h2 (by omega) _ ⟨_, .inr rfl⟩ 0 lg (sound_product (by omega) x2 x2 nofun) (by omega) (by omega) (by omega) (.inl rfl))
    fun sq c3 ⟨h3, g3, ln⟩ => ?_
  refine then_ok (pieces_cl E W hp lg (by omega) (by omega) h3 (by omega)) fun moved c4 ⟨h4, g4⟩ => ?_
  refine then_ok (factors_cl E W h4 (by omega) (by omega) (by omega)) fun g c5 ⟨h5, g5, x5⟩ => ?_
  refine then_ok (kp' E W hp h5 (by omega) ⟨_, .inl rfl⟩ (sound_star (m := 11) (by omega) le_rfl x5.1 x5.2.1 x5.2.2) (by omega) le_rfl) fun gamma c6 ⟨h6, g6, _⟩ => ?_
  refine then_ok (giv' E W h6 (by omega) lg (by omega) (by omega)) fun rest c7 ⟨h7, g7, x7⟩ => ?_
  refine then_ok (giv' E W h7 (by omega) lg (by omega) (by omega)) fun zero c8 ⟨h8, g8, x8⟩ => ?_
  refine then_ok (kp' E W hp h8 (by omega) ⟨_, .inr rfl⟩ (sound_star (m := 1) (by omega) (by omega) (x7.later g8) (x7.later g8) x8) (by omega) le_rfl)
    fun spread c9 ⟨h9, g9, _⟩ => ?_
  refine then_ok (levels_cl E W hp _ (by decide) h9 (by simp)) fun picks c10 ⟨h10, g10⟩ => ?_
  refine then_ok (factors_cl E W h10 (by simp) (by omega) (by omega)) fun last c11 ⟨h11, g11, x11⟩ => ?_
  refine then_ok (opn' E W hp h11 (by simp) _ ⟨_, .inr rfl⟩ 0 lg (sound_product (by omega) x11.1 x11.2.1 (by simpa using x11.2.2)) (by omega) le_rfl (by omega)
    (.inl rfl)) fun picked c12 ⟨h12, g12, _⟩ => ?_
  refine then_ok (giv' E W h12 (by simp) lg (by omega) (by omega)) fun sums c13 ⟨h13, g13, x13⟩ => ?_
  refine then_ok (opn' E W hp h13 (by simp) _ ⟨_, .inr rfl⟩ 0 lg (sound_linear lg (by omega) x13) (by omega) le_rfl (by omega) (.inr ⟨rfl, nil_val, rfl⟩))
    fun masked c14 ⟨h14, g14, _⟩ => ?_
  refine then_ok (levels_cl E W hp _ (by decide) h14 (by simp)) fun tests c15 ⟨h15, g15⟩ => ?_
  refine then_ok (giv' E W h15 (by simp) lg (by omega) (by omega)) fun b₁ c16 ⟨h16, g16, x16⟩ => ?_
  refine then_ok (giv' E W h16 (by simp) lg (by omega) (by omega)) fun b₂ c17 ⟨h17, g17, x17⟩ => ?_
  refine then_ok (opn' E W hp h17 (by simp) _ ⟨_, .inr rfl⟩ 0 lg (sound_product (by omega) (x16.later g17) x17 nofun) (by omega) le_rfl (by omega) (.inl rfl))
    fun verdict c18 ⟨h18, g18, _⟩ => ?_
  refine then_ok (src' E W h18 (by simp) bit (by omega) 0) fun coin c19 ⟨h19, g19, x19⟩ => ?_
  refine then_ok (opn' E W hp h19 (by simp) _ ⟨_, .inr rfl⟩ 13 bit (sound_linear bit (by omega) x19) (by omega) (by omega) le_rfl (.inr ⟨rfl, nil_val, rfl⟩))
    fun rho c20 ⟨h20, g20, _⟩ => ?_
  refine then_ok (pieces_cl E W hp (.inr (.inr rfl)) (by omega) (by omega) h20 (by simp)) fun t c21 ⟨h21, g21⟩ => ?_
  have t3 := g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans (g11.trans (g12.trans (g13.trans (g14.trans (g15.trans
    (g16.trans (g17.trans (g18.trans (g19.trans (g20.trans g21))))))))))))))))
  exact .ret ⟨h21.mono (by simp), g1.trans (g2.trans (g3.trans t3)), t3.lines ln⟩
theorem planned_accepts {t} (ht : Serves t p) : ∃ x, Keygen.plannedOn p t = .ok (.Ok x) := by
  suffices h : Keygen.plannedOn p t ⦃ r => ∃ x, r = .Ok x ⦄ by
    obtain ⟨_, er, x, rfl⟩ := spec_imp_exists h
    exact ⟨x, er⟩
  have z := hp.sizes
  have vl := hp.valid ht
  have ev : (Script.set (everyone p)).val = everyone p :=
    sval ((Proof.everyone_lt p).trans_le (Nat.pow_le_pow_right (by norm_num) (show p.n.val ≤ 32 by omega)))
  rw [plannedOn_eq E W hp ht]
  have v {α : Type} : (Build.vec ([] : List α)).val = [] := vec_val (by simp)
  obtain ⟨S, pc, wd, sl, ok⟩ := unpacked_facts (c := first p t) rfl vl (hp.one_slot ht)
  generalize first p t = c₀ at S pc wd sl ok
  have wh : Whole p ⟨c₀, Script.set (everyone p), false, .new _⟩ := by unfold Whole; rw [pc]; exact ⟨ht, rfl, ev⟩
  have cd : Build.card (Script.set (everyone p)) = p.n.val := by rw [Build.card, ev, members_everyone hp]
  have card (m : ℕ) (hm : m ≤ p.n.val) : m ≤ Build.card (Script.set (widened p (arc p 0 m))) ∧
      Build.Within (Script.set (widened p (arc p 0 m))) (Script.set (everyone p)) := by
    unfold widened
    split
    · exact ⟨cd ▸ hm, Nat.and_self _⟩
    have lt := Proof.arc_lt (p := p) 0 m
    have e : (Script.set (arc p 0 m)).val = _ := sval (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact ⟨by rw [Build.card, e, Proof.card_arc (by omega) hm],
      by rw [Build.Within, e, ev, everyone, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]⟩
  have fine : c₀.refused = false := by
    refine ok ?_ fun _ => ⟨Nat.and_self _, by rw [cd, ht.2.1]; omega⟩
    obtain ⟨a1, a2⟩ := card (2 * p.f.val + 1) (by omega)
    obtain ⟨b1, b2⟩ := card (p.f.val + 1) (by omega)
    simp only [Build.new, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
    refine ⟨by simpa [ev, ht.1] using Proof.everyone_lt p, by simp, a2, b2, by rw [ht.2.1]; exact a1, by rw [ht.2.1]; exact b1, ?_, ?_⟩
    · rw [cd, ht.2.1]; unfold Folds; omega
    · exact .inr (by rw [cd, ht.1])
  have cl : Clean 41 c₀ := by
    refine ⟨fine, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pc] <;> simp [Build.new, v]
  refine spec_bind (calls_cl E W hp ⟨S.mono (by omega), cl, wh, sl⟩) fun ⟨L, d⟩ ⟨⟨s', cl', _⟩, g', ln⟩ => ?_
  obtain ⟨j, -, built⟩ := s'.built
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 (E.passes _ j built cl'.ok s'.bare.2 cl'.sizes.2 ln (fun s m => (cl'.rounds.1 s m).1) (fun w => cl'.ready)
    (fun s m a ha w q => ⟨(cl'.once s m a ha w q).2.1, (cl'.once s m a ha w q).2.2⟩)
    (.inr ⟨fun x m => (cl'.rounds.2 x m).2, by simp [s'.bare.2], .inr (.inl fun s m => (cl'.rounds.1 s m).2)⟩)
    fun L m n q b hb => by rw [g'.goes.2.1, wd] at hb; cases hb)
  rw [(E.closes W _ j built).1, hG, bind_tc_ok]
  exact .ret ⟨_, rfl⟩

end Refine.Frazil.Joined.Key
