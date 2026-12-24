import Refine.MoulinUnaided.Proof.Engine.Answers
/-! # src/engine/lattice.rs: the final check -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.lattice engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
section Parts
variable {E : Scene G} {γ : O}

theorem sides_eq : (∀ k, sides E γ (.ph k) = γ * E.ct k - E.s.a k * E.answer γ .sk) ∧ sides E γ .sk = E.answer γ .sk ∧
    sides E γ .uk = E.answer γ .uk ∧ sides E γ (.e0 0) = beyond E γ (.ka 0) ∧ sides E γ (.e1 0) = beyond E γ (.kb 0) ∧
    (∀ j e, sides E γ (.rk j e) = E.answer γ (.rk j e)) ∧ (∀ j e, sides E γ (.e2 j e) = beyond E γ (.line (.ua j e))) ∧
    ∀ g, sides E γ (.e3 g) = beyond E γ (.line (.ub g)) := by
  simp only [sides, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shownSide, Scene.secret, beyond, mapOf, Scene.ct, mul_zero, zero_add,
    sub_eq_add_neg, implies_true, and_self]
theorem cong_coefs {N : ℕ} {x y : O} (hx : In 128 x) (hy : In 128 y) :
    (∀ i < 16384 / 128 * 1, coefs 128 (fun _ => x) i ≡ coefs 128 (fun _ => y) i [ZMOD N]) ↔ Cong N x y := by
  rw [cong_iff]
  refine ⟨fun h i => ?_, fun h i _ => h _⟩
  by_cases big : 16384 ≤ i
  · rw [co_eq_zero _ big, co_eq_zero _ big]
  by_cases dv : 128 ∣ i
  · obtain ⟨t, rfl⟩ := dv
    have := h t (by omega)
    rwa [coefs, coefs, Nat.mod_eq_of_lt (by omega)] at this
  · rw [(In_iff (by norm_num)).1 hx i dv, (In_iff (by norm_num)).1 hy i dv]
theorem Short.mono {l d n v b b'} (h : Short l d n v b) (e : b ≤ b') : Short l d n v b' := ⟨h.ints, h.inside, fun k hk => (h.small k hk).trans e⟩
/-- A pass with one input has read pos columns and holds the sums Y. -/
def Passing (p : engine.project.Pass) (f : ℕ → Stream) (η : ℕ → ℕ → ℤ) (i pos : ℕ) (Y : ℕ → O) : Prop :=
  ∃ d n φ cnt y, (∀ u, cnt u ≤ 256 + pos) ∧ PassAt p f η i 1 pos (256 + pos) d n φ cnt y ∧ y 0 = Y
/-- The sum for link c. -/
def linkSum (E : Scene G) (γ : O) (η : ℕ → ℕ → ℤ) (f : ℕ → ℕ → Stream) (x : Party G) (i c : ℕ) : O :=
  lifted 128 2 (η (4 * i + c)) (fun e => nth (fun g => beyond E γ (.cm g)) (2 * i + e)) + listSum E η (f (i + 1)) x (sides E γ) i c

variable [X : Ext] {H : Calls} {P : Signer G} {p f η i pos Y} (h : Passing p f η i pos Y) (k : Usize) (hk : k.val = i ∧ i < 3)
  {m len : ℕ} (hl : 16384 / strideOf i * m = len) (hm : spanOf i ∣ len) (most : 256 + pos + len ≤ 2 ^ 22)
include h hk hl hm most in
theorem passing_ints {x : Slice I64} {v b} (hx : Short x.val (strideOf i) m v b) :
    pass_integers p k x ⦃ p => Passing p f η i (pos + len) (Y + passed η f i pos m v) ⦄ := by
  obtain ⟨d, n, φ, cnt, y, c, hp, rfl⟩ := h
  subst hl
  exact spec_mono (pass_integers_spec hp k hk hm ⟨most, c⟩ one_pos hx) fun _ ⟨d, n, φ, cnt, c, h⟩ =>
    ⟨d, n, φ, cnt, _, Nat.add_assoc .. ▸ c, Nat.add_assoc .. ▸ h, Function.update_self ..⟩
include h hk hl hm most in
theorem passing_res {x m' v} (hx : Holds x m' (strideOf i) m v) (hw : Within (modOf (4 * i)) m') :
    pass_residues p k x ⦃ p => Passing p f η i (pos + len) (Y + passed η f i pos m v) ⦄ := by
  obtain ⟨d, n, φ, cnt, y, c, hp, rfl⟩ := h
  subst hl
  exact spec_mono (pass_residues_spec hp k hk hm ⟨most, c⟩ one_pos hx hw) fun _ ⟨d, n, φ, cnt, c, h⟩ =>
    ⟨d, n, φ, cnt, _, Nat.add_assoc .. ▸ c, Nat.add_assoc .. ▸ h, Function.update_self ..⟩
include h in
theorem passing_finish {Y'} (e : ∀ c < 4, Y c = Y' c) :
    engine.project.Pass.finish p ⦃ r => r.val.length = 1 ∧ Holds r.val[0]! (modOf (4 * i)) 128 4 Y' ⦄ := by
  obtain ⟨d, n, φ, cnt, y, -, hp, rfl⟩ := h
  exact spec_mono (pass_finish hp) fun _ hr => ⟨hr.1, (hr.2 0 one_pos).eq (.inr (.inr rfl)) e⟩
theorem link_responses_spec (hH : Serves H) (hP : InPlace P E) {c} (hc : CrsIs P E c) {e : Lattice} (ct : CtsAre e.ct.val E)
    {k t pr η} (hk : LinksAre k t pr (some η)) {ch} (hch : ChIs ch γ) {z b b'} (ho : OpenAre E E.t.old z (E.answer γ) b)
    (hg : GapAre z (E.answer γ) b') {B} (hB : FieldsAre E E.t.old B (beyond E γ)) (i : Usize) (hi : i.val < 3) :
    Lattice.link_responses e c k ch z B i ⦃ r => r.val.length = 1 ∧
      Holds r.val[0]! (modOf (4 * i)) 128 4 (linkSum E γ η (t.stream H) P.j i) ⦄ := by
  have s1 : Stride 1 := .inl rfl
  obtain ⟨ph, sk, uk, e0, e1, rk, e2, e3⟩ := sides_eq (E := E) (γ := γ)
  have few := hP.parties.2
  have cap := hP.laid.caps.1
  unfold Lattice.link_responses
  refine spec_bind (links_pass hH hk i 1#usize hi (by decide)) fun p0 h0 => ?_
  have rows : engine.params.ROWS.val = 256 := by unfold engine.params.ROWS; rfl
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun s hs => ?_
  refine spec_bind (pass_add h0 0#usize (by decide) hB.cm (a := 2 * i)
    (by rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with e | e | e <;> rw [e] <;> exact ⟨by decide, by decide⟩) s
    ⟨by rw [hs, rows]; omega, by omega, by decide⟩ (by decide)) fun p1 h1 => ?_
  replace h1 : Passing p1 (t.stream H (i + 1)) η i 0
      fun c => lifted 128 2 (η (4 * i + c)) fun e => nth (fun g => beyond E γ (.cm g)) (2 * i + e) :=
    ⟨_, _, _, _, _, fun u => by by_cases z : u = 0 <;> simp [z, Function.update], h1, by simp⟩
  simp only [secret_deref, bind_tc_ok]
  by_cases z0 : i = 0#usize
  · subst z0
    rw [if_pos rfl]
    refine spec_bind (factor_one hg.sk _ hg.nominal) fun F hF => ?_
    unfold Lattice.link_responses_loop0
    refine spec_bind (index_loop _ (fun n q => Passing q (t.stream H 1) η 0 (16384 * n) fun c => lifted 128 2 (η (4 * 0 + c))
        (fun e => nth (fun g => beyond E γ (.cm g)) (2 * 0 + e)) +
        ∑ j ∈ range n, passed η (t.stream H 1) 0 (16384 * j) 1 (fun _ => nth (fun j => sides E γ (.ph j)) j) c)
      (fun q => Passing q (t.stream H 1) η 0 (16384 * E.L.cts) (linkSum E γ η (t.stream H) P.j 0)) _ _ _ (by simp)
      (by simpa using h1) ?_ ?_) fun q hq => passing_finish hq fun _ _ => rfl
    · intro j it it' q hj e' hq
      replace hj : j.val < E.L.cts := by simpa [ct.1] using hj
      have mem : (⟨j, by omega⟩ : Fin 176) ∈ E.cts := by simpa [Scene.cts] using hj
      simp only [Lattice.link_responses_loop0.body, e', bind_tc_ok, crs.Crs.impl.a]
      refine spec_bind (Prog.vec_read _ (ct.1 ▸ hj)) ?_
      rintro _ rfl
      refine spec_bind (times_residues_spec hch s1 (ct.2 _ mem) (by decide) _ n_val) fun r0 hr0 => ?_
      obtain ⟨a, ha, hres⟩ := hc.a _ mem
      obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 (Option.mem_def.1 ha)
      refine spec_bind (Prog.vec_read _ lt) ?_
      rintro _ rfl
      rw [getElem!_pos c.a.val _ lt, ea]
      refine spec_bind (times_one (.one hres) hF) fun r2 hr2 => spec_bind (holds_sub s1 hr0 hr2 (within_refl _)) fun r3 hr3 => ?_
      refine spec_bind (passing_res hq 0#usize ⟨rfl, by decide⟩ (m := 1) (len := 16384) rfl (dvd_refl _) (by omega) hr3 (within_refl _))
        fun q' hq' => spec.ret ⟨q', rfl, ?_⟩
      rw [Nat.mul_succ]
      refine (congrArg (Passing q' _ η 0 _) (funext fun c => ?_)).mp hq'
      rw [sum_range_succ, nth, dif_pos (show j.val < 176 by omega), ph, ← add_assoc]; rfl
    · intro it it' q e' hq
      simp only [Lattice.link_responses_loop0.body, e', bind_tc_ok]
      refine spec.ret ⟨q, rfl, ?_⟩
      rw [show (alloc.vec.Vec.len e.ct).val = E.L.cts from by simpa using ct.1] at hq
      exact hq
  rw [if_neg z0]
  by_cases z1 : i = 1#usize
  · subst z1
    rw [if_pos rfl]
    refine spec_bind (passing_ints h1 1#usize ⟨rfl, hi⟩ (m := 1) (len := 16384) rfl (dvd_refl _) (by decide) (x := z.sk.deref)
      (by rw [deref_val]; exact hg.sk)) fun p2 h2 => ?_
    refine spec_bind (passing_ints h2 1#usize ⟨rfl, hi⟩ (m := 1) (len := 16384) rfl (dvd_refl _) (by decide) (x := z.uk.deref)
      (by rw [deref_val]; exact hg.uk)) fun p3 h3 => ?_
    refine spec_bind (passing_res h3 1#usize ⟨rfl, hi⟩ (m := 1) (len := 16384) rfl (dvd_refl _) (by decide) hB.ka (within_refl _)) fun p4 h4 => ?_
    refine spec_bind (passing_res h4 1#usize ⟨rfl, hi⟩ (m := 1) (len := 16384) rfl (dvd_refl _) (by decide) hB.kb (within_refl _)) fun p5 h5 => ?_
    refine passing_finish h5 fun c _ => ?_
    rw [linkSum, listSum, if_neg (by decide), if_pos (by rfl), sk, uk, e0, e1]
    simp only [Pi.add_apply, add_assoc]; rfl
  rw [if_neg z1]
  obtain rfl : i = 2#usize := by scalar_tac
  obtain ⟨lz, hz⟩ := places_of ho.rk P.j
  obtain ⟨lu, hu⟩ := places_of hB.ua P.j
  unfold Lattice.link_responses_loop1
  let S (n c : ℕ) : O := lifted 128 2 (η (4 * 2 + c)) (fun e => nth (fun g => beyond E γ (.cm g)) (2 * 2 + e)) +
    ∑ q ∈ range n, (passed η (t.stream H 3) 2 (12288 * q) 6 (nth fun e => sides E γ (.rk ((signers E).getD q P.j) e)) c +
      passed η (t.stream H 3) 2 (12288 * q + 6144) 6 (nth fun e => sides E γ (.e2 ((signers E).getD q P.j) e)) c)
  refine spec_bind (index_loop _ (fun n q => Passing q (t.stream H 3) η 2 (12288 * n) (S n))
    (fun q => Passing q (t.stream H 3) η 2 (12288 * E.T) (S E.T)) _ _ _ (by simp) (by simpa [S] using h1) ?_ ?_) fun q hq => ?_
  · intro j it it' q hj e' hq
    replace hj : j.val < E.T := by simpa [lz] using hj
    have a := hz j hj
    have b := hu j hj
    rw [if_pos (place_facts P.j hj).1] at a b
    simp only [Lattice.link_responses_loop1.body, e', bind_tc_ok, secret_deref]
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (passing_ints hq 2#usize ⟨rfl, hi⟩ (m := 6) (len := 6144) rfl (by decide) (by omega) (by rw [deref_val]; exact a)) fun q1 h1 => ?_
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (passing_res h1 2#usize ⟨rfl, hi⟩ (m := 6) (len := 6144) rfl (by decide) (by omega) b (within_refl _))
      fun q2 h2 => spec.ret ⟨q2, rfl, ?_⟩
    rw [show 12288 * (j.val + 1) = 12288 * j.val + 6144 + 6144 by omega]
    refine (congrArg (Passing q2 _ η 2 _) (funext fun c => ?_)).mp h2
    simp only [S, sum_range_succ, rk, e2, Pi.add_apply, add_assoc]
  · intro it it' q e' hq
    simp only [Lattice.link_responses_loop1.body, e', bind_tc_ok]
    exact spec.ret ⟨q, rfl, by simpa [lz] using hq⟩
  refine spec_bind (passing_res hq 2#usize ⟨rfl, hi⟩ (m := 32) (len := 32768) rfl (by decide) (by omega) hB.ub (within_refl _)) fun q1 h1 => ?_
  refine passing_finish h1 fun c _ => ?_
  rw [linkSum, listSum, if_neg (by decide), if_neg (by decide)]
  simp only [S, e3, Pi.add_apply, add_assoc]; rfl
end Parts

variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
include hH hP
theorem check_step : ∀ e s c L a l, Is H P D 6 e s → CrsIs P D c → Came P D .respond L a l →
    Lattice.Insts.Moulin_mpcEngineEngine.check e c L a ⦃ r => Ends (fun _ _ => True) r (s.finish l a) ⦄ := by
  rintro e s c L a l ⟨base, keyed, opened, ⟨t, h1, ⟨k, ek, hk⟩, o, eo, ho⟩, ⟨ch, ech, hch⟩, ⟨lc, hcl⟩, ⟨lm, hcm⟩, moves⟩ hc came
  obtain ⟨σ, τ, Λ, V₀, c1₀, c2₀, lane₀⟩ := D
  obtain ⟨⟨σ', τ', Λ', V, c1, c2, lane⟩, x, w, pr, m, mw, cu, γ⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ : σ' = σ ∧ τ' = τ ∧ Λ' = Λ := base.scene
  generalize hE : took ⟨σ', τ', Λ', V, c1, c2, lane⟩ l a 8 .respond = E
  have s128 : Stride 128 := .inr (.inr rfl)
  have same (f : Field G) (h : f.step ≠ 8) : E.V f = V f := by rw [← hE]; exact if_neg h
  replace hP : InPlace P E := hE ▸ ⟨{ hP.laid with }, hP.parties, hP.place, hP.wide⟩
  replace hc : CrsIs P E c := hE ▸ { hc with }
  replace came : Came P E .respond L a l := hE ▸ { came with }
  have sums : FieldsAre E E.t.old e.sums E.V := hE ▸ { keyed.sums with }
  have ct : CtsAre e.ct.val E := hE ▸ keyed.ct
  have ko : Holds e.ko .Q2 1 1 fun _ => E.V (.line (.ko 0)) := hE ▸ opened.ko
  replace moves : MovesAre E e.moves.val := hE ▸ moves
  replace hcl : ∀ c : Fin 36, Holds e.claims.val[c.val]! (modOf c) 128 1 fun _ => E.V (.line (.cl c)) := hE ▸ hcl
  replace hcm : ∀ c : Fin 36, Holds e.claim_moves.val[c.val]! (modOf c) 128 1 fun _ => E.V (.tau (.cl c)) := hE ▸ hcm
  replace h1 : E.c1 = coin1 E (t.stream H) := hE ▸ h1
  replace hk : LinksAre k t pr (some fun c => E.η (.ofNat 36 c)) := hE ▸ hk
  replace ho : OpeningsAre o E := hE ▸ ho.later fun f hf => if_neg (by omega)
  have zrk (i j) : E.V (.z (.rk i j)) = elem 16 (answered 1 6144 (l.entry a ((signers E).idxOf i))) j := by
    rw [← hE, took_at (n := 8) rfl]
    unfold answered
    simp only [got, Nat.cast_one, one_mul, signers, took]
  have zck : E.V (.z .ck) = elem 1 (answered E.T 16384 (l.common.getD (a + 1) [])) 0 := by
    rw [← hE, took_at (n := 8) rfl]
    unfold answered
    simp only [got, Scene.T, took]
  have fin : Held.finish ⟨⟨σ', τ', Λ', V, c1, c2, lane⟩, x, w, pr, m, mw, cu, γ⟩ l a =
      (do Wire.check .Response (Related E γ); Wire.check .Claim (E.E5 γ); Wire.check .Link (E.E6 pr); Wire.check .Openings E.E7) := by
    rw [Related, ← key_iff, ← hE]; rfl
  rw [fin]
  replace hch : ChIs ch γ := hch
  have set := base.setting
  clear fin same hE base keyed opened
  have few := hP.parties.2
  have hγ := hch.inside
  have e5 : E.E5 γ ↔ Related E γ ∧ ∀ c : Fin 36, Cong (value (modOf c)) (γ * E.V (.line (.cl c)) + E.V (.tau (.cl c))) (claimMap E γ c) := by
    simp only [Scene.E5, Related, key_iff, claim_iff hγ]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
  have fail {β} (er : Wire.Abort) {p : Prop} (no : ¬ p) (y : Except Wire.Abort β) : Ends (fun (_ : Unit) (_ : β) => True) (.Err er)
      (do Wire.check er p; y) := by rw [Wire.check, if_neg no]; rfl
  unfold Lattice.Insts.Moulin_mpcEngineEngine.check
  rw [Option.mem_def.1 ek, Option.mem_def.1 eo, Option.mem_def.1 ech]
  have due {α} (x : α) : error.due (some x) ⦃ r => r = .Ok x ⦄ := spec.ret rfl
  iterate 3
    refine spec_bind (due _) ?_
    rintro _ rfl
    refine spec_bind (ask_ok _) ?_
    rintro _ rfl
  refine spec_bind (relations_spec hP hc (by exact set) (by exact sums) (by exact ko) (by exact moves) hch came zrk zck) fun r hr => ?_
  by_cases rel : Related E γ
  swap
  · obtain rfl := (if_neg rel).mp hr
    refine spec_bind (ask_err error.Abort.Response) ?_
    rintro _ rfl
    exact spec_mono (pass_err _) fun _ e => e ▸ fail _ rel _
  obtain ⟨z, B, rfl, hz, hg, hl, hB⟩ := (if_pos rel).mp hr
  rw [Wire.check, if_pos rel]
  refine spec_bind (ask_ok _) ?_
  rintro _ rfl
  unfold check_loop0
  let η (c : ℕ) := E.η (.ofNat 36 c)
  let I (n : ℕ) (v : alloc.vec.Vec ring.residues.Residues) : Prop := v.val.length = n ∧
    ∀ i < n, Holds v.val[i]! (modOf (4 * i)) 128 4 (linkSum E γ η (t.stream H) P.j i)
  refine spec_bind (index_loop _ I (I 3) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun v ⟨lv, hv⟩ => ?_
  · rintro i it it' v hi e' ⟨lv, hv⟩
    replace hi : i.val < 3 := hi
    simp only [check_loop0.body, e', bind_tc_ok]
    refine spec_bind (link_responses_spec hH hP hc (by exact ct) hk hch hz hg hB i hi) fun r ⟨lr, hr⟩ => ?_
    refine spec_bind (Prog.vec_read _ (by simp [lr])) ?_
    rintro _ rfl
    rw [residues_clone, bind_tc_ok]
    refine spec_bind (push_val _ _ (by omega)) fun v' ev => spec.ret ⟨v', rfl, by simp [ev, lv], fun j hj => ?_⟩
    rw [ev]
    exact last_get (Q := fun j r => Holds r (modOf (4 * j)) 128 4 (linkSum E γ η (t.stream H) P.j j)) lv hj (hv j) hr
  · intro it it' v e' hv
    simp only [check_loop0.body, e', bind_tc_ok]
    exact spec.ret ⟨v, rfl, hv⟩
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (on_spec ho (l := z.lk.deref) (l' := z.sk.deref) (by simpa using hl.mono (by omega))
    (by simpa using hg.sk.mono (by omega))) fun r4 h4 => ?_
  refine spec_bind (claims_of_spec (links := v.deref) (y := fun c => linkSum E γ η (t.stream H) P.j (c / 4) (c % 4))
    ⟨by simpa using lv, fun i hi => by
      rw [deref_val]
      exact (hv i hi).eq s128 fun c hc => by rw [show (4 * i + c) / 4 = i by omega, show (4 * i + c) % 4 = c by omega]⟩ h4 hB.cm)
    fun mp ⟨lmp, hmp⟩ => ?_
  replace hmp (c : Fin 36) : Holds mp.val[c.val]! (modOf c) 128 1 fun _ => claimMap E γ c := (hmp c c.2).eq s128 fun _ _ => by
    rw [claimMap, nth, dif_pos (by omega)]
    refine congrArg₂ (· + ·) rfl ?_
    split_ifs with z
    · rw [bridged (η := η) h1 (fun c _ r _ => by simp only [η, Fin.ofNat_val_eq_self]) hP.laid.caps.1 hP.parties.2 P.j c z, linkSum, Nat.div_add_mod]
      refine congrArg₂ (· + ·) ?_ rfl
      unfold lifted
      refine sum_congr rfl fun e he => congrArg (Moulin.Engine.lift _) ?_
      rw [mem_range] at he
      beta_reduce
      rw [nth, nth, dif_pos (by omega), dif_pos (by omega)]; rfl
    · rfl
  rw [counts.2.2.1, bind_tc_ok]
  unfold check_loop1
  let C (c : Fin 36) : Prop := Cong (value (modOf c)) (γ * E.V (.line (.cl c)) + E.V (.tau (.cl c))) (claimMap E γ c)
  refine spec_bind (index_loop _ (fun n (b : Bool) => b = true ↔ ∀ c : Fin 36, c.val < n → C c) (fun b : Bool => b = true ↔ E.E5 γ)
    _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' b hi e' iff
    replace hi : i.val < 36 := hi
    simp only [check_loop1.body, e', bind_tc_ok]
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (times_residues_spec hch s128 (hcl ⟨i, hi⟩) (by decide) _ base_val) fun r0 hr0 => ?_
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (holds_add s128 hr0 (hcm ⟨i, hi⟩) (within_refl _)) fun r1 hr1 => ?_
    refine spec_bind (Prog.vec_read _ (by omega)) ?_
    rintro _ rfl
    refine spec_bind (same_spec hr1.res (hmp ⟨i, hi⟩).res) fun b' hb' => spec.ret ⟨_, rfl, ?_⟩
    rw [cong_coefs (hr1.inside 0 one_pos) ((hmp ⟨i, hi⟩).inside 0 one_pos)] at hb'
    rw [Bool.and_eq_true, iff, hb']
    refine ⟨fun ⟨x, y⟩ c hc => ?_, fun x => ⟨fun c hc => x c (by omega), x ⟨i, hi⟩ (by simp)⟩⟩
    by_cases z : c.val = i.val
    · obtain rfl : c = ⟨i, hi⟩ := Fin.ext z
      exact y
    · exact x c (by omega)
  · intro it it' b e' iff
    simp only [check_loop1.body, e', bind_tc_ok]
    exact spec.ret ⟨b, rfl, iff.trans ⟨fun x => e5.2 ⟨rel, fun c => x c c.2⟩, fun x c _ => (e5.1 x).2 c⟩⟩
  rw [check_is, bind_tc_ok]
  cases b
  · refine spec_bind (ask_err error.Abort.Claim) ?_
    rintro _ rfl
    exact spec_mono (pass_err _) fun _ e => e ▸ fail _ (fun z => Bool.false_ne_true (hb.2 z)) _
  rw [Wire.check, if_pos (hb.1 rfl)]
  refine spec_bind (ask_ok ()) ?_
  rintro _ rfl
  have claim (c : ℕ) (hc : c < 36) : Holds e.claims.val[c]! (modOf c) 128 1 fun _ => nth (fun c => E.V (.line (.cl c))) c := by
    rw [nth, dif_pos hc]; exact hcl ⟨c, hc⟩
  refine spec_bind (links_test hk e.claims.deref (by simp [lc]) fun c hc => by simpa using claim c (by omega)) fun r6 h6 => ?_
  rw [show (∀ c < 12, co (nth (fun c => E.V (.line (.cl c))) c) 0 ≡ ∑ r : Fin 256, E.η (.ofNat 36 c) r * nth pr (c / 4) r
      [ZMOD value (modOf c)]) = E.E6 pr from propext ⟨fun x c hc => by
        have := x c hc; rwa [nth_fin, Fin.ofNat_val_eq_self, ← mod_eq (G := G)] at this, fun x c hc => by
        have lt : c < 36 := by omega
        rw [nth, dif_pos lt, show Fin.ofNat 36 c = ⟨c, lt⟩ from Fin.ext (Nat.mod_eq_of_lt lt), ← mod_eq (G := G) ⟨c, lt⟩]
        exact x ⟨c, lt⟩ hc⟩] at h6
  by_cases six : E.E6 pr
  swap
  · rw [Wire.check, if_neg six] at h6 ⊢
    rcases r6 with _ | er
    · exact h6.elim
    · refine spec_bind (ask_err er) ?_
      rintro _ rfl
      exact spec_mono (pass_err _) fun _ e => e ▸ h6
  rw [Wire.check, if_pos six] at h6 ⊢
  rcases r6 with _ | er
  swap
  · exact h6.elim
  refine spec_bind (ask_ok _) ?_
  rintro _ rfl
  simp only [bind_tc_ok, counts.2.1]
  step as ⟨s4, hs4⟩
  have T : (alloc.vec.Vec.len e.setting.parties).val = E.T := by
    rw [set]; simpa [nats, signers_length] using congrArg List.length hP.parties.1
  refine test_spec ho (V := E.V) (fun _ _ => rfl) s4 ⟨by simp [hs4, lc], fun c hc => ?_⟩ _ ⟨T, few⟩
  have := claim (12 + c) (by omega)
  rw [show modOf (12 + c) = .Q1 by simp [modOf]; omega] at this
  rwa [show s4.val[c]! = e.claims.val[12 + c]! by
    rw [getElem!_pos _ _ (by simp [hs4, lc]; omega), getElem!_pos _ _ (by omega)]; simp [hs4]]
end Refine.MoulinUnaided.Engine
