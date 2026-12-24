import Refine.Frazil.Proof.Joined.Accept.Levers
import Refine.Frazil.Proof.Joined.Plan
/-! # The engine takes the program of an admitted batch -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil frazil.batch frazil.tables
open frazil.profile (Profile)
open frazil.items (Order)
open Refine.Frazil.Batch (slot gamma calls laidOut call tries kitsIn)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n v : ℕ}

/-- The builder serves the profile: all holders prepare. -/
def Whole (p : Profile) (b : Builder) : Prop := Serves b.program.plan.terms p ∧ b.program.plan.parties.preparers = b.all ∧ b.all.val = everyone p
/-- What holds between two slots. -/
def Between (p : Profile) (v : ℕ) (b : Builder) (n : ℕ) : Prop := St b.program n ∧ Clean v b.program ∧ Whole p b ∧ b.program.packs = true
theorem Whole.later {b'} (h : Whole p b) (g : Goes b.program b'.program) (e : b'.all = b.all) : Whole p b' := by
  unfold Whole; rw [g.1.fixed.1, g.1.fixed.2, e]; exact h
theorem members_everyone (hp : Tabled p) : (members (everyone p)).card = p.n.val := by
  have := hp.sizes
  rw [← Proof.rising_length, Proof.rising_everyone (by omega), List.length_range]
theorem Whole.staffed (h : Whole p b) (hp : Eleven p) (s : 1 < p.slots.val ∧ b.program.packs = true ∨ b.program.slot = 0#usize) :
    Staffed b := by
  have z := hp.sizes
  have c : Build.card b.all = p.n.val := by rw [Build.card, h.2.2, members_everyone hp]
  refine ⟨⟨h.2.1, fun e => ?_, by rw [c, h.1.2.1]; omega⟩, by rw [h.1.2.2]; exact s⟩
  rw [Build.card, e] at c
  simp [members] at c; omega
/-- An arc of f + 1 holders may open a sum in slot 0. -/
theorem Whole.narrow (h : Whole p b) (hp : Eleven p) {ring} (a : ℕ) (s : Build.slotOf b.program ring = 0#usize) :
    Sends b.program ring (Build.set (arc p a (p.f.val + 1))) False := by
  have z := hp.sizes
  have lt := Proof.arc_lt (p := p) a (p.f.val + 1)
  have v : (Build.set (arc p a (p.f.val + 1))).val = _ := sval (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have c : Build.card (Build.set (arc p a (p.f.val + 1))) = p.f.val + 1 := by rw [Build.card, v, Proof.card_arc (by omega) (by omega)]
  refine ⟨⟨fun e => ?_, ?_, by rw [Build.Panel, c, h.1.2.1]; simp⟩, .inr s⟩
  · rw [Build.card, e] at c; simp [members] at c
  · rw [Build.Within, h.2.1, h.2.2, v, everyone, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]

section
variable (E : Engine) (W : Words64) (hk : tables.constants p.row = ok k) (hp : Eleven p) (ho : Admits p o)
  (hv : ringBits p 0 ≤ v ∧ (0 < madeKits p o → 22 ≤ v))
include E W hk hp ho hv
theorem slot_cl {s : ℕ} (hs : s < p.slots.val) (h : Between p v b n) (hn : n + slotCost p < 2 ^ 31) :
    slot p k o s b ⦃ _x b' => Between p v b' (n + slotCost p) ∧ Goes b.program b'.program ∧
      (b.program.plan.lines.val ≠ [] ∨ s < o.attempts.val ∨ s < madeKits p o → b'.program.plan.lines.val ≠ []) ⦄ := by
  have a1 : tries p o s ≤ _ := inSlot_most hp ho.1
  have a2 : kitsIn p o s ≤ _ := inSlot_most hp (madeKits_le ho)
  have e : slotCost p = _ := rfl
  unfold slotCost at e
  conv at e => lhs; change slotCost p
  generalize slotCost p = T at *
  unfold slot
  refine then_spec (P := fun _ d => CSt v d (n + 1) ∧ Goes b.program d.program ∧ d.all = b.all ∧ d.program.plan = b.program.plan ∧
    d.program.slot = word s) ?_ fun _ b1 ⟨s1, g1, e1, p1, t1⟩ => ?_
  · unfold call
    rw [map_eq_pure_bind]
    refine spec_bind (turn_cl E W h.1 h.2.1 (by rw [h.2.2.1.1.2.2]; exact hs) (by omega)) fun ⟨_, c⟩ ⟨⟨u, g⟩, cl, sl, pl⟩ =>
      .ret ⟨⟨u, cl, (h.2.2.1.later (b' := { b with program := c }) g rfl).staffed hp ?_⟩, g, rfl, pl, sl⟩
    by_cases q : 1 < p.slots.val
    · exact .inl ⟨q, g.2.2.2.trans h.2.2.2⟩
    · exact .inr (by obtain rfl : s = 0 := by omega
                     exact sl.trans (UScalar.eq_of_val_eq (wval (by omega))))
  have tn : Serves b1.program.plan.terms p := p1 ▸ h.2.2.1.1
  refine then_spec (P := fun _ d => CSt v d (n + 1 + (5420 * (1536 * tries p o s + 1024) + 2 ^ 23)) ∧ AGo b1 d ∧
    (s < o.attempts.val → d.program.plan.lines.val ≠ [])) ?_ fun x b2 ⟨s2, g2, x1⟩ => ?_
  · split
    · exact map_spec (nonces_cl E W hk hp tn (inSlot_pos hp ‹_›) hv.1 s1 (by omega)) fun y d t => ⟨t.1, t.2.1, fun _ => t.2.2⟩
    · exact .ret ⟨s1.mono (by omega), .refl _ _, fun q => absurd q ‹_›⟩
  have w2 : Whole p b2 := h.2.2.1.later (g1.trans g2.1.goes) (g2.2.trans e1)
  refine then_spec (P := fun a d => d = b2 ∧ Sends b2.program (.Z 22#usize) (Build.set a) False) ?_ fun panel b3 ⟨e3, sd⟩ => ?_
  · unfold call
    rw [map_eq_pure_bind]
    refine spec_bind (Pₘ := fun r => r = (widened p (if 1 < p.slots.val then b2.all.val else arc p 0 (p.f.val + 1)), b2.program)) (.ret rfl) ?_
    rintro _ rfl
    refine .ret ⟨rfl, ?_⟩
    dsimp only [widened]
    split
    · exact w2.2.2 ▸ s2.2.2.sends (.inr ⟨_, rfl⟩) _
    split
    · exact s2.2.2.sends (.inr ⟨_, rfl⟩) _
    · refine w2.narrow hp 0 ?_
      rw [Build.slotOf, s2.2.2.slot.resolve_left (by rw [w2.1.2.2]; exact fun a => ‹¬ _› a.1), ite_self]
  subst e3
  refine then_spec (P := fun _ d => CSt v d (n + T) ∧ AGo b3 d ∧ (s < madeKits p o → d.program.plan.lines.val ≠ [])) ?_
    fun y b4 ⟨s4, g4, y1⟩ => .ret ⟨⟨s4.1, s4.2.1, w2.later g4.1.goes g4.2,
      ((g1.trans g2.1.goes).trans g4.1.goes).2.2.2.trans h.2.2.2⟩, (g1.trans g2.1.goes).trans g4.1.goes, fun q => ?_⟩
  · split
    · exact map_spec (kits_cl E W hk (inSlot_pos hp ‹_›) (hv.2 (by omega)) s2 sd (by omega)) fun y d t => ⟨t.1.mono (by omega), t.2.1, fun _ => t.2.2⟩
    · exact .ret ⟨s2.mono (by omega), .refl _ _, fun q => absurd q ‹_›⟩
  · rcases q with q | q | q
    exacts [g4.1.lines (g2.1.lines (p1 ▸ q)), g4.1.lines (x1 q), y1 q]
omit hk ho hv in
theorem gamma_cl (L : Larger) (y : ℕ) (h : Between p v b n) (hn : n + 2000 < 2 ^ 31) :
    gamma p o y b ⦃ _x b' => Between p v b' (n + 2000) ∧ Goes b.program b'.program ∧
      (b.program.plan.lines.val ≠ [] → b'.program.plan.lines.val ≠ []) ⦄ := by
  generalize hT : n + 2000 = T at *
  unfold gamma call
  rw [map_eq_pure_bind]
  refine spec_bind (Pₘ := fun r => St r.2 T ∧ Clean v r.2 ∧ Still b.program r.2) ?_ fun ⟨_, c⟩ ⟨s, cl, g⟩ =>
    .ret ⟨⟨s, cl, h.2.2.1.later (b' := { b with program := c }) g.goes rfl, g.goes.2.2.2.trans h.2.2.2⟩, g.goes, g.lines⟩
  refine then_spec (given_cl E W h.1 h.2.1 L.ring L.slot.1 (k := 128) (r := 0) (K := 200) (by omega) (by omega) (by omega) (by omega) (by omega))
    fun w c ⟨⟨s, g, l, i⟩, cl, st, nr⟩ => ?_
  have r : Build.room .Large 128 ≤ 768 := by decide
  exact map_spec (linear_cl E W s cl l i nr ⟨L.slot.1, nofun, by omega⟩
    (Proof.garblers_loose hp.toLoose .. ▸ (h.2.2.1.later (b' := { b with program := c }) g rfl).narrow hp _ (L.slot.2 _)) (by omega)
    (K := 1800) (by omega) (by omega)) fun u c' ⟨s', cl', st', _⟩ => ⟨s'.mono (by omega), cl', st.trans st'⟩
omit E W hk hp ho hv in
theorem each_cl {α β : Type} (K : ℕ) (f : α → Batch.Builds β) (Q : α → Prop) : ∀ (l : List α) {b : Builder} {n : ℕ}, Between p v b n →
    n + l.length * K < 2 ^ 31 → (∀ a ∈ l, ∀ d m, Between p v d m → m + K < 2 ^ 31 → f a d ⦃ _x d' => Between p v d' (m + K) ∧
      Goes d.program d'.program ∧ (d.program.plan.lines.val ≠ [] ∨ Q a → d'.program.plan.lines.val ≠ []) ⦄) →
    l.mapM f b ⦃ _x b' => Between p v b' (n + l.length * K) ∧ Goes b.program b'.program ∧
      (b.program.plan.lines.val ≠ [] ∨ (∃ a ∈ l, Q a) → b'.program.plan.lines.val ≠ []) ⦄
  | [], _, _, h, _, _ => .ret ⟨by simpa using h, .refl _, by simp⟩
  | a :: l, b, n, h, hn, hs => by
    rw [List.length_cons, show n + (l.length + 1) * K = n + K + l.length * K by ring] at *
    rw [List.mapM_cons]
    refine then_spec (hs a (by simp) b n h (by omega)) fun y d ⟨s, g, r⟩ => ?_
    refine then_spec (each_cl K f Q l s hn fun a ha => hs a (by simp [ha])) fun ys d' ⟨s', g', r'⟩ => .ret ⟨s', g.trans g', fun q => r' ?_⟩
    rcases q with q | ⟨x, hx, q⟩
    · exact .inl (r (.inl q))
    · exact (List.mem_cons.1 hx).elim (fun e => .inl (r (.inr (e ▸ q)))) fun m => .inr ⟨x, m, q⟩
theorem calls_cl (h : Between p v b 2) :
    calls p k o b ⦃ _L b' => (∃ n, Between p v b' n) ∧ Goes b.program b'.program ∧ b'.program.plan.lines.val ≠ [] ⦄ := by
  have c := slotCost_le hp
  have z := hp.sizes; have z' := hp.shape
  have a := ho.1
  have t : ifTwo p o.attempts.val ≤ 128 := by unfold ifTwo; split <;> omega
  unfold calls
  refine then_spec (each_cl (slotCost p) _ (fun s => s < o.attempts.val ∨ s < madeKits p o) _ h (by rw [List.length_range]; omega)
    fun s hs d m u hm => slot_cl E W hk hp ho hv (List.mem_range.1 hs) u hm) fun slots b1 ⟨s1, g1, r1⟩ => ?_
  rw [List.length_range] at s1
  refine then_spec (each_cl 2000 _ (fun _ => False) _ s1 (by rw [List.length_range]; omega) fun y _ d m u hm =>
    spec_mono (gamma_cl E W hp larger y u hm) fun ⟨_, _⟩ q => ⟨q.1, q.2.1, fun x => q.2.2 (by simpa using x)⟩)
    fun gammas b2 ⟨s2, g2, r2⟩ => .ret ⟨⟨_, s2⟩, g1.trans g2, r2 (.inl (r1 (.inr ⟨0, by simp; omega, ?_⟩)))⟩
  have a := ho.2.2.2.1; have b := ho.2.2.2.2
  unfold madeKits; split <;> simp_all <;> omega
end

/-- The narrow panel holds f + 1 preparers or more. -/
theorem narrow_fits (hp : Eleven p) (hn : Naming p → namedSet p ≠ 0) : let U := Script.set (guardsOf p (arc p 0 (p.f.val + 1)))
    Build.Within U (Script.set (everyone p)) ∧ p.f.val < Build.card U := by
  have z := hp.sizes
  have both : guardsOf p (arc p 0 (p.f.val + 1)) < 2 ^ p.n.val ∧ p.f.val < (members (guardsOf p (arc p 0 (p.f.val + 1)))).card := by
    unfold guardsOf widened
    split
    · rename_i c
      have q := ((hp.guards c.guarded).2.2 c).2.resolve_left (hn c)
      exact ⟨q.1, by rw [q.2]; omega⟩
    split
    · exact ⟨Proof.everyone_lt p, by rw [members_everyone hp]; omega⟩
    · exact ⟨Proof.arc_lt .., by rw [Proof.card_arc (by omega) (by omega)]; omega⟩
  have v := sval (both.1.trans_le (Nat.pow_le_pow_right (by norm_num) (show p.n.val ≤ 32 by omega)))
  exact ⟨by rw [Build.Within, v, sval (everyone_le hp), everyone, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt both.1],
    by rw [Build.card, v]; exact both.2⟩
theorem batch_accepts (E : Engine) (W : Words64) {p t o} (without) (hp : Eleven p) (hn : Naming p → namedSet p ≠ 0) (ht : Serves t p) (ho : Admits p o) :
    ∃ x, Layout.new p t o without = .ok (.Ok x) := by
  obtain ⟨k, hk, -⟩ := spec_imp_exists (Tables.Proof.laws_holds p.row)
  obtain ⟨e, -⟩ := Batch.layoutsOn_holds W p k t o without hp hp.loosely hk
  rw [e, if_pos ⟨ht, ho⟩]
  suffices h : Batch.laidOn p k o t ⦃ r => ∃ x, r = .Ok x ⦄ by
    obtain ⟨_, er, x, rfl⟩ := spec_imp_exists h
    exact ⟨x, er⟩
  have z := hp.sizes; have z' := hp.shape; have rb := Proof.ringBits_le p
  have ev : (Script.set (everyone p)).val = everyone p := sval (everyone_le hp)
  have v {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
  simp only [Batch.laidOn, if_neg hp.flat, if_pos hp.all, pure_bind]
  generalize hB : (if 0 < madeKits p o then 22 else ringBits p 0) = B
  have bits : 1 ≤ B ∧ B ≤ 41 := by rw [← hB]; split <;> omega
  refine begun_spec E W (hp.valid ht) (hp.one_slot ht) bits fun c hc s => ?_
  obtain ⟨pc, w, -⟩ := begun_plan hc
  have nr := narrow_fits hp hn
  have fine : c.refused = false := begun_ok hc bits (by
    have cd : Build.card (Script.set (everyone p)) = p.n.val := by rw [Build.card, ev, members_everyone hp]
    simp only [Build.new, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
    refine ⟨by simpa [ev, ht.1] using Proof.everyone_lt p, by simp, Nat.and_self _, nr.1, by rw [cd, ht.2.1]; omega, ht.2.1 ▸ nr.2, ?_, ?_⟩
    · rw [cd, ht.2.1]; unfold Folds; omega
    · exact .inr (by rw [cd, ht.1])) fun _ => ⟨nr.1, ht.2.1 ▸ nr.2⟩
  have cl : Clean B c := by
    refine ⟨fine, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pc] <;> simp [Build.new, v]
  refine spec_bind (calls_cl E W hk hp ho (v := B) (by rw [← hB]; split <;> omega) (b := ⟨c, _, _, _⟩) ⟨s, cl,
    by unfold Whole; rw [pc]; exact ⟨ht, rfl, ev⟩, begun_packs hc⟩)
    fun ⟨L, d⟩ ⟨⟨m, s', cl', _⟩, g', ln⟩ => ?_
  obtain ⟨j, -, built⟩ := s'.built
  refine spec_bind (of_eq (Q := fun c => c = _) (E.closes W _ j built).1 rfl) ?_
  rintro _ rfl
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 (E.passes _ j built cl'.ok s'.bare.2 cl'.sizes.2 ln (fun s m => (cl'.rounds.1 s m).1) (fun w => cl'.ready)
    (fun s m a ha w q => ⟨(cl'.once s m a ha w q).2.1, (cl'.once s m a ha w q).2.2⟩)
    (.inr ⟨fun x m => (cl'.rounds.2 x m).2, by simp [s'.bare.2], .inr (.inl fun s m => (cl'.rounds.1 s m).2)⟩)
    fun L m n q b hb => by rw [g'.2.1.trans w] at hb; cases hb; exact (cl'.widths L m n q).trans_eq (wval (by omega)).symm)
  rw [hG]
  exact .ret ⟨_, rfl⟩

end Refine.Frazil.Joined
