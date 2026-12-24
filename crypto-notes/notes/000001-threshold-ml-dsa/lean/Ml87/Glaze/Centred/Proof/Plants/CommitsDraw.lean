import Ml87.Glaze.Centred.Proof.Plants.CommitsHide
-- A copy of `Glaze.Centred.Proof.Plants.CommitsDraw` at the constants of ML-DSA-87.
/-! # Uniform commitments: the calls that draw a coin or a string -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Commit
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable {C : Finset (Party Γ.ρ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
  {ω : Hid Γ} {m m' : Mach π D R} {s s' : Held Γ} {T T' T₁ T₁' : Table π Γ R₀} {Q : ℕ}
variable {b : Notes π Γ.ρ} {o : Outer D R}

theorem clash {o : Option α} {a} (h : o = none) (h' : o = some a) : False := nomatch h.symm.trans h'
theorem owned (tidy : Tidy C m b) (fine : b.Fine C 5) {sid i cm} (h : m.owner (sid, i) = some cm) : (i, cm) ∈ m.tossed ∧ i ∉ C ∧ ∀ sid', m.owner (sid', i) = some cm → sid' = sid := by
  rw [tidy.owner] at h ⊢
  have e := (fine.owner ..).1 h
  have : (b.sec (i, cm)).stage ≠ 0 := by have := (fine.stage i cm).2.1 (by simp [e]); omega
  exact ⟨tidy.tossed _ _ this, (fine.stage i cm).1 this, fun sid' h' => Option.some.inj (((fine.owner ..).1 h').symm.trans e)⟩
theorem Tie.free (h : Tie ω m s T T') {p} (e : T p = none) : ¬ Owed ω m s p := by
  rintro (⟨y, w, rfl⟩ | ⟨sid, y, c, w, rfl⟩)
  exacts [clash e (h.coin y w).2.1, clash e (h.com sid y c w).2.1]

/-! ## The first digest -/
theorem tie_toss (h : Tie ω m s T T') (tidy : Tidy C m b) (fine : b.Fine C 5) (ex : Extra C m) {i run cm c} (new : (i, cm) ∉ m.tossed) (e : T (.pub (.coin i c)) = none) :
    Tie (setCoin (i, cm) ω c) (m.after C (.act i run .toss) cm) (update s (i, cm) { coin := c }) (update T (.pub (.coin i c)) (some cm)) T' := by
  have old {y} (w : Waits (m.after C (.act i run .toss) cm) y) (d : y ≠ (i, cm)) : Waits m y := ⟨w.1.resolve_left d, w.2⟩
  have held {sid y x} (w : Holds m sid y x) : y ≠ (i, cm) := fun d => new (d ▸ (owned tidy fine w.1).1)
  refine ⟨fun y => ?_, fun y w => ?_, fun sid y x w => ?_, fun p c' => ?_⟩
  · by_cases d : y = (i, cm)
    · subst d; simp [Mach.after, ex.fresh _ new]
    · simpa [update_of_ne d, Mach.after] using h.same y
  · by_cases d : y = (i, cm)
    · subst d
      rw [(coin_lens _).1, update_self, update_self]; exact ⟨rfl, rfl, (h.rest _ (h.free e)).symm.trans e⟩
    · have := h.coin y (old w d)
      have ne : Low.pub (R₀ := R₀) (.coin y.1 (ω.1 y)) ≠ .pub (.coin (π := π) i c) := fun x => h.free e (.inl ⟨y, old w d, x.symm⟩)
      rwa [show (setCoin (i, cm) ω c).1 y = ω.1 y from update_of_ne d .., update_of_ne d, update_of_ne ne]
  · rw [update_of_ne (held w), update_of_ne (by simp)]; exact h.com sid y x w
  · have w : Waits (m.after C (.act i run .toss) cm) (i, cm) := ⟨.inl rfl, fun sid x hx (d : x.2.cm = cm) => new (d ▸ (owned tidy fine (tidy.opened _ _ _ hx).2.1).1)⟩
    rw [update_of_ne fun d => c' (.inl ⟨_, w, by rw [d, (coin_lens _).1]⟩)]
    refine h.rest p ?_
    rintro (⟨y, w, rfl⟩ | ⟨sid, y, x, w, rfl⟩)
    · exact c' (.inl ⟨y, ⟨.inr w.1, w.2⟩, by
        rw [show (setCoin (i, cm) ω c).1 y = ω.1 y from update_of_ne (fun d : y = (i, cm) => new (d ▸ w.1)) ..]⟩)
    · exact c' (.inr ⟨sid, y, x, w, by rw [update_of_ne (held w)]⟩)
theorem steps_toss (i rn) : Steps (D := D) C test U n Qr z u X Q (.act i rn .toss) := fun k ⟨m, ⟨b, T'⟩, o⟩ _ good al => by
  refine ⟨1, le_rfl, 2 * Q * ε, one_le _ le_add_self, fun f A ahead => ?_⟩
  have ex := good.2.1
  have gr (cm) : Grows C Q 1 (2 * Q * ε) m T' (m.after C (.act i rn .toss) cm) T' :=
    ⟨⟨fun y c => ex.1 y fun d => c (.inr d), fun y c => c.elim (fun d => d ▸ al.2.1) (ex.2 y), ex.3⟩, Set.encard_insert_le .., le_self_add,
      add_le_add_right (by simp) _⟩
  simp only [run, go, answer, acting, show ¬ 2 ≤ 1 by omega, le_refl, if_true, if_false, val_map, val_seq, val_sample]
  calc _ ≤ mean (Common.unif (Hid Γ)) fun ω => (mean (Common.unif Dig) fun c => mean (Common.unif Dig) fun cm =>
          A (setCoin (i, cm) ω c) (cm, m.after C (.act i rn .toss) cm, (b, T'), o)) + 2 * Q * ε := by
        refine mean_mono _ fun ω _ => peak_le fun s T tie => ?_
        refine le_trans (mean_le_add_bad (B := fun c => T (.pub (.coin i c)) ≠ none) _ (fun _ => ?_) fun c _ e => ?_) (add_le_add_right ?_ _)
        · exact val_le _ (fun _ => ind_le_one _) fun _ => ahead.1 _
        · refine (val_pub (.coin i c) _).trans_le ?_
          rw [ro_none _ (not_not.1 e), mean_map]
          refine mean_mono _ fun cm _ => ahead.2 _ (cm, _, _, o) _ ?_ (gr cm)
          by_cases new : (i, cm) ∈ m.tossed
          exacts [.inl (.inr new), .inr ⟨_, rfl, rfl, rfl, tie_toss (run := rn) tie good.1.1 good.1.2 ex new (not_not.1 e)⟩]
        · have := mean_unif_set {c | T (.pub (.coin i c)) ≠ none} (Q + Q) ?_
          · exact this.trans_eq (by rw [card_Dig, ε, two_mul, div_eq_mul_inv, Nat.cast_add])
          refine (Set.encard_le_encard (t := Prod.snd '' coins T' ∪ ω.1 '' m.tossed) fun c hc => ?_).trans ((Set.encard_union_le ..).trans ?_)
          · by_cases w : Owed (R₀ := R₀) ω m s (.pub (.coin i c))
            · obtain ⟨y, w, e⟩ | ⟨_, _, _, _, e⟩ := w <;> cases e
              exact .inr ⟨y, w.1, rfl⟩
            · exact .inl ⟨(i, c), fun e => hc ((tie.rest _ w).trans e), rfl⟩
          · exact (add_le_add ((Set.encard_image_le ..).trans (le_self_add.trans good.2.2.2)) ((Set.encard_image_le ..).trans (le_self_add.trans good.2.2.1))).trans_eq
              (Nat.cast_add ..).symm
    _ = _ := by
        rw [mean_add_const, mean_comm]
        refine congrArg (· + _) ?_
        simp only [mean_comm (Common.unif (Hid Γ)) (Common.unif Dig)]
        rw [mean_comm]
        exact congrArg _ (funext fun cm => (redraw_coin (i, cm) fun ω => A ω _).symm)

/-! ## The commitment -/
variable (C) in
/-- The part of `u₀` and the image. -/
def opening (i : Party Γ.ρ) (r : Run π Γ.ρ) (d : Deal Γ.ρ) : Code π D R (Residue × Common.Vec 8 Fq) := do
  let ψ ← sample (ownNoise Γ.ρ)
  let mask ← forMembers (univ.erase i) 0 fun l => if Γ.ρ.α₀ = none then pure 0 else fetch C i r.cm (.mask r.salt {i, l})
  pure (if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ V with Deals i V, d.piece V) + signed univ i mask, ∑ V, lagrange V (point i) • image r.a.2 (d.piece V))
def held (s : Held Γ) (y : Slot Γ) (op : Opened₅) : Held Γ := update s y { s y with op }
theorem commit_one (i run r) : acting test C U 1 z X i run (.commit r) m = opening C i r (m.secrets (i, r.cm)).key >>= fun w => sample (Common.unif B32) >>= fun x =>
    (·, lower m (held m.secrets (i, r.cm) (w.1, w.2, x))) <$> pub (.commit r.sid i (w.1, w.2, x)) := by
  simp only [acting, opening, keyOf, show ¬ 4 ≤ 1 by omega, le_refl, one_le_two, if_true, if_false, bind_assoc, pure_bind]; rfl
theorem commit_two (i run r) : acting test C U 2 z X i run (.commit r) m = opening C i r (m.secrets (i, r.cm)).key >>= fun w =>
    (·, lower m (held m.secrets (i, r.cm) (w.1, w.2, 0))) <$> sample (Common.unif Dig) := by
  simp only [acting, opening, keyOf, show ¬ 4 ≤ 2 by omega, show ¬ 2 ≤ 1 by omega, le_refl, if_true, if_false, bind_assoc, pure_bind]; rfl
theorem tie_commit (h : Tie ω m s T T') (tidy : Tidy C m b) (fine : b.Fine C 5) {i run} {r : Run π Γ.ρ} (own : m.owner (r.sid, i) = some r.cm) (new : m.made (r.sid, i) = none)
    {v y x com} (e : T (.pub (.commit r.sid i (v, y, x))) = none) : Tie (setString (i, r.cm) ω x)
      ((lower m (held m.secrets (i, r.cm) (v, y, 0))).after C (.act i run (.commit r)) com) (held s (i, r.cm) (v, y, x)) (update T (.pub (.commit r.sid i (v, y, x))) (some com)) T' := by
  have ne {sid p c} (w : Holds m sid p c) : p ≠ (i, r.cm) ∧ (sid, p.1) ≠ (r.sid, i) := by
    refine ⟨fun d => ?_, fun d => clash new (d ▸ w.2.1)⟩
    subst d; obtain rfl := (owned tidy fine own).2.2 _ w.1; exact clash new w.2.1
  have holds {sid p c} : Holds ((lower m (held m.secrets (i, r.cm) (v, y, 0))).after C (.act i run (.commit r)) com) sid p c ↔
      sid = r.sid ∧ p = (i, r.cm) ∧ c = com ∨ Holds m sid p c := by
    change m.owner _ = _ ∧ update m.made _ _ _ = _ ∧ _ ∉ m.showed ↔ _
    refine ⟨fun w => ?_, ?_⟩
    · by_cases d : (sid, p.1) = (r.sid, i)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
        exact .inl ⟨rfl, Prod.ext rfl (Option.some.inj (w.1.symm.trans own)), by simpa [eq_comm] using w.2.1⟩
      · exact .inr ⟨w.1, update_of_ne d _ m.made ▸ w.2.1, w.2.2⟩
    · rintro (⟨rfl, rfl, rfl⟩ | w)
      · exact ⟨own, update_self .., fun d => let ⟨a, c⟩ := tidy.showed _ d; ((tidy.echo _).2 a).2 i c new⟩
      · exact ⟨w.1, (update_of_ne (ne w).2 ..).trans w.2.1, w.2.2⟩
  have coin (p) : (held s (i, r.cm) (v, y, x) p).coin = (s p).coin := by by_cases d : p = (i, r.cm) <;> simp [held, d]
  refine ⟨fun p => ?_, fun p w => ?_, fun sid p c w => ?_, fun p c' => ?_⟩
  · change _ = (held m.secrets _ _ p).key ∧ _ = (held m.secrets _ _ p).op.1 ∧ _ = (held m.secrets _ _ p).op.2.1
    by_cases d : p = (i, r.cm)
    · subst d; simpa [held] using (h.same _).1
    · simpa [held, update_of_ne d] using h.same p
  · rw [coin, update_of_ne (by simp)]; exact h.coin p w
  · obtain ⟨rfl, rfl, rfl⟩ | w := holds.1 w
    · rw [show (held s (i, r.cm) (v, y, x) (i, r.cm)).op = (v, y, x) by simp [held], (string_lens _).1, update_self]
      exact ⟨rfl, rfl, (h.rest _ (h.free e)).symm.trans e⟩
    · have := h.com sid p c w
      have ne' : Low.pub (R₀ := R₀) (.commit sid p.1 (s p).op) ≠ .pub (.commit (π := π) r.sid i (v, y, x)) := fun d => h.free e (.inr ⟨sid, p, c, w, d.symm⟩)
      rwa [show held s (i, r.cm) (v, y, x) p = s p from update_of_ne (ne w).1 .., show (setString (i, r.cm) ω x).2 p = ω.2 p from update_of_ne (ne w).1 .., update_of_ne ne']
  · rw [update_of_ne fun d => c' (.inr ⟨_, _, _, holds.2 (.inl ⟨rfl, rfl, rfl⟩), by rw [d, held, update_self]⟩)]
    refine h.rest p ?_
    rintro (⟨q, w, rfl⟩ | ⟨sid, q, c, w, rfl⟩)
    · exact c' (.inl ⟨q, w, rfl⟩)
    · exact c' (.inr ⟨sid, q, c, holds.2 (.inr w), by rw [held, update_of_ne (ne w).1]⟩)
theorem steps_commit (i rn r) : Steps (D := D) C test U n Qr z u X Q (.act i rn (.commit r)) := fun k ⟨m, ⟨b, T'⟩, o⟩ _ good al => by
  obtain ⟨⟨tidy, fine⟩, ex, -⟩ := id good
  obtain ⟨-, hi, ⟨own, -⟩, -, new⟩ := al
  let here := {p ∈ asks m T' | (p.1, p.2.1) = (r.sid, i)}
  refine ⟨0, Nat.zero_le _, here.encard * δ, le_trans (by gcongr; exact fun _ h => h.1) le_self_add, fun f A ahead => ?_⟩
  let next (w : Residue × Common.Vec 8 Fq) (com) := (lower m (held m.secrets (i, r.cm) (w.1, w.2, 0))).after C (.act i rn (.commit r)) com
  have gr (w com) {T T₁ T₁'} (lv : Level T T' T₁ T₁') : Grows C Q 0 (here.encard * δ) m T' (next w com) T₁' := by
    refine ⟨⟨fun y c => ?_, ex.2, fun sid p hp l cm h => ?_⟩, le_self_add, by simp [lv.coins], ?_⟩
    · have : y ≠ (i, r.cm) := fun d => c (d ▸ (owned tidy fine own).1)
      change (held m.secrets _ _ y).key = _ ∧ (held m.secrets _ _ y).op = _
      simpa [held, update_of_ne this] using ex.1 y c
    · have : (l, cm) ≠ (i, r.cm) := fun d => by
        cases d
        obtain rfl := (owned tidy fine own).2.2 _ h
        exact ((tidy.echo _).2 (mt (tidy.echo _).1.1 (by rw [show m.parts _ = _ from hp]; simp))).2 i hi new
      change _ = ((held m.secrets _ _ _).op.1, (held m.secrets _ _ _).op.2.1)
      simpa [held, update_of_ne this] using ex.3 sid p hp l cm h
    · have no {p} (h : p ∈ asks (next w com) T') : (p.1, p.2.1) ≠ (r.sid, i) := fun d => by
        have : update m.made (r.sid, i) (some com) (p.1, p.2.1) = none := h.2
        simp [d] at this
      rw [lv.asks, ← add_mul, ← ENat.toENNReal_add, ← Set.encard_union_eq (Set.disjoint_left.2 fun p h h' => no h h'.2)]
      refine le_trans ?_ le_self_add
      gcongr
      rintro p (h | h)
      exacts [⟨h.1, update_of_ne (no h) (some com) m.made ▸ h.2⟩, h.1]
  have still (d) : Only Still (opening (D := D) (R := R) C i r d) := (Only.sample _).bind fun _ => (Only.members fun l => .ite (.pure _) (still_fetch i r.cm (.mask r.salt {i, l}))).bind fun _ => .pure _
  simp only [run, go, answer, commit_one, commit_two, val_map, val_seq, val_sample]
  calc _ ≤ mean (Common.unif (Hid Γ)) fun ω => val (under test C n Qr 5 z u X) early₁ (opening C i r (m.secrets (i, r.cm)).key) (fun w =>
          mean (Common.unif B32) fun x => mean (Common.unif Dig) fun com => A (setString (i, r.cm) ω x) (com, next w.1 com, w.2)) ((b, T'), o) + here.encard * δ := by
        refine mean_mono _ fun ω _ => peak_le fun s T tie => le_trans ?_ (val_add ..)
        rw [show ((lower m s).secrets (i, r.cm)).key = _ from (tie.same _).1]
        refine tie.track (.same (still _)) ?_
        rintro w _ b T₁ T₁' o rfl lv
        have tie' := tie.keep (Stays.refl tie.same ex).toKeeps lv
        refine le_trans (mean_le_add_bad (B := fun x => T₁ (.pub (.commit r.sid i (w.1, w.2, x))) ≠ none) _ (fun _ => ?_) fun x _ e => ?_)
          (add_le_add_right ((hit_string {x | T₁ (.pub (.commit r.sid i (w.1, w.2, x))) ≠ none}).trans ?_) _)
        · exact val_le _ (fun _ => ind_le_one _) fun _ => ahead.1 _
        · refine (val_pub (.commit r.sid i (w.1, w.2, x)) _).trans_le ?_
          rw [ro_none _ (not_not.1 e), mean_map]
          exact mean_mono _ fun com _ => ahead.2 _ (com, _, _, o) _ (.inr ⟨_, rfl, rfl, rfl, tie_commit (run := rn) tie' tidy fine own new (not_not.1 e)⟩) (gr w com lv)
        · gcongr
          refine Function.Embedding.encard_le ⟨fun x => ⟨(r.sid, i, w.1, w.2, x.1), ⟨?_, new⟩, rfl⟩, fun x x' e => Subtype.ext (by simpa using e)⟩
          rw [← tie.rest, ← (lv.o ..).1]
          · exact x.2
          · rintro (⟨y, w, e⟩ | ⟨_, _, _, h, e⟩)
            · cases e
            · simp only [Low.pub.injEq, Ora₅.commit.injEq] at e
              exact clash new (by rw [e.1, e.2.1]; exact h.2.1)
    _ = _ := by
        rw [mean_add_const, ← val_mean]
        refine congrArg (· + _) (congrArg (val _ _ _ · _) (funext fun w => ?_))
        rw [mean_comm]
        simp only [mean_comm (Common.unif (Hid Γ)) (Common.unif Dig)]
        rw [mean_comm]
        exact congrArg _ (funext fun com => (redraw_string (i, r.cm) fun ω => A ω _).symm)

end Glaze.Game.Generated.Plants.Commit
