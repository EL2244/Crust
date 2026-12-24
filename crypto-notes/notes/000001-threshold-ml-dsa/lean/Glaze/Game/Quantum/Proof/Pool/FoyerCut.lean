import Glaze.Game.Quantum.Proof.Pool.Foyer
import Glaze.Game.Proof.Sessions.Runs
/-! # Up to level 2 a world is the caller over the desk -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open Sess (update_on update_off)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}
variable {K : Keys Γ} {f : Hid C → B32} {level Qa Qs Qr : ℕ} {b : Bureau Γ} {t : Shelf C}

/-- The keys of honest pairs from f, and the others from K. -/
def mix (K : Keys Γ) (f : Hid C → B32) : Keys Γ := fun a b => if h : a < b ∧ a ∉ C ∧ b ∉ C then f ⟨(a, b), h⟩ else K a b
theorem mix_hid {i l : Party Γ.ρ} (h : i ∉ C ∧ l ∉ C ∧ i ≠ l) : mix K f (min i l) (max i l) = f (hid h) := dif_pos (hid h).2
theorem mix_open {i l : Party Γ.ρ} (h : ¬ (i ∉ C ∧ l ∉ C ∧ i ≠ l)) : mix K f (min i l) (max i l) = K (min i l) (max i l) := dif_neg fun c => h <| by
  rcases le_total i l with e | e
  · rw [min_eq_left e, max_eq_right e] at c; exact ⟨c.2.1, c.2.2, c.1.ne⟩
  · rw [min_eq_right e, max_eq_left e] at c; exact ⟨c.2.2, c.2.1, c.1.ne'⟩
theorem mean_mix (φ : Keys Γ → ℝ≥0∞) :
    mean (Common.unif (Keys Γ)) φ = mean (Common.unif (Keys Γ)) fun K => mean (Common.unif (Hid C → B32)) fun f => φ (mix K f) := by
  let e : Keys Γ × (Hid C → B32) ≃ Keys Γ × (Hid C → B32) := Involutive.toPerm (fun x => (mix x.1 x.2, fun h => x.1 h.1.1 h.1.2)) fun x => by
    refine Prod.ext (funext₂ fun a b => ?_) (funext fun h => dif_pos h.2)
    simp only [mix]; split_ifs <;> rfl
  have := mean_unif_equiv e fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
variable (K f) in
structure Fits (b : Bureau Γ) (t : Shelf C) : Prop where
  (key : b.K = mix K f) (written : b.written = fun _ => none) (seeds : b.seeds = ∅) (good : ¬ b.bad)
  (salts : b.salts = t.salts) (made : b.made = t.made) (value : b.value = t.value) (opened : b.opened = t.opened)
  pads : ∀ (h : Hid C) id n, b.pairs (.pads 0 id h.1.1 h.1.2 n) = t.veiled (h, .pads id n)
  check : ∀ (h : Hid C) id v, b.pairs (.checkPad 0 id v h.1.1 h.1.2) = t.veiled (h, .check id v)
  masks : ∀ (h : Hid C) ct n, b.masks (h.1.1, h.1.2, ct, n) = t.veiled (h, .mask ct n)
abbrev Step (K : Keys Γ) (f : Hid C → B32) (r : α × Bureau Γ) (r' : α × Shelf C) : Prop := r.1 = r'.1 ∧ Fits K f r.2 r'.2
theorem via_commit (e : b.opened = t.opened) (h x salt) : (lifted (V := V) (b.commitment h x salt)).via truth = t.commit h x salt := by
  unfold Lists.commitment Shelf.commit
  rw [← e]; dsimp only
  cases (b.opened h).filter (·.1 = salt) with
  | none => rfl
  | some y => simp only [Option.elim_some]; split_ifs <;> rfl
/-- A public point of the pool. -/
def Shelf.read (t : Shelf C) : (z : Ora₂ Γ) → On V Γ z.Ans
  | .tossCommit id i x => t.commit (0, id, i) 0 x
  | .checkCommit id i x => t.commit (1, id, i) 0 x
  | .shareCommit id i x salt => t.commit (2, id, i) x salt
  | z => spot (.inl (.inr (.inr (.inl (.inr z)))))
theorem via_read (r : Fits K f b t) (z) : (lifted (V := V) (b.read z)).via truth = t.read z := by
  cases z <;> first | exact via_commit r.opened .. | (simp only [Lists.read, r.written, r.seeds, Set.mem_empty_iff_false, and_false, exists_false, if_false]; rfl)
theorem serve_pub (z) : (pub (V := V) z).serve (desk level f) t = (·, t) <$> t.read z := by cases z <;> exact serve_call ..
theorem twin_read (r : Fits K f b t) (z) : Abreast (Step K f) (((·, b) <$> lifted (V := V) (b.read z)).via truth) ((pub z).serve (desk level f) t) := by
  rw [via_map, via_read r, serve_pub]; exact .maps _ fun _ => ⟨rfl, r⟩
variable (V C level b) in
/-- How the bureau reads under the key of a pair. -/
def paired (i l : Party Γ.ρ) : (y : Bare) → Work V Γ (y.Ans × Bureau Γ)
  | .pads id n => b.pad C level i l (.pads · id (min i l) (max i l) n) fun _ => rfl
  | .check id v => b.pad C level i l (.checkPad · id v (min i l) (max i l)) fun _ => rfl
  | .mask ct n => if 1 ≤ level ∧ i ∉ C ∧ l ∉ C then
      (fun r => (r.1, { b with masks := r.2 })) <$> cell b.masks (min i l, max i l, ct, n) (sample (Common.unif Response))
    else (·, b) <$> Bureau.session (.mask (b.key i l) ct n)
theorem paired_open (r : Fits K f b t) {i l} (c : ¬ (1 ≤ level ∧ i ∉ C ∧ l ∉ C)) (y) : (paired V C level b i l y).via truth =
    (fun v => (y.value v, b)) <$> spot (.inl (y.point (mix K f (min i l) (max i l)) (min i l) (max i l))) := by
  rw [← r.key]
  cases y <;> simp only [paired, Bureau.pad, if_neg c, via_map, via_read r] <;> rfl
theorem hid_ext {h h' : Hid C} (a : h.1.1 = h'.1.1) (c : h.1.2 = h'.1.2) : h = h' := Subtype.ext (Prod.ext a c)
theorem paired_hidden (r : Fits K f b t) {i l} (c : 1 ≤ level) (h : i ∉ C ∧ l ∉ C ∧ i ≠ l) (y) :
    Abreast (Step K f) ((paired V C level b i l y).via truth) (t.hidden (hid h) y) := by
  have c' : 1 ≤ level ∧ i ∉ C ∧ l ∉ C := ⟨c, h.1, h.2.1⟩
  cases y with
  | pads id n =>
    simp only [paired, Bureau.pad, if_pos c', Shelf.hidden, ← r.pads (hid h)]
    show Abreast _ (Prog.via _ (Option.elim (b.pairs (.pads 0 id (hid h).1.1 (hid h).1.2 n)) _ _)) _
    cases b.pairs (.pads 0 id (hid h).1.1 (hid h).1.2 n) with
    | some v => exact .pure ⟨rfl, r⟩
    | none =>
      refine .draw _ fun v _ => .ret ⟨rfl, { r with pads := fun h' id' n' => ?_, check := fun h' id' n' => ?_, masks := fun h' id' n' => ?_ }⟩
      · by_cases e : (h', Bare.pads id' n') = (hid h, .pads id n)
        · cases e; exact Eq.trans (b := some v) (update_on (t := b.pairs)) (Eq.symm (update_on (t := t.veiled)))
        · refine Eq.trans (update_off (t := b.pairs) fun q => e ?_) (Eq.trans (r.pads ..) (Eq.symm (update_off (t := t.veiled) e)))
          injection q with _ q1 q2 q3 q4; rw [q1, q4, hid_ext (h' := hid h) q2 q3]
      · exact Eq.trans (update_off (t := b.pairs) (by simp)) (Eq.trans (r.check ..) (Eq.symm (update_off (t := t.veiled) (by simp))))
      · exact Eq.trans (r.masks ..) (Eq.symm (update_off (t := t.veiled) (by simp)))
  | check id n =>
    simp only [paired, Bureau.pad, if_pos c', Shelf.hidden, ← r.check (hid h)]
    show Abreast _ (Prog.via _ (Option.elim (b.pairs (.checkPad 0 id n (hid h).1.1 (hid h).1.2)) _ _)) _
    cases b.pairs (.checkPad 0 id n (hid h).1.1 (hid h).1.2) with
    | some v => exact .pure ⟨rfl, r⟩
    | none =>
      refine .draw _ fun v _ => .ret ⟨rfl, { r with pads := fun h' id' n' => ?_, check := fun h' id' n' => ?_, masks := fun h' id' n' => ?_ }⟩
      · exact Eq.trans (update_off (t := b.pairs) (by simp)) (Eq.trans (r.pads ..) (Eq.symm (update_off (t := t.veiled) (by simp))))
      · by_cases e : (h', Bare.check id' n') = (hid h, .check id n)
        · cases e; exact Eq.trans (b := some v) (update_on (t := b.pairs)) (Eq.symm (update_on (t := t.veiled)))
        · refine Eq.trans (update_off (t := b.pairs) fun q => e ?_) (Eq.trans (r.check ..) (Eq.symm (update_off (t := t.veiled) e)))
          injection q with _ q1 q4 q2 q3; rw [q1, q4, hid_ext (h' := hid h) q2 q3]
      · exact Eq.trans (r.masks ..) (Eq.symm (update_off (t := t.veiled) (by simp)))
  | mask id n =>
    simp only [paired, if_pos c', Shelf.hidden, ← r.masks (hid h), cell]
    show Abreast _ (Prog.via _ (_ <$> Option.elim (b.masks ((hid h).1.1, (hid h).1.2, id, n)) _ _)) _
    cases b.masks ((hid h).1.1, (hid h).1.2, id, n) with
    | some v => exact .pure ⟨rfl, r⟩
    | none =>
      refine .draw _ fun v _ => .ret ⟨rfl, { r with pads := fun h' id' n' => ?_, check := fun h' id' n' => ?_, masks := fun h' id' n' => ?_ }⟩
      · exact Eq.trans (r.pads ..) (Eq.symm (update_off (t := t.veiled) (by simp)))
      · exact Eq.trans (r.check ..) (Eq.symm (update_off (t := t.veiled) (by simp)))
      · dsimp only
        by_cases e : (h', Bare.mask id' n') = (hid h, .mask id n)
        · cases e; exact Eq.trans (b := some v) (update_on (β := fun _ => Option Response) (t := b.masks)) (Eq.symm (update_on (t := t.veiled)))
        · refine Eq.trans (update_off (β := fun _ => Option Response) (t := b.masks) fun q => e ?_) (Eq.trans (r.masks ..) (Eq.symm (update_off (t := t.veiled) e)))
          simp only [Prod.mk.injEq] at q; rw [q.2.2.1, q.2.2.2, hid_ext (h' := hid h) q.1 q.2.1]
theorem twin_pair (r : Fits K f b t) (i l y zero) : Abreast (Step K f) ((if i = l then pure (zero, b) else paired V C level b i l y).via truth)
    ((pair K i l y zero).serve (desk level f) t) := by
  unfold pair
  split_ifs with e h
  · exact .pure ⟨rfl, r⟩
  · rw [tell, serve_call, desk]
    split_ifs with c
    · exact paired_hidden r c h y
    · rw [paired_open r (fun u => c u.1), mix_hid h]; exact .maps _ fun _ => ⟨rfl, r⟩
  · rw [paired_open r (fun u => h ⟨u.2.1, u.2.2, e⟩), mix_open h, Common.serve_map, tell, serve_call, desk, Functor.map_map]
    exact .maps _ fun _ => ⟨rfl, r⟩
theorem via_cell {ι β : Type} (T : ι → Option β) (i : ι) (l : PMF β) : (cell T i (sample l : Work V Γ β)).via truth = cell T i (sample l) := by
  unfold cell; cases T i <;> rfl
theorem twin_base (low : level ≤ 2) (x b t) (r : Fits K f b t) :
    Abreast (Step K f) ((Bureau.serve (V := V) C level x b).via truth) ((route K x).serve (desk level f) t) := by
  have n4 : ¬ 4 ≤ level := by omega
  have n6 : ¬ 6 ≤ level := by omega
  rcases x with ⟨id, i, l, n⟩ | x | x | x
  · exact twin_pair r i l (.pads id n) 0
  · cases x with
    | ora z => cases z <;> exact .ask _ fun _ => .ret ⟨rfl, r⟩
    | pub z => exact twin_read r z
    | key i l =>
      refine .pure ⟨?_, r⟩
      dsimp only; split_ifs with c
      · rw [Bureau.key, r.key, mix_open (by tauto)]
      · rfl
    | mask i l ct n => exact twin_pair r i l (.mask ct n) 0
    | check id v i l => exact twin_pair r i l (.check id v) 0
    | known id i l n => exact twin_pair r i l (.pads id n) 0
  · cases x with
    | ask z =>
      simp only [Bureau.serve, Bureau.look, via_map, via_commit r.opened, route, tell, serve_call, desk]
      exact .maps _ fun _ => ⟨rfl, { r with good := fun u => u.elim r.good fun u => n4 u.1 }⟩
    | make h x =>
      simp only [Bureau.serve, Bureau.make, route, tell, serve_call, desk]
      split_ifs
      · exact .draw _ fun v _ => .ret ⟨rfl, { r with
          made := by rw [← r.made], value := by rw [← r.value], good := fun u => u.elim r.good fun u => n6 u.1 }⟩
      · simp only [via_bind, via_cell, via_map, via_commit r.opened, r.salts]
        exact (Abreast.same _ fun _ => rfl).bind fun _ _ e => e ▸ .maps _ fun _ => ⟨rfl, { r with salts := rfl }⟩
    | «show» h =>
      simp only [Bureau.serve, Bureau.show, route, tell, serve_call, desk, via_map, via_cell, r.salts]
      exact .maps _ fun _ => ⟨rfl, { r with
        salts := rfl, opened := by rw [← r.made, ← r.value, ← r.opened], good := fun u => u.elim r.good fun u => n6 u.1 }⟩
    | seen => exact .pure ⟨rfl, r⟩
  · cases x with
    | ask z => exact twin_read r z
    | _ => exact .pure ⟨rfl, r⟩

/-! ## The layers above -/
theorem folds_pure {Q β γ : Type} {R : Q → Type} {g : β → γ → Prog Q R β} (e : ∀ s x, g s x = pure s) (l : List γ) (s : β) : l.foldlM g s = pure s := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldlM_cons, e, pure_bind, ih]
theorem hold_low (low : level ≤ 2) (kind id S cms) : b.hold (V := V) level kind id S cms = pure b := if_neg (by omega)
theorem draw_low (low : level ≤ 2) (b : Bureau Γ) (z u) : b.draw (V := V) level z u = pure b := if_neg fun c => by omega
theorem fill_low (low : level ≤ 2) (b : Bureau Γ) (zs) : b.fill (V := V) level zs = pure b := if_neg (by omega)
theorem elim_pure {Q β γ : Type} {R : Q → Type} {o : Option γ} {g : γ → Prog Q R β} {s : β} (e : ∀ x, g x = pure s) : o.elim (pure s) g = pure s := by
  cases o; exacts [rfl, e _]
theorem tosses_low (low : level ≤ 2) (u tr id) : b.tosses (V := V) level u tr id = pure b :=
  folds_pure (fun _ _ => elim_pure fun _ => draw_low low ..) ..
theorem checks_low (low : level ≤ 2) (u id) : b.checks (V := V) level u id = pure b :=
  folds_pure (fun _ _ => elim_pure fun _ => by simp only [draw_low low, fill_low low, pure_bind]) ..
variable (K f) in
def Stands (s : Under Γ) (u : Up Γ × CoinSt Γ) (t : Shelf C) : Prop := s.1 = u.1 ∧ s.2.1 = u.2 ∧ Fits K f s.2.2 t
theorem twin_through (low : level ≤ 2) (x s u t) (r : Stands K f s u t) : Abreast (fun r r' => r.1 = r'.1.1 ∧ Stands K f r.2 r'.1.2 r'.2)
    ((through (V := V) C Qa Qr level x s).via truth) ((passed K Qa Qr x u).serve (desk level f) t) := by
  obtain ⟨s₁, s₂, b⟩ := s; obtain ⟨u₁, u₂⟩ := u; obtain ⟨rfl, rfl, r⟩ : s₁ = u₁ ∧ s₂ = u₂ ∧ Fits K f b t := r
  rw [through, passed, via_map, Common.serve_map, via_serve, serve_via]
  exact .map ((Abreast.serve (twin_base low) _ r).mono fun _ _ e => ⟨by rw [e.1], by rw [e.1], by rw [e.1], e.2⟩)
theorem twin_middle (low : level ≤ 2) (x s u t) (r : Stands K f s u t) : Abreast (fun r r' => r.1 = r'.1.1 ∧ Stands K f r.2 r'.1.2 r'.2)
    ((middle (V := V) C Qa Qr level x s).via truth) ((lobby K Qa Qr x u).serve (desk level f) t) := by
  rcases x with x | y
  swap
  · exact .ask _ fun _ => .ret ⟨rfl, r⟩
  have thru := twin_through (V := V) (Qa := Qa) (Qr := Qr) low x s u t r
  cases x with
  | ora₂ z =>
    simp only [middle, lobby, via_map, Common.serve_map, via_read r.2.2, serve_pub, Functor.map_map]
    exact .maps _ fun _ => ⟨rfl, r⟩
  | pool i tr id x =>
    rw [middle, lobby, ← r.1]
    rcases s.1.seats i id with _ | p
    · exact .pure ⟨rfl, r⟩
    simp only [Option.elim_some]
    by_cases c : Due C i p x
    · rw [if_pos c]
      cases x <;> simp only [Due] at c <;>
        simp only [if_pos c, hold_low low, tosses_low low, checks_low low, pure_bind, map_pure, Prod.mk.eta, bind_pure] <;>
        exact thru
    · rw [if_neg c]
      cases x <;> simp only [Due] at c <;> try simp only [if_neg c]
      all_goals exact .pure ⟨rfl, r⟩
  | _ => exact thru
theorem handed_mix (a d) : handed C (a, d, mix K f) = handed C (a, d, K) := by
  refine congrArg (Prod.mk _) (funext fun i => ?_)
  split_ifs with c
  · exact congrArg (fun g => some ((_, _, ({ key := _, pair := g } : Vault Γ)), _)) (funext fun l => mix_open fun h => h.1 c)
  · rfl
theorem twin_run (low : level ≤ 2) (a d) (p) : Abreast (fun x y => x ↔ y = true) (((world (V := V) C Qa Qs Qr level (a, d, mix K f)).run p).via truth)
    (Hop.Moment.rest (desk level f) (fun _ => True) (p.serve (above V C Qa Qs Qr).host ((a, d, K), opening C (a, d, K)) >>=
      fun r => (above V C Qa Qs Qr).last r.1 r.2) {}) := by
  let J (s : (world (V := V) C Qa Qs Qr level (a, d, mix K f)).σ) (u : (above V C Qa Qs Qr).σ) (t : Shelf C) : Prop :=
    u.1 = (a, d, K) ∧ s.1 = u.2.1 ∧ Stands K f s.2 u.2.2 t
  simp only [_root_.Quantum.Extract.Front.run, Hop.Moment.rest, via_bind, via_serve, serve_seq]
  rw [LawfulMonad.bind_assoc]
  refine Abreast.bind (Abreast.nest (Rel := J) (fun x s u t r => ?_) p ⟨rfl, ?_, rfl, rfl, ?_⟩) fun r r' e => ?_
  · obtain ⟨u, w, z⟩ := u; obtain ⟨s, y⟩ := s; obtain ⟨rfl, rfl, r⟩ : u = _ ∧ s = w ∧ _ := r
    rcases x with x | x
    · simp only [world, above, hosting, via_map, Common.serve_map, via_serve, Functor.map_map]
      exact .map ((Abreast.nest (twin_middle low) _ r).mono fun _ _ e => ⟨by rw [e.1], rfl, by rw [e.1], e.2⟩)
    · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl, r⟩
  · simp only [world, opening, handed_mix]
  · exact ⟨rfl, rfl, rfl, fun c => by have := c.1; omega, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨g, s, y⟩ := r; obtain ⟨⟨_, u, w, z⟩, t⟩ := r'; obtain ⟨rfl, rfl, rfl, r⟩ : g = _ ∧ u = _ ∧ s = w ∧ _ := e
    simp only [world, above, ending, via_map, Common.serve_map, via_serve, bind_pure_comp, Functor.map_map]
    exact .map ((Abreast.nest (twin_middle low) _ r).mono fun _ _ e => by simp [e.1, show ¬ y.2.2.bad from r.2.2.good])
/-- Up to level 2 the chance in a world is the chance at its desk. -/
theorem truly_eq (low : level ≤ 2) (ν : (z : Z) → PMF (V z)) (𝒜 : Quantal (scheme₂ Γ) V) :
    truly C Qa Qs Qr level ν 𝒜 = (deskly C level ν ((above V C Qa Qs Qr).run 𝒜.shadow ())).toReal := by
  rw [truly, Env.Pr, Env.law_random, ← mean_ind_true]
  refine congrArg ENNReal.toReal ?_
  have e (f : Hid C → B32) : won (Spot.law ν) (desk level f) (fun _ => True) ((above V C Qa Qs Qr).run 𝒜.shadow ()) {} =
      mean (setup Γ) fun u => mean (lazy (Spot.law ν) (Hop.Moment.rest (desk level f) (fun _ => True) ((𝒜.shadow (handed C u)).serve (above V C Qa Qs Qr).host
        (u, opening C u) >>= fun r => (above V C Qa Qs Qr).last r.1 r.2) {}) fun _ => none) fun y => ind (y = true) := by
    rw [won, ← mean_ind_eq]; exact mean_bind ..
  refine (mean_bind ..).trans ?_
  simp only [deskly, e, lazy_aside, setup, bind, pure, mean_bind, mean_pure]
  refine Eq.trans (congrArg _ (funext fun a => Eq.trans (congrArg _ (funext fun d => ?_)) (mean_comm ..))) (mean_comm ..)
  refine (mean_mix (C := C) _).trans (Eq.trans (congrArg _ (funext fun K => congrArg _ (funext fun f => ?_))) (mean_comm ..))
  refine (congrArg (mean · _) (lazy_aside ..)).trans ?_
  rw [handed_mix]
  exact (twin_run low a d _).lazy ..

end Glaze.Game.Quantum.Pool.Foyer
