import Frm.AdPad
import Frm.AdPadLazy
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Classical Lean.Grind
open Frm.Ad.Sum (Par last U Safe Keeps Seen cars known off rest move)
set_option linter.unusedSectionVars false
variable {Pt L N X O H B A C α τ τ' : Type} [IntModule N] [IntModule X] [IntModule O]
variable (P : Par Pt L N X O) (fit : List Pt → Prop) (Z : Host Pt L X H B A C) (R : List L)

abbrev JS (Z : Host Pt L X H B A C) := List Pt × Z.σ
abbrev QQ (Pt L H A : Type) := (H ⊕ Pt) ⊕ ((EA Pt L ⊕ A) ⊕ Unit)
abbrev AA (Pt L X O B C : Type) := (B ⊕ Unit) ⊕ ((EC Pt L X O ⊕ C) ⊕ List Pt)
noncomputable def hz : Step (JS Z) (H ⊕ Pt) (B ⊕ Unit) := fun x q => match q with
  | .inl h => (Z.hon x.1 x.2 h).map fun r => (.inl r.1, (x.1, r.2))
  | .inr i => if fit (i :: x.1) then .pure (.inr (), (i :: x.1, x.2)) else .zero
theorem hz_supp {x q r} (h : (hz fit Z x q).Supp r) :
    (r.2.1 = x.1 ∨ fit r.2.1) ∧ x.1 ⊆ r.2.1 ∧ Z.val r.2.2 = Z.val x.2 ∧ Z.log x.2 ⊆ Z.log r.2.2 := by
  cases q with
  | inl q => obtain ⟨y, hy, rfl⟩ := supp_map h; exact ⟨.inl rfl, fun _ a => a, Z.keepH _ _ _ _ hy⟩
  | inr i =>
    simp only [hz] at h; split at h
    · next f => cases supp_pure h; exact ⟨.inr f, fun _ a => List.mem_cons_of_mem _ a, rfl, fun _ a => a⟩
    · obtain ⟨_, m, _⟩ := h; cases m
def In (o : Option L) : Prop := ∀ l, o = some l → l ∈ R
noncomputable def lab (x : JS Z) (e : EA Pt L) : Option L := label x.1 (Z.log x.2) e
noncomputable def side (ans : EA Pt L → EC Pt L X O) (x : JS Z) : (EA Pt L ⊕ A) ⊕ Unit → Dist (AA Pt L X O B C × JS Z)
  | .inl (.inl e) => if In R (lab Z x e) then .pure (.inr (.inl (.inl (ans e))), x) else .zero
  | .inl (.inr a) => (Z.adv x.1 x.2 a).map fun r => (.inr (.inl (.inr r.1)), (x.1, r.2))
  | .inr _ => .pure (.inr (.inr x.1), x)
theorem side_supp {ans : EA Pt L → EC Pt L X O} {x q r} (h : (side Z R ans x q).Supp r) :
    r.2.1 = x.1 ∧ Z.val r.2.2 = Z.val x.2 ∧ Z.log x.2 ⊆ Z.log r.2.2 := by
  rcases q with (e | a) | _
  · simp only [side] at h; split at h
    · cases supp_pure h; exact ⟨rfl, rfl, fun _ a => a⟩
    · obtain ⟨_, m, _⟩ := h; cases m
  · obtain ⟨y, hy, rfl⟩ := supp_map h; exact ⟨rfl, Z.keepA _ _ _ _ hy⟩
  · cases supp_pure h; exact ⟨rfl, rfl, fun _ a => a⟩
/-- The label of a call, if it has one. -/
noncomputable def labQ (x : JS Z) : (EA Pt L ⊕ A) ⊕ Unit → Option L | .inl (.inl e) => lab Z x e | _ => none
theorem side_congr {ans ans' : EA Pt L → EC Pt L X O} {x q} (h : ∀ e, lab Z x e = labQ Z x q → In R (lab Z x e) → ans e = ans' e) :
    side Z R ans x q = side Z R ans' x q := by
  rcases q with (e | a) | _ <;> simp only [side]
  split
  · next i => rw [h e rfl i]
  · rfl
noncomputable def eg (upd : τ → JS Z → Option L → τ) (ans : τ → JS Z → EA Pt L → EC Pt L X O) : Step (τ × JS Z) (QQ Pt L H A) (AA Pt L X O B C) :=
  fun s q => match q with
  | .inl h => (hz fit Z s.2 h).map fun r => (.inl r.1, (s.1, r.2))
  | .inr a => (side Z R (ans (upd s.1 s.2 (labQ Z s.2 a)) s.2) s.2 a).map fun r => (r.1, (upd s.1 s.2 (labQ Z s.2 a), r.2))
theorem eg_le {upd : τ → JS Z → Option L → τ} {ans} {upd' : τ' → JS Z → Option L → τ'}
    {ans' : τ' → JS Z → EA Pt L → EC Pt L X O} (Rel : τ → τ' → JS Z → Prop)
    (grow : ∀ t t' x y, Rel t t' x → (y.1 = x.1 ∨ fit y.1) → x.1 ⊆ y.1 → Z.val y.2 = Z.val x.2 → Z.log x.2 ⊆ Z.log y.2 → Rel t t' y)
    (up : ∀ t t' x o, Rel t t' x → Rel (upd t x o) (upd' t' x o) x ∧
      ∀ e, lab Z x e = o → In R (lab Z x e) → ans (upd t x o) x e = ans' (upd' t' x o) x e)
    (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) {t t' x} (h : Rel t t' x) :
    (T.run (eg fit Z R upd ans) (t, x)).E (fun r => g r.1) ≤ (T.run (eg fit Z R upd' ans') (t', x)).E fun r => g r.1 :=
  run_sim (fun s s' => s'.2 = s.2 ∧ Rel s.1 s'.1 s.2) (fun ⟨t, x⟩ ⟨t', x'⟩ q ⟨e, h⟩ f f' k _ => by
    cases e
    cases q with
    | inl q =>
      simp only [eg, E_map]
      exact E_mono_supp fun r hr => let ⟨a, b, c, d⟩ := hz_supp fit Z hr; k _ _ _ ⟨rfl, grow _ _ _ _ h a b c d⟩
    | inr q =>
      simp only [eg, E_map, side_congr Z R (up _ _ _ (labQ Z x q) h).2]
      exact E_mono_supp fun r hr => let ⟨a, c, d⟩ := side_supp Z R hr
        k _ _ _ ⟨rfl, grow _ _ _ _ (up _ _ _ _ h).1 (.inl a) (fun _ m => a ▸ m) c d⟩) T _ _ ⟨rfl, h⟩ _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _

noncomputable def cut (δ : U Pt L N O) : U Pt L N O := (δ.1, fun l => if l ∈ R then δ.2 l else fun _ _ => 0)
def padAt (f : L → Pads Pt O) (o : Option L) : Pads Pt O := (o.map f).getD fun _ _ => 0
noncomputable def kn (x : JS Z) : L → Option O := known P (Z.val x.2) x.1 (Z.log x.2)
noncomputable def carry (x : JS Z) (e : EA Pt L) (i : Pt) (l : L) : O :=
  if i = last P x.1 (Z.log x.2) l then ((lab Z x e).bind (kn P Z x)).getD 0 else 0
noncomputable def now (p : Seen Pt L) (x : JS Z) (o : Option L) : Seen Pt L := p.next x.1 (Z.log x.2) o
noncomputable def ansH (t : U Pt L N O × Seen Pt L) (x : JS Z) (e : EA Pt L) : EC Pt L X O :=
  answer P x.1 (Z.log x.2) (P.sh t.1.1) (padAt t.1.2 (lab Z x e)) (carry P Z x e) e
noncomputable def mv (p : Seen Pt L) (x : JS Z) (o : Option L) : U Pt L N O := cut R (move P (Z.val x.2) p x.1 (Z.log x.2) o)
noncomputable def rs (p : Seen Pt L) (x : JS Z) (o : Option L) : U Pt L N O := cut R (rest P (Z.val x.2) p x.1 (Z.log x.2) o)
noncomputable def upR (t : U Pt L N O × Seen Pt L) (x : JS Z) (o : Option L) : U Pt L N O × Seen Pt L :=
  ((t.1.add (rs P Z R t.2 x o)).add (mv P Z R t.2 x o), now Z t.2 x o)
noncomputable def upI (t : U Pt L N O × Seen Pt L) (x : JS Z) (o : Option L) : U Pt L N O × Seen Pt L :=
  (t.1.add (mv P Z R t.2 x o), now Z t.2 x o)
def Good (p : Seen Pt L) (x : JS Z) : Prop := Safe P x.1 ∧ p.Before x.1 (Z.log x.2)
variable {fit}
theorem Good.grow (hf : ∀ c, fit c → Safe P c) {p x y} (h : Good P Z p x) (a : y.1 = x.1 ∨ fit y.1) (b : x.1 ⊆ y.1)
    (d : Z.log x.2 ⊆ Z.log y.2) : Good P Z p y :=
  ⟨a.elim (fun e => e ▸ h.1) (hf _), fun _ m => b (h.2.1 m), fun l => ⟨(h.2.2 l).1, fun _ m => d ((h.2.2 l).2 m)⟩⟩
theorem now_at {p : Seen Pt L} {x : JS Z} {o l} (h : o = some l) : (now Z p x o).2 l = (x.1, Z.log x.2) := if_pos h
theorem ansH_keep {x : JS Z} {δ q} (e) (h : Keeps P (now Z q x (lab Z x e)) δ) (u : U Pt L N O) (p p') (i : In R (lab Z x e)) :
    ansH P Z (u.add (cut R δ), p) x e = ansH P Z (u, p') x e := by
  cases e with
  | log => rfl
  | share j =>
    simp only [ansH, answer, U.add, cut]; congr 1; split
    · next c => rw [P.shAdd, h.1 j c]; congr 1; grind
    · rfl
  | msg j l =>
    simp only [ansH, answer, lab, label]; congr 1; split
    · next c =>
      have m : l ∈ R := i l (if_pos c)
      have := (h.2 l).2 j (by rw [now_at Z (o := lab Z x (.msg j l)) (if_pos c)]; exact c)
      simp only [padAt, Option.map_some, Option.getD_some, U.add, cut, m, if_true]
      rw [P.shAdd, Sum.net_add, P.add]; congr 2; grind
    · rfl
  | pad j k l =>
    simp only [ansH, answer, lab, label]; congr 1; split
    · next c =>
      have m : l ∈ R := i l (if_pos c)
      have z := (h.2 l).1 j (by rw [now_at Z (o := lab Z x (.pad j k l)) (if_pos c)]; exact c) k
      simp only [padAt, Option.map_some, Option.getD_some, U.add, cut, m, if_true, z.1, z.2]
      congr 2 <;> grind
    · rfl

theorem hyb (hf : ∀ c, fit c → Safe P c) {D : Dist (U Pt L N O)} (hD : ∀ δ, Comp.Ad.Pres D (U.add · (cut R δ))) (g : α → Rat)
    (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) (p : Seen Pt L) (x : JS Z) (hp : Good P Z p x) :
    D.E (fun u => (T.run (eg fit Z R (upR P Z R) (ansH P Z)) ((u, p), x)).E fun r => g r.1) =
      D.E fun u => (T.run (eg fit Z R (upI P Z R) (ansH P Z)) ((u, p), x)).E fun r => g r.1 := by
  have := Comp.Ad.recouple' D (fun p : Seen Pt L × JS Z => Good P Z p.1 p.2) (fun p s => ∃ δ, s = (U.add · (cut R δ)) ∧ Keeps P p.1 δ)
    (fun u p => ((u, p.1), p.2)) (eg fit Z R (upR P Z R) (ansH P Z)) (eg fit Z R (upI P Z R) (ansH P Z)) (fun ⟨p, x⟩ q hp => ?_) g T (p, x)
    (fun _ => 1) hp fun _ _ _ => rfl
  · simpa only [Rat.one_mul] using this
  cases q with
  | inl h =>
    refine .inl ⟨fun _ => (hz fit Z x h).map fun r => (.inl r.1, (p, r.2)), fun u G => by simp only [eg, E_map],
      fun u G => by simp only [eg, E_map], fun _ _ _ => rfl, fun u r hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := supp_map hr
    obtain ⟨a, b, _, d⟩ := hz_supp fit Z hy
    exact ⟨hp.grow P Z hf a b d, fun _ h => h⟩
  | inr a =>
    refine .inr ⟨(U.add · (rs P Z R p x (labQ Z x a))), (U.add · (mv P Z R p x (labQ Z x a))), (U.sub · (mv P Z R p x (labQ Z x a))),
      fun u => (side Z R (ansH P Z (u, now Z p x (labQ Z x a)) x) x a).map fun r => (r.1, (now Z p x (labQ Z x a), r.2)),
      ⟨_, rfl, Sum.rest_keeps P _ hp.1 hp.2 _⟩, hD _, hD _, fun u => ?_, fun u G => by simp only [eg, E_map, upR],
      fun u G => by simp only [eg, E_map, upI], fun u r hr => ?_⟩
    · exact U.ext' (by simp only [U.add, U.sub]; grind) fun _ _ _ => by simp only [U.add, U.sub]; grind
    · obtain ⟨y, hy, rfl⟩ := supp_map hr
      obtain ⟨e, _, d⟩ := side_supp Z R hy
      refine ⟨Good.grow P Z hf (x := x) ⟨hp.1, hp.2.next _⟩ (.inl e) (fun _ m => e ▸ m) d, ?_⟩
      rintro s' ⟨δ, rfl, k⟩
      refine ⟨⟨δ, rfl, k.before P hp.2⟩, fun u' => ?_, fun u' => ?_⟩
      · dsimp only; rw [side_congr Z R fun e z i => ansH_keep P Z R e (z ▸ k) u' _ (now Z p x (labQ Z x a)) i]
      · exact U.ext' (by simp only [U.add, U.sub]; grind) fun _ _ _ => by simp only [U.add, U.sub]; grind

noncomputable def ansR (u : U Pt L N O) (x : JS Z) (e : EA Pt L) : EC Pt L X O :=
  answer P x.1 (Z.log x.2) (fun i => P.sh u.1 i + P.base i (Z.val x.2)) (padAt u.2 (lab Z x e)) (fun _ _ => 0) e
theorem ans_eq {x : JS Z} (h : Safe P x.1) (u : U Pt L N O) (p) {car : L → Pt} (e) (i : In R (lab Z x e))
    (hc : ∀ l, lab Z x e = some l → car l = last P x.1 (Z.log x.2) l) :
    ansR P Z (u.add (cut R (off P (Z.val x.2) x.1 car))) x e = ansH P Z (u, p) x e := by
  have sh := fun j => Sum.share_off P x.1 car u (Z.val x.2) j
  simp only [Sum.share] at sh
  cases e with
  | log => rfl
  | share j =>
    simp only [ansR, ansH, answer]; congr 1; split
    · next c => congr 1; refine (sh j).trans ?_; rw [show Sum.tt P x.1 (Z.val x.2) j = 0 from Sum.tt_zero P h _ c]; grind
    · rfl
  | msg j l =>
    simp only [ansR, ansH, answer, lab, label]; congr 1; split
    · next c =>
      have m : l ∈ R := i l (if_pos c)
      have lb : lab Z x (.msg j l) = some l := if_pos c
      have := Sum.msg_off P x.1 (car := car) u (Z.val x.2) j (l := l) (hc l lb ▸ (Sum.last_ok P h _ l).1)
      have k : carry P Z x (.msg j l) j l = if j = car l then P.φ l (Z.val x.2) else 0 := by
        rw [hc l lb]; unfold carry; split
        · next e => rw [lb, Option.bind_some, kn, known, if_pos ((Sum.last_ok P h _ l).2.2 (e ▸ c))]; rfl
        · rfl
      simp only [Sum.msg, Sum.share, U.add] at this
      simp only [padAt, Option.map_some, Option.getD_some, U.add, cut, m, if_true, k]
      rw [← this]; congr 1; grind
    · rfl
  | pad j k l =>
    simp only [ansR, ansH, answer, lab, label]; congr 1; split
    · next c =>
      have m : l ∈ R := i l (if_pos c)
      have a := Sum.off_out P h (Z.val x.2) (car := car) (l := l) c (fun e => (Sum.last_ok P h (Z.log x.2) l).2.1 (hc l (if_pos c) ▸ e ▸ c)) k
      simp only [padAt, Option.map_some, Option.getD_some, U.add, cut, m, if_true, a.1, a.2]
      congr 2 <;> grind
    · rfl
theorem real_le (hf : ∀ c, fit c → Safe P c) (T : Prog (QQ Pt L H A) (AA Pt L X O B C) α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x)
    (u : U Pt L N O) (p x) (hp : Good P Z p x) :
    (T.run (eg fit Z R (fun t _ _ => t) (ansR P Z)) (u.add (cut R (off P (Z.val x.2) p.1 (cars P p))), x)).E (fun r => g r.1) ≤
      (T.run (eg fit Z R (upR P Z R) (ansH P Z)) ((u, p), x)).E fun r => g r.1 :=
  eg_le fit Z R (fun t t' x => Good P Z t'.2 x ∧ t = t'.1.add (cut R (off P (Z.val x.2) t'.2.1 (cars P t'.2))))
    (fun _ t' x y h a b c d => ⟨Good.grow P Z hf (p := t'.2) (x := x) (y := y) h.1 a b d, by rw [c]; exact h.2⟩) (fun t t' x o h => by
      have e : t = (upR P Z R t' x o).1.add (cut R (off P (Z.val x.2) x.1 (cars P (now Z t'.2 x o)))) := h.2.trans
        (U.ext' (by simp only [upR, rs, mv, kn, now, cut, rest, U.add, U.sub]; grind) fun l _ _ => by
          simp only [upR, rs, mv, kn, now, cut, rest, U.add, U.sub]; split <;> grind)
      exact ⟨⟨⟨h.1.1, h.1.2.next o⟩, e⟩, fun q z i => by
        rw [e]; exact ans_eq P Z R h.1.1 _ _ q i fun l w => by rw [cars, now_at Z (z ▸ w)]⟩) T hg ⟨hp, rfl⟩

end Frm.Ad.Pad
