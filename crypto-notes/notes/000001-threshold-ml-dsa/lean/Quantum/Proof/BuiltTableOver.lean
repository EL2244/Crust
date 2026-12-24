import Quantum.Proof.BuiltTable
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Two general steps that change a reduction's own oracles

Built.over serves all code of a reduction by one more host, and Built.drawn turns a family of reductions on drawn tables into
one reduction that reads the tables as oracles. Quantum.Proof.BuiltTableTop has the cases that the claims use. -/
noncomputable section
namespace Quantum
open Classical Common Function
variable {I Q A B G G' α β τ Γ : Type} {C : Type*} {R : Q → Type} {RA : A → Type} {RB : B → Type} {RG : G → Type}
  {RG' : G' → Type}

/-- A host with no more marked calls than the call that it answers keeps each count. -/
theorem spends_over {m : A → Bool} {m' : B → Bool} {tr : (c : A) → τ → Prog B RB (RA c × τ)}
    (htr : ∀ c u, Law.Calls m' (tr c u) (m c).toNat) {p : Prog A RA α} {n n' : ℕ} {P : α → ℕ → Prop} {u : τ}
    (h : Law.Spends m p n P) (l : n ≤ n') : Law.Spends m' (p.serve tr u) n' fun r j => ∃ i ≤ j, P r.1 i := by
  induction p generalizing n n' u with
  | ret a => exact ⟨n, l, h⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (htr x u) (h.1.trans l) fun r j hj => ih r.1 (h.2 r.1) (by omega))
theorem spends_thru {m : A → Bool} {m' : B → Bool} {tr : (c : A) → Prog B RB (RA c)}
    (htr : ∀ c, Law.Calls m' (tr c) (m c).toNat) {p : Prog A RA α} {n n' : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends m p n P) (l : n ≤ n') : Law.Spends m' (thru tr p) n' fun a j => ∃ i ≤ j, P a i := by
  rw [← thru_eq]
  exact Law.spends_map.2 (spends_over (fun c _ => Law.calls_map.2 (htr c)) h l)
theorem plain_thru {m : A → Bool} {m' : B → Bool} {tr : (c : A) → Prog B RB (RA c)} (htr : ∀ c, m c → Law.Plain m' (tr c) 1)
    {p : Prog A RA α} {k : ℕ} (h : Law.Plain m p k) : Law.Plain m' (thru tr p) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x f ih => exact ((htr x h.1).bind fun r => ih r (h.2.2 r)).mono (by have := h.2.1; omega)

variable {K : Keeps R RG} {K' : Keeps R RG'} {o : Q → Bool} {a : G → Bool} {a' : G' → Bool}
/-- The reduction's code, served by the host tr from the state u. -/
def Wrap.over (w : Wrap K I α β) (K' : Keeps R RG') (d : K.T → K'.T)
    (tr : (c : G ⊕ K.Z) → τ → Prog (G' ⊕ K'.Z) (Two RG' K'.V) (Two RG K.V c × τ)) (u : τ) : Wrap K' I α β where
  σ := w.σ × τ
  first := (fun r => (r.1.1, r.1.2, r.2)) <$> w.first.serve tr u
  host := Law.nest w.host tr
  last y s := Prod.fst <$> (w.last y s.1).serve tr s.2
  data s := d (w.data s.1)
theorem Wrap.over_run (w : Wrap K I α β) (d : K.T → K'.T) (tr) (u : τ) (p : I → Prog Q R α) :
    (w.over K' d tr u).run p = aside K'.ν (Prod.fst <$>
      (w.first >>= fun y => (p y.1).serve w.host y.2 >>= fun r => w.last r.1 r.2).serve tr u) := by
  simp only [Wrap.run, Wrap.over, bind, Law.serve_bind, Law.map_eq, Law.bind_assoc, Prog.bind, Law.serve_serve]
theorem Wrap.over_own {w : Wrap K I α β} {d : K.T → K'.T} {tr} {m m'} (htr : ∀ c u, Law.Calls m' (tr c u) (m c).toNat)
    (hd : ∀ t, K.fits t → K'.fits (d t)) (u₀ : τ) {p : Prog Q R α} {s u n n'} (h : w.Own o m p s n) (l : n ≤ n') :
    (w.over K' d tr u₀).Own o m' p (s, u) n' := by
  induction p generalizing s u n n' with
  | ret y => exact ⟨hd _ h.1, Law.calls_map.2 (Law.calls_iff.2 ((spends_over htr (Law.calls_iff.1 h.2) l).imp fun _ _ _ => trivial))⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    by_cases hx : o x
    · have h := (if_pos hx).mp h; exact (if_pos hx).mpr ⟨hd _ h.1, fun r => ih r (h.2 r) l⟩
    · exact (if_neg hx).mpr
        (Law.spends_map.2 ((spends_over htr ((if_neg hx).mp h) l).imp fun r j ⟨i, hi, hr⟩ => ih _ hr hi))
/-- One more host under all code of the reduction. It answers the routine of K by the routine of K' and keeps its state
there, and it makes no more marked calls than the call that it answers. -/
theorem Built.over {k k' n : ℕ} {P : C → Prop} {view : C → I → Prog Q R α} {F : C → Prog G RG β} {F' : C → Prog G' RG' β}
    (b : Built K o a k n P view F) (d : K.T → K'.T)
    (tr : (c : G ⊕ K.Z) → τ → Prog (G' ⊕ K'.Z) (Two RG' K'.V) (Two RG K.V c × τ)) (u₀ : τ)
    (hd : ∀ t, K.fits t → K'.fits (d t))
    (hans : ∀ t x, o x → Law.Plain (Sum.elim a fun _ => true) (K.ans t x) k →
      (∀ u, (K.ans t x).serve tr u = (·, u) <$> K'.ans (d t) x) ∧ Law.Plain (Sum.elim a' fun _ => true) (K'.ans (d t) x) k')
    (htr : ∀ c u, Law.Calls (Sum.elim a' fun _ => true) (tr c u) (Sum.elim a (fun _ => true) c).toNat)
    (hF : ∀ c p, Same (F c) (aside K.ν p) → Same (F' c) (aside K'.ν (Prod.fst <$> p.serve tr u₀))) :
    Built K' o a' k' n P view F' := by
  obtain ⟨w, ok, h⟩ := b
  refine ⟨w.over K' d tr u₀, fun s x hx => ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · obtain ⟨e, pl⟩ := ok s.1 x hx
    obtain ⟨e', pl'⟩ := hans _ x hx pl
    refine ⟨?_, pl'⟩
    simp only [Wrap.over, Law.nest, e, Law.map_eq, Law.serve_bind, e', Law.bind_assoc]; rfl
  · rw [Wrap.over_run]; exact hF c _ (h c).1
  · exact Law.spends_map.2 ((spends_over htr ((h c).2 hc) le_rfl).imp fun r j ⟨i, hi, hr⟩ => Wrap.over_own htr hd u₀ hr hi)
/-- The case of a host with no state. -/
theorem Built.through {k n : ℕ} {P : C → Prop} {view : C → I → Prog Q R α} {F : C → Prog G RG β} {F' : C → Prog G' RG' β}
    (b : Built K o a k n P view F) (d : K.T → K'.T)
    (tr : (c : G ⊕ K.Z) → Prog (G' ⊕ K'.Z) (Two RG' K'.V) (Two RG K.V c)) (hd : ∀ t, K.fits t → K'.fits (d t))
    (hans : ∀ t x, o x → K'.ans (d t) x = thru tr (K.ans t x))
    (hpl : ∀ c, Sum.elim a (fun _ => true) c = true → Law.Plain (Sum.elim a' fun _ => true) (tr c) 1)
    (htr : ∀ c, Law.Calls (Sum.elim a' fun _ => true) (tr c) (Sum.elim a (fun _ => true) c).toNat)
    (hF : ∀ c p, Same (F c) (aside K.ν p) → Same (F' c) (aside K'.ν (thru tr p))) : Built K' o a' k n P view F' := by
  refine b.over d (fun c (_ : Unit) => (·, ()) <$> tr c) () hd (fun t x hx pl => ⟨fun u => ?_, ?_⟩)
    (fun c _ => Law.calls_map.2 (htr c)) fun c p h => by rw [thru_eq]; exact hF c p h
  · rw [hans t x hx, ← thru_eq, Functor.map_map]; exact (id_map _).symm
  · rw [hans t x hx]; exact plain_thru hpl pl

/-! ## A family of reductions on drawn tables -/
section
variable {K' : Keeps R RG} {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
  (fix : Γ → (c : G ⊕ K'.Z) → Prog (G ⊕ Z) (Two RG V) (Two RG K'.V c))
  (lift : (c : G ⊕ Z) → Prog (G ⊕ K'.Z) (Two RG K'.V) (Two RG V c)) (read : Prog (G ⊕ K'.Z) (Two RG K'.V) Γ)
/-- K' with the tables fixed at g. -/
abbrev Keeps.at (ν : (z : Z) → PMF (V z)) (g : Γ) : Keeps R RG := ⟨Z, V, ν, K'.T, K'.fits, fun t x => thru (fix g) (K'.ans t x)⟩
/-- The code reads the tables, and then runs the code for their value. -/
def Wrap.drawn (o : Q → Bool) (w : (g : Γ) → Wrap (Keeps.at fix ν g) I α β) : Wrap K' I α β where
  σ := (g : Γ) × (w g).σ
  first := read.bind fun g => (fun y => (y.1, ⟨g, y.2⟩)) <$> thru lift (w g).first
  host x s := if o x then (·, s) <$> K'.ans ((w s.1).data s.2) x
    else (fun r => (r.1, ⟨s.1, r.2⟩)) <$> thru lift ((w s.1).host x s.2)
  last y s := thru lift ((w s.1).last y s.2)
  data s := (w s.1).data s.2
variable {fix lift read}
theorem thru_thru {g : Γ} (hl : ∀ c, thru (fix g) (lift c) = call c) (p : Prog (G ⊕ Z) (Two RG V) α) :
    thru (fix g) (thru lift p) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => simp only [thru, thru_bind, hl, ih]; rfl
theorem Wrap.drawn_own {w : (g : Γ) → Wrap (Keeps.at fix ν g) I α β} {m : G ⊕ Z → Bool} {m'}
    (hc : ∀ c, Law.Calls m' (lift c) (m c).toNat)
    {p : Prog Q R α} {g s n n'} (h : (w g).Own o m p s n) (l : n ≤ n') : (Wrap.drawn fix lift read o w).Own o m' p ⟨g, s⟩ n' := by
  induction p generalizing s n n' with
  | ret y => exact ⟨h.1, Law.calls_iff.2 ((spends_thru hc (Law.calls_iff.1 h.2) l).imp fun _ _ _ => trivial)⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    by_cases hx : o x
    · have h := (if_pos hx).mp h; exact (if_pos hx).mpr ⟨h.1, fun r => ih r (h.2 r) l⟩
    · refine (if_neg hx).mpr ?_
      simp only [Wrap.drawn, if_neg hx]
      exact Law.spends_map.2 ((spends_thru hc ((if_neg hx).mp h) l).imp fun r j ⟨i, hi, hr⟩ => ih _ hr hi)
/-- Let the oracles of K' have the law of tables g drawn by π, beside the oracles Z. If the reduction for each g is Built
with the routine read at g, then the reduction that draws g first is Built with K'. Reading the tables costs N calls. -/
theorem Built.drawn {π : PMF Γ} {k k' n N : ℕ} {P : C → Prop} {view : C → I → Prog Q R α} {F : C → Prog G RG β}
    {F' : Γ → C → Prog G RG β} (hl : ∀ g c, thru (fix g) (lift c) = call c) (hr : ∀ g, thru (fix g) read = .ret g)
    (law : ∀ p : Prog (G ⊕ K'.Z) (Two RG K'.V) β, Same (.draw π fun g => aside ν (thru (fix g) p)) (aside K'.ν p))
    (hc : ∀ c, Law.Calls (Sum.elim a fun _ => true) (lift c) (Sum.elim a (fun _ => true) c).toNat)
    (hN : Law.Calls (Sum.elim a fun _ => true) read N)
    (hpl : ∀ t x, o x → Law.Plain (Sum.elim a fun _ => true) (K'.ans t x) k')
    (b : ∀ g, Built (Keeps.at fix ν g) o a k n P view (F' g)) (hF : ∀ c, Same (F c) (.draw π fun g => F' g c)) :
    Built K' o a k' (n + N) P view F := by
  choose w ok h using b
  refine ⟨Wrap.drawn fix lift read o w, fun s x hx => ⟨if_pos hx, hpl _ x hx⟩, fun c => ⟨fun _ H s => ?_, fun hP => ?_⟩⟩
  · rw [hF c, Wrap.run, ← law]
    refine congrArg π.bind (funext fun g => ((h g c).1 _ H s).trans (Alike.lawWith_eq (Alike.aside ν ?_) H s))
    simp only [Wrap.drawn, bind, thru_bind, hr, thru_serve, thru_map, thru_thru (hl g), Prog.bind, Law.map_bind]
    refine Alike.bind_right _ fun y => ?_
    refine .trans ?_ (Alike.bind_left (alike_sim (h := (w g).host) (fun s => (⟨g, s⟩ : (g : Γ) × (w g).σ)) (fun x s => ?_) _ _) _)
    · simp only [Law.map_bind]; exact .refl _
    · by_cases hx : o x
      · simp only [if_pos hx, (ok g s x hx).1, thru_map, Functor.map_map]; exact .refl _
      · simp only [if_neg hx, thru_map, thru_thru (hl g)]; exact .refl _
  · refine Law.spends_bind.2 (Law.spends_of_calls hN (Nat.le_add_left ..) fun g j hj => Law.spends_map.2 ?_)
    exact (spends_thru hc ((h g c).2 hP) (by omega)).imp fun r j ⟨i, hi, hr⟩ => Wrap.drawn_own hc hr hi
end
end Quantum
