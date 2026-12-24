import Frm.SumMask
namespace Frm.Sum
open Skel Skel.Dist Comp
variable {Pt Pb In Sl X X₀ U O HX HY A C σ : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {kind : Nat → Kind} {D : Dist U}
  {emb : U → Nat → X₀ → X} {x0 : X} {d : Dist O} (M : Masked Γ kind D emb x0 d)

def LineG (Γ : Prg Pt Pb In Sl X O HX HY) (c : Cache Pb X₀) (a : Sl) (l : Line In X O) : Prop :=
  ∃ q, pubs c (Γ.G a) = some q ∧ (Γ.W a q).isSome ∧ (∀ φ, l.cur = some φ → Yields (Γ.next a q l.m (vals l.cl)) (some φ)) ∧
    (l.ok = false → l.cl ≠ [])
def Good (Γ : Prg Pt Pb In Sl X O HX HY) (p : MP Pt Pb In Sl X X₀ O HX HY σ) : Prop := ∀ a l, p.ln a = some l → LineG Γ p.e.c a l
def Free (kind : Nat → Kind) (n : Nat) : Option (Line In X O) → Prop
  | none => 1 < n
  | some l => l.cl.length + 1 < n ∨ (l.cl.length + 1 = n ∧ kind n = .sum ∧ l.seen = none ∧ l.ok = false)
def V (p : MP Pt Pb In Sl X X₀ O HX HY σ) (s : U → U) : Prop := ∃ a n δ, s = M.sh a n δ ∧ Free kind n (p.ln a)
def Z (p : MP Pt Pb In Sl X X₀ O HX HY σ) (s : U → U) : Prop := ∃ a n δ l, s = M.sh a n δ ∧ p.ln a = some l ∧ l.ok = false
theorem vals_len (cl : List (Claim X O)) : (vals cl).length = cl.length := by simp [vals]
theorem val_keep {p : MP Pt Pb In Sl X X₀ O HX HY σ} (g : Good Γ p) {a l φ} (hl : p.ln a = some l) (hφ : l.cur = some φ) (o : l.ok = true)
    {s} (h : V M p s ∨ Z M p s) (u) : φ ((lift emb (s u) p.e.c).val x0) = φ ((lift emb u p.e.c).val x0) := by
  obtain ⟨q, _, _, y, _⟩ := g a l hl
  rcases h with ⟨b, n, δ, rfl, f⟩ | ⟨b, n, δ, l', rfl, e, k⟩
  · refine M.keep b n δ a q l.m _ φ ?_ (y φ hφ) _ _
    by_cases c : a = b
    · subst c; rw [hl] at f; rw [vals_len]
      exact f.elim .inr fun z => by rw [o] at z; cases z.2.2.2
    · exact .inl c
  · refine M.keep b n δ a q l.m _ φ (.inl fun c => ?_) (y φ hφ) _ _
    subst c; rw [hl] at e; cases e; rw [o] at k; cases k
theorem put_ln {ln : Sl → Option (Line In X O)} {a b l l'} (h : put ln a (some l) b = some l') : (b = a ∧ l' = l) ∨ (b ≠ a ∧ ln b = some l') := by
  by_cases c : b = a
  · rw [c, put_self] at h; exact .inl ⟨c, (Option.some.inj h).symm⟩
  · rw [put_ne _ _ c] at h; exact .inr ⟨c, h⟩
theorem newLine {p : MP Pt Pb In Sl X X₀ O HX HY σ} (g : Good Γ p) (a : Sl) (l : Line In X O) (τ) (h1 : LineG Γ p.e.c a l)
    (h2 : ∀ n, Free kind n (some l) → Free kind n (p.ln a)) (h3 : ∀ l', p.ln a = some l' → l'.ok = false → l.ok = false) :
    let p' : MP Pt Pb In Sl X X₀ O HX HY σ := { p with ln := put p.ln a (some l), τ := τ }
    Good Γ p' ∧ (∀ s, V M p' s → V M p s) ∧ ∀ s, Z M p s → Z M p' s := by
  refine ⟨fun b l' e => ?_, fun s ⟨b, n, δ, e, f⟩ => ⟨b, n, δ, e, ?_⟩, fun s ⟨b, n, δ, l', e, f, k⟩ => ?_⟩
  · rcases put_ln e with ⟨rfl, rfl⟩ | ⟨_, e⟩
    · exact h1
    · exact g b l' e
  · by_cases c : b = a
    · subst c; dsimp only at f; rw [put_self] at f; exact h2 n f
    · dsimp only at f; rw [put_ne _ _ c] at f; exact f
  · by_cases c : b = a
    · subst c; exact ⟨b, n, δ, l, e, put_self _ _ _, h3 l' f k⟩
    · exact ⟨b, n, δ, l', e, (put_ne _ _ c).trans f, k⟩
theorem Good.ext {p p' : MP Pt Pb In Sl X X₀ O HX HY σ} (g : Good Γ p) (c : CExt p.e.c p'.e.c) (h : p'.ln = p.ln) : Good Γ p' :=
  fun a l e => let ⟨q, x, y⟩ := g a l (h ▸ e); ⟨q, Run.pubs_mono c x, y⟩

variable (S : Src Pt Pb X₀ A C) (uY : List HY) (P : Pol Pt)
def IsFresh (kind : Nat → Kind) (p : MP Pt Pb In Sl X X₀ O HX HY S.σ) (q : MQ Pt In Sl O HX A) : Prop :=
  ∃ a l φ, q = .inr (.inl (.opn a)) ∧ p.ln a = some l ∧ l.cur = some φ ∧ kind (l.cl.length + 1) = .sum ∧ l.seen = none ∧ l.ok = false
theorem ker_supp (fr) {p : MP Pt Pb In Sl X X₀ O HX HY S.σ} (g : Good Γ p) (q u r) (hf : fr = none → ¬ IsFresh S kind p q)
    (h : (ker emb S uY Γ kind fr P x0 p u q).Supp r) : Good Γ r.2 ∧ (∀ s, V M r.2 s → V M p s) ∧ ∀ s, Z M p s → Z M r.2 s := by
  have same : Good Γ p ∧ (∀ s, V M p s → V M p s) ∧ ∀ s, Z M p s → Z M p s := ⟨g, fun _ z => z, fun _ z => z⟩
  rcases q with (x | x | i) | (_ | ⟨i, k⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | a | x <;> simp only [ker] at h
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact same
  · obtain rfl := supp_pure h; exact same
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact ⟨g.ext (after_ext _ _ _) rfl, fun _ z => z, fun _ z => z⟩
  · obtain rfl := supp_pure h; exact same
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact ⟨g.ext (after_ext _ _ _) rfl, fun _ z => z, fun _ z => z⟩
  · split at h
    · next l e =>
      split at h
      · next c =>
        obtain ⟨y, hy, rfl⟩ := supp_map h
        obtain ⟨l', W, b1, b2, _⟩ := c.2
        obtain rfl : l' = l := Option.some.inj (b1.symm.trans e)
        exact newLine M g a _ _ ⟨l', e, by rw [b2]; rfl, fun φ z => by have := supp_yields hy; dsimp only at z; rw [z] at this; exact this,
          fun z => nomatch z⟩ (fun n f => by rw [c.1]; exact f.elim id fun z => nomatch z.2.2.2) fun l' z => by rw [c.1] at z; cases z
      · obtain rfl := supp_pure h; exact same
    · obtain rfl := supp_pure h; exact same
  · split at h
    · next x e =>
      obtain ⟨o, ho, rfl⟩ := supp_map h
      obtain ⟨e1, e2⟩ := bind_some e
      refine newLine M g a _ p.τ (g a x.1 e1) (fun n f => ?_) fun l' z k => by rw [e1] at z; cases z; exact k
      rw [e1]; refine f.imp id fun ⟨z1, z2, z3, z4⟩ => ⟨z1, z2, ?_, z4⟩
      cases y : x.1.seen with
      | none => rfl
      | some w =>
        dsimp only at z1 z3; subst z3 z1
        unfold shown at ho; rw [z2, y] at ho; cases supp_pure ho
    · obtain rfl := supp_pure h; exact same
  · split at h
    · next x l e e' =>
      obtain ⟨y, hy, rfl⟩ := supp_map h
      obtain ⟨e1, e2⟩ := bind_some e
      obtain ⟨l', b1, b2, _⟩ := g a x.1 e1
      obtain rfl : l' = l := Option.some.inj (b1.symm.trans e')
      refine newLine M g a _ _ ⟨l', e', b2, fun φ z => ?_, fun _ => by simp⟩ (fun n f => ?_)
        fun l' z k => by rw [e1] at z; cases z; simp [k]
      · have := supp_yields hy; dsimp only at z ⊢; rw [z] at this; rw [vals_snoc]; exact this
      · rw [e1]; left; rcases f with f | f <;> simp only [List.length_append, List.length_singleton] at f <;> omega
    · obtain rfl := supp_pure h; exact same
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact same
  · obtain ⟨_, _, rfl⟩ := supp_map h; exact same
theorem shown_same {l : Line In X O} (h : ¬ (kind (l.cl.length + 1) = .sum ∧ l.seen = none ∧ l.ok = false)) (y : O) :
    shown kind none l y = shown kind (some d) l y := by
  unfold shown; split
  · rfl
  · rfl
  · next k =>
    cases e : l.seen with
    | some y => rfl
    | none => cases o : l.ok with
      | true => rfl
      | false => exact absurd ⟨k, e, o⟩ h
theorem ker_inv {p : MP Pt Pb In Sl X X₀ O HX HY S.σ} (g : Good Γ p) (q) {s} (h : V M p s ∨ Z M p s) (u) :
    ker emb S uY Γ kind (some d) P x0 p (s u) q = ker emb S uY Γ kind (some d) P x0 p u q := by
  rcases q with (x | x | i) | (_ | ⟨i, k⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | a | x <;> simp only [ker]
  · split
    · next x e =>
      by_cases o : x.1.ok = true
      · rw [val_keep M g (bind_some e).1 (bind_some e).2 o h]
      · rw [shown_dead kind o d _ (x.2 ((lift emb u p.e.c).val x0))]
    · rfl
  · split
    · next x l e _ =>
      by_cases o : x.1.ok = true
      · rw [val_keep M g (bind_some e).1 (bind_some e).2 o h]
      · simp only [Bool.not_eq_true] at o; simp only [o, Bool.false_and]
    · rfl
theorem ker_same {p : MP Pt Pb In Sl X X₀ O HX HY S.σ} (q) (h : ¬ IsFresh S kind p q) (u) :
    ker emb S uY Γ kind none P x0 p u q = ker emb S uY Γ kind (some d) P x0 p u q := by
  rcases q with (x | x | i) | (_ | ⟨i, k⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | a | x <;> simp only [ker]
  split
  · next x e => rw [shown_same fun z => h ⟨a, x.1, x.2, rfl, (bind_some e).1, (bind_some e).2, z⟩]
  · rfl

include M in
/-- **A masked step may open on false reports**: it reveals a fresh value. -/
theorem steered_masked : Le 0 (steered Γ kind none P x0 uY (withMask S D emb)) (steered Γ kind (some d) P x0 uY (withMask S D emb)) := by
  intro α T g hg
  have key := fun s τ => recoin D (Good Γ) (V M) (Z M) (mk emb S) (mst emb S D uY Γ kind none P x0) (mst emb S D uY Γ kind (some d) P x0)
    M.mass (fun p q hp => ⟨fun u => ker emb S uY Γ kind (some d) P x0 p u q, fun u G => E_ker .., fun s z u => ker_inv M S uY P hp q (.inr z) u,
      fun u r z => let k := ker_supp M S uY P (some d) hp q u r (fun y => nomatch y) z; ⟨k.1, k.2.2⟩⟩)
    (fun p q hp => by
      by_cases c : IsFresh S kind p q
      · obtain ⟨a, l, φ, rfl, hl, hφ, k1, k2, k3⟩ := c
        obtain ⟨pq, b1, b2, b3, b4⟩ := hp a l hl
        have bs : ((p.ln a).bind fun l => l.cur.map (l, ·)) = some (l, φ) := by rw [hl]; simp [hφ]
        refine .inr ⟨fun u => φ ((lift emb u p.e.c).val x0),
          fun y => (.inr (.inl (.val (some y))), { p with ln := put p.ln a (some { l with seen := some y }) }),
          M.sh a (l.cl.length + 1), M.add, M.hide, fun δ => ⟨M.pres _ _ _, ⟨a, _, δ, rfl, by rw [hl]; exact .inr ⟨rfl, k1, k2, k3⟩⟩, fun u => ?_⟩,
          fun u G => ?_, fun u G => ?_, fun y => ?_⟩
        · have := M.own a pq l.m (vals l.cl) φ (by simpa [vals] using b4 k3) (by rw [vals_len]; exact k1) (b3 φ hφ) p.e.c u δ
            ((pubs_lift ..).trans b1) b2
          rwa [vals_len] at this
        · rw [E_ker]; simp only [ker, bs, shown, k1, k2, E_map, E_pure]
        · rw [E_ker]; simp only [ker, bs, shown, k1, k2, k3, Bool.false_eq_true, if_false, E_map]
        · have n := newLine M hp a { l with seen := some y } p.τ ⟨pq, b1, b2, b3, b4⟩
            (fun n f => by rw [hl]; exact f.elim .inl fun z => nomatch z.2.2.1) fun _ _ _ => k3
          refine ⟨n.1, fun δ => n.2.2 _ ⟨a, _, δ, l, rfl, hl, k3⟩, fun s z => ⟨n.2.1 s z, fun u => ?_⟩⟩
          obtain ⟨b, k, δ, rfl, f⟩ := z
          refine M.keep b k δ a pq l.m _ φ ?_ (b3 φ hφ) _ _
          by_cases e : a = b
          · subst e; dsimp only at f; rw [put_self] at f; rw [vals_len]; exact f.elim .inr fun z => nomatch z.2.2.1
          · exact .inl e
      · exact .inl ⟨fun u => ker emb S uY Γ kind (some d) P x0 p u q, fun u G => by rw [E_ker, ker_same (d := d) S uY P q c],
          fun u G => E_ker .., fun s z u => ker_inv M S uY P hp q (.inl z) u,
          fun u r z => let k := ker_supp M S uY P (some d) hp q u r (fun y => nomatch y) z; ⟨k.1, k.2.1⟩⟩)
    g T ⟨{}, fun _ => none, s, τ⟩ (fun _ => 1) (fun _ _ e => nomatch e) fun _ _ _ => rfl
  have init : ∀ fr (G : TS Pt Pb In Sl X O HX HY (U × S.σ) → Rat), (texI (withMask S D emb) uY Γ kind fr P x0).E G =
      S.init.E fun s => D.E fun u => G (mk emb S u ⟨{}, fun _ => none, s, []⟩) := fun fr G => by
    rw [E_comm]
    refine (E_texI (withMask S D emb) uY Γ kind fr P x0 G).trans ?_
    show (((D.bind fun u => S.init.map fun s => (u, s)).bind fun s => (Dist.pure ([] : Table HX HY)).map fun s₂ => (s, s₂)).E
      fun z => G ({}, z)) = _
    simp only [E_bind, E_map, E_pure]; rfl
  simp only [Rat.one_mul] at key
  rw [Rat.add_zero]
  refine le2 ((Comp.E_out _ _ _).trans (init none _)) ((Comp.E_out _ _ _).trans (init (some d) _)) (E_mono _ fun s => le_of_eq' (key s []))

end Frm.Sum
