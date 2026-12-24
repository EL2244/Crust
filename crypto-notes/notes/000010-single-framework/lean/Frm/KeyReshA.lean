import Frm.KeyResh
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb X A C : Type}

section src
variable (D : Dist X) (p : Pb) (nw : Pt → Bool) (S : Src Pt Pb X A C)
abbrev Mk (Pt X : Type) := Option X × List Pt
abbrev Mv (Pt Pb X : Type) := Cache Pb X × List Pt
noncomputable def loH : Step (Mk Pt X × S.σ) (Pt × Nat) (Option (Pb × X)) := ((masked D p).on S).hon
noncomputable def hiH : Step (Mv Pt Pb X × S.σ) (Pt × Nat) (Option (Pb × X)) := ((moved nw).on S).hon
variable (i : Pt) (s : S.σ)
theorem lo_some (x : X) (h : List Pt) (hi : i ∈ h) (F) : (loH D p S ((some x, h), s) (i, 0)).E F = F (some (p, x), ((some x, h), s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [masked]; rw [if_pos hi]; exact E_ret _ _ _ _
theorem lo_none (h : List Pt) (hi : i ∈ h) (F) :
    (loH D p S ((none, h), s) (i, 0)).E F = D.E fun x => F (some (p, x), ((some x, h), s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [masked]; rw [if_pos hi]
  exact (E_coin _ _ _ _ _).trans (E_congr _ fun x => E_ret _ _ _ _)
theorem lo_not (m : Mk Pt X) (hi : i ∉ m.2) (F) : (loH D p S (m, s) (i, 0)).E F = F (none, (m, s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [masked]; rw [if_neg hi]; exact E_ret _ _ _ _
theorem lo_src (m : Mk Pt X) (g : Nat) (F) : (loH D p S (m, s) (i, g + 1)).E F = (S.hon s (i, g)).E fun r => F (r.1, (m, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))
theorem hi_new (m : Mv Pt Pb X) (hn : nw i = true) (F) :
    (hiH nw S (m, s) (i, 0)).E F = F (if i ∈ m.2 then m.1 0 else none, (m, s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [moved]; rw [if_pos trivial, if_pos hn]; exact E_ret _ _ _ _
theorem hi_old (m : Mv Pt Pb X) (hn : ¬ nw i = true) (F) : (hiH nw S (m, s) (i, 0)).E F = (S.hon s (i, 0)).E fun r =>
    F (if (keepO m.1 0 r.1).1.isSome then (keepO m.1 0 r.1).2 0 else none, (((keepO m.1 0 r.1).2, m.2), r.2)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [moved]; rw [if_pos trivial, if_neg hn]
  exact (E_run_map _ _ _ _ _).trans (E_read1 _ _ _ _ _ _)
theorem hi_src (m : Mv Pt Pb X) {g : Nat} (hg : g ≠ 0) (F) :
    (hiH nw S (m, s) (i, g)).E F = (S.hon s (i, g)).E fun r => F (r.1, (m, r.2)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_; simp only [moved]; rw [if_neg hg]
  exact (E_run_map _ _ _ _ _).trans (E_call _ _ _ _)
end src

structure CR (l m h : Cache Pb X) : Prop where
  k : l 1 = m 0
  z : (h 0).isSome → h 0 = m 0
  o : ∀ g, g ≠ 0 → h g = l (g + 1)
structure Gr (l m h l' m' h' : Cache Pb X) : Prop where
  l0 : l' 0 = l 0
  m0 : (m 0).isSome → m' 0 = m 0
  h0 : (h 0).isSome → (h' 0).isSome
theorem Gr.refl (l m h : Cache Pb X) : Gr l m h l m h := ⟨rfl, fun _ => rfl, id⟩
theorem Gr.trans {l m h l' m' h' l'' m'' h'' : Cache Pb X} (a : Gr l m h l' m' h') (b : Gr l' m' h' l'' m'' h'') : Gr l m h l'' m'' h'' :=
  ⟨b.l0.trans a.l0, fun x => (b.m0 (by rw [a.m0 x]; exact x)).trans (a.m0 x), fun x => b.h0 (a.h0 x)⟩
theorem keep_eq {c c' : Cache Pb X} {g g' : Nat} (x : Pb × X) (h : c g = c' g') : c.keep g x g = c'.keep g' x g' := by
  unfold Cache.keep; rw [h]; split
  · exact h
  · simp [put]
theorem keep_same {c : Cache Pb X} {g : Nat} (x : Pb × X) (h : (c g).isSome) : c.keep g x = c := if_pos h
theorem CR.key {l m h : Cache Pb X} (c : CR l m h) (y : Pb × X) :
    CR (l.keep 1 y) (m.keep 0 y) h ∧ Gr l m h (l.keep 1 y) (m.keep 0 y) h := by
  refine ⟨⟨keep_eq y c.k, fun a => ?_, fun g hg => by rw [Lss.keep_ne _ y (by omega)]; exact c.o g hg⟩,
    Lss.keep_ne _ y (by decide), fun a => keep_old y a, id⟩
  rw [keep_old y (c.z a ▸ a)]; exact c.z a
theorem CR.top {l m h : Cache Pb X} (c : CR l m h) {y : Pb × X} (e : m 0 = some y) :
    CR l m (h.keep 0 y) ∧ Gr l m h l m (h.keep 0 y) ∧ h.keep 0 y 0 = m 0 := by
  have z : h.keep 0 y 0 = m 0 := by
    by_cases a : (h 0).isSome
    · rw [keep_old y a]; exact c.z a
    · unfold Cache.keep; rw [if_neg a, e]; simp [put]
  exact ⟨⟨c.k, fun _ => z, fun g hg => by rw [Lss.keep_ne _ y hg]; exact c.o g hg⟩, ⟨rfl, fun _ => rfl, fun _ => keep_some _ _ _⟩, z⟩

section read
variable (D : Dist X) (p : Pb) (nw : Pt → Bool) (S : Src Pt Pb X A C) {i : Pt} {mk : Mk Pt X} {got : List Pt}
def Can (p : Pb) (i : Pt) (mk : Mk Pt X) (got : List Pt) (l m : Cache Pb X) : Prop :=
  i ∈ got ∧ i ∈ mk.2 ∧ (m 0).isSome ∧ ∃ x, mk.1 = some x ∧ l 0 = some (p, x)
theorem Can.gr {l m h l' m' h' : Cache Pb X} (c : Can p i mk got l m) (g : Gr l m h l' m' h') : Can p i mk got l' m' :=
  let ⟨a, b, d, x, e, f⟩ := c; ⟨a, b, by rw [g.m0 d]; exact d, x, e, g.l0.trans f⟩
theorem read_sim {l m h : Cache Pb X} (c : CR l m h) (g : Nat) (hc : nw i = true → g = 0 → Can p i mk got l m) (s : S.σ) (f f')
    (hf : ∀ o o' l' m' h' s', CR l' m' h' → Gr l m h l' m' h' → o.isSome = o'.isSome → (¬ (nw i = true ∧ g = 0) → o = o') →
      (g = 0 → o'.isSome → (h' 0).isSome) → f ((o, l'), (mk, s')) ≤ f' ((o', h'), ((m', got), s'))) :
    ((read1 l i (up (nw i) g)).run (loH D p S) (mk, s)).E f ≤ ((read1 h i g).run (hiH nw S) ((m, got), s)).E f' := by
  rw [E_read1, E_read1]
  by_cases z : g = 0
  · subst z
    by_cases n : nw i = true
    · obtain ⟨a, b, d, x, e, k⟩ := hc n rfl
      obtain ⟨mk1, mk2⟩ := mk; dsimp only at e b; subst e
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 d
      rw [show up (nw i) 0 = 0 by simp [up, n], lo_some D p S i s x mk2 b, hi_new nw S i s _ n, if_pos a]
      dsimp only; rw [hy]
      obtain ⟨c1, c2, c3⟩ := c.top hy
      simp only [keepO]; rw [keep_same _ (by rw [k]; rfl)]
      exact hf _ _ _ _ _ _ c1 c2 (by rw [k, c3, hy]; rfl) (fun x => absurd ⟨n, rfl⟩ x) fun _ _ => keep_some _ _ _
    · rw [show up (nw i) 0 = 0 + 1 by simp [up, n], lo_src, hi_old nw S i s _ n]
      refine E_mono _ fun r => ?_
      obtain ⟨_ | y, s'⟩ := r
      · exact hf _ _ _ _ _ _ c (.refl _ _ _) rfl (fun _ => rfl) fun _ x => nomatch x
      · obtain ⟨c1, c2⟩ := c.key y
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (keep_some m 0 y)
        obtain ⟨d1, d2, d3⟩ := c1.top hw
        simp only [keepO, hw, Option.map_some, Option.isSome_some, if_true]
        have e : (l.keep 1 y 1).map (·.1) = (h.keep 0 w 0).map (·.1) := by rw [d3, c1.k]
        exact hf _ _ _ _ _ _ d1 (c2.trans d2) (by rw [e]) (fun _ => e) fun _ _ => keep_some _ _ _
  · rw [show up (nw i) g = g + 1 by simp [up, z], lo_src, hi_src nw S i s _ z]
    refine E_mono _ fun r => ?_
    obtain ⟨_ | y, s'⟩ := r
    · exact hf _ _ _ _ _ _ c (.refl _ _ _) rfl (fun _ => rfl) fun x => absurd x z
    · have e := keep_eq y (c.o g z)
      refine hf _ _ _ _ _ _ ⟨by rw [Lss.keep_ne _ y (by omega)]; exact c.k, fun a => ?_, fun g' hg => ?_⟩
        ⟨Lss.keep_ne _ y (by omega), fun _ => rfl, fun a => by rw [Lss.keep_ne _ y (Ne.symm z)]; exact a⟩
        (by rw [e]) (fun _ => by rw [e]) fun x => absurd x z
      · rw [Lss.keep_ne _ y (Ne.symm z)] at a ⊢; exact c.z a
      · by_cases q : g' = g
        · subst q; exact e
        · rw [Lss.keep_ne _ y q, Lss.keep_ne _ y (by omega)]; exact c.o g' hg
theorem E_readAll_cons' {σ : Type} (st : Step σ (Pt × Nat) (Option (Pb × X))) (c : Cache Pb X) (i : Pt) (g : Nat) (l : List Nat) (s : σ) (F) :
    ((readAll i (g :: l) c).run st s).E F = ((read1 c i g).run st s).E fun r =>
      if r.1.1.isSome then ((readAll i l r.1.2).run st r.2).E F else F ((false, r.1.2), r.2) := by
  rw [E_readAll_cons, E_read1]
theorem readAll_sim (G : List Nat) : ∀ {l m h : Cache Pb X}, CR l m h → (nw i = true → 0 ∈ G → Can p i mk got l m) → ∀ (s : S.σ) (f f'),
    (∀ o l' m' h' s', CR l' m' h' → Gr l m h l' m' h' → (0 ∈ G → o = true → (h' 0).isSome) →
      f ((o, l'), (mk, s')) ≤ f' ((o, h'), ((m', got), s'))) →
    ((readAll i (G.map (up (nw i))) l).run (loH D p S) (mk, s)).E f ≤ ((readAll i G h).run (hiH nw S) ((m, got), s)).E f' := by
  induction G with
  | nil => intro l m h c _ s f f' hf; exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ _ _ c (.refl _ _ _) fun x => nomatch x)
  | cons g G ih =>
    intro l m h c hc s f f' hf
    rw [List.map_cons, E_readAll_cons', E_readAll_cons']
    refine read_sim D p nw S c g (fun n z => hc n (z ▸ List.mem_cons_self)) s _ _ fun o o' l' m' h' s' c' g' eo _ h0 => ?_
    dsimp only; rw [eo]; split
    · next y =>
      refine ih c' (fun n z => (hc n (List.mem_cons_of_mem _ z)).gr p g') s' _ _ fun b l'' m'' h'' s'' c'' g'' h1 => ?_
      refine hf _ _ _ _ _ c'' (g'.trans g'') fun z e => ?_
      rcases List.mem_cons.1 z with z | z
      · exact g''.h0 (h0 z.symm y)
      · exact h1 z e
    · exact hf _ _ _ _ _ c' g' fun _ x => nomatch x
theorem readPre_sim (n : nw i = true) (hn : i ∉ got) (G : List Nat) (z : 0 ∈ G) : ∀ {l m h : Cache Pb X}, CR l m h → ∀ (s : S.σ) (f f'),
    (∀ o l' m' h' s', CR l' m' h' → Gr l m h l' m' h' → f ((o, l'), (mk, s')) ≤ f' ((false, h'), ((m', got), s'))) →
    ((readAll i ((G.takeWhile (· ≠ 0)).map (up true)) l).run (loH D p S) (mk, s)).E f ≤
      ((readAll i G h).run (hiH nw S) ((m, got), s)).E f' := by
  induction G with
  | nil => cases z
  | cons g G ih =>
    intro l m h c s f f' hf
    by_cases q : g = 0
    · subst q
      rw [E_readAll_cons, hi_new nw S i s _ n, if_neg hn]
      exact le2 (E_ret _ _ _ _) rfl (hf _ _ _ _ _ c (.refl _ _ _))
    · rw [List.takeWhile_cons_of_pos (by simpa using q), List.map_cons, E_readAll_cons', E_readAll_cons', ← n]
      refine read_sim D p nw S c g (fun _ z => absurd z q) s _ _ fun o o' l' m' h' s' c' g' eo _ _ => ?_
      dsimp only; rw [eo]; split
      · rw [n]; exact ih ((List.mem_cons.1 z).resolve_left (Ne.symm q)) c' s' _ _ fun b l'' m'' h'' s'' c'' g'' =>
          hf _ _ _ _ _ c'' (g'.trans g'')
      · exact hf _ _ _ _ _ c' g'
end read
end Frm.Key
