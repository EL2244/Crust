import Refine.MoulinMajorityFull.Proof.JoinFrameQuiet
import Refine.MoulinMajorityFull.Proof.JoinFrameSpec
import Refine.MoulinMajorityFull.Proof.JoinTakePre
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Frame
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {o : Option ℕ} {s : OnState G}
  {w : Wires G} {b b' : Under G} {a : Option (ℕ ⊕ ℕ)} {c : ℕ} {l : Link G}

variable (o s) in
def Good (w : Wires G) (b : Under G) : Prop := Apart (joined (w, b)) ∧ NamesIn (joined (w, b)) ∧ Framed o s (joined (w, b))
theorem Good.start (hA : Apart s) (hN : NamesIn s) : Good o s s.1.1 (s.1.2.2, s.2) :=
  ⟨hA, hN, fun _ _ _ e => ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩, le_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem held_below {x} (h : Held b.1 x) (e : Below a b b') : Held b'.1 x := by
  cases x
  exacts [Nat.lt_of_lt_of_le h e.1.1.1, Nat.lt_of_lt_of_le h e.1.2.1]
theorem Good.below (h : Good o s w b) (e : Below a b b')
    (free : ∀ c l, o ≠ some c → s.1.1.links[c]? = some l → a ≠ some l.runBelow) : Good o s w b' := by
  obtain ⟨hA, hN, hF⟩ := h
  refine ⟨fun c l hl => ⟨held_below (hA c l hl).1 e, (hA c l hl).2⟩,
    fun c l hl n j hj => (hN c l hl n j hj).trans_le e.2.1.2.2.length_le, fun c l hc hl => ?_, hF.length,
    hF.kems.trans e.2.1.1, hF.pairs.trans e.2.1.2.1, hF.names.trans e.2.1.2.2, e.2.2.trans hF.seeds, hF.wire⟩
  obtain ⟨u, v, y⟩ := hF.links c l hc hl
  have held := (hA c l u).1
  have := free c l hc hl
  exact ⟨u, fun x ex => (e.1.1.2 x (fun q => this (q.trans (ex ▸ rfl))) (by rw [ex] at held; exact held)).trans (v x ex),
    fun x ex => (e.1.2.2 x (fun q => this (q.trans (ex ▸ rfl))) (by rw [ex] at held; exact held)).trans (y x ex)⟩

variable (o s) in
def Slot (c : ℕ) (x : ℕ ⊕ ℕ) (w : Wires G) (b : Under G) : Prop := Good o s w b ∧ (o = some c ∨ s.1.1.links.length ≤ c) ∧
  Held b.1 x ∧ ∀ (c' : ℕ) (l' : Link G), c' ≠ c → w.links[c']? = some l' → l'.runBelow ≠ x
theorem Slot.ne {x} (h : Slot o s c x w b) {c' : ℕ} {l' : Link G} (hc : o ≠ some c') (hl : s.1.1.links[c']? = some l') : c' ≠ c := by
  rintro rfl
  have := (List.getElem?_eq_some_iff.1 hl).1
  exact h.2.1.elim hc (by omega)
theorem Slot.below {x} (h : Slot o s c x w b) (e : Below a b b') (ha : a = none ∨ a = some x) : Slot o s c x w b' :=
  ⟨h.1.below e fun c' l' hc hl q => by
    rcases ha with rfl | rfl
    · cases q
    · exact h.2.2.2 c' l' (h.ne hc hl) (h.1.2.2.links c' l' hc hl).1 (Option.some.inj q).symm,
   h.2.1, held_below h.2.2.1 e, h.2.2.2⟩
theorem Slot.of (h : Good o s w b) (ho : o = some c) (hl : w.links[c]? = some l) : Slot o s c l.runBelow w b :=
  ⟨h, .inl ho, (h.1 c l hl).1, fun c' l' ne e q => ne ((h.1 c l hl).2 c' l' e q)⟩
theorem Slot.links (h : Slot o s c l.runBelow w b) (hn : 1 ≤ l.n → Named l b) {L : List (Link G)} (off : ∀ c' ≠ c, L[c']? = w.links[c']?)
    (on : ∀ l', L[c]? = some l' → l' = l) (len : w.links.length ≤ L.length) : Slot o s c l.runBelow { w with links := L } b := by
  obtain ⟨⟨hA, hN, hF⟩, ho, held, free⟩ := id h
  refine ⟨⟨fun i x hi => ?_, fun i x hi => ?_, fun i x hi e => ?_, hF.length.trans len, hF.kems, hF.pairs, hF.names, hF.seeds,
    hF.wire⟩, ho, held, fun i x ne e => free i x ne (off i ne ▸ e)⟩
  · by_cases e : i = c
    · subst e; obtain rfl := on x hi
      exact ⟨held, fun j y hj q => by_contra fun ne => free j y ne (off j ne ▸ hj) q⟩
    · have hi' : w.links[i]? = some x := off i e ▸ hi
      refine ⟨(hA i x hi').1, fun j y hj q => ?_⟩
      by_cases e' : j = c
      · subst e'; obtain rfl := on y hj; exact absurd q.symm (free i x e hi')
      · exact (hA i x hi').2 j y (off j e' ▸ hj) q
  · by_cases e : i = c
    · subst e; obtain rfl := on x hi; exact hn
    · exact hN i x (off i e ▸ hi)
  · have u := hF.links i x hi e
    exact ⟨(off i (h.ne hi e)).trans u.1, u.2⟩
theorem Slot.set (h : Slot o s c l.runBelow w b) (hn : 1 ≤ l.n → Named l b) : Slot o s c l.runBelow { w with links := w.links.set c l } b :=
  h.links hn (fun _ ne => List.getElem?_set_ne ne.symm) (fun _ e => by
    rw [List.getElem?_set_self'] at e; cases hx : w.links[c]? <;> simp_all) (by simp)
theorem Slot.snoc (h : Slot o s w.links.length l.runBelow w b) (hn : 1 ≤ l.n → Named l b) :
    Slot o s w.links.length l.runBelow { w with links := w.links ++ [l] } b :=
  h.links hn (fun i ne => by
    rcases Nat.lt_or_gt_of_ne ne with e | e
    · exact List.getElem?_append_left e
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none e.le]) (fun _ e => by simpa using e.symm) (by simp)
theorem Slot.fresh {x} (h : Good o s w b) (h' : Good o s w b') (hc : o = some c ∨ s.1.1.links.length ≤ c) (new : ¬ Held b.1 x)
    (now : Held b'.1 x) : Slot o s c x w b' := ⟨h', hc, now, fun i l' _ e q => new (q ▸ (h.1 i l' e).1)⟩

variable (k X ch o s) in
def Safe' (P : Wires G → Under G → Prop) (p : W G α) : Prop :=
  ∀ w b f, P w b → Good o s (runW k X ch p w b f).1.2 (runW k X ch p w b f).2.1
variable (o s) in
def Lasting (P : Wires G → Under G → Prop) : Prop := (∀ w b, P w b → Good o s w b) ∧ ∀ w b b', P w b → Below none b b' → P w b'
variable {P : Wires G → Under G → Prop}
theorem Safe'.step (hP : Lasting o s P) {p : W G α} {Q} (h : Quiet k X ch p Q) {g : α → W G β}
    (hg : ∀ v, Safe' k X ch o s (fun w b => P w b ∧ Q v b) (g v)) : Safe' k X ch o s P (p >>= g) := fun w b f hp => by
  have h := h w b f
  rw [runW_bind]
  rcases e : runW k X ch p w b f with ⟨⟨_ | v, w'⟩, b', f'⟩ <;> rw [e] at h <;> obtain ⟨rfl, h, q⟩ := h
  · exact hP.1 _ _ (hP.2 _ _ _ hp h)
  · exact hg v _ _ _ ⟨hP.2 _ _ _ hp h, q v rfl⟩
theorem Safe'.bind (hP : Lasting o s P) {p : W G α} (h : Quiet k X ch p) {g : α → W G β}
    (hg : ∀ v, Safe' k X ch o s P (g v)) : Safe' k X ch o s P (p >>= g) :=
  .step hP h fun v w b f hp => hg v w b f hp.1
theorem Safe'.last (hP : Lasting o s P) {p : W G α} {Q} (h : Quiet k X ch p Q) : Safe' k X ch o s P p := fun w b f hp => by
  rw [(h w b f).1]; exact hP.1 _ _ (hP.2 _ _ _ hp (h w b f).2.1)
theorem lasting_good : Lasting o s (Good o s) := ⟨fun _ _ h => h, fun _ _ _ h e => h.below e fun _ _ _ _ => nofun⟩
variable (o s) in
def Takes (c : ℕ) (l : Link G) (w : Wires G) (b : Under G) : Prop := Slot o s c l.runBelow w b ∧ (1 ≤ l.n → Named l b)
theorem lasting_takes : Lasting o s (Takes o s c l) :=
  ⟨fun _ _ h => h.1.1, fun _ _ _ h e => ⟨h.1.below e (.inl rfl), fun n => (h.2 n).below e⟩⟩
theorem safe_put (said : Response G) : Safe' k X ch o s (Takes o s c l) (l.put c said) := fun w b f h => by
  unfold Link.put
  split <;> rw [runW_bind, runW_modify]
  · refine Safe'.last lasting_good (Quiet.message _ _) _ _ _ (Slot.set ?_ ?_).1
    exacts [h.1, h.2]
  · exact (Slot.set (l := { l with isOpen := false }) h.1 h.2).1
end Refine.MoulinMajorityFull.Frame
