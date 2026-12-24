import Quantum.Proof.LoggedBase
import Quantum.Proof.BaseLive
import Quantum.Proof.UnrollSkel
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Logged and Under -/
noncomputable section
namespace Quantum.Log
open Classical Common Matrix
variable {Q G Z α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

/-! ## Unroll on the tagged adversary -/
theorem plain_tagged {o : Q → Bool} {f : Prog Q R β} {j} (h : Law.Plain o f j) :
    Law.Plain (R := fun y : Bool × Q => R y.2) (fun y => y.1 && o y.2) (tagged true f) j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem caps_tag {o o' : Q → Bool} {t : Tree S Q R α} {j q d n} (h : t.Caps o' (Law.Plain o · j) q d n) :
    t.tag.Caps (first o') (Law.Plain (fun y => y.1 && o y.2) · j) q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => plain_tagged (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem skel_tag (t : Tree S Q R α) : Law.Calls (·.1) t.tag.skel 0 := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
  | act m op k ih => exact fun i _ => ih i
  | layer l f k ih => exact ih
def drop : Prog (Bool × Q) (fun y => R y.2) β → Prog Q R β
  | .ret a => .ret a
  | .draw p k => .draw p fun b => drop (k b)
  | .ask y k => .ask y.2 fun r => drop (k r)
/-- The tree without its tags. -/
def untag : Tree S (Bool × Q) (fun y => R y.2) α → Tree S Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => untag (k b)
  | .ask y k => .ask y.2 fun r => untag (k r)
  | .act m op k => .act m op fun i => untag (k i)
  | .layer l f k => .layer l (fun x => drop (f x)) (untag k)
/-- A tree whose classical calls carry false and whose routines call with true is, on supports, the tag of its untagged form. -/
theorem untag_holds {o o' : Q → Bool} {enc : (x : Q) → R x → S.V} {t : Tree S (Bool × Q) (fun y => R y.2) α} {q d n}
    (h : t.Caps (first o') (Once (fun y => y.1 && o y.2) fun y => enc y.2) q d n) (h0 : Law.Calls (·.1) t.skel 0) :
    (untag t).Caps o' (Once o enc) q d n ∧ ∀ ψ, Alike ((untag t).tag.shadow ψ) (t.shadow ψ) := by
  induction t generalizing q d n with
  | ret a => exact ⟨trivial, fun _ => .refl _⟩
  | draw p k ih =>
    exact ⟨fun b hb => (ih b (h b hb) (h0 b hb)).1, fun ψ => .draw p fun b hb => (ih b (h b hb) (h0 b hb)).2 ψ⟩
  | ask y k ih =>
    obtain ⟨_ | _, x⟩ := y
    · exact ⟨⟨h.1, fun r => (ih r (h.2 r) (h0.2 r)).1⟩, fun ψ => .ask _ fun r => (ih r (h.2 r) (h0.2 r)).2 ψ⟩
    · exact absurd h0.1 (Nat.not_succ_le_zero 0)
  | act m op k ih =>
    have all := fun i => ih i (h.2 i) (h0 i (PMF.mem_support_uniformOfFintype i))
    exact ⟨⟨h.1, fun i => (all i).1⟩, fun ψ => .draw _ fun i _ => (all i).2 _⟩
  | layer l f k ih =>
    have one (x) : Once o enc (drop (f x)) ∧ tagged true (drop (f x)) = f x := by
      obtain ⟨⟨_ | _, y⟩, hy, e⟩ := h.1 x
      · cases hy
      · rw [e]; exact ⟨⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨fun x => (one x).1, h.2.1, h.2.2.1, (ih h.2.2.2 h0).1⟩, fun ψ => ?_⟩
    have e : (fun x => tagged true (drop (f x))) = f := funext fun x => (one x).2
    show Alike ((every fun x => tagged true (drop (f x))).bind _) ((every f).bind _)
    rw [e]; exact Alike.bind_right _ fun v => (ih h.2.2.2 h0).2 _
theorem alike_drop {p p' : Prog (Bool × Q) (fun y => R y.2) β} (h : Alike p p') : Alike (drop p) (drop p') := by
  induction h with
  | ret a => exact .ret a
  | ask x _ ih => exact .ask x.2 ih
  | map q g _ ih => exact .map q g ih
  | sure b k => exact .sure b fun c => drop (k c)
  | split q g k => exact .split q g fun c => drop (k c)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem skel_untag (t : Tree S (Bool × Q) (fun y => R y.2) α) : (untag t).skel = drop t.skel := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y.2) (funext ih)
  | act m op k ih => exact congrArg (Prog.draw _) (funext ih)
  | layer l f k ih => exact ih
theorem drop_skel_tag (t : Tree S Q R α) : drop t.tag.skel = t.skel := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  | act m op k ih => exact congrArg (Prog.draw _) (funext ih)
  | layer l f k ih => exact ih
theorem logged : Logged := by
  intro I Q α V R _ _ A o o' j q d h enc inj hA
  obtain ⟨B, e, one, caps, skel, law⟩ := unroll I (Bool × Q) α V (fun y => R y.2) ⟨A.S, A.start, fun i => (A.tree i).tag⟩
    (fun y => y.1 && o y.2) (first o') j q d h (fun y => enc y.2) (fun y hy => inj _ (Bool.and_eq_true_iff.1 hy).2) hA.1
    fun i => caps_tag (hA.2 i)
  have u := fun i => untag_holds (enc := fun x r => e (enc x r)) (caps i) ((Alike.calls_iff (skel i) 0).2 (skel_tag _))
  refine ⟨⟨B.S, B.start, fun i => untag (B.tree i)⟩, e, ⟨one, fun i => (u i).1⟩, fun i => ?_, fun i c σ host s still => ?_⟩
  · show Alike (untag (B.tree i)).skel (A.tree i).skel
    rw [skel_untag, ← drop_skel_tag (A.tree i)]
    exact alike_drop (skel i)
  refine (((u i).2 _).lawWith_eq _ _).trans (law i _ _ _ fun y t hy => ?_)
  obtain ⟨b, x⟩ := y
  obtain ⟨rfl, hx⟩ := Bool.and_eq_true_iff.1 hy
  obtain ⟨r, hr⟩ := still x t.1 hx
  exact ⟨r, by simp [hr, PMF.pure_map]⟩

/-! ## A relay on fixed side tables -/
/-- The answers of a host whose side tables are g. -/
def On (g : (z : Z) → V z) : (x : G ⊕ Z) → Two RG V x → Prop | .inl _, _ => True | .inr z, v => v = g z
theorem along_down {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) {c : G → Bool}
    {u : Prog (G ⊕ Z) (Two RG V) β} {T n P} (hT : Agrees T g) (h : Law.Spends c (down ν u T) n P) :
    Along (On g) (Sum.elim c fun _ => false) u n fun b m => ∃ T', Agrees T' g ∧ P (b, T') m := by
  induction u generalizing T n with
  | ret a => exact ⟨T, hT, h⟩
  | draw p k ih => exact fun b hb => ih b hT (h b hb)
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r _ => ih r hT (h.2 r)⟩
    · refine ⟨Nat.zero_le _, fun r hr => ?_⟩
      obtain rfl : r = g z := hr
      cases e : T z with
      | some v => rw [down_some _ k e] at h; obtain rfl := hT z v e; exact ih _ hT h
      | none =>
        rw [down_none _ k e] at h
        refine ih _ (fun z' v' e' => ?_) (h _ (hg z))
        by_cases hz : z' = z
        · subst hz; simpa using e'
        · exact hT z' v' (by simpa [Function.update_of_ne hz] using e')
variable {W : Relay R RG} {o : Q → Bool} {a c : G → Bool} {g : (z : W.Z) → W.V z}
theorem Along.free {L : (x : Q) → R x → Prop} {c : Q → Bool} {p : Prog Q R α} {n N} {P : α → ℕ → Prop} (h : Along L c p n P)
    (hc : ∀ x, c x = false) : Along L (fun _ => false) p N fun a m => P a n ∧ m = N := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨Nat.zero_le _, fun r hr => ih r (by simpa [hc x] using h.2 r hr)⟩
theorem mine_marked (hg : ∀ z, g z ∈ (W.ν z).support) {p : Prog Q R β} {K : β → Prog Q R α} (hp : Live.Marked o p) {s T n N}
    (hT : Agrees T g) (h : W.Mine o c (p.bind K) s T n) : Along (On g) (fun _ => false) (p.serve W.answer s) N
      fun r m => (∃ T', Agrees T' g ∧ W.Mine o c (K r.1) r.2 T' n) ∧ m = N := by
  induction p generalizing s T with
  | ret b => exact ⟨⟨T, hT, h⟩, rfl⟩
  | draw p k ih => exact hp.elim
  | ask x k ih =>
    refine along_bind.2 (((along_down hg hT h).free (N := N) ?_).imp fun r m ⟨⟨T', hT', u⟩, e⟩ => e ▸ ih r.1 (hp.2 _) hT' u)
    rintro (y | z) <;> simp [hp.1]
theorem along_serve {j k} (hW : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer) (hg : ∀ z, g z ∈ (W.ν z).support)
    {t : Tree S Q R α} {q d h ψ s T n N} (ht : t.Caps o (Law.Plain o · j) q d h) (hT : Agrees T g)
    (u : W.Mine o c (t.shadow ψ) s T n) (l : n + k * h ≤ N) :
    Along (R := fun y : Bool × (G ⊕ W.Z) => Two RG W.V y.2) (fun y => On g y.2) (first (Sum.elim c fun _ => false))
      ((t.serve W.answer (fun a _ => .ret a) s).tag.shadow ψ) N fun _ _ => True := by
  induction t generalizing q d h ψ s T n N with
  | ret b => trivial
  | draw p f ih => exact fun b hb => ih b (ht b hb) hT (u b hb) l
  | act m op f ih => exact fun i hi => ih i (ht.2 i) hT (u i hi) l
  | ask x f ih =>
    rw [Tree.serve, tag_after, shadow_after]
    refine along_bind.2 (along_tagged ?_)
    have dn := along_down hg hT u
    obtain ⟨c1, c2⟩ := ht
    cases hx : o x <;> rw [hx] at c1 c2
    · refine (dn.two (d := k * h) (calls_none _) ?_ (by omega)).imp fun r m ⟨i, ⟨T', hT', e⟩, l'⟩ => ih _ (c2 _) hT' e l'
      rintro (y | z) <;> simp [hx]
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' c1
      obtain ⟨w, pl, e⟩ := hW x s hx
      have few : Law.Calls (fun _ => true) (W.answer x s) k := e ▸ Law.calls_map.2 (pl.calls_any _)
      exact (dn.two (d := k * h) few (fun _ _ => .inr rfl) (by simp [Nat.mul_add] at l; omega)).imp
        fun r m ⟨i, ⟨T', hT', e⟩, l'⟩ => ih _ (c2 _) hT' e (by simpa using l')
  | layer sl f t ih =>
    rw [Tree.serve, shadow_tag_layer]
    refine along_bind.2 (along_tagged ?_)
    have m := mine_marked (N := N) hg (Live.marked_every fun x => Live.of_plain (ht.1 x)) hT u
    rw [serve_every (fun x => stays_plain hW (ht.1 x)), Law.map_eq, along_bind] at m
    exact Along.imp m fun v i ⟨⟨T', hT', e⟩, e'⟩ => e' ▸ ih ht.2.2.2 hT' e l
theorem under : Under := by
  intro I Q G α σ R RG A W o a c j k q d h n i g host s hA fit hg hh y hy
  have := count_le (L := fun y : Bool × (G ⊕ W.Z) => On g y.2) ?_
    (along_serve fit.1 hg (hA.2 i) (fun _ _ e => by cases e) (W.mine_iff.1 fit.2) le_rfl) s 0 y hy
  · simpa using this
  · rintro ⟨b, x | z⟩ t r hr
    exacts [trivial, hh z t r hr]
end Quantum.Log
