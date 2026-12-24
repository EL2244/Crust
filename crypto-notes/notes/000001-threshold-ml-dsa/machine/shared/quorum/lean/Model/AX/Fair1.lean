import Model.SK.Fair
import Model.AX.Stmt
namespace E2E.AX.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {α β : Type} {cd : Codec} {m : Prop} {md : Bool}

abbrev BH (K : Kem1) := List (BQ K × BA K)
/-- The family with the claimed parties, the corrupted parties with a key, and all parties with a key. -/
structure Cx where
  V : Setup
  gone : List Party
  met : List Party
variable {X : Cx}
def TidyQ (X : Cx) : BQ K → Prop
  | .enc _ tk _ j p => (X.V.par tk.1).C j = false ∧ p = partyAt tk.1 j ∧ p ∈ X.met
  | .encTo _ tk _ j _ => (X.V.par tk.1).C j = true
  | _ => True
def Up (X : Cx) (h : BH K) (k : Nat) : Prop := ∀ p ∈ X.gone, root h k ≠ some p
def Loc (cd : Codec) (X : Cx) (h : BH K) : BQ K → Prop
  | .enc sv tk i j p => kindAt h sv = some .sv ∧ TidyQ X (K := K) (.enc sv tk i j p) ∧ Up X h sv
  | .encTo sv tk i j e => kindAt h sv = some .sv ∧ K.ok e = true ∧ TidyQ X (.encTo sv tk i j e) ∧ Up X h sv
  | .hedge p => p ∉ X.gone
  | .dec p _ => p ∉ X.gone
  | .derive k c => Fair cd h (.derive k c) ∧ Up X h k
  | .eval k c => Fair cd h (.eval k c) ∧ (c.kind = some .dr → Up X h k)
  | .pair a b i j cx lo hi => Fair cd h (.pair a b i j cx lo hi) ∧ Tied h (.pair a b i j cx lo hi)
  | .ro c => Tied h (.ro c)
  | q => Fair cd h q
/-- isKem, or twice isUse. -/
def ke (md : Bool) : BQ K → Nat
  | .enc .. => if md then 0 else 2 | .encTo .. => if md then 1 else 0 | .dec .. => if md then 1 else 2 | .pair .. => if md then 1 else 0 | _ => 0
def FB (cd : Codec) (X : Cx) (m : Prop) (md : Bool) (post : BH K → α → Prop) : BP K α → BH K → Nat → Nat → Nat → Prop
  | .ret x, h, _, _, _ => post h x
  | .ask q k, h, e, c, g => (m → Loc cd X h q) ∧ (¬ m → ke md q ≤ e ∧ q.isCheck ≤ c ∧ gc md q ≤ g) ∧
      ∀ a, (m → F.Ans h a) → FB cd X m md post (k a) ((q, a) :: h) (e - ke md q) (c - q.isCheck) (g - gc md q)
  | .coin d k, h, e, c, g => ∀ b, d.Supp b → FB cd X m md post (k b) h e c g
def Tidy (X : Cx) (h : BH K) : Prop := ∀ q a, (q, a) ∈ h → TidyQ X q
theorem Tidy.cons {h : BH K} {q} (t : Tidy X h) (l : Loc cd X h q) (a : BA K) : Tidy X ((q, a) :: h) := fun q' a' x => by
  rcases List.mem_cons.1 x with x | x
  · cases x
    cases q <;> first | trivial | exact l.2.1 | exact l.2.2.1
  · exact t _ _ x
theorem C_at (U : Setup) (hd : Head) (j : Id) : (U.par hd).C j = (U.com (partyAt hd j).1).bad (partyAt hd j).2 := by
  unfold partyAt; show dite _ _ _ = _; split <;> rfl
theorem Tidy.fair {h : BH K} {q} (t : Tidy X h) (l : Loc cd X h q) : Fair cd h q ∧ Tied h q ∧
    ∀ p ∈ X.gone, q ≠ .hedge p ∧ (∀ c, q ≠ .dec p c) ∧ ∀ n, under q = some n → root h n ≠ some p := by
  cases q with
  | enc sv tk i j p =>
    exact ⟨⟨l.1, fun _ _ _ x _ => Bool.noConfusion ((show _ = true from t _ _ x).symm.trans l.2.1.1), fun _ _ _ x _ =>
      (show _ ∧ _ ∧ _ from t _ _ x).2.1.trans l.2.1.2.1.symm⟩, l.2.1.2.1, fun p y => ⟨nofun, nofun, fun _ e => by cases e; exact l.2.2 p y⟩⟩
  | encTo sv tk i j e =>
    refine ⟨⟨l.1, l.2.1, fun _ _ _ x _ => Bool.noConfusion ((show _ = true from l.2.2.1).symm.trans (show _ ∧ _ from t _ _ x).1)⟩,
      fun _ _ _ _ _ _ x z => ?_, fun p y => ⟨nofun, nofun, fun _ e => by cases e; exact l.2.2.2 p y⟩⟩
    have a : _ ∧ _ ∧ _ := t _ _ x
    have b : _ = true := l.2.2.1
    rw [C_at, ← z, a.2.1, ← C_at, a.1] at b; cases b
  | hedge p => exact ⟨trivial, trivial, fun p y => ⟨fun e => by cases e; exact l y, nofun, nofun⟩⟩
  | dec p c => exact ⟨trivial, trivial, fun p y => ⟨nofun, fun _ e => by cases e; exact l y, nofun⟩⟩
  | derive k c => exact ⟨l.1, trivial, fun p y => ⟨nofun, nofun, fun _ e => by cases e; exact l.2 p y⟩⟩
  | eval k c => exact ⟨l.1, trivial, fun p y => ⟨nofun, nofun, fun _ e => by cases c <;> cases e; exact l.2 rfl p y⟩⟩
  | pair => exact ⟨l.1, l.2, fun _ _ => ⟨nofun, nofun, nofun⟩⟩
  | ro c => exact ⟨trivial, l, fun _ _ => ⟨nofun, nofun, nofun⟩⟩
  | _ => exact ⟨l, trivial, fun _ _ => ⟨nofun, nofun, nofun⟩⟩
theorem chain_up {l t : List (BQ K)} : ∀ {f f' n x}, chain l f n = some x → f ≤ f' → chain (l ++ t) f' n = some x
  | 0, _, _, _, h, _ => nomatch h
  | _ + 1, 0, _, _, _, c => nomatch c
  | f + 1, f' + 1, n, x, h, c => by
    unfold chain at h ⊢
    split at h
    · next e => rw [at_app e]; exact h
    · next e =>
      obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 h
      rw [at_app e]; dsimp only; rw [chain_up a (by omega)]; exact congrArg some b
    · cases h
/-- The handle k descends from the hedge of p in fewer than d steps. -/
def Rt (m : Prop) (h : BH K) (d k : Nat) (p : Party) : Prop := m → ∃ l, chain (makers h) d k = some (p, l)
theorem Rt.ext {h h' : BH K} {d k p} (a : Rt m h d k p) (e : Ext h h') : Rt m h' d k p := fun hm =>
  let ⟨_, z⟩ := e.mk; (a hm).imp fun _ y => z ▸ chain_up y (Nat.le_refl _)
theorem Rt.root {h : BH K} {d k p} (a : Rt m h d k p) (hm : m) (hd : d ≤ 4 := by omega) : root h k = some p := by
  obtain ⟨l, y⟩ := a hm
  have := chain_up (t := []) y hd
  rw [List.append_nil] at this; unfold AK.root; rw [this]; rfl
theorem Rt.up {h : BH K} {d k p} (a : Rt m h d k p) (u : p ∉ X.gone) (hm : m) (hd : d ≤ 4 := by omega) : Up X h k := fun _ y e =>
  u (Option.some.inj ((a.root hm hd).symm.trans e) ▸ y)
theorem up_pair {h : BH K} {k} (a : kindAt h k = some .pair) : Up X h k := fun p _ e => by
  unfold AK.root chain at e; unfold kindAt at a
  split at e
  · next z => rw [z] at a; cases a
  · next c z => rw [z] at a; cases c <;> cases a
  · cases e

theorem FB.mono {p : BH K → α → Prop} {T : BP K α} {h e c g e' c' g'} (H : FB cd X m md p T h e c g)
    (le : ¬ m → e ≤ e' ∧ c ≤ c' ∧ g ≤ g') : FB cd X m md p T h e' c' g' := by
  induction T generalizing h e c g e' c' g' with
  | ret x => exact H
  | ask q k ih =>
    exact ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega,
      fun a ha => ih a (H.2.2 a ha) fun n => by have := le n; omega⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) le
theorem FB.fail {p : BH K → α → Prop} {h e c g} : FB cd X m md p (Prog.fail : BP K α) h e c g := fun b _ => b.elim
theorem FB.bind {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → BP K β} {h e c g E C G}
    (H : FB cd X m md p T h e c g) (hf : ∀ h' x, Ext h h' → p h' x → FB cd X m md p' (f x) h' (E - e) (C - c) (G - g))
    (le : ¬ m → e ≤ E ∧ c ≤ C ∧ g ≤ G := by omega) : FB cd X m md p' (T.bind f) h E C G := by
  induction T generalizing h e c g E C G with
  | ret x => exact (hf h x (.refl h) H).mono fun _ => by omega
  | ask q k ih =>
    refine ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega, fun a ha => ?_⟩
    refine ih a (H.2.2 a ha) (fun h' x x1 x2 => (hf h' x ((Ext.cons _ h).trans x1) x2).mono fun n => ?_) fun n => ?_
    · have := H.2.1 n; have := le n; omega
    · have := le n; omega
  | coin d k ih => exact fun b hb => ih b (H b hb) hf le
theorem FB.map {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → β} {h e c g}
    (H : FB cd X m md p T h e c g) (hf : ∀ h' x, Ext h h' → p h' x → p' h' (f x)) : FB cd X m md p' (T.map f) h e c g :=
  H.bind (f := fun x => .ret (f x)) hf
theorem FB.imp {p p' : BH K → α → Prop} {T : BP K α} {h e c g} (H : FB cd X m md p T h e c g)
    (hf : ∀ h' x, Ext h h' → p h' x → p' h' x) : FB cd X m md p' T h e c g := by
  induction T generalizing h e c g with
  | ret x => exact hf h x (.refl h) H
  | ask q k ih => exact ⟨H.1, H.2.1, fun a ha => ih a (H.2.2 a ha) fun h' x e => hf h' x ((Ext.cons _ h).trans e)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) hf
theorem fb_ite {p : BH K → α → Prop} {c : Prop} [Decidable c] {a b : BP K α} {h E C G} (ha : c → FB cd X m md p a h E C G)
    (hb : ¬ c → FB cd X m md p b h E C G) : FB cd X m md p (if c then a else b) h E C G := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem FB.each {γ : Type} {f : γ → BP K β} {Q : γ → BH K → β → Prop} {e c g : Nat}
    (mono : ∀ a h h' b, Q a h b → Ext h h' → Q a h' b) {l : List γ} {L : Nat} (hl : l.length ≤ L) {h : BH K}
    (H : ∀ h', Ext h h' → ∀ a ∈ l, FB cd X m md (Q a) (f a) h' e c g) :
    FB cd X m md (fun h' bs => bs.length = l.length ∧ (∀ b ∈ bs, ∃ a ∈ l, Q a h' b) ∧ ∀ a ∈ l, ∃ b ∈ bs, Q a h' b)
      (each f l) h (L * e) (L * c) (L * g) := by
  induction l generalizing L h with
  | nil => exact ⟨rfl, fun _ x => (nomatch x), fun _ x => (nomatch x)⟩
  | cons a l ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hl; omega⟩
    refine (H h (.refl h) a List.mem_cons_self).bind (fun h' b x1 x2 => ?_) fun _ => by simp only [Nat.succ_mul]; omega
    refine ((ih (L := L) (by simpa using hl) fun h2 y a' ha' => H h2 (x1.trans y) a' (List.mem_cons_of_mem _ ha')).map
      fun h2 bs y z => ⟨by simp [z.1], fun b' hb' => ?_, fun a' ha' => ?_⟩).mono fun _ => by simp only [Nat.succ_mul]; omega
    · rcases List.mem_cons.1 hb' with r | r
      · exact ⟨a, List.mem_cons_self, r ▸ mono _ _ _ _ x2 y⟩
      · let ⟨a', u, v⟩ := z.2.1 b' r; exact ⟨a', List.mem_cons_of_mem _ u, v⟩
    · rcases List.mem_cons.1 ha' with r | r
      · exact ⟨b, List.mem_cons_self, r ▸ mono _ _ _ _ x2 y⟩
      · let ⟨b', u, v⟩ := z.2.2 a' r; exact ⟨b', List.mem_cons_of_mem _ u, v⟩
theorem FB.each' {γ : Type} {f : γ → BP K β} {e c g : Nat} {l : List γ} {L : Nat} (hl : l.length ≤ L) {h : BH K}
    (H : ∀ h', Ext h h' → ∀ a ∈ l, FB cd X m md (fun _ _ => True) (f a) h' e c g) :
    FB cd X m md (fun _ _ => True) (RO.each f l) h (L * e) (L * c) (L * g) :=
  (FB.each (Q := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) hl H).imp fun _ _ _ _ => trivial

section
variable {h : BH K} {q : BQ K} (hq : m → Loc cd X h q)
include hq
theorem fb_getY : FB cd X m md (fun _ _ => True) (getY q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBig : FB cd X m md (fun _ _ => True) (getBig q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBit : FB cd X m md (fun _ _ => True) (getBit q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBytes : FB cd X m md (fun _ _ => True) (getBytes q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getH : FB cd X m md (fun h' n => Mk m h' n q ∧ (q, .h n) ∈ h') (getH q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a ha => by
    cases a <;> first | exact FB.fail | skip
    exact ⟨fun hm => by
      show (makers h ++ [q])[_]? = _
      rw [show _ = (makers h).length from ha hm]; simp, List.mem_cons_self⟩⟩
theorem fb_getCt : FB cd X m md (fun h' r => Mk m h' r.2 q ∧ (q, .ct r.1 r.2) ∈ h') (getCt q) h (ke md q) q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a ha => by
    cases a <;> first | exact FB.fail | skip
    exact ⟨fun hm => by
      show (makers h ++ [q])[_]? = _
      rw [show _ = (makers h).length from ha hm]; simp, List.mem_cons_self⟩⟩
end
theorem fb_getEk {h : BH K} (p : Party) : FB cd X m md (fun _ _ => True) (getEk p) h 0 0 1 :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_ro {h : BH K} (c : Call K) (t : Tied h (.ro c) := by trivial) : FB cd X m md (fun _ _ => True) (getBig (.ro c)) h 0 0 1 :=
  fb_getBig (q := .ro c) fun _ => t
theorem fb_hashM {h : BH K} (c : PCall) : FB cd X m md (fun h' y => ∃ z : Big, (.ro (.pub c), .big z) ∈ h' ∧ y = z.y) (hashP c) h 0 0 1 :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun a _ => by
    cases a <;> first | exact ⟨_, List.mem_cons_self, rfl⟩ | exact fun b _ => b.elim⟩
theorem fb_hashP {h : BH K} (c : PCall) : FB cd X m md (fun _ _ => True) (hashP c) h 0 0 1 :=
  (fb_ro _).map fun _ _ _ _ => trivial
theorem fb_liftB {h : BH K} (T : Prog Bytes Y α) : FB cd X m md (fun _ _ => True) (liftB T) h 0 0 0 := by
  induction T generalizing h with
  | ret x => trivial
  | ask x k ih =>
    exact FB.bind (e := 0) (c := 0) (g := 0) (fb_getY (q := .hash x) fun _ => trivial) fun _ y _ _ => ih y
  | coin d k ih => exact fun b _ => ih b
theorem fb_note {h : BH K} (y : Y) : FB cd X m md (fun _ _ => True) (note y) h 0 0 1 :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun _ _ => trivial⟩

end E2E.AX.F
