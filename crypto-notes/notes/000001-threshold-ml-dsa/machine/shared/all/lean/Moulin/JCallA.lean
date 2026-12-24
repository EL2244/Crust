import Moulin.JRelDef
import Moulin.JBase
import Lang.Eval
/-! A small logic for programs over the store, under a fixed oracle. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {α β γ : Type} {b b' b'' : BK}

theorem via_bind' {Q A Q' A' τ : Type} (st : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ) :
    (T.bind k).via st t = (T.via st t).bind fun r => (k r.1).via st r.2 := by
  induction T generalizing t with
  | ret x => rfl
  | ask q f ih => simp only [Prog.bind, Prog.via, bind_assoc']; congr; funext r; exact ih _ _
  | coin d f ih => simp only [Prog.bind, Prog.via]; congr; funext x; exact ih _ _

/-- The store grows, and keys and counts stay. -/
structure Grows (b b' : BK) : Prop where
  ext : Ext b b'
  keys : b'.2 = b.2
  cnt : b'.1.cnt = b.1.cnt
theorem Ext.refl (b : BK) : Ext b b := ⟨List.prefix_refl _, fun _ _ h => h, fun _ _ h => h⟩
theorem Ext.trans (h : Ext b b') (h' : Ext b' b'') : Ext b b'' :=
  ⟨h.vals.trans h'.vals, fun c x e => h'.ro c x (h.ro c x e), fun c x e => h'.keys c x (h.keys c x e)⟩
theorem Grows.refl (b : BK) : Grows b b := ⟨.refl b, rfl, rfl⟩
theorem Grows.trans (h : Grows b b') (h' : Grows b' b'') : Grows b b'' := ⟨h.ext.trans h'.ext, h'.keys.trans h.keys, h'.cnt.trans h.cnt⟩
theorem At.ext {n : Nat} {x : Bytes} (a : At b n x) (h : Ext b b') : At b' n x := by
  obtain ⟨l, e⟩ := h.vals
  unfold At at a ⊢
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
theorem At.val {n : Nat} {x : Bytes} (a : At b n x) : b.1.val n = x := by
  unfold At at a; unfold BSt.val; rw [List.getD_eq_getElem?_getD, a]; rfl
theorem At.lt {n : Nat} {x : Bytes} (a : At b n x) : n < b.1.vals.length := (List.getElem?_eq_some_iff.1 a).1
theorem At.of_lt {n : Nat} (h : n < b.1.vals.length) : At b n (b.1.val n) := by
  unfold At BSt.val; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem Ext.lt (h : Ext b b') {n : Nat} (a : n < b.1.vals.length) : n < b'.1.vals.length := Nat.lt_of_lt_of_le a h.vals.length_le
theorem Ext.val (h : Ext b b') {n : Nat} (a : n < b.1.vals.length) : b'.1.val n = b.1.val n := ((At.of_lt a).ext h).val

theorem look_keep {X A : Type} (τ : Table X A) (x y : X) (a : A) :
    look (keep τ x a) y = if look τ x = none ∧ x = y then some a else look τ y := by
  unfold keep
  by_cases h : look τ x = none
  · rw [if_pos h]; simp only [look, h, true_and]
  · rw [if_neg h, if_neg fun c => h c.1]
/-- The store after the call c. -/
noncomputable def noted (Ω : Pt → Big) (b : BK) (c : RCall) : BK := ({ b.1 with ro := keep b.1.ro c (Ω (.ro c)) }, b.2)
def pushed (b : BK) (v : Bytes) : BK := ({ b.1 with vals := b.1.vals ++ [v] }, b.2)
theorem grows_noted (c : RCall) : Grows b (noted Ω b c) := ⟨⟨List.prefix_refl _, fun y x e => by
  show look (keep _ _ _) _ = _
  rw [look_keep, if_neg fun h => by rw [h.2, e] at h; exact nomatch h.1]; exact e, fun _ _ h => h⟩, rfl, rfl⟩
theorem Good.noted (h : Good Ω b) (c : RCall) : Good Ω (noted Ω b c) := ⟨fun y x e => by
  replace e : look (keep _ _ _) _ = _ := e
  rw [look_keep] at e
  split at e
  · next d => cases e; rw [d.2]
  · exact h.ro y x e, h.keys⟩
theorem look_noted (h : Good Ω b) (c : RCall) : look (noted Ω b c).1.ro c = some (Ω (.ro c)) := by
  show look (keep _ _ _) _ = _
  rw [look_keep]
  cases e : look b.1.ro c with
  | none => simp
  | some x => rw [if_neg fun d => nomatch d.1]; exact congrArg some (h.ro c x e)
theorem grows_pushed (v : Bytes) : Grows b (pushed b v) := ⟨⟨List.prefix_append .., fun _ _ h => h, fun _ _ h => h⟩, rfl, rfl⟩
theorem Good.pushed (h : Good Ω b) (v : Bytes) : Good Ω (pushed b v) := ⟨h.ro, h.keys⟩
theorem at_pushed (v : Bytes) : At (pushed b v) b.1.vals.length v := List.getElem?_concat_length

/-- From the store b, T gives a value and a store with Q. -/
def Yields (L : Lim) (Ω : Pt → Big) (T : BP K α) (b : BK) (Q : α → BK → Prop) : Prop :=
  Good Ω b → ∃ a b', Gives Ω (T.via (boxP codec L.k L.r) b) (a, b') ∧ Grows b b' ∧ Good Ω b' ∧ Q a b'
/-- T gives the value a. -/
abbrev Val (L : Lim) (Ω : Pt → Big) (T : BP K α) (b : BK) (a : α) : Prop := Yields L Ω T b fun x _ => x = a
namespace Yields
variable {T : BP K α} {P Q : α → BK → Prop}
theorem ret {a : α} (h : Q a b) : Yields L Ω (.ret a) b Q := fun g => ⟨a, b, rfl, .refl b, g, h⟩
theorem mono (h : Yields L Ω T b P) (hq : ∀ a b', Grows b b' → P a b' → Q a b') : Yields L Ω T b Q := fun g =>
  let ⟨a, b', h1, h2, h3, h4⟩ := h g; ⟨a, b', h1, h2, h3, hq a b' h2 h4⟩
theorem bind {f : α → BP K β} {Q : β → BK → Prop} (h : Yields L Ω T b P)
    (hf : ∀ a b', Grows b b' → P a b' → Yields L Ω (f a) b' Q) : Yields L Ω (T.bind f) b Q := fun g => by
  obtain ⟨a, b', h1, h2, h3, h4⟩ := h g
  obtain ⟨c, b'', k1, k2, k3, k4⟩ := hf a b' h2 h4 h3
  exact ⟨c, b'', by rw [via_bind']; exact h1.bind k1, h2.trans k2, k3, k4⟩
theorem bindv {f : α → BP K β} {Q : β → BK → Prop} {a : α} (h : Val L Ω T b a)
    (hf : ∀ b', Grows b b' → Yields L Ω (f a) b' Q) : Yields L Ω (T.bind f) b Q :=
  h.bind fun _ b' g e => e ▸ hf b' g
theorem map {f : α → β} {Q : β → BK → Prop} (h : Yields L Ω T b P) (hf : ∀ a b', Grows b b' → P a b' → Q (f a) b') :
    Yields L Ω (T.map f) b Q := h.bind fun a b' g e => ret (hf a b' g e)
theorem mapv {f : α → β} {a : α} (h : Val L Ω T b a) : Val L Ω (T.map f) b (f a) := h.map fun _ _ _ e => congrArg f e
theorem of (a : α) (b' : BK) (h : Gives Ω (T.via (boxP codec L.k L.r) b) (a, b')) (g : Grows b b') (k : Good Ω b → Good Ω b')
    (q : Good Ω b → Q a b') : Yields L Ω T b Q := fun x => ⟨a, b', h, g, k x, q x⟩
/-- A list of results, seen through vw; In keeps what is seen. -/
theorem each {f : α → BP K β} {In : BK → β → Prop} {vw : BK → β → γ} {g : α → γ}
    (st : ∀ b b' y, Ext b b' → In b y → In b' y ∧ vw b' y = vw b y) (l : List α)
    (hf : ∀ x ∈ l, ∀ b', Grows b b' → Yields L Ω (f x) b' fun y b'' => In b'' y ∧ vw b'' y = g x) :
    Yields L Ω (RO.each f l) b fun ys b' => (∀ y ∈ ys, In b' y) ∧ ys.map (vw b') = l.map g := by
  induction l generalizing b with
  | nil => exact ret ⟨nofun, rfl⟩
  | cons a l ih =>
    refine (hf a List.mem_cons_self b (.refl b)).bind fun y b1 g1 h1 => ?_
    refine (ih fun x hx b' g' => hf x (List.mem_cons_of_mem _ hx) b' (g1.trans g')).map fun ys b2 g2 h2 => ?_
    have k := st b1 b2 y g2.ext h1.1
    exact ⟨List.forall_mem_cons.2 ⟨k.1, h2.1⟩, by rw [List.map_cons, List.map_cons, k.2, h1.2, h2.2]⟩
theorem eachv {f : α → BP K β} {g : α → β} (l : List α) (hf : ∀ x ∈ l, ∀ b', Grows b b' → Val L Ω (f x) b' (g x)) :
    Val L Ω (RO.each f l) b (l.map g) :=
  (each (In := fun _ _ => True) (vw := fun _ y => y) (fun _ _ _ _ _ => ⟨trivial, rfl⟩) l fun x hx b' g' =>
    (hf x hx b' g').mono fun _ _ _ e => ⟨trivial, e⟩).mono fun _ _ _ e => (List.map_id' _).symm.trans e.2
/-- A list of handles, and a list of places with handles. -/
theorem eachh {f : α → BP K Nat} {g : α → Bytes} (l : List α)
    (hf : ∀ x ∈ l, ∀ b', Grows b b' → Yields L Ω (f x) b' fun y b'' => At b'' y (g x)) :
    Yields L Ω (RO.each f l) b fun ys b' => (∀ y ∈ ys, y < b'.1.vals.length) ∧ ys.map b'.1.val = l.map g :=
  each (In := fun b y => y < b.1.vals.length) (vw := fun b y => b.1.val y) (fun _ _ _ e h => ⟨e.lt h, e.val h⟩) l fun x hx b' g' =>
    (hf x hx b' g').mono fun _ _ _ e => ⟨e.lt, e.val⟩
theorem eachp {f : α → BP K (γ × Nat)} {g : α → γ × Bytes} (l : List α)
    (hf : ∀ x ∈ l, ∀ b', Grows b b' → Yields L Ω (f x) b' fun y b'' => y.1 = (g x).1 ∧ At b'' y.2 (g x).2) :
    Yields L Ω (RO.each f l) b fun ys b' => (∀ y ∈ ys, y.2 < b'.1.vals.length) ∧ ys.map (fun y => (y.1, b'.1.val y.2)) = l.map g :=
  each (In := fun b y => y.2 < b.1.vals.length) (vw := fun b y => (y.1, b.1.val y.2))
    (fun _ _ _ e h => ⟨e.lt h, by simp only [e.val h]⟩) l fun x hx b' g' =>
    (hf x hx b' g').mono fun _ _ _ e => ⟨e.2.lt, Prod.ext e.1 e.2.val⟩
end Yields

theorem y_ro (c : RCall) : Yields L Ω (getBig (.ro c)) b fun x b' => x = Ω (.ro c) ∧ look b'.1.ro c = some x :=
  .of _ (noted Ω b c) rfl (grows_noted c) (·.noted c) fun g => ⟨rfl, look_noted g c⟩
theorem v_ro (c : RCall) : Val L Ω (getBig (.ro c)) b ((opsOf Ω E).ro c) := (y_ro c).mono fun _ _ _ e => e.1
theorem v_hashP (c : PCall) : Val L Ω (hashP c) b (pubH (opsOf Ω E) c) := (v_ro (E := E) _).mapv
theorem y_hashP (c : PCall) : Yields L Ω (hashP c) b fun y b' => y = pubH (opsOf Ω E) c ∧ ∃ x, look b'.1.ro (.pub c) = some x ∧ x.y = y :=
  (y_ro _).map fun _ _ _ e => ⟨congrArg Big.y e.1, _, e.2, rfl⟩
theorem y_eval {h : Nat} {k : Bytes} (a : At b h k) (c : KCall K) :
    Yields L Ω (getBig (.eval h c)) b fun x b' => x = Ω (.ro (.key k c)) ∧ look b'.1.ro (.key k c) = some x := by
  obtain rfl := a.val
  exact .of _ (noted Ω b _) rfl (grows_noted _) (·.noted _) fun g => ⟨rfl, look_noted g _⟩
theorem v_eval {h : Nat} {k : Bytes} (a : At b h k) (c : KCall K) : Val L Ω (getBig (.eval h c)) b ((opsOf Ω E).ro (.key k c)) :=
  (y_eval a c).mono fun _ _ _ e => e.1
theorem v_check {h : Nat} {k : Bytes} (a : At b h k) (c : KCall K) (n : Nat) (tag : Bytes) :
    Val L Ω (getBit (.check h c n tag)) b (decide (tag = ((opsOf Ω E).ro (.key k c)).take n)) := by
  obtain rfl := a.val
  exact .of _ (noted Ω b _) rfl (grows_noted _) (·.noted _) fun _ => rfl
theorem v_sum {h : Nat} {k : Bytes} (a : At b h k) (x : Bytes) : Val L Ω (getBit (.sum h x)) b (decide (x = k)) := by
  obtain rfl := a.val
  exact .of _ b rfl (.refl b) id fun _ => rfl
theorem y_derive {h : Nat} {k : Bytes} (a : At b h k) (c : KCall K) : Yields L Ω (getH (.derive h c)) b fun y b' =>
    At b' y (derive (opsOf Ω E) k c) ∧ look b'.1.ro (.key k c) = some (Ω (.ro (.key k c))) := by
  obtain rfl := a.val
  exact .of _ (pushed (noted Ω b _) _) rfl ((grows_noted _).trans (grows_pushed _)) (fun g => (g.noted _).pushed _)
    fun g => ⟨at_pushed (b := noted Ω b _) _, look_noted g _⟩
theorem y_dec {p : Party} {e dk : Bytes} (a : b.2.keys p = some (e, dk)) (ct : Bytes) :
    Yields L Ω (getH (.dec p ct)) b fun y b' => At b' y (bytesOf (K.dec dk ct)) := by
  refine .of _ (pushed b _) ?_ (grows_pushed _) (·.pushed _) fun _ => at_pushed _
  simp only [getH, Prog.via, boxP, keyP, a]; rfl
theorem y_pair {h h' : Nat} {k k' : Bytes} (a : At b h k) (a' : At b h' k') (i j : Place) (cx : Nat ⊕ Y) (l u : Bytes) :
    Yields L Ω (getH (.pair h h' i j cx l u)) b fun y b' => At b' y (pairKey (opsOf Ω E) k k' i j cx l u) := by
  obtain rfl := a.val
  obtain rfl := a'.val
  exact .of _ (pushed (noted Ω (noted Ω b _) _) _) rfl ((grows_noted _).trans ((grows_noted _).trans (grows_pushed _)))
    (fun g => ((g.noted _).noted _).pushed _) fun _ => at_pushed (b := noted Ω (noted Ω b _) _) _
theorem v_note (y : Y) : Val L Ω (note y) b () := .of _ b rfl (.refl b) id fun _ => rfl
theorem v_getY (x : Bytes) : Val L Ω (getY (.hash x)) b ((opsOf Ω E).H x) :=
  .of _ ({ b.1 with τ := keep b.1.τ x (Ω (.h x)).y }, b.2) rfl ⟨⟨List.prefix_refl _, fun _ _ h => h, fun _ _ h => h⟩, rfl, rfl⟩
    (fun g => ⟨g.ro, g.keys⟩) fun _ => rfl
theorem v_liftB [Inhabited α] {T : Prog Bytes Y α} (h : NoCoin T) : Val L Ω (liftB T) b (evalH (opsOf Ω E).H T) := by
  induction T generalizing b with
  | ret x => exact .ret rfl
  | ask x k ih => exact (v_getY (E := E) x).bindv fun _ _ => ih _ (h _)
  | coin d k ih => exact h.elim
theorem tagsP_gives (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) (g : Good Ω b) :
    ∃ b', Grows b b' ∧ Good Ω b' ∧ b'.1.vals = b.1.vals ∧ ∀ (f : BK → List Bytes → PP α) (r : α),
      Gives Ω (f b' (l.map fun x => derive (opsOf Ω E) (b.1.val x.2) (.vtag x.1 i th w))) r → Gives Ω (tagsP th i w l b f) r := by
  induction l generalizing b with
  | nil => exact ⟨b, .refl b, g, rfl, fun _ _ h => h⟩
  | cons x l ih =>
    obtain ⟨b', h1, h2, h3, h4⟩ := ih (g.noted (.key (b.1.val x.2) (.vtag x.1 i th w)))
    exact ⟨b', (grows_noted _).trans h1, h2, h3, fun f r h => h4 (fun s r => f s (_ :: r)) r h⟩
theorem y_vkey (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) : Yields L Ω (getH (.vkey th i w l)) b fun y b' =>
    At b' y (sumOf (l.map fun x => derive (opsOf Ω E) (b.1.val x.2) (.vtag x.1 i th w))) := fun g => by
  obtain ⟨b', h1, h2, h3, h4⟩ := tagsP_gives (E := E) (α := BA K × BK) th i w l g
  exact ⟨_, pushed b' _, Gives.bind (h4 _ _ rfl) rfl, h1.trans (grows_pushed _), h2.pushed _, at_pushed _⟩
theorem v_seal {sk : Nat} {k : Bytes} (a : At b sk k) (th : Y) (i : Place) (w : Wt) (m : Inner) (hs : List Nat) :
    Val L Ω (getBytes (.seal sk th i w m hs)) b (xorB (plain m (hs.map b.1.val))
      (((opsOf Ω E).ro (.key k (.stream th i w))).take (plain m (hs.map b.1.val)).length)) := by
  obtain rfl := a.val
  exact .of _ (noted Ω b _) rfl (grows_noted _) (·.noted _) fun _ => rfl
theorem Yields.run {T : BP K α} {Q : α → BK → Prop} (h : Yields L Ω T b Q) (g : Good Ω b) :
    ∃ a b', Gives Ω (T.via (boxP codec L.k L.r) b) (a, b') ∧ Grows b b' ∧ Good Ω b' ∧ Q a b' := h g
attribute [irreducible] Yields
end Threshold.Moulin
