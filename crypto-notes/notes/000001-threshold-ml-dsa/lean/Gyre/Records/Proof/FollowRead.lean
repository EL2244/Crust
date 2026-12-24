import Gyre.Records.Proof.FollowTr
/-! # What the simulator's reads return on whole tables -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type}

abbrev Whole (p : Setup) (π : Primitives) := (x : Index p π) → x.Out
abbrev Ocall (p : Setup) (π : Primitives) := Reshare.Move p ⊕ In p π ⊕ In p π
abbrev Oreply (p : Setup) (π : Primitives) : Ocall p π → Type := Two (fun _ => List Fq) (Two In.Out In.Out)
variable (g : Whole p π)
def gHash (x : HashIn p) : Ext Fq := g (.inr (.inl x))
def gPad (x : PadIn p) : Fq := g (.inr (.inr x))
def gPub (x : In p π) : x.Out := g (.inl (.inl x))
def gPriv (x : In p π) : x.Out := g (.inl (.inr x))
def ansG : (x : Ocall p π) → Oreply p π x
  | .inl (.hash x) => List.ofFn (gHash g x) | .inl (.pad x) => [gPad g x] | .inl _ => []
  | .inr (.inl x) => gPub g x | .inr (.inr x) => gPriv g x
/-- The calls that the ideal game answers from its tables, when `D` holds the parties that have disclosed. -/
def okT (D : Party p × Sid p → Prop) : Ocall p π → Prop
  | .inl (.hash _) => True
  | .inl (.pad x) => (x.2.2.2.2.1 ∈ p.C ∨ D (x.2.2.2.2.1, x.1)) ∨ (x.2.2.2.2.2 ∈ p.C ∨ D (x.2.2.2.2.2, x.1))
  | .inl _ => False
  | .inr _ => True
def Tri (D : Party p × Sid p → Prop) (c : Sim p π α) (s : Shadow p π) (post : α → Shadow p π → Prop) : Prop :=
  Path (okT D) (fun x r => r = ansG g x) (fun y => post y.1 y.2) (c s)
/-- Only the registry and the log have grown. -/
structure Grown (s s' : Shadow p π) : Prop where
  eq : s' = { s with entries := s'.entries, hashed := s'.hashed }
  entries : s.entries <+: s'.entries
  hashed : s.hashed <+: s'.hashed
  listed : Listed g s'
variable {g} {D : Party p × Sid p → Prop}
theorem Grown.refl {s : Shadow p π} (h : Listed g s) : Grown g s s := ⟨rfl, List.prefix_refl _, List.prefix_refl _, h⟩
theorem Grown.trans {a b c : Shadow p π} (h : Grown g a b) (h' : Grown g b c) : Grown g a c :=
  ⟨by rw [h'.eq, h.eq], h.entries.trans h'.entries, h.hashed.trans h'.hashed, h'.listed⟩
theorem Grown.dealer {a b : Shadow p π} (h : Grown g a b) : b.dealer = a.dealer := by rw [h.eq]; rfl
theorem Grown.known {a b : Shadow p π} (h : Grown g a b) : b.known = a.known := by rw [h.eq]
theorem Grown.state {a b : Shadow p π} (h : Grown g a b) : b.state = a.state := by rw [h.eq]
theorem Grown.wider {a b : Shadow p π} (h : Grown g a b) : Wider a b := ⟨h.entries, fun _ _ _ hx => by rw [h.dealer]; exact hx⟩
namespace Tri
variable {s : Shadow p π}
theorem pure {a : α} {post} (h : post a s) : Tri g D (pure a : Sim p π α) s post := h
theorem bind {c : Sim p π α} {f : α → Sim p π β} {mid post} (h : Tri g D c s mid) (hf : ∀ a u, mid a u → Tri g D (f a) u post) :
    Tri g D (c >>= f) s post := Path.bind h fun y hy => hf y.1 y.2 hy
theorem imp {c : Sim p π α} {a b} (h : Tri g D c s a) (i : ∀ x u, a x u → b x u) : Tri g D c s b := Path.imp h fun _ => i _ _
theorem map {c : Sim p π α} {f : α → β} {post} (h : Tri g D c s fun a u => post (f a) u) : Tri g D (f <$> c) s post := by
  rw [map_eq_pure_bind]; exact h.bind fun _ _ h => h
theorem get {f : Shadow p π → Sim p π β} {post} (h : Tri g D (f s) s post) : Tri g D (get >>= f) s post := h
theorem call {x : Ocall p π} (h : okT D x) :
    Tri g D (StateT.lift (call (R := Oreply p π) x) : Sim p π _) s fun a u => a = ansG g x ∧ u = s := ⟨h, fun _ e => ⟨e, rfl⟩⟩
theorem obind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} {mid post} (h : Tri g D c.run s mid)
    (hf : ∀ a u, mid (some a) u → Tri g D (f a).run u post) (hn : ∀ u, mid none u → post none u) : Tri g D (c >>= f).run s post := by
  refine bind (c := c.run) (f := fun o => match o with | some a => (f a).run | none => Pure.pure none) h fun a u m => ?_
  cases a with | none => exact hn u m | some a => exact hf a u m
theorem olift {c : Sim p π α} {post} (h : Tri g D c s fun a u => post (some a) u) :
    Tri g D (OptionT.lift c : OptionT (Sim p π) α).run s post := h.bind fun _ _ h => h
/-- A loop, with a relation `R` on states and a property of each result that later states keep. -/
theorem each {n : ℕ} {f : Fin n → Sim p π α} {R : Shadow p π → Shadow p π → Prop} {P : Fin n → α → Shadow p π → Prop}
    (tr : ∀ {a b c}, R a b → R b c → R a c) (keep : ∀ i a u v, P i a u → R u v → P i a v)
    (h : ∀ i u, R u u → Tri g D (f i) u fun a v => R u v ∧ R v v ∧ P i a v) (r : R s s) :
    Tri g D (each n f) s fun a v => R s v ∧ R v v ∧ ∀ i, P i (a i) v := by
  induction n generalizing s with
  | zero => exact ⟨r, r, fun i => i.elim0⟩
  | succ n ih =>
    exact (h 0 s r).bind fun a u m => (ih (P := fun i => P i.succ) (fun i => keep i.succ) (fun i => h i.succ) m.2.1).bind
      fun v w m' => ⟨tr m.1 m'.1, m'.2.1, Fin.cases (keep _ _ _ _ m.2.2 m'.1) m'.2.2⟩
theorem hidden (x : In p π) : Tri g D (hidden x) s fun a u => a = gPriv g x ∧ u = s := call (x := .inr (.inr x)) trivial
theorem idealG (x : HashIn p) : Tri g D (idealG x) s fun a u => a = gHash g x ∧ u = s :=
  map ((call (x := .inl (.hash x)) trivial).imp fun a u h => ⟨by
    rw [h.1]; funext k; simp only [ansG, Ext.read, zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp, h.2⟩)
def logged (s : Shadow p π) : In p π → Shadow p π
  | .kappa k sid i l => { s with hashed := s.hashed ++ [(k, sid, i, l, gPub g (.kappa k sid i l))] }
  | _ => s
theorem table (x : In p π) : Tri g D (table x) s fun a u => a = gPub g x ∧ u = logged (g := g) s x :=
  (call (x := .inr (.inl x)) trivial).bind fun a u h => by
    obtain ⟨rfl, rfl⟩ := h
    cases x <;> exact ⟨rfl, rfl⟩
theorem listed_mono {s s' : Shadow p π} (h : Listed g s) (e : s'.entries = s.entries) (l : s.hashed <+: s'.hashed) : Listed g s' :=
  fun n x hx => by
    obtain ⟨a, b, c⟩ := h n x (e ▸ hx)
    exact ⟨a, b, fun l' k hk => let ⟨u, w, hw, m⟩ := c l' k hk; ⟨u, w, hw, l.subset m⟩⟩
theorem grown_logged (h : Listed g s) (x : In p π) : Grown g s (logged (g := g) s x) := by
  cases x <;> first | exact .refl h | exact ⟨rfl, List.prefix_refl _, List.prefix_append .., listed_mono h rfl (List.prefix_append ..)⟩
theorem entry (h : Listed g s) {sid : Batch p π} {i : Party p} (hi : i ∈ p.C) (w : Wires p π) : Tri g D (entry sid i w) s fun e u =>
    Grown g s u ∧ u.hashed = s.hashed ∧ u.find sid i w = some e ∧ ((s.find sid i w).isSome → u = s) := by
  refine get ?_
  dsimp only; split
  · rename_i e he; exact ⟨.refl h, rfl, he, fun _ => rfl⟩
  · rename_i he
    have hn : s.find sid i w = none := by cases e : s.find sid i w; rfl; exact absurd e (he _)
    generalize hk : (fun l => if l ∈ p.C then none else (w l).bind fun a =>
      (s.hashed.find? fun y => y.2 = (sid, i, l, a.kappa)).map (·.1)) = keys
    refine bind (each (R := fun a b => a = b) (P := fun l (a : Rows p Fq) _ => a = match keys l, w l with
      | some k, some a => spread sid.rows (gPub g (.stream k sid i l)) + a.item
      | _, _ => if l = i then digits s.entries.length else 0) Eq.trans (fun _ _ _ _ h _ => h) (fun l u _ => ?_) rfl) fun v u m => ?_
    · rw [show (if l ∈ p.C then none else (w l).bind fun a =>
        (s.hashed.find? fun y => y.2 = (sid, i, l, a.kappa)).map (·.1)) = keys l from congrFun hk l]
      cases keys l with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some k => cases w l with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some a => exact map ((table _).imp fun a u h => ⟨h.2.symm, rfl, by rw [h.1]⟩)
    · obtain ⟨rfl, -, m⟩ := m
      refine ⟨⟨rfl, List.prefix_append .., List.prefix_refl _, fun n e he => ?_⟩, rfl, ?_, by simp [hn]⟩
      · by_cases c : n < s.entries.length
        · exact h n e (by rwa [List.getElem?_append_left c] at he)
        · rw [List.getElem?_append_right (by omega)] at he
          have h1 : n - s.entries.length = 0 := by have := (List.getElem?_eq_some_iff.1 he).1; simp at this; omega
          rw [h1] at he; cases he
          rw [show n = s.entries.length by omega]
          refine ⟨hi, m, fun l k hk' => ?_⟩
          subst hk; dsimp only at hk'; split at hk'
          · cases hk'
          · obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 hk'; obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
            have := List.find?_some hy; simp only [decide_eq_true_eq] at this
            exact ⟨‹_›, a, ha, this ▸ List.mem_of_find?_eq_some hy⟩
      · unfold Shadow.find at *; rw [List.find?_append, hn]; simp
/-- The result is the translation at the end, and nothing changes if the translation stood at the start. -/
def Gives (g : Whole p π) (s : Shadow p π) (tr : Shadow p π → Option α) (a : Option α) (u : Shadow p π) : Prop :=
  Grown g s u ∧ u.hashed = s.hashed ∧ a = tr u ∧ ((tr s).isSome → u = s)
theorem oeach {n : ℕ} {f : Fin n → OptionT (Sim p π) α} {tr : Fin n → Shadow p π → Option α}
    (keep : ∀ i a u v, tr i u = some a → Wider u v → tr i v = some a)
    (h : ∀ i u, Listed g u → Tri g D (f i).run u (Gives g u (tr i))) (r : Listed g s) :
    Tri g D (Common.each n f).run s fun a v => Grown g s v ∧ v.hashed = s.hashed ∧
      (∀ b ∈ a, ∀ i, tr i v = some (b i)) ∧ (a = none → ∃ i, tr i v = none) ∧ ((∀ i, (tr i s).isSome) → v = s) := by
  induction n generalizing s with
  | zero => exact ⟨.refl r, rfl, fun _ _ i => i.elim0, fun h => (by cases h), fun _ => rfl⟩
  | succ n ih =>
    refine obind (h 0 s r) (fun a u m => obind (ih (tr := fun i => tr i.succ) (fun i => keep i.succ)
      (fun i => h i.succ) m.1.listed) (fun v w m' => ?_) fun w m' => ?_) fun u m => ?_
    · refine ⟨m.1.trans m'.1, m'.2.1.trans m.2.1, fun b hb => ?_, fun h => (by cases h), fun h => ?_⟩
      · cases hb; exact Fin.cases (keep _ _ _ _ m.2.2.1.symm m'.1.wider) (m'.2.2.1 v rfl)
      · obtain rfl := m.2.2.2 (h 0); exact m'.2.2.2.2 fun i => h i.succ
    · refine ⟨m.1.trans m'.1, m'.2.1.trans m.2.1, fun b hb => (by cases hb), fun _ => (m'.2.2.2.1 rfl).elim fun i e => ⟨i.succ, e⟩, fun h => ?_⟩
      obtain rfl := m.2.2.2 (h 0); exact m'.2.2.2.2 fun i => h i.succ
    · exact ⟨m.1, m.2.1, fun b hb => (by cases hb), fun _ => ⟨0, m.2.2.1.symm⟩, fun h => m.2.2.2 (h 0)⟩
theorem view (h : Listed g s) (sid : Batch p π) (V : Script p π) : Tri g D (view sid V).run s (Gives g s (trView · sid V)) := by
  refine obind (oeach (tr := fun i u => (V.heads i).elim (some none) fun k => (trHead u sid i k).map some) (fun i a u v e w => ?_)
    (fun i u L => ?_) h) (fun a u m => ?_) fun u m => ?_
  · cases e' : V.heads i <;> simp only [e', Option.elim] at e ⊢
    · exact e
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e; rw [w.head hb]; rfl
  · cases V.heads i with
    | none => exact ⟨.refl L, rfl, rfl, fun _ => rfl⟩
    | some k =>
      dsimp only [Option.elim]; split
      · rename_i c
        exact obind (olift (post := fun e v => ∃ e' ∈ e, Grown g u v ∧ v.hashed = u.hashed ∧ v.find sid i k.wires = some e' ∧
            ((u.find sid i k.wires).isSome → v = u)) ((entry L c _).imp fun e v m => ⟨e, rfl, m⟩))
          (fun e v ⟨_, rfl, m⟩ => ⟨m.1, m.2.1, by simp [trHead, c, m.2.2.1], fun h => m.2.2.2 (by simpa [trHead, c] using h)⟩)
          fun v ⟨_, h, _⟩ => by cases h
      · rename_i c
        show Tri g D (OptionT.run (if ∃ x ∈ u.dealer sid i, x.2.2 = some k then _ else _)) u _
        split <;> rename_i c' <;> exact ⟨.refl L, rfl, by simp only [trHead, c, c', if_true, if_false]; rfl, fun _ => rfl⟩
  · have all : ∀ i, ∀ k ∈ V.heads i, trHead u sid i k = a i := fun i k e => by
      have := m.2.2.1 a rfl i; rw [e] at this; obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 this; rw [hb, e]
    refine ⟨m.1, m.2.1, ?_, fun h => m.2.2.2.2 fun i => ?_⟩
    · show some _ = trView u sid V
      unfold trView; rw [if_pos fun i k e => by
        have := m.2.2.1 a rfl i; rw [e] at this; obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 this; simp [hb]]
      congr 3; funext i
      cases e : V.heads i with
      | none => have := m.2.2.1 a rfl i; rw [e] at this; exact (Option.some.inj this).symm
      | some k => exact (all i k e).symm
    · change (trView s sid V).isSome at h; unfold trView at h; split at h
      · rename_i h'; cases e : V.heads i with
        | none => rfl
        | some k => simpa using h' i k e
      · cases h
  · refine ⟨m.1, m.2.1, ?_, fun h => m.2.2.2.2 fun i => ?_⟩
    · obtain ⟨i, e⟩ := m.2.2.2.1 rfl
      show none = trView u sid V
      unfold trView; rw [if_neg fun h' => ?_]
      cases e' : V.heads i with
      | none => simp [e'] at e
      | some k => have := h' i k e'; simp_all
    · change (trView s sid V).isSome at h; unfold trView at h; split at h
      · rename_i h'; cases e : V.heads i with
        | none => rfl
        | some k => simpa using h' i k e
      · cases h
theorem omap {c : OptionT (Sim p π) α} {tr} (f : α → β) (h : Tri g D c.run s (Gives g s tr)) :
    Tri g D (f <$> c).run s (Gives g s fun u => (tr u).map f) :=
  obind h (fun a u m => ⟨m.1, m.2.1, congrArg (Option.map f) m.2.2.1, fun h => m.2.2.2 (by simpa using h)⟩)
    fun u m => ⟨m.1, m.2.1, congrArg (Option.map f) m.2.2.1, fun h => m.2.2.2 (by simpa using h)⟩
theorem name (h : Listed g s) (a : Label p π) : Tri g D (name a).run s (Gives g s (trName · a)) := by
  induction a generalizing s with
  | born => exact omap _ (view h _ _)
  | moved old R r M V ih =>
    unfold Records.name; split <;> rename_i c
    · exact ⟨.refl h, rfl, by simp only [trName, if_pos c], fun _ => rfl⟩
    refine obind (ih h) (fun a u m => (omap _ (view m.1.listed _ _)).imp fun b v m' =>
      ⟨m.1.trans m'.1, m'.2.1.trans m.2.1, ?_, fun e => ?_⟩) fun u m => ⟨m.1, m.2.1, ?_, fun e => ?_⟩
    · simp only [trName, if_neg c, m'.1.wider.name m.2.2.1.symm, Option.bind_some]; exact m'.2.2.1
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e; obtain ⟨-, b, W, hb, hW, -⟩ := trName_moved.1 e
      obtain rfl := m.2.2.2 (by simp [hb]); exact m'.2.2.2 (by simp [hW])
    · have : trName u old = none := m.2.2.1.symm
      simp only [trName, if_neg c, this, Option.bind_none]
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e; obtain ⟨-, b, W, hb, hW, -⟩ := trName_moved.1 e
      exact m.2.2.2 (by simp [hb])
theorem task (h : Listed g s) (a : Job p π) : Tri g D (task a).run s (Gives g s (trTask · a)) := by
  refine omap (tr := (trKind · a)) _ ?_
  cases a with
  | keygen => exact ⟨.refl h, rfl, rfl, fun _ => rfl⟩
  | sign => exact omap _ (name h _)
  | reshare => exact omap _ (name h _)
theorem batch (h : Listed g s) (a : Batch p π) : Tri g D (batch a).run s (Gives g s (trSid · a)) := omap _ (task h _)
end Tri
end Gyre.Records
