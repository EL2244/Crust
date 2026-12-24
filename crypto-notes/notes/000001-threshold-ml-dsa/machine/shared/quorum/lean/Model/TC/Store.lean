import Model.TK.Mid
import Model.SC.Final
namespace E2E.TK.C
set_option linter.unusedSectionVars false
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.SK.N E2E.SC
variable {K : Kem1} [Tb K] {s₀ s : ISt K}

structure Kp (s₀ t : ISt K) : Prop where
  non : ∀ n e l y, Non t n e l y → Non s₀ n e l y
  seen : s₀.seen ⊆ t.seen
theorem Kp.refl (s : ISt K) : Kp s s := ⟨fun _ _ _ _ a => a, List.Subset.refl _⟩
theorem Kp.same {t : ISt K} (h : Kp s₀ s) (e2 : t.priv = s.priv := by rfl)
    (e3 : s.seen ⊆ t.seen := by first | exact List.Subset.refl _ | exact List.subset_cons_self _ _) : Kp s₀ t :=
  ⟨fun n e l y a => h.non n e l y (by unfold Non at *; rw [← e2]; exact a), List.Subset.trans h.seen e3⟩
theorem Kp.new {t : ISt K} (h : Kp s₀ s) {n c x} (hc : ∀ e l, c ≠ .nonce e l) (e2 : t.priv = ((n, c), x) :: s.priv) (e3 : t.seen = s.seen) :
    Kp s₀ t := by
  refine ⟨fun m e l y ⟨z, a, b⟩ => h.non m e l y ⟨z, ?_, b⟩, e3 ▸ h.seen⟩
  rw [e2, look_cons, if_neg fun q => by cases q; exact hc e l rfl] at a; exact a
section
variable {α : Type} {p : α → Prop} (h : Kp s₀ s)
include h
theorem under_all {n : KN K} {c : KCall K} (hc : ∀ e l, c ≠ .nonce e l) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, Kp s₀ t → AllS p (f t b)) : AllS p (s.under n c f) := fun r hr => by
  rcases lazy_supp hr with e | ⟨a, e⟩
  · exact hf _ _ (h.same (e2 := e))
  · exact hf _ _ (h.new hc e rfl)
theorem call_all (c : Call K) {f : ISt K → Big → KP K α} (hf : ∀ t b, Kp s₀ t → True → AllS p (f t b)) : AllS p (s.callG c f) := by
  unfold ISt.callG
  cases c with
  | pub c =>
    cases e : look s.ro (.pub c) with
    | some b => exact hf _ _ h trivial
    | none =>
      intro b _; dsimp only; split
      · exact AllS.fail _
      · unfold S2.record; split <;> exact hf _ _ h.same trivial
  | key v c =>
    simp only [S2.own]
    cases a : s.owner v c with
    | some n => exact under_all h (owner_no a) fun t b u => hf t b u trivial
    | none =>
      cases e : look s.ro (.key v c) with
      | some b => exact hf _ _ h trivial
      | none =>
        intro b _; dsimp only; split
        · exact AllS.fail _
        · unfold S2.record; split <;> exact hf _ _ h.same trivial
theorem half_all (n c) {f : ISt K → KN K → KP K α} (hf : ∀ t m, Kp s₀ t → AllS p (f t m)) : AllS p (s.halfG n c f) := by
  unfold ISt.halfG
  split
  · exact call_all h _ fun t b a _ => hf t _ a
  · exact hf s _ h
theorem tags_all (th i w) (l : List (Id × KN K)) {f : ISt K → List (Id × KN K) → KP K α} (hf : ∀ t m, Kp s₀ t → AllS p (f t m)) :
    AllS p (ISt.compsG th i w l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact call_all h _ fun _ _ a _ => ih a fun _ _ b => hf _ _ b
      | exact ih h fun _ _ b => hf _ _ b
theorem reveal_all (l : List (KN K × Bytes)) {f : ISt K → KP K α} (hf : ∀ t, Kp s₀ t → AllS p (f t)) : AllS p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih =>
    unfold ISt.reveal; split
    · exact AllS.fail _
    · exact ih h.same
theorem expose_all (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Kp s₀ t → AllS p (f t)) : AllS p (s.expose n f) := by
  unfold ISt.expose; split
  · exact hf _ h
  · exact fun _ _ => reveal_all h _ hf
theorem exposeAll_all (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Kp s₀ t → AllS p (f t)) : AllS p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact expose_all h x fun t a => ih a
theorem tie_all (a b : KN K) {f : ISt K → Bytes → KP K α} (hf : ∀ t d, Kp s₀ t → AllS p (f t d)) : AllS p (s.tie a b f) := by
  unfold ISt.tie; split
  · exact hf _ _ h
  split
  · exact fun _ _ => hf _ _ h.same
  · exact expose_all h _ fun _ u => expose_all u _ fun _ v => hf _ _ v
theorem tieAll_all (l : List (KN K × KN K)) {f : ISt K → List Bytes → KP K α} (hf : ∀ t d, Kp s₀ t → AllS p (f t d)) :
    AllS p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih => exact tie_all h _ _ fun t d a => ih a fun _ _ b => hf _ _ b
theorem unlock_all (cd : Codec) (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Kp s₀ t → AllS p (f t)) : AllS p (s.unlock cd n f) := by
  unfold ISt.unlock
  split
  · refine exposeAll_all h _ fun u b => ?_
    split
    · exact AllS.fail _
    · exact hf _ b.same
  · exact hf _ h
theorem unlockAll_all (cd : Codec) (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Kp s₀ t → AllS p (f t)) :
    AllS p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact unlock_all h cd x fun t a => ih a
theorem send_all (cd : Codec) (n : KN K) {c : KCall K} (hc : ∀ e l, c ≠ .nonce e l) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, Kp s₀ t → AllS p (f t b)) : AllS p (s.send cd n c f) := by
  unfold ISt.send; split
  · exact hf _ _ h
  · next e =>
    intro x _
    have h1 : Kp s₀ { s with priv := ((n, c), x) :: s.priv } := h.new hc rfl rfl
    exact reveal_all h1 _ fun _ u => unlockAll_all u cd _ fun _ v => hf _ _ v
theorem sendAll_all (cd : Codec) (l : List (KN K × KCall K)) (hl : ∀ x ∈ l, ∀ e m, x.2 ≠ .nonce e m) {f : ISt K → KP K α}
    (hf : ∀ t, Kp s₀ t → AllS p (f t)) : AllS p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact send_all h cd _ (hl x List.mem_cons_self) fun t _ a => ih a fun y m => hl y (List.mem_cons_of_mem _ m)
end
theorem boxG_all (cd : Codec) (kem : Bool) (h : Kp s₀ s) (q : BQ K) (hq : q.isNon = 0) :
    AllS (fun r => Kp s₀ r.2 ∧ True) (boxG cd kem s q) := by
  cases q with
  | hash x => exact fun _ _ => ⟨h.same, trivial⟩
  | ro c =>
    simp only [boxG]; split
    · exact ⟨h, trivial⟩
    · exact call_all h _ fun t b a m => ⟨a, trivial⟩
  | ek p => intro a; cases a <;> first | exact AllS.fail _ | exact ⟨h, trivial⟩
  | mention y => exact ⟨h.same, trivial⟩
  | hedge p => exact ⟨h.same, trivial⟩
  | derive k c =>
    simp only [boxG]; split
    · exact call_all h _ fun t b a _ => ⟨a.same, trivial⟩
    · split
      · exact ⟨h.same, trivial⟩
      · exact under_all h (by exact fun _ _ z => nomatch z) fun t b a => ⟨a.same, trivial⟩
    · split <;> exact ⟨h.same, trivial⟩
    · exact ⟨h.same, trivial⟩
  | enc cv tk i j p =>
    simp only [boxG]; split
    · exact ⟨h.same, trivial⟩
    · intro a; cases a <;> try exact AllS.fail _
      dsimp only; split
      · exact AllS.fail _
      · exact ⟨h.same, trivial⟩
  | encTo cv tk i j e =>
    simp only [boxG]; split
    · exact ⟨h.same, trivial⟩
    · exact fun _ _ => ⟨h.same, trivial⟩
  | dec p ct => intro a; dsimp only; split <;> first | exact AllS.fail _ | exact ⟨h.same, trivial⟩
  | pair a b i j cx lo hi =>
    simp only [boxG]
    refine half_all h _ _ fun t u ht => half_all ht _ _ fun t v ht => ?_
    split <;> exact ⟨ht.same, trivial⟩
  | eval k c =>
    simp only [boxG]; split
    · exact call_all h _ fun t b a _ => ⟨a, trivial⟩
    · exact send_all h cd _ (by exact fun _ _ z => nomatch z) fun t b a => ⟨a, trivial⟩
    · exact nomatch hq
    · next n _ => exact under_all h (fun e l z => n e l z) fun t b a => ⟨a, trivial⟩
  | check k c n tag =>
    simp only [boxG]; split
    · exact call_all h _ fun t b a _ => ⟨a, trivial⟩
    · exact ⟨h, trivial⟩
  | vkey th i w l =>
    simp only [boxG]
    refine tags_all h _ _ _ _ fun _ _ a => ?_
    (try dsimp only); split
    · exact ⟨a.same, trivial⟩
    split
    · exact ⟨a.same, trivial⟩
    · exact sendAll_all a cd _ (fun x m => let ⟨_, _, z⟩ := List.mem_flatMap.1 m; secret_no z) fun _ u => ⟨u.same, trivial⟩
  | «seal» sk th i w m hs =>
    simp only [boxG]; split
    · exact exposeAll_all h _ fun _ a => call_all a _ fun _ _ b _ => ⟨b, trivial⟩
    · exact ⟨h, trivial⟩
    · exact fun _ _ => ⟨h.same, trivial⟩
    · split
      · exact tieAll_all h _ fun _ _ a => ⟨a.same, trivial⟩
      · exact exposeAll_all h _ fun _ a => ⟨a.same, trivial⟩
  | sum sk b => exact ⟨h, trivial⟩
  | tell k => exact ⟨h, trivial⟩

section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool} {σ : (boxGSys K cd nk cm kem real).σ}
local notation "ST" => Sys.step (boxGSys K cd nk cm kem real)
theorem ne_hr {α : Type} {X : BP K α} (a : NE X) (b : Kp s₀ σ.1) : Hr ST (fun _ u => Kp s₀ u.1) X σ := by
  induction X generalizing σ with
  | ret x => exact b
  | ask q k ih => exact fun r hr => ih r.1 (a.2 r.1) (box_supp (boxG_all cd kem b q a.1) hr).1
  | coin d k ih => exact fun x => ih x (a x) b
theorem Hr.and {Q A α σ : Type} {st : Step σ Q A} {p p' : α → σ → Prop} {T : Prog Q A α} {s : σ} (a : Hr st p T s) (b : Hr st p' T s) :
    Hr st (fun x t => p x t ∧ p' x t) T s := by
  induction T generalizing s with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact fun r hr => ih r.1 (a r hr) (b r hr)
  | coin d k ih => exact fun x => ih x (a x) (b x)
theorem non_hr (b : Kp s₀ σ.1) {k n c} (hk : TK.At σ.1 k (.der n c)) (e : K.EK) (l : Nat) :
    Hr ST (fun x u => s₀.seen ⊆ u.1.seen ∧ (∀ m e' l' y, Non u.1 m e' l' y → Non s₀ m e' l' y ∨ y = x.y) ∧
      (x.y ∈ s₀.seen → Non s₀ (.der n c) e l x.y)) (getBig (.eval k (.nonce e l))) σ := by
  intro r hr
  have a2 : AllS (fun r : BA K × ISt K => ∀ x, r.1 = .big x → s₀.seen ⊆ r.2.seen ∧
      (∀ m e' l' y, Non r.2 m e' l' y → Non s₀ m e' l' y ∨ y = x.y) ∧ (x.y ∈ s₀.seen → Non s₀ (.der n c) e l x.y))
      (boxG cd kem σ.1 (.eval k (.nonce e l))) := by
    simp only [boxG]; rw [hk.name]; dsimp only
    cases q : look σ.1.priv (.der n c, .nonce e l) with
    | some y => exact fun x z => by cases z; exact ⟨b.seen, fun _ _ _ _ a => .inl (b.non _ _ _ _ a), fun _ => b.non _ _ _ _ ⟨_, q, rfl⟩⟩
    | none =>
      intro x _; (try dsimp only); split
      · exact AllS.fail _
      · next ns =>
        refine fun y z => ?_
        cases z
        refine ⟨List.Subset.trans b.seen (List.subset_cons_self _ _), fun m e' l' y ⟨z, a, d⟩ => ?_, fun h => absurd (b.seen h) ns⟩
        dsimp only at a; rw [look_cons] at a; split at a
        · cases a; exact .inr d.symm
        · exact .inl (b.non _ _ _ _ ⟨z, a, d⟩)
  have h2 := box_supp a2 hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact h2 _ rfl
theorem hello_kp {U : Setup} (h : TK.Inv σ.1) (s : RWorld K) (p hd name per seed) :
    Hr ST (fun r u => σ.1.seen ⊆ u.1.seen ∧ ∀ P, r.2.procs = s.procs ++ [P] →
      (∀ m e l y, Non u.1 m e l y → Non σ.1 m e l y ∨ y = P.nonce) ∧ (P.nonce ∈ σ.1.seen → ∃ m e l, Non σ.1 m e l P.nonce))
      (rhello U s p hd name per seed) σ := by
  unfold rhello
  refine (Hr.and (ne_hr (ne_getEk _) (Kp.refl _)) (lift (All.triv _) (Aft.refl h))).bind fun e u1 ⟨h1, _, g1⟩ => ?_
  rw [← bind_assoc']
  refine (Hr.and (ne_hr ((ne_getH rfl).bind fun _ => ne_getH rfl) h1) (show Hr ST (fun k u => ∃ n c, TK.Inv u.1 ∧ TK.At u.1 k (.der n c)) _ u1 from
    (draw_hr g1 p _ _ _ _).mono fun _ _ x => ⟨_, _, x.1.inv, x.2⟩)).bind fun dr u4 ⟨k4, n, c, h4, a4⟩ => ?_
  refine (Hr.and (ne_hr (ne_getH rfl) k4) (lift (All.triv _) (Aft.refl h4))).bind fun sv u5 ⟨k5, _, h5⟩ => ?_
  refine (Hr.and (ne_hr (ne_each (fun j => NE.map ?_ _) _) k5) (lift (All.triv _) h5)).bind fun cts u7 ⟨k7, _, h7⟩ =>
    (non_hr k7 (a4.aft h7) e _).bind fun z u8 ⟨b1, b2, b3⟩ => ⟨b1, fun P x => ?_⟩
  · split
    · split
      · exact ne_getCt rfl
      · exact ne_fail
    · exact ne_getCt rfl
  · cases List.cons.inj (List.append_cancel_left x) with
    | intro y _ => subst y; exact ⟨b2, fun m => ⟨_, _, _, b3 m⟩⟩
theorem notes_hr : ∀ (l : List Y) {σ : (boxGSys K cd nk cm kem real).σ}, Hr ST (fun _ u => ∀ y ∈ l, y ∈ u.1.seen) (RO.each note l) σ
  | [], _ => fun _ h => nomatch h
  | a :: l, σ => by
    intro r hr
    have h1 : a ∈ r.2.1.seen := box_supp (p := fun r => a ∈ r.2.seen) (show AllS _ (boxG cd kem σ.1 (.mention a)) from List.mem_cons_self) hr
    exact (Hr.and (notes_hr l) (ne_hr (ne_each ne_note l) (Kp.refl r.2.1))).bind fun _ u ⟨b, k⟩ y hy =>
      (List.mem_cons.1 hy).elim (fun e => e ▸ k.seen h1) (b y)
theorem first_seen {U : Setup} {cap : Caps} (s : RWorld K) (j : Nat) (P : RProc K) (ns cts rc) :
    Hr ST (fun _ u => ∀ i ∈ (U.par P.hd).places, ns i ∈ u.1.seen) (rfirst U cap s j P ns cts rc) σ := by
  have a : NE (rfirst U cap s j P ns cts rc) := ne_first
  unfold rfirst keysUp at a ⊢
  dsimp only at a ⊢
  rw [bind_assoc'] at a ⊢
  have key : ∀ {α β : Type} {T : BP K α} {f : α → BP K β} {σ : (boxGSys K cd nk cm kem real).σ} {p : ISt K → Prop},
      (∀ s t, Kp s t → p s → p t) → NE (T.bind f) → Hr ST (fun _ u => p u.1) T σ → Hr ST (fun _ u => p u.1) (T.bind f) σ :=
    fun {α β T f σ p} hp a b => by
      induction T generalizing σ with
      | ret x => exact (ne_hr a (Kp.refl _)).mono fun _ u k => hp _ _ k b
      | ask q k ih => exact fun r hr => ih r.1 (a.2 r.1) (b r hr)
      | coin d k ih => exact fun x => ih x (a x) (b x)
  exact key (p := fun b => ∀ i ∈ (U.par P.hd).places, ns i ∈ b.seen) (fun _ _ k h i hi => k.seen (h i hi)) a
    ((notes_hr _).mono fun _ _ h (i : Id) hi => h (ns i) (List.mem_map_of_mem hi))
end
end E2E.TK.C
