import Refine.GyreHelpedBatch.Proof.Play.Good
import Refine.GyreHelped.Proof.GameRounds
/-! # Rounds of a signer: the model's answers, shares and frames -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {T : Tab c} {g : F11} {ω : Table c.p lock} {k : Book c} {s s' : Rec c} {x x' : Code c} {i : Fin c.N} {r : Run c.p}

theorem sign_each {β : Type} {n : ℕ} {f : Fin n → Host c β} {v} (h : Under T (each n f) v) (j : Fin n) : Under T (f j) (v j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    obtain ⟨a, h1, h⟩ := under_bind.1 h
    obtain ⟨w, h2, rfl⟩ := under_bind.1 h
    exact Fin.cases h1 (fun j => ih h2 j) j
theorem sign_share {a : Engine.Name c.p} {named sh} (h : Under T (shareOf a i named) sh) : sh = shareAt T a i named := by
  obtain ⟨rs, h1, rfl⟩ := under_bind.1 h
  refine congrArg (Deal.handoffHeld _ · _) (funext fun b => ?_)
  have := sign_each h1 b
  by_cases m : b ∈ a.1.req.senders
  · rw [if_pos m] at this ⊢
    by_cases q : b ∈ c.Ch
    · rw [if_pos q] at this ⊢; exact this.symm
    · rw [if_neg q] at this ⊢
      obtain ⟨v, e, rfl⟩ := under_ask.1 this
      rw [e]; rfl
  · rw [if_neg m] at this ⊢; exact this.symm
theorem sign_sums {Γ : Type} [AddCommGroup Γ] (P : Finset (Fin c.N)) (u : Pairs c.N Γ) : sums P u = padsOf P u := rfl

section Model
variable {a : Engine.Name c.p} {named d msg e} {share : Layer.KeyShare lock c.N} {pk : Rho × Vec 6 Fq}
  (h1 : s.took a i = some named) (h2 : a.pub = some (false, d))
include h1 h2
theorem sign_one {v} (hi : i ∉ c.Cs) (h3 : s.msg1 a i = none) (h : Under T (answerAt g ω (.round1 a i msg) s) (v, s')) :
    ∃ u, T (.pad1 (a, msg)) = some u ∧ v = some (send1 (shareAt T a i named) (padsOf (a.1.req.signers \ c.Cs) u i)) ∧
      s' = { s with msg1 := update s.msg1 a (update (s.msg1 a) i (some msg)) } := by
  simp only [answerAt, answer, answerWith, h1, h2] at h
  rw [if_pos ⟨hi, h3⟩] at h
  obtain ⟨sh, q1, h⟩ := under_bind.1 h
  obtain ⟨_, ⟨u, q2, rfl⟩, h⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (under_pure.1 h)
  exact ⟨u, q2, by rw [sign_share q1]; rfl, rfl⟩
variable (h3 : s.msg1 a i = some msg) (hk : holderKey GyreHelped.expand slots ω s i a.1.rid.run = some (share, pk))
include h3 hk
theorem sign_two {v} (h4 : s.e2 a i = none) (h : Under T (answerAt g ω (.round2 a i e) s) (v, s')) :
    ∃ u, T (.pad2 (a, msg, e)) = some u ∧ v = some (send2 a.1.req.signers i (shareAt T a i named) share (GyreHelped.expand pk.1)
        (Wrapped.chal H ((c.setting r pk).mu msg) (Layer.highOfPacked d e)) (padsOf (a.1.req.signers \ c.Cs) u i)) ∧
      s' = { s with e2 := update s.e2 a (update (s.e2 a) i (some e)) } := by
  obtain ⟨rho, t⟩ := pk
  simp only [answerAt, answer, answerWith, h1, h2, h3, hk] at h
  rw [if_pos h4] at h
  obtain ⟨mu, rfl, h⟩ := under_bind.1 h
  obtain ⟨sh, q1, h⟩ := under_bind.1 h
  obtain ⟨_, ⟨u, q2, rfl⟩, h⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (under_pure.1 h)
  exact ⟨u, q2, by rw [sign_share q1]; rfl, rfl⟩
theorem sign_three {v psi psi'} (h4 : s.e2 a i = some e) (h5 : s.v3 a i = none)
    (h : Under T (answerAt g ω (.round3 a i psi psi') s) (v, s')) :
    let ch := Wrapped.chal H ((c.setting r pk).mu msg) (Layer.highOfPacked d e)
    s' = { s with v3 := update s.v3 a (update (s.v3 a) i (some (psi, psi'))) } ∧
    if Passes d pk.2 ch (Layer.highOfPacked d e, psi, psi') then ∃ G u, T (.g ((a, msg, e, psi, psi'), i, g)) = some G ∧
      T (.pad3 (a, msg, e, psi, psi')) = some u ∧ v = some (send3 a.1.req.signers i (shareAt T a i named) share (ω.key a.1.rid.run i) g G ch pk.2
        (pack (e, psi, psi')) (padsOf (a.1.req.signers \ c.Cs) u i))
    else v = none := by
  obtain ⟨rho, t⟩ := pk
  intro ch
  simp only [answerAt, h1, h2, h3, h4, hk] at h
  rw [if_pos h5] at h
  obtain ⟨mu, rfl, h⟩ := under_bind.1 h
  by_cases pass : Passes d t ch (Layer.highOfPacked d e, psi, psi')
  · rw [if_pos pass]
    erw [if_pos pass] at h
    obtain ⟨_, ⟨G, q0, rfl⟩, h⟩ := under_bind.1 h
    obtain ⟨_, ⟨u, q2, rfl⟩, h⟩ := under_bind.1 h
    obtain ⟨sh, q1, h⟩ := under_bind.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (under_pure.1 h)
    exact ⟨rfl, G, u, q0, q2, by rw [sign_share q1]; rfl⟩
  · rw [if_neg pass]
    erw [if_neg pass] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (under_pure.1 h)
    exact ⟨rfl, rfl⟩
end Model

/-! ## Shares that list the same values -/
theorem sign_flatF {N : ℕ} {S : List (Fin N)} {y z : Fin N → F11} (h : flatF S y = flatF S z) : ∀ j ∈ S, y j = z j := by
  induction S with
  | nil => simp
  | cons a l ih =>
    obtain ⟨e1, e2⟩ := List.append_inj (show ofFn (coords (y a)) ++ flatF l y = ofFn (coords (z a)) ++ flatF l z from h) (by simp)
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [← elem_coords (y j), List.ofFn_injective e1, elem_coords]
    · exact ih e2 j hj
theorem sign_flat {N : ℕ} {S : List (Fin N)} {y z : Share N} (h : y.flat S = z.flat S) :
    y.1 = z.1 ∧ y.2.1 = z.2.1 ∧ y.2.2.1 = z.2.2.1 ∧ y.2.2.2.1 = z.2.2.2.1 ∧ ∀ j ∈ S, y.2.2.2.2 j = z.2.2.2.2 j := by
  obtain ⟨h, e5⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨h, e4⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨h, e3⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨e1, e2⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  exact ⟨List.ofFn_injective e1, List.ofFn_injective e2, List.ofFn_injective e3, List.ofFn_injective e4, sign_flatF e5⟩
theorem sign_send3 {N : ℕ} {S : List (Fin N)} {y z : Share N} (h : y.flat S = z.flat S) (j sk K g G ch t v p) :
    send3 S.toFinset j y sk K g G ch t v p = send3 S.toFinset j z sk K g G ch t v p := by
  obtain ⟨-, -, -, e4, e5⟩ := sign_flat h
  have e : Layer.lockOf lock S.toFinset j y sk K g ch t v = Layer.lockOf lock S.toFinset j z sk K g ch t v := by
    funext a
    unfold Layer.lockOf
    split
    · rename_i m; rw [e5 a (List.mem_toFinset.1 m)]
    · rfl
  rw [send3, send3, e4, e]
theorem sign_sent {v : core.result.Result (alloc.vec.Vec U8) Abort} {out} (h : Gives Sent v out) : sent (bytes ·.val) v = out := by
  cases v <;> cases out <;> first | exact h.elim | exact congrArg _ h

/-! ## Frames -/
/-- The record changes only in the rounds of signer `i` on attempts that `A` names. -/
structure Touch (A : Engine.Name c.p → Prop) (i : Fin c.N) (s s' : Rec c) : Prop where
  same : s'.batches = s.batches ∧ s'.spent = s.spent ∧ s'.said = s.said ∧ s'.nonces = s.nonces ∧ s'.takes = s.takes
  rest : ∀ a j, j ≠ i ∨ ¬ A a → s'.msg1 a j = s.msg1 a j ∧ s'.e2 a j = s.e2 a j ∧ s'.v3 a j = s.v3 a j
theorem sign_update {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (a : α) (j : β) (v : γ) {a' j'} (h : j' ≠ j ∨ ¬ a' = a) :
    update f a (update (f a) j v) a' j' = f a' j' := by
  by_cases e : a' = a
  · subst e; rw [update_self, update_of_ne (h.resolve_right (by simp))]
  · rw [update_of_ne e]
theorem Good.signed {z z' : Holder c} {A} (h : Good O key ω T k s x) (hz : k.signers i r = some z) (rc : Reach ω s') (ex : Extends s s')
    (t : Touch A i s s') (hA : ∀ a, A a → a.1.rid.run = r) (lv : z'.live = z.live) (c1 : x'.procs = x.procs)
    (c2 : ∀ j q, j ≠ i ∨ q ≠ r → x'.signers j q = x.signers j q) (new : HolderOk O key ω T (k.put i r z') s' x' i r z') :
    Good O key ω T (k.put i r z') s' x' := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := t.same
  have put (j q) (ne : j ≠ i ∨ q ≠ r) : (k.put i r z').signers j q = k.signers j q := sign_update k.signers i r _ ne.symm
  have self : (k.put i r z').signers i r = some z' := by simp [Book.put]
  have live (q) (w) (hw : w ∈ (k.put i r z').signers i q) : ∃ w' ∈ k.signers i q, w'.live = w.live := by
    by_cases e : q = r
    · subst e; rw [self] at hw; cases hw; exact ⟨z, hz, lv.symm⟩
    · rw [put i q (.inr e)] at hw; exact ⟨w, hw, rfl⟩
  refine ⟨rc, h.procs.frame h.reach ex (t1 ▸ List.prefix_rfl) t2 (fun _ _ _ => by rw [t3]) rfl rfl c1,
    h.labels.frame (fun _ _ => by rw [t3]) rfl rfl, fun j q w hw => ?_, fun j q hw => ?_, fun j q q' w hw w' hw' ne => ?_, fun j q hq => ?_⟩
  · by_cases e : j ≠ i ∨ q ≠ r
    · rw [put j q e] at hw
      have old := h.signers.ok j q w hw
      refine old.frame h.reach ex List.prefix_rfl (fun m _ hm => t4 ▸ hm) (fun u hu a ha => t.rest a j ?_) (c2 j q e)
      obtain ⟨-, _, _, -, -, held, -⟩ := old
      obtain ⟨a', d, H⟩ := held u hu
      obtain rfl : a' = a := Option.some.inj (H.named.1.symm.trans ha)
      exact e.imp id fun ne y => ne (H.named.2.symm.trans (hA _ y))
    · obtain ⟨rfl, rfl⟩ : j = i ∧ q = r := by simpa using e
      rw [self] at hw; cases hw; exact new
  · by_cases e : j ≠ i ∨ q ≠ r
    · rw [put j q e] at hw; rw [c2 j q e]; exact h.signers.none j q hw
    · obtain ⟨rfl, rfl⟩ : j = i ∧ q = r := by simpa using e
      rw [self] at hw; cases hw
  · by_cases e : j = i
    · subst e
      obtain ⟨u, hu, e1⟩ := live q w hw
      obtain ⟨u', hu', e2⟩ := live q' w' hw'
      rw [← e1, ← e2]; exact h.signers.apart j q q' u hu u' hu' ne
    · rw [put j q (.inl e)] at hw; rw [put j q' (.inl e)] at hw'; exact h.signers.apart j q q' w hw w' hw' ne
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.signers.stored j q hq)
    rw [Links.holderKey_stable h.reach.core ex hy]; rfl

/-! ## One signer after a round -/
/-- The crate's attempt holds the book's, with the model's public value and share. -/
abbrev Same (O : Oracles) (key : Keys c) (T : Tab c) (k : Book c) (s : Rec c) (i : Fin c.N) (r : Run c.p) {pk}
    (u : Attempt (c.setting r pk) × GyreHelped.Stage) (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) : Prop :=
  u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk O key T k s i r h a d →
    u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt O key i r h.2.1 h.1.1))
theorem sign_place {pk} {sp : Signer (c.setting r pk)} {z : Holder c} (h : List.Forall₂ (Same O key T k s i r) sp.held z.held) (n) :
    sp.place n = z.place n := by
  unfold Signer.place Holder.place
  generalize sp.held = l at h
  generalize z.held = l' at h
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.findIdx_cons, List.findIdx_cons, e.1, ih]
theorem sign_at {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (p : ℕ) :
    (l[p]? = none ∧ l'[p]? = none) ∨ ∃ a b, l[p]? = some a ∧ l'[p]? = some b ∧ R a b := by
  induction h generalizing p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons e _ ih => cases p with
    | zero => exact .inr ⟨_, _, rfl, rfl, e⟩
    | succ p => exact ih p
theorem sign_erase {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (p : ℕ) :
    List.Forall₂ R (l.eraseIdx p) (l'.eraseIdx p) := by
  induction h generalizing p with
  | nil => exact .nil
  | cons e t ih => cases p with
    | zero => exact t
    | succ p => exact .cons e (ih p)
theorem sign_imp {α β : Type} {R R' : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (f : ∀ a, ∀ b ∈ l', R a b → R' a b) :
    List.Forall₂ R' l l' := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (f _ _ List.mem_cons_self e) (ih fun a b m => f a b (List.mem_cons_of_mem _ m))
theorem place_named {z : Holder c} {n u} (h : z.held[z.place n]? = some u) : u.1 = n := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact of_decide_eq_true (List.findIdx_getElem (p := fun u : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage => decide (u.1 = n))
    (xs := z.held) (w := lt))

section Moved
variable {z : Holder c} {k' : Book c} {p : ℕ} {h₀ a d} (held : ∀ h ∈ z.held, ∃ a d, HeldOk O key T k s i r h a d)
  (nd : (z.held.map fun h => k.attempt h.1).Nodup) (hp : z.held[p]? = some h₀) (H : HeldOk O key T k s i r h₀ a d)
  (t : Touch (· = a) i s s') (kl : k'.labels = k.labels)
include held nd hp H t kl
theorem sign_others {q h} (ne : q ≠ p) (hq : z.held[q]? = some h) : ∃ a d, HeldOk O key T k' s' i r h a d := by
  obtain ⟨a', d', H'⟩ := held h (List.mem_of_getElem? hq)
  refine ⟨a', d', H'.frame (kl ▸ List.prefix_rfl) (t.same.2.2.2.2 ▸ List.prefix_rfl) (t.rest a' i (.inr fun e => ne ?_))⟩
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  refine (nd.getElem_inj_iff (i := q) (j := p) (hi := by simpa using l1) (hj := by simpa using l2)).1 ?_
  rw [List.getElem_map, List.getElem_map, H'.named.1, H.named.1, e]
omit nd hp H t in
theorem sign_same {pk} {l : List (Attempt (c.setting r pk) × GyreHelped.Stage)} (f : List.Forall₂ (Same O key T k s i r) l z.held) :
    List.Forall₂ (Same O key T k' s' i r) l z.held := sign_imp f fun u h m e => ⟨e.1, e.2.1, e.2.2.1, fun a' d' H' => by
  obtain ⟨a, d, H⟩ := held h m
  obtain ⟨rfl, rfl⟩ := H.unique H' (kl ▸ List.prefix_rfl)
  exact e.2.2.2 a d H⟩
theorem sign_set {st} (new : HeldOk O key T k' s' i r (h₀.1, h₀.2.1, st) a d) :
    (∀ h ∈ z.held.set p (h₀.1, h₀.2.1, st), ∃ a d, HeldOk O key T k' s' i r h a d) ∧
    ((z.held.set p (h₀.1, h₀.2.1, st)).map fun h => k'.attempt h.1).Nodup := by
  have e : k'.attempt = k.attempt := by funext n; simp only [Book.attempt, kl]
  refine ⟨fun h m => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := List.getElem?_of_mem m
    by_cases c : p = q
    · subst c
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hp).1] at hq
      cases hq; exact ⟨a, d, new⟩
    · rw [List.getElem?_set_ne c] at hq
      exact sign_others held nd hp H t kl (Ne.symm c) hq
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    rw [List.map_set, e]
    have := List.set_getElem_self (show p < (z.held.map fun h => k.attempt h.1).length by simpa using lt)
    rw [List.getElem_map] at this
    rwa [this]
theorem sign_drop : (∀ h ∈ z.held.eraseIdx p, ∃ a d, HeldOk O key T k' s' i r h a d) ∧
    ((z.held.eraseIdx p).map fun h => k'.attempt h.1).Nodup := by
  have e : k'.attempt = k.attempt := by funext n; simp only [Book.attempt, kl]
  refine ⟨fun h m => ?_, e ▸ nd.sublist ((List.eraseIdx_sublist _ _).map _)⟩
  obtain ⟨q, ne, hq⟩ := List.mem_eraseIdx_iff_getElem?.1 m
  exact sign_others held nd hp H t kl ne hq
omit held nd hp t in
theorem Same.set {pk} {u : Attempt (c.setting r pk)} {st} (e : Same O key T k s i r (u, h₀.2.2) h₀) :
    Same O key T k' s' i r (u, st) (h₀.1, h₀.2.1, st) := ⟨e.1, e.2.1, rfl, fun a' d' H' => by
  have e1 : k'.attempt = k.attempt := by funext n; simp only [Book.attempt, kl]
  obtain rfl : a = a' := Option.some.inj (H.named.1.symm.trans (e1 ▸ H'.named.1))
  obtain rfl : d = d' := (Prod.mk.inj (Option.some.inj (H.pub.symm.trans H'.pub))).2
  exact e.2.2.2 _ _ H⟩
end Moved
end Refine.GyreHelpedBatch.Play
