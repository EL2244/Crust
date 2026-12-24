import SpongeKem.RouteDef
import Sponge.OKemGives
import Moulin.JCoinsA
/-! The store that asks for J: what it asks, and the store that it is for a table of J. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
attribute [local irreducible] KemO.keyGen KemO.encaps KemO.decaps Kem.Ora.keyGen Kem.Ora.encaps Kem.Ora.decaps
variable (τ : Tbl) (cd : Codec) (nk cm : Nat)

section
variable (j : Tbl) {α : Type}
theorem fd_lift (T : PP α) : onto (fd j) (lift T) = T := by
  induction T with
  | ret a => rfl
  | ask p k ih => exact congrArg (Prog.ask p) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem fd_askK (p : XQ) : onto (fd j) (askK τ p) = .ret (mixJ τ j p) := by
  unfold askK mixJ
  split
  · next h =>
    obtain ⟨d, x, i⟩ := p
    have a : d = .shake256 := h.1
    have c : i = 0 := h.2.1
    subst a c
    rfl
  · rfl
theorem fd_kem {T : Orc α} {a : α} (h : Gives (mixJ τ j) T a) : onto (fd j) (onto (askK τ) T) = .ret a := by
  induction T with
  | ret x => cases h; rfl
  | ask p k ih => rw [onto, Blk.onto_bind, fd_askK]; exact ih _ h
  | coin d k ih => exact h.elim
theorem fd_fail : onto (fd j) (Prog.fail : TP α) = Prog.fail := congrArg (Prog.coin _) (funext fun b => b.elim)
theorem fail_map {β : Type} (g : α → β) : (Prog.fail : PP α).map g = Prog.fail := congrArg (Prog.coin _) (funext fun b => b.elim)
theorem fd_key {β : Type} (s : BK) (p : Party) {f : BK → Bytes × Bytes → TP α} {f' : BK → Bytes × Bytes → PP β} (g : PP β → PP α)
    (g0 : g Prog.fail = Prog.fail) (g1 : ∀ q k, g (.ask q k) = .ask q fun b => g (k b))
    (h : ∀ s x, onto (fd j) (f s x) = g (f' s x)) : onto (fd j) (keyQ τ nk s p f) = g (@keyP (kit (mixJ τ j)) _ nk s p f') := by
  unfold keyQ keyP
  cases s.2.keys p with
  | some x => exact h s x
  | none =>
    dsimp only
    split
    · rw [g0]; exact fd_fail j
    · rw [g1]
      refine congrArg (Prog.ask _) (funext fun b => ?_)
      show onto (fd j) (Prog.bind _ _) = _
      rw [Blk.onto_bind, fd_kem τ j (Kem.Ora.keyGen_gives _ _)]
      exact h _ _
theorem fd_enc (s : BK) (sv tk i i' e) :
    onto (fd j) (encQ τ s sv tk i i' e) = (@encP' (kit (mixJ τ j)) s sv tk i i' e).map fun r => (.a r.1, r.2) := by
  refine congrArg (Prog.ask _) (funext fun b => ?_)
  show onto (fd j) (Prog.map _ _) = _
  rw [Blk.onto_map, fd_kem τ j (Kem.Ora.encaps_gives _ _ _)]
  rfl
attribute [local irreducible] keyQ keyP in
theorem fd_box (b : BK) (q : BQA K) : onto (fd j) (boxQ τ cd nk cm b q) = @boxPA (kit (mixJ τ j)) cd nk cm b q := by
  rcases q with q | c | p
  · cases q with
    | ek p =>
      refine fd_key τ nk j b p (Prog.map fun r : BA K × BK => (BAA.a r.1, r.2)) (fail_map _) (fun _ _ => rfl) fun _ _ => ?_
      rfl
    | enc sv tk i i' p =>
      refine fd_key τ nk j b p (Prog.map fun r : BA K × BK => (BAA.a r.1, r.2)) (fail_map _) (fun _ _ => rfl) fun s x => ?_
      split
      · exact fd_enc ..
      · split
        · rw [fail_map]; exact fd_fail j
        · exact fd_enc ..
    | encTo sv tk i i' e => exact fd_enc ..
    | dec p ct =>
      refine fd_key τ nk j b p (Prog.map fun r : BA K × BK => (BAA.a r.1, r.2)) (fail_map _) (fun _ _ => rfl) fun s x => ?_
      rw [Blk.onto_map, fd_kem τ j (Kem.Ora.decaps_gives _ _ _)]
      rfl
    | _ => exact fd_lift j _
  · exact fd_lift j _
  · refine fd_key τ nk j b p id rfl (fun _ _ => rfl) fun _ _ => ?_
    rfl
end
theorem fd_via (j : Tbl) {α : Type} (T : AP K α) (b : BK) :
    onto (fd j) (T.via (boxQ τ cd nk cm) b) = T.via (@boxPA (kit (mixJ τ j)) cd nk cm) b := by
  rw [Blk.onto_via]
  exact congrArg (T.via · b) (funext fun b => funext fun q => fd_box τ cd nk cm j b q)

/-- All points have the property P, and all values the property R. -/
def Both {Q A α : Type} (P : Q → Prop) (R : α → Prop) (T : Prog Q A α) : Prop := Asks P T ∧ All R T
section
variable {Q A Q' A' α β : Type} {P : Q → Prop} {R : α → Prop} {R' : β → Prop} {T : Prog Q A α}
theorem Both.ret {a : α} (h : R a) : Both P R (.ret a : Prog Q A α) := ⟨trivial, h⟩
theorem Both.ask {q : Q} {k : A → Prog Q A α} (h : P q) (hk : ∀ a, Both P R (k a)) : Both P R (.ask q k) :=
  ⟨⟨h, fun a => (hk a).1⟩, fun a => (hk a).2⟩
theorem Both.fail : Both P R (Prog.fail : Prog Q A α) := ⟨fun b => b.elim, fun b => b.elim⟩
theorem Both.bind {f : α → Prog Q A β} (h : Both P R T) (hf : ∀ a, R a → Both P R' (f a)) : Both P R' (T.bind f) := by
  induction T with
  | ret a => exact hf a h.2
  | ask q k ih => exact .ask h.1.1 fun a => ih a ⟨h.1.2 a, h.2 a⟩
  | coin d k ih => exact ⟨fun b => (ih b ⟨h.1 b, h.2 b⟩).1, fun b => (ih b ⟨h.1 b, h.2 b⟩).2⟩
theorem Both.map {f : α → β} (h : Both P R T) (hf : ∀ a, R a → R' (f a)) : Both P R' (T.map f) := h.bind fun a r => .ret (hf a r)
theorem Both.onto {P' : Q' → Prop} {f : Q → Prog Q' A' A} (hf : ∀ q, P q → Asks P' (f q)) (h : Both P R T) : Both P' R (onto f T) := by
  induction T with
  | ret a => exact .ret h.2
  | ask q k ih => exact Both.bind ⟨hf q h.1.1, All.triv _⟩ fun a _ => ih a ⟨h.1.2 a, h.2 a⟩
  | coin d k ih => exact ⟨fun b => (ih b ⟨h.1 b, h.2 b⟩).1, fun b => (ih b ⟨h.1 b, h.2 b⟩).2⟩
theorem both_mapM {f : β → Prog Q A α} (h : ∀ b, Both P (fun _ => True) (f b)) (l : List β) : Both P (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact .ret trivial
  | cons a l ih => rw [mapM_cons']; exact (h a).bind fun _ _ => ih.map fun _ _ => trivial
theorem both_askAll (l : List Q) (h : ∀ q ∈ l, P q) : Both P (fun _ => True) (Vecs.askAll l : Prog Q A _) := by
  induction l with
  | nil => exact .ret trivial
  | cons a l ih => exact .ask (h a List.mem_cons_self) fun _ => (ih fun q m => h q (List.mem_cons_of_mem _ m)).map fun _ _ => trivial
end
def Kp (Z : List Bytes) (p : XQ) : Prop := JPt p → p.2.1.length = 33 ∨ p.2.1.take 32 ∈ Z
section
variable {Z : List Bytes}
theorem idle_askK (p : XQ) (h : Kp Z p) : Asks (Idle Z) (askK τ p) := by
  unfold askK
  split
  · next c => exact ⟨h c, fun _ => trivial⟩
  · trivial
theorem kp_hash {d x} (n : Nat) (h : ∀ i, Kp Z (d, x, i)) : Both (Kp Z) (fun _ => True) (hash d x n) := by
  rw [hash_eq]
  refine (both_askAll _ fun ⟨a, b, c⟩ m => ?_).map fun _ _ => trivial
  obtain ⟨rfl, rfl, -⟩ := mem_pts.1 m
  exact h c
theorem kp_short (x : Bytes) {n : Nat} (h0 : 0 < n) (h : n ≤ 64) : Both (Kp Z) (·.length = n) (hash .shake128 x n) := by
  rw [hash_short _ x h0 h]
  exact .ask (fun c => nomatch c.1) fun y => .ret (by rw [List.length_take, E2E.PF.bytesOf_length]; omega)
theorem kp_G (x : Bytes) : Both (Kp Z) (·.length = 64) (KemO.G x) := kp_short _ (by decide) (by decide)
theorem kp_H (x : Bytes) : Both (Kp Z) (·.length = 32) (KemO.H x) := kp_short _ (by decide) (by decide)
attribute [local instance] kem
theorem kp_sample (x : Bytes) : Both (Kp Z) (fun _ => True) (Kem.On.sampleNTT KemO.oracles x) :=
  (kp_hash (d := .shake128) _ fun _ c => nomatch c.1).map fun _ _ => trivial
theorem kp_matrix (ρ : Bytes) : Both (Kp Z) (fun _ => True) (Kem.On.matrix KemO.oracles ρ) :=
  (both_mapM (fun _ => kp_sample _) _).map fun _ _ => trivial
theorem kp_noise {g : Bytes} (h : g.length = 64) (η N) : Both (Kp Z) (fun _ => True) (Kem.On.noise KemO.oracles η (g.drop 32) N) :=
  (kp_hash _ fun _ _ => .inl (by simp [h])).map fun _ _ => trivial
theorem kp_noises {g : Bytes} (h : g.length = 64) (η N) : Both (Kp Z) (fun _ => True) (Kem.On.noises KemO.oracles η (g.drop 32) N) :=
  (both_mapM (kp_noise h η) _).map fun _ _ => trivial
theorem kp_encrypt (ek m) {g : Bytes} (h : g.length = 64) : Both (Kp Z) (fun _ => True) (Kem.On.encrypt KemO.oracles ek m (g.drop 32)) :=
  (kp_matrix _).bind fun _ _ => (kp_noises h ..).bind fun _ _ => (kp_noises h ..).bind fun _ _ => (kp_noise h ..).bind fun _ _ => .ret trivial
theorem kp_encaps (ek m) : Both (Kp Z) (fun _ => True) (KemO.encaps ek m) := by
  unfold KemO.encaps
  exact (kp_H _).bind fun _ _ => (kp_G _).bind fun _ h => (kp_encrypt _ _ h).bind fun _ _ => .ret trivial
theorem kp_decaps {x : Bytes × Bytes} (h : zOf x ∈ Z) (l : (zOf x).length = 32) (c) : Both (Kp Z) (fun _ => True) (KemO.decaps x.2 c) := by
  unfold KemO.decaps
  exact (kp_G _).bind fun _ g => (kp_hash _ fun _ _ => .inr ((List.take_left' l).symm ▸ h)).bind fun _ _ =>
    (kp_encrypt _ _ g).bind fun _ _ => .ret trivial
theorem kp_keyGen (seed : Bytes) : Both (Kp Z) (fun x => zOf x = seed.drop 32) (KemO.keyGen seed) := by
  unfold KemO.keyGen
  refine (kp_G _).bind fun _ g => (kp_matrix _).bind fun _ _ => (kp_noises g ..).bind fun _ _ =>
    (kp_noises g ..).bind fun _ _ => (kp_H _).bind fun _ h => .ret ?_
  refine List.drop_left' ?_
  simp only [List.length_append, OnLists.length_nats, Vector.length_toList, List.length_take, g, h]
  decide
end
theorem gen_idle (Z) (y : Y) : Asks (Idle Z) (onto (askK τ) (KemO.keyGen (bytesOf y))) ∧
    All (fun x => zOf x = (bytesOf y).drop 32) (onto (askK τ) (KemO.keyGen (bytesOf y))) := (kp_keyGen _).onto (idle_askK τ)
theorem enc_idle (Z) (s : BK) (sv tk i j e) : Both (Idle Z) (·.2.2 = s.2) (encQ τ s sv tk i j e) :=
  .ask trivial fun _ => ((kp_encaps _ _).onto (idle_askK τ)).map fun _ _ => rfl
theorem lift_idle {Z} {α : Type} {R : α → Prop} {T : PP α} (h : Both (fun p => Idle Z (.inl p)) R T) : Both (Idle Z) R (lift T) :=
  h.onto fun _ c => ⟨c, fun _ => trivial⟩
theorem tags_idle {Z} {α : Type} {R : α → Prop} (th i w) (l : List (Place × Nat)) (s : BK) {f : BK → List Bytes → PP α}
    (h : ∀ t r, t.2 = s.2 → Both (fun p => Idle Z (.inl p)) R (f t r)) : Both (fun p => Idle Z (.inl p)) R (tagsP th i w l s f) := by
  induction l generalizing s f with
  | nil => exact h s [] rfl
  | cons x l ih => exact .ask trivial fun _ => ih _ fun t r e => h t _ e
attribute [local irreducible] keyQ in
theorem box_shape (b : BK) {q : BQA K} (h : calmA q) : (∀ Z, Asks (Idle Z) (boxQ τ cd nk cm b q) ∧ All (·.2.2 = b.2) (boxQ τ cd nk cm b q)) ∨
    ∃ p f, boxQ τ cd nk cm b q = keyQ τ nk b p f ∧
      ∀ Z s x, zOf x ∈ Z → (zOf x).length = 32 → Asks (Idle Z) (f s x) ∧ All (·.2.2 = s.2) (f s x) := by
  rcases q with q | c | p
  · cases q with
    | ek p => exact .inr ⟨p, _, rfl, fun _ _ _ _ _ => ⟨trivial, rfl⟩⟩
    | enc sv tk i j p =>
      refine .inr ⟨p, _, rfl, fun Z s x _ _ => ?_⟩
      show Both _ _ _
      split
      · exact enc_idle ..
      · split
        · exact .fail
        · exact enc_idle τ Z (_, s.2) ..
    | encTo sv tk i j e => exact .inl fun Z => enc_idle ..
    | dec p ct => exact .inr ⟨p, _, rfl, fun Z s x m l => ((kp_decaps m l ct).onto (idle_askK τ)).map fun _ _ => rfl⟩
    | hash x => exact .inl fun Z => lift_idle (.ask h fun _ => .ret rfl)
    | pair => exact .inl fun Z => lift_idle (.ask trivial fun _ => .ask trivial fun _ => .ret rfl)
    | vkey th i w l => exact .inl fun Z => lift_idle (Both.map (R := (·.2.2 = b.2)) (tags_idle th i w l b fun _ _ e => .ret e) fun _ e => e)
    | sum => exact .inl fun Z => ⟨trivial, rfl⟩
    | mention => exact .inl fun Z => ⟨trivial, rfl⟩
    | tell => exact .inl fun Z => ⟨trivial, rfl⟩
    | _ => exact .inl fun Z => lift_idle (.ask trivial fun _ => .ret rfl)
  · exact .inl fun Z => lift_idle (.ask trivial fun _ => .ret rfl)
  · exact .inr ⟨p, _, rfl, fun _ _ _ _ _ => Both.ask trivial fun _ => .ret rfl⟩
theorem box_hash (b : BK) (x : Bytes) : boxQ τ cd nk cm b (.q (.hash x)) =
    .ask (.inl (.h x)) fun a => .ret (.a (.y a.1.y), { b.1 with τ := keep b.1.τ x a.1.y }, b.2) := rfl
end Threshold.Moulin.Ora.Rt
