import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsWorld
import MoulinMajority.Adaptive.OnBytes.Proof.SolverCalls
/-! # The names and ciphertexts that the machines use -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Linking.Fairly (Mon Obeys obeys_run)
open MoulinMajority.Adaptive.OnBytes.Linking.Solver (tally tally_of)
variable {G : Setup} {α β : Type} {W : Gear G}

/-- The ciphertexts sent, the names in use, the draws made, the hashes of tasks and committees, and a count that pays for new ciphertexts and new names. -/
structure Trail (G : Setup) where
  (sent : List (Party G × Party G × Ct)) (names : List (Party G × Party G × Handle G)) (drawn : List (Party G × Source)) (hashes : List (Party G × Made)) (left : ℕ)
def Trail.Allows (s : Trail G) : Svc G → Prop
  | .wish i (.send u _ j) => j ≠ i ∧ (i, u) ∈ s.drawn ∧ 1 ≤ s.left
  | .wish i (.old κ x) => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ s.names
  | .wish i (.flow j h ..) => ∀ x ∈ h, j ≠ i ∧ (i, j, x.from i j) ∈ s.sent ∧ ((i, j, x) ∈ s.names ∨ 1 ≤ s.left) ∧
      (i, x.1) ∈ s.hashes ∧ {i, j} ⊆ G.members x.1.old ∪ G.members x.1.new
  | _ => True
def Trail.next (s : Trail G) : (x : Svc G) → x.Ans → Trail G
  | .wish i (.send _ _ j), c => { s with sent := (i, j, c) :: s.sent, left := s.left - 1 }
  | .wish i (.old _ (.nonce u)), _ => { s with drawn := (i, u) :: s.drawn }
  | .wish i (.flow j h ..), _ => { s with names := h.toList.map (i, j, ·) ++ s.names, left := if ∀ x ∈ h, (i, j, x) ∈ s.names then s.left else s.left - 1 }
  | x, r => { s with hashes := hashed x r ++ s.hashes }
def trail : Mon (Trail G) (Svc.Ans (G := G)) := ⟨Trail.Allows, fun _ _ => True, Trail.next⟩
def acting (i : Party G) : Mon (Trail G) (Wish.Ans (G := G)) := ⟨fun s x => s.Allows (.wish i x), fun _ _ => True, fun s x => s.next (.wish i x)⟩
variable {s s' s'' : Trail G} {i : Party G}
theorem owned_of {p : Served G α} {P} (h : Obeys trail s p P) : Owned p s.sent s.names ∧ Drew p s.drawn ∧ Bound p s.hashes := by
  induction p generalizing s with
  | ret => exact ⟨trivial, trivial, trivial⟩
  | draw q k ih => exact ⟨fun b hb => (ih b (h b hb)).1, fun b hb => (ih b (h b hb)).2.1, fun b hb => (ih b (h b hb)).2.2⟩
  | ask x k ih =>
    have n r := ih r (h.2 r trivial)
    rcases x with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _ | _⟩
    iterate 6 exact ⟨fun r => (n r).1, fun r => (n r).2.1, trivial, fun r => (n r).2.2⟩
    · cases x <;> exact ⟨⟨h.1, fun r => (n r).1⟩, fun r => (n r).2.1, trivial, fun r => (n r).2.2⟩
    · exact ⟨fun r => (n r).1, fun r => (n r).2.1, trivial, fun r => (n r).2.2⟩
    · exact ⟨⟨h.1.1, fun r => (n r).1⟩, ⟨h.1.2.1, fun r => (n r).2.1⟩, trivial, fun r => (n r).2.2⟩
    · exact ⟨⟨fun x m => ⟨(h.1 x m).1, (h.1 x m).2.1⟩, fun r => (n r).1⟩, fun r => (n r).2.1, fun x m => (h.1 x m).2.2.2, fun r => (n r).2.2⟩
    · exact ⟨fun r => (n r).1, fun r => (n r).2.1, trivial, fun r => (n r).2.2⟩
    · exact ⟨fun r => (n r).1, fun r => (n r).2.1, trivial, fun r => (n r).2.2⟩
theorem obeys_wish {p : Acts G α} {P} (h : Obeys (acting i) s p P) : Obeys trail s (p.via fun w => .ask (.wish i w) .ret) P := by
  induction p generalizing s with
  | ret => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
/-- The lists grow, and at most n of the count is spent. -/
def Trail.Grown (s : Trail G) (n : ℕ) (s' : Trail G) : Prop := s.sent ⊆ s'.sent ∧ s.names ⊆ s'.names ∧ s.drawn ⊆ s'.drawn ∧ s.hashes ⊆ s'.hashes ∧ s.left ≤ s'.left + n
theorem Trail.Grown.refl (s : Trail G) (n) : s.Grown n s := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, Nat.le_add_right ..⟩
theorem Trail.Grown.trans {n n' k} (h : s.Grown n s') (h' : s'.Grown n' s'') (l : n + n' ≤ k) : s.Grown k s'' :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, List.Subset.trans h.2.2.1 h'.2.2.1, List.Subset.trans h.2.2.2.1 h'.2.2.2.1,
    by have := h.2.2.2.2; have := h'.2.2.2.2; omega⟩
theorem Trail.hears (s : Trail G) (l) : s.Grown 0 { s with hashes := l ++ s.hashes } := ⟨fun _ => id, fun _ => id, fun _ => id, List.subset_append_right .., le_rfl⟩
/-- A name holds a ciphertext that i sent to another party, both are members of its committees, and a held name is in use. Party i was given the hash in a held name, and in a
name on one committee. -/
def Trail.known (s : Trail G) (i : Party G) : Known G := fun b j h => ∀ x ∈ h, j ≠ i ∧ (i, j, x.from i j) ∈ s.sent ∧ (b → (i, j, x) ∈ s.names) ∧
  (b ∨ x.1.old = x.1.new → (i, x.1) ∈ s.hashes) ∧ {i, j} ⊆ G.members x.1.old ∪ G.members x.1.new
theorem Trail.Grown.known {n b j h} (g : s.Grown n s') (k : s.known i b j h) : s'.known i b j h := fun x m =>
  ⟨(k x m).1, g.1 (k x m).2.1, fun v => g.2.1 ((k x m).2.2.1 v), fun v => g.2.2.2.1 ((k x m).2.2.2.1 v), (k x m).2.2.2.2⟩
theorem Trail.Grown.seat {n} {a : Seat G} (g : s.Grown n s') (k : a.Fit (s.known i) i) : a.Fit (s'.known i) i :=
  ⟨k.1, fun j => g.known (k.2.1 j), fun j v cx x u => g.known (k.2.2 j v cx x u)⟩
theorem Trail.Grown.desk {n} {q : Desk G} (g : s.Grown n s') (k : q.Fit (s.known i) i) : q.Fit (s'.known i) i :=
  ⟨fun p a m => g.seat (k.1 p a m), fun r m j => g.known (k.2 r m j)⟩
/-- The call makes no ciphertext, and uses names that are in use. -/
def Trail.Usual (s : Trail G) (i : Party G) : Wish G → Prop
  | .send .. => False | .old κ x => ∀ j ∈ peers i x, s.known i true j (κ j) | .flow j h .. => s.known i true j h | _ => True
def strange (s : Trail G) (i : Party G) (x : Wish G) : ℕ := if s.Usual i x then 0 else 1
theorem obeys_of {p : Acts G α} {P n} (h : Pay (strange s i) p 0 P) (g : s.Grown n s') : Obeys (acting i) s' p fun a s'' => P a ∧ s'.Grown 0 s'' := by
  induction p generalizing s' n with
  | ret a => exact ⟨h, .refl ..⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) g
  | ask x k ih =>
    have u : s.Usual i x := by_contra fun u => by have := h.1; rw [strange, if_neg u] at this; omega
    have this (r) : s'.Allows (.wish i x) ∧ s'.Grown 0 (s'.next (.wish i x) r) := by
      rcases x with ⟨κ, x⟩ | _ | _ | ⟨j, o, _, _⟩ | _ | _
      · refine ⟨fun j m y v => (g.known (u j m) y v).2.2.1 rfl, ?_⟩
        cases x <;> first | exact s'.hears _ | exact ⟨fun _ => id, fun _ => id, List.subset_cons_self .., fun _ => id, le_rfl⟩
      · exact ⟨trivial, s'.hears _⟩
      · exact u.elim
      · have k y v := g.known u y v
        exact ⟨fun y v => ⟨(k y v).1, (k y v).2.1, .inl ((k y v).2.2.1 rfl), (k y v).2.2.2.1 (.inl rfl), (k y v).2.2.2.2⟩, fun _ => id, List.subset_append_right .., fun _ => id,
          fun _ => id, (if_pos fun y v => (k y v).2.2.1 rfl).ge⟩
      · exact ⟨trivial, s'.hears _⟩
      · exact ⟨trivial, s'.hears _⟩
    exact ⟨(this x.junk).1, fun r _ => (ih r ((h.2 r).up (Nat.sub_le ..)) (g.trans (this r).2 le_rfl)).mono fun _ _ v => ⟨v.1, (this r).2.trans v.2 le_rfl⟩⟩
theorem strange_prices (s : Trail G) (i : Party G) : Prices (strange s i) (s.known i) False 0 0 0 0 0 0 0 0 0 0 0 0 fun _ => 0 := by
  have k {x : Wish G} (h : s.Usual i x) : strange s i x ≤ 0 := (if_pos h).le
  exact ⟨fun _ => nofun, fun κ h => by constructor <;> intros <;> exact k fun j _ => h j, fun κ h _ _ _ _ _ _ _ => k fun j _ => h j, fun κ h _ _ _ _ => k fun j _ => h j,
    fun _ => k trivial, False.elim, fun _ _ _ _ _ h => k h, fun _ _ => k trivial, fun _ _ _ => k trivial, False.elim⟩
theorem obeys_sends (u τ) (L : List (Party G)) (o : ∀ j ∈ L, j ≠ i) : ∀ s : Trail G, (i, u) ∈ s.drawn → L.length ≤ s.left →
    Obeys (acting i) s (L.mapM fun j => wish (.send u τ j)) fun c s' => s.Grown L.length s' ∧ ∀ j ∈ L, (i, j, ((L.zip c).lookup j).getD 0) ∈ s'.sent := by
  induction L with
  | nil => exact fun s _ _ => ⟨.refl .., nofun⟩
  | cons j L ih =>
    intro s d l
    rw [List.length_cons] at l
    rw [List.mapM_cons]
    refine ⟨⟨o j (.head _), d, by omega⟩, fun c _ => (ih (fun k m => o k (.tail _ m)) (s.next (.wish i (.send u τ j)) c) d (show _ ≤ s.left - 1 by omega)).bind fun cs s' v =>
      ⟨Trail.Grown.trans (n := 1) (by exact ⟨List.subset_cons_self .., fun _ => id, fun _ => id, fun _ => id, show s.left ≤ s.left - 1 + 1 by omega⟩) v.1 (by simp [Nat.add_comm]), fun j' m => ?_⟩⟩
    rw [List.zip_cons_cons, List.lookup_cons]
    cases e : j' == j
    · exact v.2 j' ((List.mem_cons.1 m).resolve_left (by simpa using e))
    · cases eq_of_beq e; exact v.1.1 (.head _)
theorem obeys_flows (κ : Party G → Option (Handle G)) (rid R) (N : Party G → ℕ) {k} (g : Fin k → Party G) : ∀ s : Trail G, (∀ j, s.known i false j (κ j)) →
    (∀ j, ∀ x ∈ κ j, (i, x.1) ∈ s.hashes) → (∀ j, s.known i true j (κ j) ∨ 1 ≤ N j) → ∑ j, N (g j) ≤ s.left →
    Obeys (acting i) s (each k fun j => do pure (← wish (.flow (g j) (κ (g j)) rid true R), ← wish (.flow (g j) (κ (g j)) rid false R)))
      fun _ s' => s.Grown (∑ j, N (g j)) s' ∧ ∀ j, s'.known i true (g j) (κ (g j)) := by
  induction k with
  | zero => exact fun s _ _ _ _ => ⟨.refl .., nofun⟩
  | succ k ih =>
    intro s h heard new l
    rw [Fin.sum_univ_succ] at l ⊢
    let s₁ := s.next (.wish i (.flow (g 0) (κ (g 0)) rid true R)) 0
    have g₁ : s.Grown (N (g 0)) s₁ := ⟨fun _ => id, List.subset_append_right .., fun _ => id, fun _ => id, by
      simp only [s₁, Trail.next]; split_ifs with v
      · omega
      · have := (new (g 0)).resolve_left fun w => v fun x m => (w x m).2.2.1 rfl; omega⟩
    have k₁ : s₁.known i true (g 0) (κ (g 0)) := fun x m => ⟨(h _ x m).1, (h _ x m).2.1, fun _ => List.mem_append_left _ (List.mem_map.2 ⟨x, by simpa using m, rfl⟩),
      fun _ => heard _ x m, (h _ x m).2.2.2.2⟩
    let s₂ := s₁.next (.wish i (.flow (g 0) (κ (g 0)) rid false R)) 0
    have g₂ : s₁.Grown 0 s₂ := ⟨fun _ => id, List.subset_append_right .., fun _ => id, fun _ => id, (if_pos fun x m => (k₁ x m).2.2.1 rfl).ge⟩
    have g₃ := g₁.trans g₂ le_rfl
    refine ⟨fun x m => ⟨(h _ x m).1, (h _ x m).2.1, (new _).imp (fun w => (w x m).2.2.1 rfl) fun w => by omega, heard _ x m, (h _ x m).2.2.2.2⟩, fun _ _ =>
      ⟨fun x m => ⟨(k₁ x m).1, (k₁ x m).2.1, .inl ((k₁ x m).2.2.1 rfl), heard _ x m, (h _ x m).2.2.2.2⟩, fun _ _ => (ih (fun j => g j.succ) s₂ (fun j => g₃.known (h j)) heard
      (fun j => (new j).imp_left g₃.known) (by have := g₃.2.2.2.2; omega)).bind fun _ s' v => ⟨g₃.trans v.1 (by omega), Fin.cases (v.1.known (g₂.known k₁)) v.2⟩⟩⟩
theorem via_then {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := Hop.via_bind ..
theorem via_each {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) {k} (f : Fin k → Prog Q R α) :
    (each k f).via h = each k fun j => (f j).via h := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [each, via_then, ih]; rfl
theorem not_mate {i j : Party G} {τ : Task G} (hi : i ∈ everyone τ) (m : j ∈ mates i τ) : j ≠ i := by
  unfold mates at m; split at m
  · cases m
  · exact ne_of_mem_erase m
  · split_ifs at m with v
    exacts [ne_of_mem_erase m, fun e => v (e ▸ m)]
theorem hashed_cohort (κ : Ring G) (ρ r) : hashed (.wish i (.old κ (.hash (cohort ρ)))) r = [(i, ⟨r, ρ, ρ⟩)] := by
  have h : ∃ ρ', cohort (G := G) ρ = cohort ρ' := ⟨ρ, rfl⟩
  have e : h.choose = ρ := (Task.keygen.inj (Hashed.rid.inj h.choose_spec).1).symm
  rw [hashed, dif_pos h, e]
theorem everyone_members {τ : Task G} (ht : τ.Ok) : everyone τ ⊆ G.members τ.committee ∪ G.members (target τ) := by
  refine union_subset_union ht.1 ?_
  cases τ; exacts [empty_subset _, empty_subset _, Subset.refl _]
theorem name_made (a : Seat G) (i j cx x) : (a.name i j cx x).1 = ⟨cx, a.proc.t.committee, target a.proc.t⟩ := by unfold Seat.name; dsimp only; split_ifs <;> rfl
theorem obeys_context (τ parts) : Obeys (acting i) s (contextOf τ parts) fun cx s' => s.Grown 0 s' ∧
    (τ matches .reshare .. ∨ cx = block 64 (parts.getD 3 []) 0) ∧ (τ matches .reshare .. → (i, ⟨cx, τ.committee, target τ⟩) ∈ s'.hashes) := by
  unfold contextOf; split_ifs with v
  exacts [⟨trivial, fun _ _ => ⟨s.hears _, .inl v, fun _ => .head _⟩⟩, ⟨.refl .., .inr rfl, fun w => (v w).elim⟩]
theorem obeys_greet (hG : G.Fit) {a : Seat G} (ha : a.Fit (s.known i) i) (l : 256 ≤ s.left) (nonces cts list own) :
    Obeys (acting i) s (a.greet W i nonces cts list own) fun y s' => s.Grown 256 s' ∧ ∀ z ∈ y, z.2.1.Fit (s'.known i) i ∧ z.2.2 = none := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show Obeys _ s (ite _ _ _) _
  split
  · exact ⟨.refl .., fun _ m => by cases m; exact ⟨ha, rfl⟩⟩
  refine ⟨nofun, fun rid _ => ⟨nofun, fun th _ => (obeys_context ..).bind fun cx s₁ ⟨g₁, hcx, heard⟩ => ?_⟩⟩
  have g : s.Grown 0 s₁ := ((s.hears _).trans (Trail.hears ..) le_rfl).trans g₁ le_rfl
  clear g₁
  replace ha := g.seat ha
  let κ : Party G → Option (Handle G) := fun j => if j ∈ mates i a.proc.t then some (a.name i j cx (cts j)) else a.ring j
  let b : Seat G := { a with proc := { a.proc with rid := rid, first := th, th := th }, ring.of := κ }
  have c : ∑ j, (if j ∈ mates i a.proc.t then 1 else 0) ≤ 256 := by
    rw [← card_filter]; exact (card_le_card fun j m => mates_sub _ (mem_filter.1 m).2).trans (everyone_le hG ha.1.1)
  show Obeys _ s₁ ((dealt i a.proc.t).via (b.needs W i th) >>= _) _
  rw [dealt, via_then, via_each, LawfulMonad.bind_assoc]
  refine (obeys_flows κ rid a.ring.new (fun j => if j ∈ mates i a.proc.t then 1 else 0) id s₁ (fun j => ?_) (fun j x w => ?_) (fun j => ?_)
    (c.trans (l.trans g.2.2.2.2))).bind fun keys s' v => ?_
  · simp only [κ]; split_ifs with m
    exacts [ha.2.2 j m cx _ hcx, fun x w => ⟨(ha.2.1 j x w).1, (ha.2.1 j x w).2.1, nofun, fun _ => (ha.2.1 j x w).2.2.2.1 (.inl rfl), (ha.2.1 j x w).2.2.2.2⟩]
  · simp only [κ] at w; split_ifs at w with m
    swap; · exact (ha.2.1 j x w).2.2.2.1 (.inl rfl)
    by_cases r : a.proc.t matches .reshare ..
    · cases w; rw [name_made]; exact heard r
    · refine (ha.2.2 j m cx _ hcx x w).2.2.2.1 (.inr ?_)
      cases w; rw [name_made]; revert r; cases a.proc.t <;> simp [target]
  · by_cases m : j ∈ mates i a.proc.t
    exacts [.inr (if_pos m).ge, .inl (by simpa only [κ, if_neg m] using ha.2.1 j)]
  refine (obeys_of (s := s') ((((pay_less (pay_send ..) (toward_le 0 (fun _ => 0) 0 0)).bind (m := 0) (T := fun y : Out G × Memory G => Calmed y.2) (f := fun y => pure (y.1, { batch := some y.2 })) fun _ _ => .ret nofun).via
    (pay_needs (b := b) (strange_prices s' i) v.2 th)).up (by simp)) (.refl s' 0)).bind fun y s'' w => ⟨(g.trans v.1 le_rfl).trans w.2 (by simpa using c), fun _ m => ?_⟩
  cases m
  exact ⟨⟨⟨ha.1.1, w.1⟩, fun j => w.2.known (v.2 j), fun j m cx x u => w.2.known (v.1.known (ha.2.2 j m cx x u))⟩, rfl⟩
theorem trail_easy (hG : G.Fit) {q : Desk G} (hq : q.Fit (s.known i) i) {x} (e : Easy x) :
    Obeys (acting i) s (q.step W i x) fun y s' => s.Grown 256 s' ∧ y.2.Fit (s'.known i) i :=
  (obeys_of ((pay_desk (strange_prices s i) hG hq x (.inl e) fun _ _ v => by cases v; exact e).up (by simp [price, rate])) (.refl s 0)).mono fun _ _ v =>
    ⟨(Trail.Grown.refl s 0).trans v.2 (Nat.zero_le _), v.2.desk v.1.1⟩
theorem trail_give (hG : G.Fit) {q : Desk G} (hq : q.Fit (s.known i) i) (l : 256 ≤ s.left) (p x) :
    Obeys (acting i) s (q.give W i p x) fun y s' => s.Grown 256 s' ∧ y.2.Fit (s'.known i) i := by
  rcases x with x | ⟨nonces, cts, list, own⟩
  · exact trail_easy hG hq (x := .inr (.give p (.layer x))) trivial
  have idle : Obeys (acting i) s (pure ({}, q) : Acts G (Said G × Desk G)) fun y s' => s.Grown 256 s' ∧ y.2.Fit (s'.known i) i := ⟨.refl .., hq⟩
  rw [Desk.give]; split
  swap; · exact idle
  rename_i a ha
  rw [Seat.take]; split_ifs
  swap; · exact idle
  refine (obeys_greet hG (hq.1 p a ha) l ..).bind fun y s' v => ?_
  rcases y with _ | ⟨w, b, y⟩
  · exact ⟨v.1, v.1.desk hq⟩
  obtain ⟨f, rfl⟩ := v.2 _ rfl
  exact ⟨v.1, (v.1.desk hq).put p (fun a m => by cases m; exact f) nofun⟩
theorem block_ofFn (u : Dig) : block 64 (List.ofFn u) 0 = u := by
  funext k; simp only [block, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, dif_pos, Option.getD_some]
theorem obeys_admits (τ) (κ : Ring G) (parts) : Obeys (acting i) s (admits τ κ parts) fun y s' => s.Grown 0 s' ∧
    (y → (i, ⟨block 64 (parts.getD 3 []) 0, τ.committee, τ.committee⟩) ∈ s'.hashes) :=
  ⟨nofun, fun u _ => ⟨nofun, fun _ _ => ⟨(s.hears _).trans (Trail.hears ..) le_rfl, fun e => List.mem_append_right _ (List.mem_append_left _ (by
    rw [hashed_cohort, (of_decide_eq_true e).1, block_ofFn]; exact .head _))⟩⟩⟩
theorem trail_desk (hG : G.Fit) {q : Desk G} (hq : q.Fit (s.known i) i) (l : 256 ≤ s.left) (x) :
    Obeys (acting i) s (q.step W i x) fun y s' => s.Grown 256 s' ∧ y.2.Fit (s'.known i) i := by
  rcases x with x | ⟨p, τ, u, parts⟩ | _ | ⟨p, x⟩ | ⟨p, y⟩
  · exact trail_easy hG hq trivial
  · have idle {s'} (g : s.Grown 0 s') : Obeys (acting i) s' (pure ({}, q) : Acts G (Said G × Desk G)) fun y s' => s.Grown 256 s' ∧ y.2.Fit (s'.known i) i :=
      ⟨g.trans (.refl _ 0) (by omega), g.desk hq⟩
    rw [Desk.step]; split
    swap; · exact idle (.refl ..)
    rename_i x hx
    by_cases m : q.procs p = none ∧ τ.Ok ∧ i ∈ everyone τ
    swap; · rw [if_neg m]; exact idle (.refl ..)
    rw [if_pos m]
    refine (obeys_admits ..).bind fun y s₁ ⟨g₁, heard⟩ => ?_
    cases y
    · exact idle g₁
    have c : (placed τ (mates i τ)).length ≤ 256 := length_placed.trans_le ((card_le_card (mates_sub τ)).trans (everyone_le hG m.2.1))
    refine ⟨nofun, fun y _ => (obeys_sends u _ _ (fun j n => not_mate m.2.2 (mem_placed.1 n)) (s₁.next (.wish i (.old x.2 (.nonce u))) y) (.head _)
      (c.trans (l.trans g₁.2.2.2.2))).bind fun cs s' v => ?_⟩
    have g₂ : s₁.Grown 256 s' := Trail.Grown.trans (n := 0) (by exact ⟨fun _ => id, fun _ => id, List.subset_cons_self .., fun _ => id, le_rfl⟩) v.1 (by omega)
    have g : s.Grown 256 s' := g₁.trans g₂ le_rfl
    refine ⟨g, List.append_nil q.named ▸ (g.desk hq).put p (l := []) (fun a n => ?_) nofun⟩
    cases n
    refine ⟨⟨m.2.1, nofun⟩, fun j => g.known (hq.holds (fun _ => nofun) hx j), fun j n cx y hcx z e => ⟨not_mate m.2.2 n, ?_, nofun, fun one => ?_, ?_⟩⟩ <;> cases e
    · have := v.2 j (mem_placed.2 n)
      unfold Handle.from Seat.name; dsimp only; split_ifs <;> exact this
    · rw [name_made] at one ⊢
      replace one : τ.committee = target τ := one.resolve_left nofun
      obtain r | rfl := hcx
      · cases τ <;> first | exact (m.2.1.2.2.2.1 one.symm).elim | cases r
      · exact g₂.2.2.2.1 (one ▸ heard rfl)
    · rw [name_made]
      exact insert_subset (everyone_members m.2.1 m.2.2) (singleton_subset_iff.2 (everyone_members m.2.1 (mates_sub τ n)))
  · exact trail_easy hG hq trivial
  · exact trail_give hG hq l p x
  rw [Desk.step]
  refine (obeys_of (P := fun _ => True) ?_ (.refl s 0)).bind fun x s' v => (trail_give hG (v.2.desk hq) (l.trans v.2.2.2.2.2) p x).bind fun _ _ w => ⟨v.2.trans w.1 le_rfl, w.2⟩
  cases e : q.procs p
  exacts [.ret trivial, pay_read (strange_prices s i) (hq.1 _ _ e).2.1 y]
variable {fin : α → Seats W → X Bool}
theorem obeys_world (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    Obeys trail ⟨[], [], [], [], 256 * M⟩ ((worldBy W fin).run A ()) fun _ _ => True := by
  refine obeys_run (w := tally (!Threshold.Move.isOracle ·)) (m := M) (worldBy W fin) (fun m s r => r.Fit s.known ∧ 256 * m ≤ s.left) ⟨opening_fit _, le_rfl⟩
    ?_ ?_ fun i => tally_of (hM i)
  · intro x (r : Seats W) m s ⟨f, l⟩ o
    refine Obeys.inl (p := moving' x r) ?_
    rcases x with ((z | z) | z) | ⟨i, run, x⟩ | i | ⟨c, j⟩
    iterate 3 exact ⟨trivial, fun _ _ => ⟨trivial, f, l⟩⟩
    all_goals
      change 1 ≤ m at o
      have l' : 256 * (m - 1) ≤ s.left := by omega
      simp only [moving']; split_ifs
    · rw [map_eq_pure_bind]
      exact (obeys_wish (trail_desk hG (f i) (by omega) x)).bind fun y s' v => ⟨trivial, Seats.Fit.step (fun j => v.1.desk (f j)) v.2,
        show 256 * (m - 1) ≤ _ by have := v.1.2.2.2.2; omega⟩
    exacts [⟨trivial, f, l'⟩, ⟨trivial, f, l'⟩, ⟨trivial, fun _ _ => ⟨trivial, f, l'⟩⟩, ⟨trivial, fun _ _ => ⟨trivial, f, l'⟩⟩, ⟨trivial, f, l'⟩]
  · intro a r s
    show Obeys _ s ((fin a r).via _) _
    induction fin a r with
    | ret => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem world_owns (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Owns ((worldBy W fin).run A) := (owned_of (obeys_world hG hM)).1
theorem world_drew (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Drew ((worldBy W fin).run A ()) [] := (owned_of (obeys_world hG hM)).2.1
theorem world_bound (hG : G.Fit) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Bound ((worldBy W fin).run A ()) [] := (owned_of (obeys_world hG hM)).2.2
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
