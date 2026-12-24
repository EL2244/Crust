import Nunatak.Whole.Bound.Proof.Pair
import Nunatak.Engine.Keygen.Proof.Bind.Top
/-! # The claims of the whole with the binding from those of its layers -/
noncomputable section
namespace Nunatak.Whole.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Engine.Keygen.Bind (draws)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ) (k : ℕ)

/-! ## The counts -/
theorem guarded_paired (o : BindCall G κ L → Bool) : Guarded (paired G κ L c) o := fun _ x => by
  show (guard x).Calls o _
  rcases guard_cases x with ⟨-, e⟩ | ⟨r, e⟩ <;> rw [e]
  exacts [Prog.Calls.call x, trivial]
theorem outside_calls [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) {o : BindCall G κ L → Bool} {m : ℕ}
    (h₁ : ∀ k i, o (.inr (.share k i)) = false) (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false)
    (h₃ : ∀ k i, o (.inr (.link k i)) = false) (h : B.KeyCalls o m) : (outside c e e' Fw expandA H C strong B).Calls o m :=
  first_calls (guarded_paired c o) (ι := Nunatak.Key × Bool) B.first [] (f := fun i b => B.rest b.2 i.1 i.2)
    (fun b _ hb => (after_calls c e e' Fw H expandA C (X := paired G κ L c) ⟨fun _ _ => .call_zero (h₁ ..) 0,
      fun _ _ _ _ => .call_zero (h₂ ..) 0, fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩ strong b.1.1 fun pk t =>
        two_calls B _ _ pk t (guarded_paired c o _) (hb (pk, t))).map) fun i => h i.1 i.2
/-- Both stages behind the guard make no more calls of a class than the forger. -/
theorem both_calls {W : World} {X : Runs L} (B : Forger X F M W) {o : X.O → Bool} (hg : Guarded X o) {m : ℕ} (h : B.KeyCalls o m)
    (pk b) : ((B.one.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)) >>= fun r => B.two r.1.1 r.1.2 pk b).Calls
      (Sum.elim o fun _ => false) m := by
  suffices ∀ (p : Prog X.O X.RO (ℕ × B.σ)) S m, ((p.via fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)) >>=
      fun r => B.rest r.2 pk b).Calls (Sum.elim o fun _ => false) m →
      (((p.serve (fun x opened => (·, (X.opens x).toList ++ opened) <$> X.guard (fun _ => False) x) S).via
        fun y => call (R := Two X.RO (BatchReply F M W)) (.inl y)) >>= fun r => B.two r.1.1 r.1.2 pk b).Calls
        (Sum.elim o fun _ => false) m from this B.first [] m (h pk b)
  intro p
  induction p using Prog.induction_do with
  | hp a => exact fun S m h => two_calls B _ _ pk b (hg _) h
  | hs β l k ih => exact fun S m h x => ih x S m (h x)
  | hc x k ih =>
    intro S m h
    simp only [via_bind, via_call, bind_assoc, serve_seq, serve_call, bind_map_left] at h ⊢
    exact (calls_inl (hg _ x)).bind_le (fun r => ih r _ _ (h.2 r)) (le_of_eq (Nat.add_sub_cancel' h.1))
theorem onPair_calls {W : World} (B : Forger (paired G κ L c) F M W) {o : Bytes.ByteCall G κ L → Bool} {l a b d q : ℕ}
    (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (hl : ∀ x, (o (.inl x)).toNat ≤ l) (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
    (hb : ∀ k i bad h xs, (o (.inr (.deliver k i bad h xs))).toNat ≤ b) (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    (hd : B.KeyCalls Keygen.Bind.isDeliver d) (hq : B.KeyCalls Sum.isLeft q) :
    (onPair c D nm Mac prf expandA dg k B).KeyCalls (Sum.elim o fun _ => false) (l * q + (301 * l + b) * d + (a + 2 * b)) := by
  intro pk t
  let j := min (pairAt c k (c + 1)) (pairAt c k (c + 2))
  have := Keygen.Bind.serve_budget (h := beside (Z := BatchCall F M W) (RZ := BatchReply F M W) (front c D nm Mac prf expandA dg k))
    (o' := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (k₁ := l) (k₂ := 301 * l + b)
    (fun u => if u.1.length ≤ j then a + 2 * b else 0) ?_ (both_calls B (guarded_paired c _) hq pk t)
    (both_calls B (guarded_paired c _) hd pk t) ([], fun _ => none)
  · rw [serve_seq, beside_inl] at this
    have e : (do
        let (_, x) ← (onPair c D nm Mac prf expandA dg k B).first.via fun y =>
          call (R := Two (wired G κ L L').RO (BatchReply F M W)) (.inl y)
        (onPair c D nm Mac prf expandA dg k B).rest x pk t) = Prod.fst <$> (((B.one.serve (front c D nm Mac prf expandA dg k)
          ([], fun _ => none)).via fun y => call (R := Two (wired G κ L L').RO (BatchReply F M W)) (.inl y)) >>= fun r =>
            (B.two r.1.1.1 r.1.1.2 pk t).serve (beside (front c D nm Mac prf expandA dg k)) r.2) := by
      rw [map_bind]
      exact ((congrArg (· >>= _) (via_map ..)).trans (bind_map_left ..)).trans
        (congrArg _ (funext fun r => onPair_rest c D nm Mac prf expandA dg k B (r.1.1, r.2) pk t))
    rw [e]
    exact (this.mono (Nat.add_le_add_left (if_pos (Nat.zero_le _)).le _)).map
  · rintro (x | x) ⟨s, z⟩
    · refine ⟨if Keygen.Bind.isStart x ∧ s.length = j then a + 2 * b else 0, by dsimp only; split_ifs <;> omega, calls_inl (calls_inl ?_),
        leaves_via (leaves_mono (front_length c D nm Mac prf expandA dg k x (s, z)) fun y hy => ?_) _⟩
      · exact Keygen.Bind.others_calls c D nm Mac prf expandA dg (pairAt c k) one hl ha hb h₁ h₂ h₃ x s z
      · dsimp only at hy ⊢
        rw [hy]
        cases Keygen.Bind.isStart x <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, true_and, false_and, if_false] <;>
          split_ifs <;> omega
    · exact ⟨0, Nat.zero_le _, (Prog.Calls.call_zero rfl _).map, fun _ => (zero_add _).le⟩
theorem counts : Counts := by
  intro W expandA G κ F M L L' D nm Mac prf c dg B k one A
  refine ⟨fun d q h => ?_, fun o m h y pk t => ?_⟩
  · have hd : B.KeyCalls Keygen.Bind.isDeliver d := Bytes.recount h.1 (by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl)
    have a := onPair_calls c D nm Mac prf expandA dg k B (o := fun x => x matches .inr (.deliver ..)) (l := 0) (a := 0) (b := 1) one
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
    have b := onPair_calls c D nm Mac prf expandA dg k B (o := Sum.isLeft) (l := 1) (a := 0) (b := 0) one
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
    have z := onPair_calls c D nm Mac prf expandA dg k B (o := fun x => x matches .inr (.start _)) (l := 0) (a := 1) (b := 0) one
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
    refine ⟨Bytes.recount (o := Sum.elim (fun x => x matches .inr (.start _)) fun _ => false) (fun pk t => (z pk t).mono (by omega)) ?_,
      Bytes.recount (o := Sum.elim (fun x => x matches .inr (.deliver ..)) fun _ => false) (fun pk t => (a pk t).mono (by omega)) ?_,
      Bytes.recount (o := Sum.elim Sum.isLeft fun _ => false) (fun pk t => (b pk t).mono (by omega)) ?_⟩
    all_goals rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl
  · rw [onPair_rest, ← one_mul m]
    refine ((two_calls B _ _ pk t (o₁ := fun _ => false) (fun _ => .none _ _) (h _ pk t)).serve (k := 1) ?_ _).map
    rintro (x | x) s
    · exact calls_inl (.none _ _)
    · rw [one_mul]; exact (Prog.Calls.call (o := Sum.elim (fun _ => false) o) _).map

/-! ## One pair at a time -/
theorem wins_pair {Y : Type} {s : List (Keygen.Bind.Run G κ Y)} (t : Keygen.Bind.Inv c s) {y : ℕ × Prop}
    (h : Wins c y (s.map (·.note))) (nu : ¬ Keygen.Bind.Unbound c (s.map (·.note))) :
    y.2 ∧ Keygen.Bind.Clean c (s.map (·.note)) (pairAt c y.1) := by
  obtain ⟨g, i, m, e, pa, no, op⟩ := h
  obtain ⟨k₁, l₁, k₂, l₂, ⟨-, x⟩, cl⟩ := Keygen.Bind.wins_clean t (y := ((pairAt c y.1 i, i), y.2))
    ⟨g, m, e, by rw [pa]; rfl, no, op⟩ nu
  obtain ⟨r, er, rfl⟩ := Keygen.Bind.note_at e
  have hi := (((t r (List.mem_of_getElem? er)).2 i).2 _ pa).1
  have x' := (cl i hi _ (x ▸ e)).2.2.1 _ pa
  have ne : c + 2 ≠ c + 1 := (by decide : ∀ c : Party, c + 2 ≠ c + 1) c
  obtain ⟨rfl, rfl⟩ : y.1.unpair.1 = k₁ ∧ y.1.unpair.2 = k₂ := by
    dsimp only [pairAt, Keygen.Bind.pair] at x x'
    rcases (by decide : ∀ i c : Party, i ≠ c → i = c + 1 ∧ Keygen.third i c = c + 2 ∨ i = c + 2 ∧ Keygen.third i c = c + 1) i c hi with
      ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a, if_pos a] at x; rw [b, if_neg ne, if_neg ne] at x'; exact ⟨x, x'⟩
    · rw [a, if_neg ne, if_neg ne] at x; rw [if_pos b, if_pos b] at x'; exact ⟨x', x⟩
  exact ⟨g, cl⟩
theorem passed_stays {α : Type} (p : Keygen.Bind.Adversary G κ (Raw L) α) {s : Keygen.Bind.Runs G κ (Raw L) L'}
    (t : Keygen.Bind.Inv c s) {m a : ℕ} {j : Party} (h : ∃ r, s[m]? = some r ∧ r.note.passed j = some a) :
    Leaves (fun y => ∃ r, y.2[m]? = some r ∧ r.note.passed j = some a)
      (p.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) :=
  leaves_mono (leaves_serve (Inv := fun u => Keygen.Bind.Inv c u ∧ ∃ r, u[m]? = some r ∧ r.note.passed j = some a) (fun x u hu =>
    leaves_mono (Keygen.Bind.host_next c D nm Mac prf expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)
      fun y n => ⟨n.inv hu.1, by
        obtain ⟨r, er, o⟩ := hu.2
        obtain ⟨r', er', g⟩ := (n.tidy fun r hr => (hu.1 r hr).1).2 m r er
        exact ⟨r', er', g.passed j a o⟩⟩) p ⟨t, h⟩) fun _ h => h.2
/-- A clean pair is won only if both of its runs started in the first stage. -/
theorem first_pairs [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) {n₁ : ℕ}
    (hn : B.first.Calls Keygen.Bind.isStart n₁) :
    Leaves (fun y => y.1.2 → Keygen.Bind.Clean c (y.2.map (·.note)) (pairAt c y.1.1) → y.1.1 < n₁ ^ 2)
      ((outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) := by
  have o : outside c e e' Fw expandA H C strong B = B.one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) := rfl
  have h1 : B.one.Calls Keygen.Bind.isStart n₁ := by
    rw [← one_mul n₁]
    exact hn.serve (fun x _ => by rw [one_mul]; exact (guarded_paired c _ (fun _ => False) x).map) _
  rw [o, serve_seq]
  refine leaves_bind (Keygen.Bind.leaves_and (Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _)
    (Keygen.Bind.play_length c D nm Mac prf expandA dg _ h1)) ?_
  rintro ⟨⟨⟨k, x⟩, opened⟩, s⟩ ⟨t, l⟩
  dsimp only at t l ⊢
  rw [serve_map]
  refine leaves_map _ ?_
  by_cases hk : k < n₁ ^ 2
  · exact leaves_all (fun _ _ _ => hk) _
  have ne : c + 2 ≠ c + 1 := (by decide : ∀ c : Party, c + 2 ≠ c + 1) c
  have out : ¬ (pairAt c k (c + 1) < s.length ∧ pairAt c k (c + 2) < s.length) := fun h => hk (by
    simp only [pairAt, Keygen.Bind.pair, if_true, if_neg ne] at h
    rw [← Nat.pair_unpair k]
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2))
  have read (i) : ((paired G κ L c).share k i).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s =
      pure (Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k i) i, s) := by simp only [ask, serve_call]; rfl
  have kept {j v} (h : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k j) j = some v) :
      ∃ a < s.length, pairAt c k j < s.length ∧ ∃ r, s[pairAt c k j]? = some r ∧ r.note.passed j = some a := by
    unfold Keygen.Bind.shareOf at h
    split at h
    · cases h
    rw [List.getElem?_map] at h
    rcases er : s[pairAt c k j]? with _ | r
    · rw [er] at h; cases h
    rw [er] at h
    have g := (t r (List.mem_of_getElem? er)).2 j
    obtain ⟨a, pa⟩ := Option.isSome_iff_exists.1 (g.1.gate.resolve_right fun z => by rw [Option.map_some, Option.bind_some, z.2] at h; cases h)
    obtain ⟨-, r', -, ea, -⟩ := g.2 a pa
    exact ⟨a, (List.getElem?_eq_some_iff.1 ea).1, (List.getElem?_eq_some_iff.1 er).1, r, rfl, pa⟩
  have lone {j v} (hj : j ≠ c) (h : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k j) j = some v)
      (far : pairAt c k j < s.length → s.length ≤ pairAt c k (Keygen.third j c)) (p : Keygen.Bind.Adversary G κ (Raw L) Prop) :
      Leaves (fun y => y.1 → Keygen.Bind.Clean c (y.2.map (·.note)) (pairAt c k) → k < n₁ ^ 2)
        (p.serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) := by
    obtain ⟨a, la, lj, pa⟩ := kept h
    refine leaves_mono (passed_stays c D nm Mac prf expandA dg p t pa) fun y ⟨r, er, pr⟩ _ cl => ?_
    have := (cl j hj _ (Keygen.Bind.at_note er)).2.2.1 a pr
    have := far lj
    omega
  obtain ⟨h₁, h₂, t₁, t₂⟩ := (by decide : ∀ c : Party, c + 1 ≠ c ∧ c + 2 ≠ c ∧ Keygen.third (c + 1) c = c + 2 ∧
    Keygen.third (c + 2) c = c + 1) c
  simp only [after_eq, serve_seq, read, pure_bind]
  rcases x₁ : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k (c + 1)) (c + 1) with _ | v₁ <;>
    rcases x₂ : Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k (c + 2)) (c + 2) with _ | v₂
  · exact fun h => h.elim
  · exact lone h₂ x₂ (fun h => t₂ ▸ not_lt.1 fun h' => out ⟨h', h⟩) _
  · exact lone h₁ x₁ (fun h => t₁ ▸ not_lt.1 fun h' => out ⟨h, h'⟩) _
  · obtain ⟨_, -, a, -⟩ := kept x₁
    obtain ⟨_, -, b, -⟩ := kept x₂
    exact absurd ⟨a, b⟩ out
theorem reduces_of (binds : Keygen.Bind.Binds) (one : Keygen.Bind.OnePair) : Reduces := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J n₁ n ⟨h₁, hn⟩
  have hn := outside_calls c expandA e e' Fw H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn
  replace hn : (outside c e e' Fw expandA H C strong B).Calls Keygen.Bind.isStart n :=
    .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  have fp := first_pairs c D nm Mac prf expandA dg e e' Fw H C strong B
    (h₁.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
  have bd := binds G κ _ L' D nm Mac prf expandA c dg _ _ n (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
  let p := (outside c e e' Fw expandA H C strong B).serve (Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Keygen.Bind.Runs G κ (Raw L) L') : Prop :=
    (y.1.1 = k ∧ y.1.2) ∧ Keygen.Bind.Clean c (y.2.map (·.note)) (pairAt c k)
  have a := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J)
    (B := fun y => ∃ k ∈ pairs J n₁, A k y) (C := fun y => Keygen.Bind.Unbound c (y.2.map (·.note))) fun y hy h => by
      refine (Classical.em _).elim .inr fun nu => .inl ?_
      obtain ⟨g, cl⟩ := wins_pair c (Keygen.Bind.law_leaves _ (Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) y hy) h.1 nu
      exact ⟨_, mem_filter.2 ⟨mem_range.2 (Keygen.Bind.law_leaves _ fp y hy g cl), h.2⟩, ⟨rfl, g⟩, cl⟩
  have b := (Keygen.Bind.pr_exists_le (Env.random Keygen.Call.law) p (pairs J n₁) A).trans (sum_le_sum fun k _ =>
    le_of_eq_of_le (by rw [← one, Keygen.Bind.chance_eq, serve_map, Functor.map_map])
      (pair_le c D nm Mac prf expandA dg k e e' Fw H C strong B))
  rw [Keygen.Bind.chance_eq] at bd
  rw [chance, collides, Keygen.Bind.chance_eq, add_assoc]
  exact a.trans (add_le_add b bd)
theorem rare_of (h : Keygen.Bind.Birthday) : Rare := fun H expandA G κ _ _ e e' _ L' C D nm Mac Fw prf c strong B d q hB =>
  h G κ _ L' D nm Mac prf expandA c _ _ d q
    ((outside_calls c expandA e e' Fw H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hB.1).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
    (outside_calls c expandA e e' Fw H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hB.2)

/-! ## The bounds -/
theorem card_field (ι : (Fin 11 → Fq) ≃ G.E) : 2 ^ 16 < Fintype.card G.E := by
  have a := Fintype.card_le_of_injective (fun x : ZMod q => ι fun _ => x) fun x y h => congrFun (ι.injective h) 0
  rw [ZMod.card] at a
  exact lt_of_lt_of_le (by norm_num) a
theorem binding_le (h : Rare) [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (n : ℕ) {d q : ℕ}
    (hB : Generates c B d q) : collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 ≤
      binding c e e' Fw D nm Mac prf expandA dg H C strong B n d q := by
  refine add_le_add_left ?_ _
  split
  · subst_vars; exact h H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong B d q hB
  · rfl
theorem realizes_of (r : Reduces) (h : Rare) (kb : Bytes.Kmac.Realizes) : Realizes := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac K ι c dg strong B J n₁ n d q m r' b one hn hB hc hw W Fw prf A S
  refine (r H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J n₁ n hn).trans ((add_assoc ..).le.trans (add_le_add
    (sum_le_sum fun k _ => ?_) (binding_le c D nm Mac prf expandA dg h e e' Fw H C strong B n hB)))
  obtain ⟨n₁, n₂⟩ := counts W expandA G κ F M L L' D nm Mac prf c dg B k one
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀⟩ := hw
  have := kb H expandA G κ F M e e' L L' C D nm Mac K ι c strong (A k) {0} _ _ m r' b (card_field ι) (n₁ d q hB).2
    ⟨n₂ _ _ hc.1, n₂ _ _ hc.2⟩
    ⟨n₂ _ _ w₁, n₂ _ _ w₂, n₂ _ _ w₃, n₂ _ _ w₄, n₂ _ _ w₅, n₂ _ _ w₆, n₂ _ _ w₇, n₂ _ _ w₈, n₂ _ _ w₉, n₂ _ _ w₁₀⟩
  simp only [sum_singleton, coe_singleton] at this
  exact this
theorem unforgeable_of (r : Reduces) (hr : Rare) (kb : Bytes.Kmac.Unforgeable) : Unforgeable := by
  intro K _ H expandA G κ F M e e' L L' C D nm Mac ι c dg B J n₁ n d q m r' N P b one hn hB hc hw hN hP W Fw prf A B' w rare
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀⟩ := hw
  have h (k : ℕ) := by
    obtain ⟨n₁, n₂⟩ := counts W expandA G κ F M L L' D nm Mac prf c dg B k one
    have := kb K H expandA G κ F M e e' L L' C D nm Mac ι c (A k) {0} _ _ m r' N P b (card_field ι) (n₁ d q hB).2
      ⟨n₂ _ _ hc.1, n₂ _ _ hc.2⟩
      ⟨n₂ _ _ w₁, n₂ _ _ w₂, n₂ _ _ w₃, n₂ _ _ w₄, n₂ _ _ w₅, n₂ _ _ w₆, n₂ _ _ w₇, n₂ _ _ w₈, n₂ _ _ w₉, n₂ _ _ w₁₀⟩ (n₂ _ _ hN) hP
    simp only [sum_singleton, coe_singleton] at this
    exact this
  exact ⟨(r H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg false B J n₁ n hn).trans ((add_assoc ..).le.trans (add_le_add
      (sum_le_sum fun k _ => (h k).1) (binding_le c D nm Mac prf expandA dg hr e e' Fw H C false B n hB))),
    (r H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg true B J n₁ n hn).trans ((add_assoc ..).le.trans (add_le_add
      (sum_le_sum fun k _ => (h k).2) (binding_le c D nm Mac prf expandA dg hr e e' Fw H C true B n hB)))⟩
end Nunatak.Whole.Bound
