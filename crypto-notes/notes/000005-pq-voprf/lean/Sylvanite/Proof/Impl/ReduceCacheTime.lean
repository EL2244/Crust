import Sylvanite.Proof.Impl.ReduceCacheSim
import Sylvanite.Proof.Math.Final.Guess
/-! The cost of the cache layer on all paths, in any weight that is at most linear in steps and in hashed bytes. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function

namespace Sylvanite.Impl.Cache
open Cost Final Final.Model Scheme Layer
open Seeding (WOQ WOR WForgery)
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx}
  {K : Core T cx} {n : Nums} (S : Steps K n) {w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ} {u v₀ v₁ : ℕ}
  (hu : ∀ k : ℕ, w (.inl (.inl k)) ≤ u * k) 
  (hv : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ v₀ + v₁ * b.length)

/-- What the layer adds to a call, when a step weighs `u` and a hash of `l` bytes `v₀ + v₁ l`. -/
def toll (n : Nums) (u v₀ v₁ : ℕ) : One → ℕ
  | .eval t r => u * (n.s₁ + n.a + 2 + (2 * n.b + 2) * size [t, r] + (n.b + 2) * (2 ^ 24 + 9)) +
      v₀ * n.h₁ + v₁ * (n.l₁ + size [t, r])
  | .check t x y => u * (2 * n.a + n.b + 12 + (n.b + 2) * size [t, x, y])
  | .upkeep => u * (n.s₁ + n.a + (2 ^ 24 + 9)) + v₀ * n.h₁ + v₁ * n.l₁

/-- The weight of the call that is passed on. -/
def passed (w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ) : One → ℕ
  | .eval t r => w (.inr (.eval t r))
  | .check t x y => w (.inr (.check t x (readDigest y)))
  | .upkeep => 0

def Idle (K : Core T cx) (s : cache.CachePhase) : Prop :=
  s = .Dead ∨ ∃ h, s = .Ready h ∧ Sound K s

theorem Idle.sound {s} (h : Idle K s) : Sound K s := by
  rcases h with rfl | ⟨_, -, h⟩; exacts [trivial, h]

theorem size_rep (a b ok) : size (rep a b ok).enc = 9 + (a.getD []).length + (b.getD []).length := by
  simp [size, reply_enc]; omega

include hu
theorem ret_bound {s a m k c} {p : _ → Prop} (h : Returns a m) (hc : size m ≤ c) (hp : p (some (s, m))) :
    ((env (N := N) cx).next (cacheProgram cx) k (s, a)).Bound w (u * c) p := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact ⟨(hu _).trans (by gcongr), fun _ => hp⟩

theorem ask_bound {s a m k g c p} (h : Asks a m) (e : (woqBelow (N := N)).dec m = some g)
    (hk : ∀ r, (goC (N := N) cx k s 0#u8 (clip (woqBelow.enc g r))).Bound w c p) :
    ((env (N := N) cx).next (cacheProgram cx) k (s, a)).Bound w (u * size m + w (.inr g) + c) p := by
  obtain ⟨m, rfl, rfl⟩ := h
  refine Bound.bind (n := u * size (ofMsg m)) (m := w (.inr g) + c) (P := fun _ => True)
    ⟨hu _, fun _ => trivial⟩ (fun _ _ => ?_) (by omega)
  change Comp.Bound w (Env.andThen ((woqBelow.dec (ofMsg m)).elim _ _) _) _ _
  rw [e]
  exact ⟨by omega, fun r => (hk r).mono (by omega) fun _ h => h⟩

include S hv
theorem call_bound {s} (hs : Idle K s) (q : One) (hq : long q = 0) :
    (goC (N := N) cx Env.fuel s (oneCodec.enc (.inr q)).1 (oneCodec.enc (.inr q)).2).Bound w
      (toll n u v₀ v₁ q + passed w q) fun o => ∃ s' m, o = some (s', m) ∧ Idle K s' := by
  have sh := short_of hq
  rw [fuel_eq]
  rcases hs with rfl | ⟨h, rfl, so⟩
  · refine (step_bound sh (fun O m w _ => step_dead O _ m w (by cases q <;> simp only [oneCodec] <;> decide) (by cases q <;> simp only [oneCodec] <;> decide))
      (fun O m w e => e ▸ S.light O .Dead _ m w (by simp [Light]) (e ▸ few _)) (Nat.zero_le _) hu hv
      (c := u * 9) fun O o p => ret_bound hu p.2 (by simp [size_rep]) ⟨_, _, rfl, .inl p.1⟩).mono ?_
      fun _ h => h
    cases q <;> simp only [toll, oneCodec, extra, show size [] = 0 from rfl] <;> ring_nf <;> omega
  have id : Idle K (.Ready h) := .inr ⟨h, rfl, so⟩
  obtain ⟨ck, pk, c, hh⟩ := id.sound
  rcases q with ⟨t, r⟩ | ⟨t, x, y⟩ | _
  · have sz : size [[2], t, r] = size [t, r] + 2 := by simp [size]; omega
    refine (step_bound sh (fun O m w e => step_eval hh O e (sh.2 t (by simp [oneCodec])) w)
      (fun O m w e => e ▸ S.heavy O h _ m w so (.inl rfl) (e ▸ few _) (e ▸ short_of' hq)) S.fuel.2 hu hv
      (c := u * (size [t, r] + 2) + w (.inr (.eval t r)) +
        u * (n.a + n.b * size [t, r] + (n.b + 2) * (2 ^ 24 + 9))) ?_).mono ?_ fun _ h => h
    · rintro O ⟨s, a⟩ p
      have ret : ∀ {b : Option Bytes}, (b.getD []).length ≤ 2 ^ 24 → s = .Ready h →
          Returns a (rep b none false).enc → ((env (N := N) cx).next (cacheProgram cx) (Env.fuel - 2 + 1)
            (s, a)).Bound w (u * (size [t, r] + 2) + w (.inr (.eval t r)) +
            u * (n.a + n.b * size [t, r] + (n.b + 2) * (2 ^ 24 + 9)))
            fun o => ∃ s' m, o = some (s', m) ∧ Idle K s' := fun hb e1 e2 =>
        (ret_bound hu e2 (c := 2 ^ 24 + 9) (by rw [size_rep]; simp; omega) ⟨_, _, rfl, e1 ▸ id⟩).mono
          (by ring_nf; omega) fun _ h => h
      split_ifs at p with hl
      · exact ret (by simp) p.1 p.2
      split at p
      · obtain ⟨ly, b, -, e2, e3⟩ := p
        exact ret (by cases b; exacts [Nat.zero_le _, ly]) e2 e3
      obtain ⟨k, e1, ek, em⟩ := p
      dsimp only at e1 em
      subst e1
      refine sz ▸ ask_bound hu em (g := .eval t r) rfl fun o => ?_
      have lo : size (clip o.toList) ≤ 2 ^ 24 + 1 ∧ ((clip o.toList).head?.getD []).length ≤ 2 ^ 24 := by
        cases o <;> simp [size, Cost.clip]
      have lk : k.val.length ≤ size [t, r] := by
        have := congrArg List.length ek
        simp only [str, length_bytesV, List.length_append, List.length_take] at this
        simp [size]; omega
      refine (step_bound (s := .Waiting h k) (op := 0#u8) (short_clip o.toList)
        (fun O m w e => e ▸ step_waiting hh O k ek (by rw [List.length_take]; omega) m w
          (e ▸ (clip_short _).2))
        (fun O m w e => e ▸ S.light O (.Waiting h k) 0#u8 m w (by simp [Light])
          (by rw [e]; cases o <;> simp [Cost.clip])) (Nat.zero_le _) hu hv
        (c := u * (2 ^ 24 + 9)) ?_).mono ?_ fun _ h => h
      · rintro O ⟨s, a⟩ ⟨h', p0, p1, p2⟩
        exact ret_bound hu p2 (by rw [size_rep]; simp only [Option.getD_none, List.length_nil]; omega)
          ⟨_, _, rfl, .inr ⟨h', p0, (show s = _ from p0) ▸ ⟨_, _, _, p1⟩⟩⟩
      · simp only [extra, mul_zero, add_zero, ← mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.mul_le_mul_left n.b (Nat.add_le_add lo.1 lk)
        have := lo.1
        generalize size (Cost.clip o.toList) = g at *
        ring_nf at *; omega
    · simp only [toll, passed, oneCodec]; ring_nf; omega
  · have sz : size [[3], t, x, y] = size [t, x, y] + 2 := by simp [size]; omega
    refine (step_bound sh (fun O m w e => step_check (h := h) O e w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inl ⟨rfl, _, rfl⟩) (e ▸ few _)) (Nat.zero_le _) hu hv
      (c := u * (size [t, x, y] + 2) + w (.inr (.check t x (readDigest y))) + u * (n.a + n.b + 10)) ?_).mono
      ?_ fun _ h => h
    · rintro O ⟨s, a⟩ p
      split_ifs at p
      swap
      · exact (ret_bound hu p.2 (c := 9) (by simp [size_rep]) ⟨_, _, rfl, (show s = _ from p.1) ▸ id⟩).mono (by ring_nf; omega)
          fun _ h => h
      obtain ⟨e1, em⟩ := p
      dsimp only at e1 em
      subst e1
      refine sz ▸ ask_bound hu em (g := .check t x (readDigest y)) rfl fun o => ?_
      have lo : size (clip (if o then [[]] else [])) ≤ 1 := by cases o <;> simp [size, Cost.clip]
      refine (step_bound (s := .Checking h) (op := 0#u8) (short_clip (if o then [[]] else []))
        (fun O m w e => e ▸ step_checking (h := h) O m w)
        (fun O m w e => e ▸ S.light O (.Checking h) 0#u8 m w (by simp [Light])
          (by rw [e]; cases o <;> simp [Cost.clip])) (Nat.zero_le _) hu hv
        (c := u * 9) ?_).mono ?_ fun _ h => h
      · rintro O ⟨s, a⟩ p
        exact ret_bound hu p.2 (by simp [size_rep]) ⟨_, _, rfl, (show s = _ from p.1) ▸ id⟩
      simp only [extra, mul_zero, add_zero, ← mul_add]
      have := Nat.mul_le_mul_left n.b lo
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [toll, passed, oneCodec, extra]; ring_nf; omega
  · refine (step_bound sh (fun O m w _ => step_upkeep hh O m w) (fun O m w e => e ▸ S.heavy O h _ m w so (.inr rfl) (e ▸ few _) (e ▸ short_of' hq))
      S.fuel.2 hu hv (c := u * (2 ^ 24 + 9)) fun O o p => ret_bound hu p.2
        (by have := hh.len; rw [size_rep]; simp; omega) ⟨_, _, rfl, p.1 ▸ id⟩).mono ?_ fun _ h => h
    simp only [toll, passed, oneCodec, size, List.map_nil, List.sum_nil]; ring_nf; omega

theorem finish_bound {s} (hs : Idle K s) (ms : List (List Bytes)) (hm : ∀ m ∈ ms, Cost.Short m ∧ m.length ≤ 3) (k) :
    ((cacheLayer (N := N) cx).finish (ms.map (8#u8, ·)) (k + 1) s).Bound w
      (u * (n.a * (ms.length + 1) + (n.b + 2) * (ms.map size).sum)) (· = some ms) := by
  have ex : extra s = 0 := by rcases hs with rfl | ⟨_, rfl, -⟩ <;> rfl
  induction ms with
  | nil =>
    rw [List.map_nil]
    erw [Layer.finish]
    rw [fuel_eq]
    refine (step_bound (m := []) ⟨by simp, by simp⟩ (fun O m w _ => step_end O s m w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inr (.inr (.inl rfl))) (by simp [e])) (Nat.zero_le _) hu hv
      (c := u * 0) (post := (· = some (s, []))) fun O o p => ret_bound hu p.2 le_rfl
        (by rw [p.1]; rfl)).bind (m := 0) ?_ (by simp [size, ex])
    rintro _ rfl; rfl
  | cons m ms ih =>
    rw [List.map_cons]
    erw [Layer.finish]
    rw [fuel_eq]
    refine (step_bound (hm m (by simp)).1 (fun O m' w e => e ▸ step_echo O s m' w)
      (fun O m w e => e ▸ S.light O _ _ m w (.inr (.inl rfl)) (e ▸ (hm _ (by simp)).2)) (Nat.zero_le _) hu hv
      (c := u * size m) (post := (· = some (s, m))) fun O o p => ret_bound hu p.2 le_rfl
        (by rw [p.1]; rfl)).bind (m := u * (n.a * (ms.length + 1) + (n.b + 2) * (ms.map size).sum)) ?_ ?_
    · rintro _ rfl
      exact (ih fun x hx => hm x (by simp [hx])).map _ (by rintro _ rfl; rfl)
    · simp only [ex, List.length_cons, List.map_cons, List.sum_cons]; ring_nf; omega

/-- **Cost of the cache.** The adversary's ticks and hash calls keep their weight. If no call carries a string
of 2^30 bytes or more and the forgery has at most `k` parts of `z` bytes in all, the layer does not refuse. -/
theorem run_bound {A : List ℕ × Option (Bytes × Bytes) → timed.Adv One (fun q => q.srv.Ans ℕ)
      (Option (Bytes × List (Bytes × Bytes)))} {t k z : ℕ}
    (hA : ∀ x, (A x).Bound (Sum.elim (fun q => w (.inl q)) fun q => toll n u v₀ v₁ q + passed w q) t
      fun o => ∃ f, o = some f ∧ ShortOut f ∧ (parts f).length ≤ k ∧ ((parts f).map size).sum ≤ z)
    (hl : ∀ x, Calls (A x) long 0) (pk) :
    ((cacheLayer (N := N) cx).run A pk).Bound w
      (u * (n.s₀ + 2 ^ 25 + num(digestBytes + 11)) + v₀ * n.h₀ + v₁ * n.l₀ + t + u * (n.a * (k + 1) + (n.b + 2) * z))
      fun o => ∃ g, o = some g ∧ ∃ f, ShortOut f ∧ (parts f).length ≤ k ∧ ((parts f).map size).sum ≤ z ∧
        g = outW f := by
  refine Layer.run_bound _ (v := fun _ => 0) (m := 0) (fun _ => Idle K) (fun _ _ _ _ h => h) ?_ ?_ ?_ hA
    (fun _ => Comp.Cost.zero _) hl
  · have e : clip [pk] = [pk.take (2 ^ 24)] := rfl
    have l : (pk.take (2 ^ 24)).length ≤ 2 ^ 24 := by simp
    have sz : size [pk.take (2 ^ 24)] ≤ 2 ^ 24 + 1 := by simp [size]
    rw [fuel_eq]
    refine (step_bound (s := .Fresh) (op := 0#u8) (e ▸ short_clip _) (fun O m w e => step_start K O e l w)
      (fun O m w e => S.start O m w (e ▸ sz)) S.fuel.1 hu hv (c := u * (2 ^ 24 + num(digestBytes + 10))) ?_).mono
      (by have := Nat.mul_le_mul_left u sz; ring_nf at this ⊢; omega) fun _ h => h
    rintro O ⟨s, a⟩ ⟨⟨p0, p⟩ | ⟨h, ck, p0, p1, p⟩, -⟩
    · exact ret_bound hu p (by simp [size_rep]) ⟨_, _, rfl, .inl p0⟩
    · exact ret_bound hu p (by
        rw [size_rep]
        have := Sylvanite.length_encD ck.kid
        simp only [kref, Option.getD_some, List.length_cons]; omega) ⟨_, _, rfl, .inr ⟨h, p0, (show s = _ from p0) ▸ ⟨_, _, _, p1⟩⟩⟩
  · rintro ((q | q) | q) s _ hq hs
    · exact ⟨le_rfl, fun _ => ⟨_, rfl, hs⟩⟩
    · exact ⟨le_rfl, fun _ => ⟨_, rfl, hs⟩⟩
    · exact (call_bound S hu hv hs q hq).map _ (by rintro _ ⟨s', m, rfl, h⟩; exact ⟨_, rfl, h⟩)
  · rintro f s ⟨sf, h1, h2⟩ hs
    refine (out_eq (N := N) f ▸ finish_bound S hu hv hs _ sf.parts (2 ^ 128 - 1)).mono (by gcongr) ?_
    rintro _ rfl
    exact ⟨_, rfl, f, sf, h1, h2, result_parts f⟩

omit S hu hv in
theorem bound_of_cost {Q α} {R : Q → Type} {w w' : Q → ℕ} {c : Comp Q R α} {k k' p} (h : c.Cost w k)
    (h' : c.Bound w' k' p) : c.Bound w k p := by
  induction c generalizing k k' with
  | pure a => exact h'
  | query q f ih => exact ⟨h.of_query.1, fun r => ih r (h.of_query.2 r) (h'.2 r)⟩
  | sample q f ih => exact fun b => ih b (h.of_sample b) (h' b)

end Sylvanite.Impl.Cache
