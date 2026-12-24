import Sylvanite.Proof.Impl.ReduceSharpTop
import Sylvanite.Proof.Impl.ReduceGuessSharp
import Sylvanite.Proof.Impl.ReduceForgerSharp
import Sylvanite.Proof.Impl.ReduceFast
/-! The claims of Spec/Cost/Sharp.lean, from the finer bounds on the layers. -/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final Final.Model Scheme
open Seeding (WOQ WOR WForgery wireOmuAdv)
open Sylvanite.Comp hiding pure

/-- Rates at the bottom, with `y` for a byte of a test. -/
structure Low where
  (u v v' e₀ c₀ x y : ℕ)

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

structure Bottom2 (w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ) (b : Low) : Prop where
  tick : ∀ k : ℕ, w (.inl (.inl k)) ≤ b.u * k
  hash : ∀ s : Bytes, s.length < 2 ^ 31 → w (.inl (.inr s)) ≤ b.v + b.v' * s.length
  eval : ∀ i r : Bytes, i.length < 2 ^ 30 → r.length < 2 ^ 30 → w (.inr (.eval i r)) ≤ b.e₀ + b.x * size [i, r]
  check : ∀ (i a : Bytes) y, i.length < 2 ^ 30 → a.length < 2 ^ 30 →
    w (.inr (.check i a y)) ≤ b.c₀ + b.y * size [i, a]

variable (π : Prices) (g : Guess.Quick)

def linOne2 (b : Low) : Lin2 :=
  let Λ := linOne π.cache π.cs π.ch π.cb π.ce π.E b.u b.v b.v' b.e₀ 0 b.x
  { Λ with
    v₂ := b.v
    v₂' := b.v'
    y := b.u * (2 + g.e) + b.v' * g.e' + b.u * (π.cache.b + 2) + b.y
    κ := fun op => if op = 3 then b.u * 2 ^ 23 else if op = 7 then b.u * (2 ^ 25 + 40 + g.s) + b.v * g.h +
      b.v' * g.b + Guess.price π.cs π.ch π.cb π.ce b.u b.v b.v' 0 (2 ^ 24 + 9) +
      b.u * (2 * π.cache.a + π.cache.b + 12) + b.c₀ else Λ.κ op }

variable {π g} in
theorem Bottom2.under {w b} (h : Bottom2 (N := N) w b) (hE : ∀ k, π.ce k ≤ π.E) :
    Under2 (2 ^ 31) (Sum.elim (fun q => w (.inl q)) fun q => Guess.tollQ π.cs π.ch π.cb π.ce g b.u b.v b.v' q +
      Guess.passed (aboveCache π.cache w b.u b.v b.v') q) (linOne2 π g b) := by
  refine ⟨h.tick, fun s l => by simpa [linOne2, linOne] using h.hash s l, fun q s => ?_⟩
  let w' : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ := fun | .inr (.check ..) => 0 | q => w q
  have o := (Bottom.under (n := π.cache) (cs := π.cs) (ch := π.ch) (cb := π.cb) (w := w') (c₀ := 0)
    ⟨h.tick, h.hash, h.eval, fun _ _ _ _ _ => Nat.zero_le _⟩ hE).call q s
  rcases q with (_ | _) | _ | _ | _ | _ | ⟨i, t, a, y⟩ | _ | _ | _
  case corrupt => simp -implicitDefEqProofs [linOne2, Guess.tollQ, Guess.passed, srvMsg]
  case check =>
    have k := h.check t a (readDigest y) (s.2.1 _ (by simp [srvMsg])) (s.2.1 _ (by simp [srvMsg]))
    simp -implicitDefEqProofs only [linOne2, Guess.tollQ, srvMsg, Srv.wCheck, Guess.passed, aboveCache, Sum.elim, Cache.toll,
      Cache.passed, size, List.map, List.sum_cons, List.sum_nil, length_num, op_val] at k ⊢
    generalize Guess.price _ _ _ _ _ _ _ _ _ = p
    norm_num at k ⊢
    ring_nf at k ⊢; omega
  all_goals
    simp -implicitDefEqProofs only [aboveGuess, Sum.elim_inr, Guess.tollQ, Guess.passed, aboveCache, Cache.passed, w',
      linOne2, srvMsg, Srv.wCheck, op_val, Nat.reduceEqDiff, reduceIte, Nat.zero_ne_one] at o ⊢
    exact o

def oneCost2 (φ : Lin2 → ℕ) (lo : ℕ) (b : Low) : ℕ :=
  oneCost π.cache π.cs π.ch π.cb π.ce π.E (fun _ => φ (linOne2 π g b)) lo b.u b.v b.v' 0 0 0

def linForger2 (n : Forger.Nums) (Λ : Lin2) : Lin2 :=
  let v := max Λ.v Λ.v₂
  let v' := max Λ.v' Λ.v₂'
  let L := linForger n 32 ⟨Λ.u, v, v', Λ.x, Λ.κ⟩
  { L with
    v := Λ.u * (2 ^ 15 + 139) + v
    v' := Λ.u * 143 + v'
    v₂ := Λ.u * (2 ^ 15 + 139) + v + Λ.u * (2 ^ 24 + 2 ^ 17) + (Λ.κ 7 + num(digestBytes + 20) * Λ.y)
    v₂' := Λ.u * 143 + v' + Λ.u * 2800 + Λ.y
    y := L.x }

def viaCost2 (n : Forger.Nums) (u : ℕ) (φ : Lin2 → ℕ) (Λ : Lin2) : ℕ :=
  viaCost n 32 u (fun _ => 0) ⟨Λ.u, max Λ.v Λ.v₂, max Λ.v' Λ.v₂', Λ.x, Λ.κ⟩ + φ (linForger2 n Λ) +
    φ linUses.lift * (1024 * n.weight 32 Λ.u (max Λ.v Λ.v₂) (max Λ.v' Λ.v₂') 25 + 1024 * (Λ.u * 2 ^ 17))
end

theorem Shape2.forger {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
    {E : S.Echo X} {ε : ENNReal} {K : ClientCode cx S L X E ε} {u : U128} {n : Forger.Nums}
    (hS : Forger.StepBounds K u n) (hu : u.val < 2 ^ 60) {α}
    {A : timed.Adv Srv (Srv.Ans ℕ) (Option α)} {φ p} (h : Shape2 (2 ^ 30) A φ p)
    (z : φ (Lin.calls fun _ => 0).lift = 0) (few : A.Cost Forger.uses (2 ^ 100)) :
    Shape2 (2 ^ 31) ((forgerLayer cx u α).run (fun _ => A) ()) (viaCost2 n u.val φ)
      (Brief (2 ^ 17 + (1024 * φ linUses.lift + 1) * 2 ^ 18)) := fun w Λ hw => by
  have c₁ : A.Cost Forger.uses (φ linUses.lift) := (h.coarse _ _ ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, by
    rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _ | _) - <;> simp [Forger.uses, linUses, Lin.calls, srvMsg]⟩).cost
  have c₂ := h.coarse.large z
  obtain ⟨m, m1, m2, c₃⟩ : ∃ m ≤ φ linUses.lift, m < 2 ^ 111 ∧ A.Cost Forger.uses m := by
    rcases le_total (φ linUses.lift) (2 ^ 100) with e | e
    exacts [⟨_, le_rfl, by omega, c₁⟩, ⟨_, e, by norm_num, few⟩]
  have k : w (.inr (.key none)) ≤ Λ.κ 2 := by
    simpa [srvMsg, size] using hw.call (.key none) (by simp [Forger.Small, srvMsg])
  have hv : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ max Λ.v Λ.v₂ + max Λ.v' Λ.v₂' * b.length :=
    fun b s => (hw.hash b s).trans (by split <;> gcongr <;> simp)
  let w' : (timed.E ⊕ Bytes) ⊕ Srv → ℕ := fun | .inr (.check ..) => 0 | q => w q
  have o := (Under.forger (n := n) (d := 32) (τ := 2 ^ 31) (w := w')
    (Λ := ⟨Λ.u, max Λ.v Λ.v₂, max Λ.v' Λ.v₂', Λ.x, Λ.κ⟩) ⟨hw.tick, hv, fun q s => by
      cases q <;> first | exact hw.call _ s | exact Nat.zero_le _⟩ (wc := fun _ => 0) fun _ _ => Nat.zero_le _).call
  refine (Forger.run_sharp hS Forger.keeps hw.tick hv Forger.routes (wc := fun l => Λ.κ 7 + Λ.y * (l + num(digestBytes + 20)))
    (fun i t x y l hs hi hl hy => ?_) (by omega) m2 ((h (Forger.aboveS w Λ.u (max Λ.v Λ.v₂) (max Λ.v' Λ.v₂')
      (Λ.u * n.per + max Λ.v' Λ.v₂') (n.weight 32 Λ.u (max Λ.v Λ.v₂) (max Λ.v' Λ.v₂')) fun l => Λ.κ 7 + Λ.y * (l + num(digestBytes + 20)))
      (linForger2 n Λ) ⟨hw.tick, fun b _ => ?_, fun q s => ?_⟩).mono
      le_rfl (by rintro _ ⟨a, rfl, -⟩; rfl)) c₃ c₂).mono ?_ ?_
  · refine (hw.call (.check i t x y) ⟨by simp [srvMsg], ?_, hi⟩).trans ?_
    · simp only [srvMsg, List.forall_mem_cons, length_num]; simp; omega
    · simp only [srvMsg, size, List.map, List.sum_cons, List.sum_nil, length_num, op_val, Srv.wCheck, if_true]
      exact add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))
  · simp only [Forger.aboveS, linForger2]
    generalize max Λ.v Λ.v₂ = V
    generalize max Λ.v' Λ.v₂' = V'
    split <;> (ring_nf; omega)
  · rw [Forger.aboveS_call]
    refine le_trans ?_ ((o q s).trans (le_of_eq ?_))
    · cases q <;> exact le_rfl
    · simp only [linForger2, ite_self]
  · have := Nat.mul_le_mul_right (1024 * n.weight 32 Λ.u (max Λ.v Λ.v₂) (max Λ.v' Λ.v₂') 25 + 1024 * (Λ.u * 2 ^ 17)) m1
    have := Nat.mul_le_mul_left u.val k
    simp only [viaCost2, viaCost]
    generalize n.weight 32 Λ.u _ _ = ρ at *
    generalize φ (linForger2 n Λ) = a at *
    generalize φ linUses.lift = b at *
    ring_nf at *; omega
  · rintro _ ⟨f, rfl, o⟩
    exact ⟨f, rfl, (brief_of o).1, (brief_of o).2.trans (by gcongr)⟩

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx} {id : U8}
  {conf : ℕ → ℕ → omu.Conf} {K : ℕ} {π : Prices} (p : Parts T cx id conf K π) (g : Guess.Quick) (r : FastRates)

structure Parts2 : Prop where
  quick : ∀ col, Guess.Sharp id col g
  fast : ∀ {A : Forger (C.suite N)} {t qH qE qV l U np lo}, Limits (S := C.suite N) encD A t qH qE qV l →
    (∀ pk, (A pk).Bound (wFast r) U (OutOk (S := C.suite N) encD np lo)) →
    (machines (N := N) id cx conf).Fast A (2 ^ 58 + U + 2 ^ 17 * np + 2 ^ 10 * lo + 2 ^ 38 * qE)

variable (π) in
structure Fit2 (φ : Lin2 → ℕ) (lo u t t' U e v : ℕ) : Prop where
  other : φ (Lin.calls fun op => if op = 6 ∨ 8 ≤ op then 1 else 0).lift = 0
  keys : φ (Lin.calls fun op => if op = 2 then 1 else 0).lift ≤ u
  eval : oneCost2 π g φ lo ⟨0, 0, 0, 1, 0, 0, 0⟩ ≤ e
  check : oneCost2 π g φ lo ⟨0, 0, 0, 0, 1, 0, 0⟩ ≤ v
  calls : oneCost2 π g φ lo ⟨0, 1, 0, 0, 0, 0, 0⟩ + 2 ^ 9 * e + v + 3 ≤ U
  time : oneCost2 π g φ lo ⟨1, 0, 0, 0, 0, 0, 0⟩ + π.c₀ +
    π.c₁ * (oneCost2 π g φ lo ⟨0, 1, 1, 0, num(digestBytes + 1), 1, 1⟩ + num(digestBytes + 2) * lo) +
    π.cH * oneCost2 π g φ lo ⟨0, 1, 0, 0, 0, 0, 0⟩ + π.cE * e + π.cV * v ≤ t
  fast : 2 ^ 58 + oneCost2 π g φ lo ⟨1, r.hH, r.hB, r.eE, r.cV, r.eB, r.cB⟩ + 2 ^ 17 * lo + 2 ^ 10 * (num(digestBytes + 2) * lo) +
    2 ^ 38 * e ≤ t'

variable {p g r} (p' : Parts2 (N := N) (cx := cx) (id := id) (conf := conf) g r)
  {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {φ lo u t t' U e v} (h : Shape2 (2 ^ 31) A φ (Brief lo))
  (f : Fit2 π g r φ lo u t t' U e v) (hu' : u < 2 ^ 60)
include p p' h f hu'

theorem oneKey_bound2 {w b} (hw : Bottom2 (N := N) w b) (i pk) :
    (oneKey (N := N) id cx i A pk).Bound w (oneCost2 π g φ lo b) fun o =>
      ∃ y, o = some y ∧ ∃ x, Cache.ShortOut x ∧ (Cache.parts x).length ≤ lo ∧
        ((Cache.parts x).map size).sum ≤ lo ∧ y = outW x := by
  have few : φ (Lin.calls fun op => if op = 2 then 1 else 0).lift < 2 ^ 128 := f.keys.trans_lt (by omega)
  refine Cache.run_bound p.cache hw.tick hw.hash (k := lo) (z := lo) (fun k => (Guess.run_sharp p.ground
    (p.guess _) (p'.quick _) (w := aboveCache π.cache w b.u b.v b.v') ⟨hw.tick, hw.hash⟩ (l := lo) (P := Brief lo)
    ((h _ _ (hw.under p.each)).mono le_rfl ?_) (guess_keys h.coarse) few (guess_small h.coarse f.other) k).mono
      le_rfl ?_) (fun k => (guessed_short p.ground (p.guess _) h.coarse f.other few k).cost) pk
  · rintro _ ⟨f, rfl, x⟩; exact ⟨f, rfl, x.writable, x.2, x⟩
  · rintro _ ⟨_, rfl, f, x, rfl⟩; exact ⟨_, rfl, x.1, parts_le x⟩

omit p p' h f hu' in
theorem out_short {x : Bytes × List (Bytes × Bytes)} (s : Cache.ShortOut x) (a : (Cache.parts x).length ≤ lo)
    (b : ((Cache.parts x).map size).sum ≤ lo) :
    (∀ m ∈ omuOut (S := C.suite N) encD (outW x), Cost.Short m.2) ∧
      ((omuOut (S := C.suite N) encD (outW x)).map (size ·.2)).sum ≤ num(digestBytes + 2) * lo := by
  obtain ⟨tag, ps⟩ := x
  refine ⟨?_, ?_⟩
  · simp only [omuOut, outW, List.mem_append, List.mem_cons, List.mem_map]
    rintro _ ((rfl | ⟨_, ⟨io, x, rfl⟩, rfl⟩) | rfl | ⟨⟨⟩⟩)
    · exact ⟨by simp, by have := s.1; simp at *; omega⟩
    · exact ⟨by simp, by have := (s.2 io x).1; simp [Sylvanite.length_encD] at *; omega⟩
    · exact ⟨by simp, by simp⟩
  · have : ∀ l : List (Bytes × Bytes), (((l.map fun io => (io.1, readDigest io.2)).map
        fun io => ((5#u8, [io.1, encD io.2]) : Msg)).map (size ·.2)).sum ≤
        ((l.map fun io => [io.1, io.2]).map size).sum + num(digestBytes + 1) * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simp only [size, List.map, List.sum_cons, List.sum_nil, List.length_cons,
          Sylvanite.length_encD] at *; omega
    have := this ps
    simp only [Cache.parts, List.length_cons, List.length_map, List.map_cons, List.sum_cons] at a b
    simp only [omuOut, outW, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil]
    refine le_trans (add_le_add (add_le_add le_rfl this) le_rfl) ?_
    change size [tag] + _ + (0 + 0) ≤ _
    omega

theorem limits2 (he : e < 2 ^ 64) (i) : Limits (S := C.suite N) encD (oneKey (N := N) id cx i A)
    (oneCost2 π g φ lo ⟨1, 0, 0, 0, 0, 0, 0⟩) (oneCost2 π g φ lo ⟨0, 1, 0, 0, 0, 0, 0⟩) e v
    (oneCost2 π g φ lo ⟨0, 1, 1, 0, num(digestBytes + 1), 1, 1⟩ + num(digestBytes + 2) * lo) := by
  have k := fun {w b} (hw : Bottom2 (N := N) w b) => oneKey_bound2 (p := p) p' h f hu' hw i
  have o := Nat.zero_le
  refine ⟨fun pk => (k ⟨fun _ => (one_mul _).ge, fun _ _ => o _, fun _ _ _ _ => o _, fun _ _ _ _ _ => o _⟩ pk).cost,
    fun pk => (k ⟨fun _ => o _, fun _ _ => Nat.le_add_right .., fun _ _ _ _ => o _, fun _ _ _ _ _ => o _⟩ pk).cost,
    fun pk => (k ⟨fun _ => o _, fun _ _ => o _, fun _ _ _ _ => Nat.le_add_right .., fun _ _ _ _ _ => o _⟩ pk).cost.mono
      f.eval,
    fun pk => (k ⟨fun _ => o _, fun _ _ => o _, fun _ _ _ _ => o _, fun _ _ _ _ _ => Nat.le_add_right ..⟩ pk).cost.mono
      f.check,
    fun pk => (k (b := ⟨0, 1, 1, 0, num(digestBytes + 1), 1, 1⟩) ⟨fun _ => o _, fun b s => ?_,
      fun a b s s' => ?_, fun a b y s s' => ?_⟩ pk).mono (by omega) ?_, he⟩
  · have : Cost.Short [b] := ⟨by simp, by simpa using s⟩
    exact (if_pos this).le.trans (by simp [omuCodec, size, Nat.add_comm])
  · have : Cost.Short [a, b] := ⟨by simp, by simp; omega⟩
    exact (if_pos this).le.trans (by simp [omuCodec])
  · have e : (encD y).length = num(digestBytes) := Sylvanite.length_encD y
    have : Cost.Short [a, b, encD y] := ⟨by simp, by simp [e]; omega⟩
    exact (if_pos this).le.trans (by simp [omuCodec, size, e]; omega)
  · rintro _ ⟨_, rfl, x, s, a, b, rfl⟩
    exact ⟨_, rfl, (out_short s a b).1, (out_short s a b).2.trans (Nat.le_add_left ..)⟩

theorem solve2 (hu : 0 < u) (he : e < 2 ^ 64) :
    T.strS.fresh.omuAdv ((·.getD (0, [], [])) <$> A) ≤ ∑ i ∈ Finset.range u,
      (K * (machines (N := N) id cx conf).solves (oneKey id cx i A) + K * U / 2 ^ num(level) + K * U ^ 2 / 2 ^ num(digestBits - 5) +
        1 / 2 ^ 200) ∧
    ∀ i, (machines (N := N) id cx conf).Run (oneKey id cx i A) t e v ∧
      (machines (N := N) id cx conf).Fast (oneKey id cx i A) t' := by
  have few : φ (Lin.calls fun op => if op = 2 then 1 else 0).lift < 2 ^ 128 := f.keys.trans_lt (by omega)
  have l := limits2 (p := p) p' h f hu' he
  have b := fun i => p.base (l i) f.calls
  refine ⟨?_, fun i => ⟨run_mono (b i).2 f.time le_rfl le_rfl, fast_mono (p'.fast (np := lo) (lo := num(digestBytes + 2) * lo) (l i)
    fun pk => (oneKey_bound2 (p := p) p' h f hu' (b := ⟨1, r.hH, r.hB, r.eE, r.cV, r.eB, r.cB⟩)
      ⟨fun _ => (one_mul _).ge, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩ i pk).mono
        le_rfl ?_) f.fast⟩⟩
  · have : NeZero u := ⟨hu.ne'⟩
    refine (Guess.omu_le_guess (u := u) p.tidy (fun i => u128 i) (fun i => u128_val (by omega)) (fun _ => p.guess _)
      p.ground ⟨(guess_keys h.coarse).mono f.keys, by omega, guess_small h.coarse f.other, ?_⟩).trans ?_
    · refine Cache.bound_of_cost (Cost.zero _) ((h.coarse (fun _ => 0) (.calls fun _ => 0)
        ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩).mono le_rfl ?_)
      rintro _ ⟨x, rfl, y⟩ _ ⟨⟩; exact y.writable
    · rw [Finset.sum_range]
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (b i).1
      have g := guessed_short p.ground (p.guess (u128 i)) h.coarse f.other few
      exact Cache.one_le p.cache (fun k => (g k).cost) (fun k => Cache.bound_of_cost (Cost.zero _) (g k)) p.hyp
  · rintro _ ⟨_, rfl, x, s, a, c, rfl⟩
    refine ⟨_, rfl, ⟨s.1.trans (by norm_num), fun io m => ?_⟩, ?_, (out_short s a c).2⟩
    · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      exact (s.2 y m').1.trans (by norm_num)
    · simp only [Cache.parts, List.length_cons, List.length_map] at a
      simp only [outW, List.length_map]; omega

omit h f hu'

abbrev Via2 (π : Prices) (g : Guess.Quick) (r : FastRates) (φ : Lin2 → ℕ) (u t t' U e v : ℕ) : Prop :=
  Fit2 π g r (viaCost2 π.forger u φ) (2 ^ 17 + (1024 * φ linUses.lift + 1) * 2 ^ 18) u t t' U e v

theorem via2 {α} {A : timed.Adv Srv (Srv.Ans ℕ) (Option α)} {φ s U₀ qS q} (h : Shape2 (2 ^ 30) A φ s)
    (z : φ (Lin.calls fun _ => 0).lift = 0) (few : Calls A (1 - ·.wCheck) (2 ^ 90))
    (hS : φ (Lin.calls fun op => if op = 8 ∨ op = 9 then 1 else 0).lift ≤ qS) (f : Via2 π g r φ u t t' U₀ e v)
    (hu : 0 < u) (hu' : u < 2 ^ 60) (he : e < 2 ^ 64) (hU : U₀ + (qS + q) ≤ U) {x} (hx : x ≤ 16 * tau U) (b c) :
    T.strS.fresh.omuAdv (T.strS.forger T.strL T.strX T.strE u A) + (32 * q : ℕ) * T.ε + x ≤
      Cost.server (machines (N := N) id cx conf) ⟨K, b, c⟩ (viaForger id cx u · A) u U ∧
    ∀ i, (machines (N := N) id cx conf).Run (viaForger id cx u i A) t e v ∧
      (machines (N := N) id cx conf).Fast (viaForger id cx u i A) t' := by
  have eu : (u128 u).val = u := u128_val (by omega)
  have z₀ := h.coarse (fun _ => 0) (.calls fun _ => 0)
    ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  have s := Shape2.forger (p.forger (u128 u)) (by omega) h z
    ((Comp.Cost.mono_weight (by
      rintro (_ | q); exacts [Nat.zero_le _, by cases q <;> simp [Forger.uses, Srv.wCheck]]) (few.smul 64)).mono
      (by norm_num))
  rw [eu] at s
  obtain ⟨a, y⟩ := solve2 (p := p) p' s f hu' hu he
  refine ⟨?_, y⟩
  have l := Forger.omu_le_forger (p.forger (u128 u)).few (by omega) (Forger.goodServers p.short) (B := A) (qS := qS)
    ⟨h.coarse.large z, ⟨_, by norm_num, Comp.Cost.mono_weight (by
      rintro (_ | q); exacts [le_rfl, by cases q <;> simp [Forger.wCall, Forger.grows, Srv.wCheck]]) few⟩,
      (h.coarse.calls (by
        rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _ | _) - <;> simp [Srv.wSession, srvMsg])).mono hS,
      Cache.bound_of_cost (Cost.zero _) (z₀.mono le_rfl (by rintro _ ⟨a, rfl, -⟩; rfl))⟩
  rw [eu] at l
  refine le_trans ?_ (slack p.loss hu hU hx p.eps)
  rw [Nat.mul_add, Nat.cast_add, add_mul, ← add_assoc]
  gcongr
  exact l.trans (add_le_add a le_rfl)

omit p p' in
variable (π g r) in
/-- The prices fit the rates `ρ`. -/
structure Ok2 (ρ : Cost.Rates) : Prop where
  omu : ∀ n x t l m, n.value = 0 → n.session = 0 → n.close = 0 →
    Fit2 π g r (·.checks n x t l m) m n.key (t + ρ.slow n x l m)
      (t + ρ.steps n x l m) (strings n + ρ.weight * x.tests) n.eval x.tests
  prf : ∀ n x t l m, ∃ U, U + 2 * n.session ≤ strings n + ρ.weight * x.tests ∧
    Via2 π g r (·.asks n x t l m) n.key (t + ρ.slow n x l m)
      (t + ρ.steps n x l m) U n.eval x.tests
  pw : ∀ n x t l m, ∃ U, U + (2 * n.session + n.start) ≤ strings n + ρ.weight * x.tests ∧
    Via2 π g r (toldAsks π.victim n x t l m) n.key
      (t + ρ.slow n x l m)
      (t + ρ.steps n x l m) U n.eval x.tests

omit p' in
theorem quick_of {G α RG} {B : timed.Adv G RG α} {F : ℕ → Forger (C.suite N)} {ρ : Cost.Rates} {n x t l m}
    (s : ∀ i, (machines (N := N) id cx conf).Run (F i) (t + ρ.slow n x l m) n.eval x.tests ∧
      (machines (N := N) id cx conf).Fast (F i) (t + ρ.steps n x l m))
    (w : Words isTick B → ∀ i pk, Words isTick (F i pk)) :
    Quick ρ (machines (N := N) id cx conf) B F n x t l m :=
  fun i _ => ⟨⟨(s i).2.1, (s i).2.2.1, (s i).2.2.2, (s i).1.2.2.2⟩, fun y => p.fair (w y i)⟩

theorem prf2 {ρ} (ok : Ok2 π g r ρ) {α} {A : timed.Adv Srv (Srv.Ans ℕ) α} {n x U t l m} (a : AtServers A n)
    (z : Cost.Asks A srvStrs corrupts x m) (e : Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l)
    (hu : 0 < n.key) (hu' : n.key < 2 ^ 60) (hU : strings n + ρ.weight * x.tests ≤ U) {y} (hy : y ≤ 16 * tau U)
    (b c) :
    T.strS.fresh.omuAdv (T.strS.forger T.strL T.strX T.strE n.key (some <$> A)) + y ≤
      Cost.server (machines (N := N) id cx conf) ⟨K, b, c⟩ ((machines (N := N) id cx conf).prf n.key · A) n.key U ∧
    Quick ρ (machines (N := N) id cx conf) A ((machines (N := N) id cx conf).prf n.key · A) n x t l m := by
  obtain ⟨U₀, h1, f⟩ := ok.prf n x t l m
  obtain ⟨y, s⟩ := via2 (p := p) p' (q := 0) (U := U) (qS := 2 * n.session) (shape_asks e.effort a z)
    (by simp [Lin2.asks, Lin2.each, Lin.calls, Lin.lift]) (e.calls.map _)
    (by simp [Lin2.asks, Lin2.each, Lin.calls, Lin.lift]) f hu hu' e.requests
    (h1.trans hU) hy b c
  rw [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero] at y
  exact ⟨y, quick_of (p := p) s fun w _ => oneKey_words (Layer.run_words _ (layerEnv_paid ..) (fun _ => w.map _) _)⟩

variable [Nonempty (Fin (C.suite N).P.m)] {setup : (C.suite N).OmuAdv → (C.suite N).Setup} {b c : ℕ}

/-- **The claims with running time.** -/
theorem sharp {ρ} (ok : Ok2 π g r ρ) (cl : T.ClientCores b) (sv : Setting.ServerCores T setup K) :
    Sharp ρ ((T.data setup).spec.play (T.data setup).good Rom) (T.data setup).spec
      ((T.data setup).spec.simulator (T.data setup).last (T.data setup).sim (M := Rom))
      (machines (N := N) id cx conf) ⟨K, b, c⟩ := by
  classical
  let : ∀ q, Fintype (TR C N q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (TR C N q) := fun q => by cases q <;> infer_instance
  have h := Setting.serverHyp (k := ⟨K, b, c⟩) cl sv fun _ _ => pure (Data.emptyTag, [])
  have k : ∀ {x y z w r : ℝ≥0∞}, x ≤ y + z + w → ∀ {y'}, y ≤ y' → y' + z ≤ r → x ≤ r + w :=
    fun a _ b c => a.trans (add_le_add ((add_le_add b le_rfl).trans c) le_rfl)
  have t10 : ∀ U, 10 * tau U ≤ 16 * tau U := fun U => by gcongr; norm_num
  have t11 : ∀ U, 11 * tau U ≤ 16 * tau U := fun U => by gcongr; norm_num
  have wk : ∀ {n y U}, strings n + y ≤ U → n.work ≤ U := fun x => (work_le _).trans (le_self_add.trans x)
  refine ⟨fun A n x U t l m a z e hu hu' h1 h2 h3 hU => ?_, fun A n x U t l m a z e hu hu' hU => ?_,
    fun A n x U t l m a z e hu hu' hU => ?_,
    fun y q A B n x U t l m a s a' z e hu hu' hU => ?_⟩
  · obtain ⟨y, s⟩ := solve2 (p := p) p' ((shape_checks e.effort a z).mono (by norm_num))
      (ok.omu n x t l m h1 h2 h3) hu' hu e.requests
    have hU' := (add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.le_add_left ..))).trans hU
    refine ⟨(h.omu_stat (within_untimed a) (T := U) ?_).trans ?_, quick_of (p := p)
      s fun w _ => oneKey_words (w.map _)⟩
    · simp only [Count.work, strings, add_mul] at hU ⊢; omega
    · refine le_trans ?_ (slack (q := 0) p.loss hu hU' (x := tau U) (le_mul_of_one_le_left' (by norm_num)) p.eps)
      exact add_le_add (((fresh_untimed A).trans y).trans le_self_add) le_rfl
  · have := prf2 (p := p) p' ok a z e hu hu' hU (t10 U) b c
    exact ⟨k (h.poprf_stat (within_untimed a) hu (wk hU)) (p.cross (padded_refl _) _) this.1, this.2⟩
  · have := prf2 (p := p) p' ok a z e hu hu' hU (t11 U) b c
    exact ⟨k (h.omuAll_stat (within_untimed a) hu (wk hU)) (p.cross (padded_typed (padded_omu _)) _) this.1, this.2⟩
  · obtain ⟨U₀, h1, f⟩ := ok.pw n x t l m
    have sh := Shape2.victim p.victim (cl.main.2.trans (by norm_num)) a' z e.effort e.calls
    obtain ⟨w, s'⟩ := via2 (p := p) p' (q := n.start) (U := U) (qS := 2 * n.session) sh
      (by simp [toldAsks, Lin.calls, Lin.lift, Victim.rt]) (victim_few p.victim e.effort e.calls)
      (by simp [toldAsks, Lin.calls, Lin.lift, Victim.rt]) f hu hu' e.requests
      (h1.trans hU) (t10 U) b c
    refine ⟨(h.password_stat y q (within_untimed a) hu (wk hU)).trans ?_, quick_of (p := p) s' fun w _ =>
      oneKey_words (Layer.run_words _ (layerEnv_paid ..)
        (fun _ => Layer.run_words _ (layerEnv_paid ..) (fun _ => w.map _) _) _)⟩
    gcongr
    refine le_trans (add_le_add ((Setting.victim_law p.short _ p.victim y q _ s (a := n.start)
      (a'.start.mono_weight (by
        rintro ((g | _ | _ | _ | _ | (_ | _ | _)) | _) <;> simp [Victim.starts, Told.cliCalls, Pw.cliCalls, Cli.wStart]))
      (by norm_num) e.calls (told_big e.effort)).trans_eq ?_) le_rfl) w
    exact congrArg (_ + ·) (by push_cast; ring)

end Sylvanite.Impl.Chain
