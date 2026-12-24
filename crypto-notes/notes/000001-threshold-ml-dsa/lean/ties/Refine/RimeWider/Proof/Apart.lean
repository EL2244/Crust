import Refine.RimeWider.Statement.Apart
/-! # The uses of the hash H lie apart -/
noncomputable section
namespace Refine.RimeWider.Apart
open Classical Finset Common
open Rust (le number number_le)
open Fips204 (part)
open Rime (ascii xorBytes)

@[simp] theorem sized (φ : Fns) (l p n) : (φ.H l p n).length = n := by simp [Fns.H, AllLive.Tie.first]
theorem bind_ok {α β : Type} {x : Except Why α} {g : α → Except Why β} {y} (h : x >>= g = .ok y) : ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem need_ok {p : Prop} {w u} (h : need p w = .ok u) : p := by
  unfold need at h; split_ifs at h; assumption
theorem must_ok {α : Type} {w} {x : Option α} {y} (h : must w x = .ok y) : x = some y := by
  cases x <;> cases h; rfl
theorem every_some {l f x} (h : every l f = some x) {m} (hm : m ∈ l) : f m = some (x m) := by
  unfold every at h
  split_ifs at h with c
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (c m hm)
  rw [← Option.some.inj h, e]; simp only [hm, e, if_true, Option.getD_some]
theorem same : ∀ {a b : List Bytes}, a.map List.length = b.map List.length → ∀ {x y : Bytes}, a.flatten ++ x = b.flatten ++ y → a = b ∧ x = y
  | [], [], _, _, _, e => ⟨rfl, by simpa using e⟩
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h
  | u :: a, v :: b, h, x, y, e => by
    simp only [List.map_cons, List.cons.injEq, List.flatten_cons, List.append_assoc] at h e
    obtain ⟨rfl, e'⟩ := List.append_inj e h.1
    obtain ⟨rfl, rfl⟩ := same h.2 e'
    exact ⟨rfl, rfl⟩
theorem split {p : List Bytes} {m n} (h : p.length = m + 1 + n) : p = p.take m ++ p[m]'(by omega) :: p.drop (m + 1) := by
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]
theorem parts {l p p'} (h : Fits l p) (h' : Fits l p') (e : p.flatten = p'.flatten) : p = p' := by
  obtain ⟨s, k, n, a, b⟩ := h
  obtain ⟨s', k', n', a', b'⟩ := h'
  obtain rfl : s = s' := Option.some.inj (k.symm.trans k')
  rw [split n, split n'] at e ⊢
  simp only [List.flatten_append, List.flatten_cons] at e
  obtain ⟨e₁, e⟩ := same (a.trans a'.symm) e
  have t : (p.drop (s.1.length + 1)).flatten.length = (p'.drop (s.1.length + 1)).flatten.length := by
    rw [List.length_flatten, List.length_flatten, b, b']
  obtain ⟨e₂, e₃⟩ := List.append_inj' e t
  have := (same (x := []) (y := []) (b.trans b'.symm) (by simpa using e₃)).1
  rw [e₁, e₂, this]
theorem parted : Parted := by
  refine ⟨by decide +kernel, fun _ _ _ => parts, fun n a b ha hb e => ?_, by decide +kernel, ?_⟩
  · have := congrArg number e
    rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro kinds k m k' m' x x' h h' e
    have key : ∀ k ∈ kinds, ∀ k' ∈ kinds, (ascii k.1).length + k.2 = (ascii k'.1).length + k'.2 →
        (ascii k.1).length = (ascii k'.1).length ∧ (ascii k.1 = ascii k'.1 → k = k') := by decide +kernel
    obtain ⟨a, b⟩ := key k m k' m' (by rw [← h, ← h', ← List.length_append, e, List.length_append])
    obtain ⟨c, d⟩ := List.append_inj e a
    exact ⟨b c, d⟩
theorem fits {l} (s) (h : shapes.lookup l = some s) {p : List Bytes} (k : p.length = s.1.length + 1 + s.2.length ∧
    (p.take s.1.length).map List.length = s.1 ∧ (p.drop (s.1.length + 1)).map List.length = s.2) : Fits l p := ⟨s, h, k⟩
@[simp] theorem gid_size (φ : Fns) (g : Group) : (g.gid φ).length = 64 := sized ..
@[simp] theorem did_size (φ : Fns) (d : Description) : (d.did φ).length = 64 := sized ..
@[simp] theorem view_size (φ : Fns) (u : Run) (r) : (u.view φ r).length = 64 := by cases r <;> simp [Run.view]
@[simp] theorem salt_size (φ : Fns) (u : Run) : (u.salt φ).length = 64 := by simp [Run.salt, Run.toss]
theorem shares : SharesApart := fun φ =>
  ⟨fun _ => ⟨⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, rfl, fits ([], []) (by decide +kernel) (by simp)⟩,
    fun _ => ⟨rfl, fits ([5], []) (by decide +kernel) (by simp [Row.title])⟩, fun _ _ _ => ⟨rfl, fits ([8], []) (by decide +kernel) (by simp)⟩,
    fun _ _ _ _ a b => ⟨_, ⟨rfl, fits ([32, 64], []) (by decide +kernel) (by simp [a, b])⟩, rfl⟩,
    fun _ _ _ _ b => ⟨_, ⟨rfl, fits ([32, 64], []) (by decide +kernel) (by simp [keyOf, b])⟩, rfl⟩, fun g i seeds a h => by
      iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
      cases h
      exact ⟨⟨if_pos rfl, fits ([2], []) (by decide +kernel) (by simp)⟩, fun j c => if_neg c⟩⟩
theorem drawn {φ : Fns} {a : Signer} {o l y} (h : every (List.range a.g.ρ.K) (fun k => sample ((32 * a.g.ρ.V, 1), (a.g.ρ.V, 1)) (φ.flow "nonce" [φ.H o l, le 2 k])) = some y) (w) :
    Drawn φ a ⟨w, φ.H o l, y, φ.H "seed" [φ.H o l] 48, φ.H "commit" [a.g.gid φ, le 2 a.i, φ.H "seed" [φ.H o l] 48]⟩ :=
  ⟨⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, ⟨rfl, fits ([64, 2], []) (by decide +kernel) (by simp)⟩,
    fun k hk => ⟨_, ⟨rfl, fits ([64], []) (by decide +kernel) (by simp)⟩, every_some h (List.mem_range.2 hk)⟩⟩
theorem mu_size {φ : Fns} {g : Group} {ctx msg mu} (h : g.mu φ ctx msg = .ok mu) : mu.length = 64 := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rw [take, List.length_take, List.length_ofFn]; rfl
theorem session : SessionApart := by
  refine fun φ a => ⟨fun fresh c m k h => ?_, fun _ _ _ => ⟨_, ⟨rfl, fits ([64, 2], [2]) (by decide +kernel) (by simp)⟩, fun _ => rfl⟩, fun c b ctx msg r m h => ?_,
    fun r seeds f m k k' h => ?_, fun f k c h => ⟨_, fun j => ⟨rfl, fits ([], [64, 2]) (by decide +kernel) (by simp [h])⟩, rfl⟩⟩
  · obtain ⟨y, hy, h⟩ := bind_ok h
    cases h
    exact ⟨⟨rfl, fits ([64, 2, 32], []) (by decide +kernel) (by simp [k])⟩, drawn (must_ok hy) _⟩
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, n, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨mu, e, h⟩ := bind_ok h
    cases h
    have n := need_ok n
    exact ⟨rfl, e, by simp [Fips204.part, n]; omega, by simp [Fns.H, Fns.flow], fits ([64, 64, 8], []) (by decide +kernel) (by simp [mu_size e])⟩
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨G, e, h⟩ := bind_ok h
    cases h
    exact ⟨rfl, rfl, fun _ => rfl, ⟨rfl, fits ([64], []) (by decide +kernel) (by simp [k'])⟩, G, _,
      fun n hn => ⟨_, ⟨rfl, fits ([64, 64], []) (by decide +kernel) (by simp [k])⟩, every_some (must_ok e) (List.mem_range.2 hn)⟩,
      ⟨rfl, fits ([64], []) (by decide +kernel) (by simp [k])⟩, fun _ c => of_decide_eq_true c⟩
theorem entered {φ : Fns} {u u' : Run} {body m} (h : u.entry φ body = .ok (u', m)) : u' = { u with mine := body } ∧ let x := u.d.signed φ (u.under φ) u.round u.i body
    ∃ sig ∈ φ.sign (identitySeed φ u.seed) (ascii "rime-wider/keygen") x (u.drawOn φ "sig" x), m = body ++ sig := by
  obtain ⟨sig, e, h⟩ := bind_ok h
  cases h; exact ⟨rfl, sig, must_ok e, rfl⟩
theorem views : ViewsApart := fun φ =>
  ⟨fun _ h => ⟨⟨rfl, fits ([64], []) (by decide +kernel) (by simp [h])⟩, rfl, fits ([64], []) (by decide +kernel) (by simp [h])⟩,
    fun _ => ⟨⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, fun _ _ _ _ h => ⟨rfl, fits ([64, 64, 1, 2], []) (by decide +kernel) (by simp [h])⟩,
      fun _ _ h => ⟨rfl, fits ([64, 64], [64]) (by decide +kernel) (by simp [h])⟩⟩,
    fun u => ⟨rfl, fun _ => ⟨rfl, fits ([64, 1], []) (by decide +kernel) (by simp)⟩, ⟨rfl, fits ([64, 64], []) (by decide +kernel) (by simp)⟩,
      fun _ h => ⟨h.1.symm, fits ([64, 64, 2], []) (by decide +kernel) (by simp)⟩,
      ⟨_, _, fun j => φ.H "opening" [u.opening φ j], fun _ => ⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, by simp only [Run.record, List.flatMap_map]; rfl⟩,
      fun _ _ _ h => (entered h).2⟩⟩
theorem secrets : SecretsApart := by
  refine fun φ => ⟨fun d seed i fresh u m k h => ?_, fun u k => ⟨fun _ _ => ⟨by simp [Run.draw, Fns.H, Fns.flow], fits ([64], []) (by decide +kernel) (by simp [k])⟩,
    fun _ _ => ⟨by simp [Run.drawOn, Fns.H, Fns.flow], fits ([64], []) (by decide +kernel) (by simp [k])⟩, rfl,
    fun _ _ => ⟨rfl, fits ([64, 64, 2], []) (by decide +kernel) (by simp)⟩, fun _ _ _ => ⟨_, ⟨rfl, fits ([], [8]) (by decide +kernel) (by simp)⟩, rfl⟩,
    fun j => ⟨_, rfl, fun a b => ⟨rfl, fits ([64, 64, 2, 2], [32]) (by decide +kernel) (by split_ifs <;> simp [a, b])⟩⟩,
    ⟨_, fun _ => ⟨rfl, fits ([64, 64, 8], []) (by decide +kernel) (by simp)⟩, rfl⟩, fun u' body h => ?_⟩⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain rfl := (entered h).1
    refine ⟨⟨rfl, fits ([], [64, 32]) (by decide +kernel) (by simp [k])⟩, rfl, fun _ => rfl, ?_, fits ([64, 2], [32]) (by decide +kernel) (by simp [Run.draw])⟩
    rw [List.take_left' (sized ..), List.drop_left' (sized ..)]; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨x, e, h⟩ := bind_ok h
    cases h
    exact ⟨x, _, _, ⟨rfl, fits ([64, 64, 2], []) (by decide +kernel) (by simp)⟩, fun _ => ⟨rfl, fits ([], [64]) (by decide +kernel) (by simp)⟩, must_ok e, rfl⟩
theorem dealt : DealApart := fun φ ρ e bytes r parcels h => by
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, _, _, _, _, _, _, _, _, ⟨rfl, fits ([], [64, 64]) (by decide +kernel) (by simp [Row.digest, origin])⟩,
    fun _ _ _ => ⟨rfl, fits ([64, 1], []) (by decide +kernel) (by simp)⟩, rfl, rfl, fun _ =>
    ⟨⟨rfl, fits ([64, 2], []) (by decide +kernel) (by simp)⟩, ⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩, ⟨rfl, fits ([], []) (by decide +kernel) (by simp)⟩,
      rfl, fits ([], [2, 64]) (by decide +kernel) (by simp)⟩⟩
end Refine.RimeWider.Apart
