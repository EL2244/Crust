import Proof.Dsa.Verdicts
/-! # The loop over attempts -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

/-- A part of a value at the head of the loop. -/
inductive Desc where
  | keep (p : Piece)
  | mask (c d lo n : Nat)     -- n bytes from lo on of the state for block d of mask κ + c
  | turn | counter
  deriving DecidableEq

def Desc.len : Desc → Nat
  | .keep p => p.len
  | .mask _ _ _ n => n
  | _ => 8

def Desc.Is (P : Params) (τ : List Bytes) (ρ : Bytes) (n : Nat) (b : Bytes) : Desc → Prop
  | .keep p => Mt τ [p] b
  | .mask c d lo k => b = part (stateBytes (maskState ρ (n * P.l + c) d)) lo k
  | .turn => b = word n
  | .counter => b = word (n * P.l)

def Are (P : Params) (τ : List Bytes) (ρ : Bytes) (n : Nat) : List Desc → Bytes → Prop
  | [], b => b = []
  | d :: r, b => ∃ x y, b = x ++ y ∧ d.Is P τ ρ n x ∧ Are P τ ρ n r y

def AllAre (P : Params) (τ : List Bytes) (ρ : Bytes) (n : Nat) : List (List Desc) → List Bytes → Prop
  | [], [] => True
  | d :: r, b :: t => Are P τ ρ n d b ∧ AllAre P τ ρ n r t
  | _, _ => False

/-- The number of iterations is N + p, the counter K + c. -/
def fitsD (s : S) (k : Nat) (ρ N K : Str) (p c : Nat) : List Desc → Str → Bool
  | [], x => x.len == 0
  | d :: r, x => Nat.ble d.len x.len && fitsD s k ρ N K p c r (x.drop d.len) &&
    let y := (x.take d.len).norm
    match d with
    | .keep (.junk _) => true
    | .keep q => Str.below k [q] && y == Str.norm [q]
    | .mask e d lo n => let t := sub (base s y) 64 8
      good s t && good s y && tailIs s t K (c + e) && sub (stateFor s ρ t d).1 lo n == y
    | .turn => good s y && lin s 80 y == (N, p)
    | .counter => good s y && lin s 80 y == (K, c)

def allFitD (s : S) (k : Nat) (ρ N K : Str) (p c : Nat) : List (List Desc) → List Str → Bool
  | [], [] => true
  | d :: r, x :: t => fitsD s k ρ N K p c d x && allFitD s k ρ N K p c r t
  | _, _ => false

def describe (P : Params) (s : S) (ρ : Str) (c : Nat) (x : Str) : List Desc :=
  if x = const c 8 then [.counter] else if x = const (c / P.l) 8 then [.turn] else x.map fun
    | .seg g =>
      let b := base s [.seg g]
      let e := (tailOf s (sub b 64 8) + 65536 - c) % 65536
      if sub b 0 64 = ρ ∧ e < 64 then
        .mask e (match s.ext g.a with | some (.inl (.after _ n)) => n.c | _ => 0) g.lo g.n
      else .keep (.junk g.n)
    | q => .keep (.junk q.len)

def build (ρ N K : Str) : List Desc → S → Str × S
  | [], s => ([], s)
  | .keep p :: r, s => let x := build ρ N K r s; (p :: x.1, x.2)
  | .mask c d lo n :: r, s =>
    let t := s.intern (fact (.tailw c) [K])
    let a := stateFor t.2 ρ (atom t.1 8) d
    let x := build ρ N K r a.2; (a.1.part lo n ++ x.1, x.2)
  | .turn :: r, s => let x := build ρ N K r s; (N ++ x.1, x.2)
  | .counter :: r, s => let x := build ρ N K r s; (K ++ x.1, x.2)

def builds (ρ N K : Str) : List (List Desc) → S → List Str × S
  | [], s => ([], s)
  | d :: r, s => let x := build ρ N K d s; let y := builds ρ N K r x.2; (x.1.norm :: y.1, y.2)

def lastRej (s : S) : Option (Nat × List Str) := recall s fun | .rej c, xs => some (c, xs) | _, _ => none

abbrev Head := List (List Desc) × Nat × List Str

def enter (P : Params) (s : S) (init : List Str) : Option (S × List Str × Head) :=
  (lastRej s).bind fun (c, xs) =>
    let ρ := strAt xs 2
    let ds := init.map (describe P s ρ c)
    let (N, K) := (atom s.n 8, atom (s.n + 1) 8)
    let ys := [strAt xs 0, strAt xs 1, ρ, K]
    if strAt xs 3 == const 0 8 && Nat.ble (c / P.l) 1024 && good s ρ && allFitD s s.n ρ (const 0 8) (const 0 8) (c / P.l) c ds init then
      let x := builds ρ N K ds (learn (learn ((s.push ⟨.free, none⟩).push ⟨.free, none⟩) .link [N, K]) (.rej 0) ys)
      some (x.2, x.1, ds, s.n, ys)
    else none

def cLimit : Str := const 1024 8

def again (P : Params) (l : Head) (s : S) (u : List Str) : Bool :=
  (lastRej s).any fun (c, xs) =>
    let N := atom l.2.1 8
    xs == l.2.2 && Nat.blt 0 (c / P.l) && Nat.blt c 1000 && allFitD s l.2.1 (strAt xs 2) N (strAt xs 3) (c / P.l) c l.1 u &&
      s.known.any fun
        | (.lt y d, true) => d == cLimit && y.len == 8 && lin s 80 y == (N, c / P.l - 1)
        | _ => false

variable {T : Target} {P : Params} {cm : List Nat → Common} {s : S} {τ ε : List Bytes}

variable {π}

theorem lin_word (h : Fine T P cm τ s) {y b c v} (l : y.len = 8) (e : lin s 80 y = (b, c)) (hv : b.nat τ + c = v) (lt : v < 2 ^ 64) :
    y.nat τ = v := by
  have := lin_ok h 80 y
  have := nat_lt (τ := τ) y
  rw [e, l] at *; dsimp only at *; omega

theorem fitsD_ok (h : Fine T P cm (τ ++ ε) s) {ρ N K r p c n} (hρ : Mt (τ ++ ε) ρ r) (hN : N.nat (τ ++ ε) + p = n)
    (hK : K.nat (τ ++ ε) + c = n * P.l) (lt : n < 2 ^ 64 ∧ n * P.l < 2 ^ 64) :
    ∀ {ds x b}, fitsD s τ.length ρ N K p c ds x = true → Mt (τ ++ ε) x b → Are P τ r n ds b
  | [], x, b, e, m => List.length_eq_zero_iff.1 (m.length.trans (eq_of_beq e))
  | d :: ds, x, b, e, m => by
    simp only [fitsD, Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨le, e1⟩, e⟩ := e
    refine ⟨b.take d.len, b.drop d.len, (List.take_append_drop ..).symm, ?_, fitsD_ok h hρ hN hK lt e1 (m.drop _)⟩
    have y := (m.take d.len).norm
    have ly : (b.take d.len).length = d.len := by rw [List.length_take, m.length]; omega
    have wd : ∀ {B q v}, d.len = 8 → good s (x.take d.len).norm = true → lin s 80 (x.take d.len).norm = (B, q) →
        B.nat (τ ++ ε) + q = v → v < 2 ^ 64 → b.take d.len = word v := fun l8 g e hv lv => by
      rw [word_of (ly.trans l8), ← lin_word h (y.length.symm.trans (ly.trans l8)) e hv lv, Str.nat, ← y.eq (good_ok h g).1]
    split at e
    · exact .junk ly
    · simp only [Bool.and_eq_true, beq_iff_eq] at e
      rw [e.2] at y
      exact (mt_iff e.1).1 ⟨Str.below_le (by simp) e.1, Str.opt_norm _ ▸ y.fit⟩
    · rename_i e' d' lo k
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨⟨g1, g2⟩, t⟩, e⟩ := e
      obtain ⟨δ, -, st⟩ := stateFor_ok h hρ (tailIs_ok h t ▸ Mt.of (good_ok h g1).2 (good_ok h g1).1) d'
      have := (st.part lo k).norm
      rw [← sub, e, ← Nat.add_assoc, hK] at this
      exact (y.eq (good_ok h g2).1).trans (same_bytes this (good_ok h g2).1 (good_ok h g2).2)
    · simp only [Bool.and_eq_true, beq_iff_eq] at e; exact wd rfl e.1 e.2 hN lt.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at e; exact wd rfl e.1 e.2 hK lt.2

theorem allFitD_ok (h : Fine T P cm (τ ++ ε) s) {ρ N K r p c n} (hρ : Mt (τ ++ ε) ρ r) (hN : N.nat (τ ++ ε) + p = n)
    (hK : K.nat (τ ++ ε) + c = n * P.l) (lt : n < 2 ^ 64 ∧ n * P.l < 2 ^ 64) :
    ∀ {ds x b}, allFitD s τ.length ρ N K p c ds x = true → Mts (τ ++ ε) x b → AllAre P τ r n ds b
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, e, m => by
    simp only [allFitD, Bool.and_eq_true] at e
    exact ⟨fitsD_ok h hρ hN hK lt e.1 m.1, allFitD_ok h hρ hN hK lt e.2 m.2⟩

theorem build_ok {ρ N K r n} (lt : n * P.l < 2 ^ 64) : ∀ {ds b s ε}, Fine T P cm (τ ++ ε) s → Mt (τ ++ ε) ρ r → Mt (τ ++ ε) N (word n) →
    Mt (τ ++ ε) K (word (n * P.l)) → K.solid = true → Are P τ r n ds b →
    ∃ δ, Fine T P cm (τ ++ ε ++ δ) (build ρ N K ds s).2 ∧ Mt (τ ++ ε ++ δ) (build ρ N K ds s).1 b
  | [], _, _, _, h, _, _, _, _, a => by cases a; exact ⟨[], by simpa [build] using h, .nil⟩
  | .keep p :: _, _, _, _, h, a, b, c, k, ⟨_, _, e, u, w⟩ => by
    obtain ⟨δ, h', m⟩ := build_ok lt h a b c k w
    exact ⟨δ, h', e ▸ Mt.append ((Mt.mono u _).mono _) m⟩
  | .turn :: _, _, _, _, h, a, b, c, k, ⟨_, _, e, u, w⟩ => by
    obtain ⟨δ, h', m⟩ := build_ok lt h a b c k w
    exact ⟨δ, h', e ▸ Mt.append (u ▸ b.mono _) m⟩
  | .counter :: _, _, _, _, h, a, b, c, k, ⟨_, _, e, u, w⟩ => by
    obtain ⟨δ, h', m⟩ := build_ok lt h a b c k w
    exact ⟨δ, h', e ▸ Mt.append (u ▸ c.mono _) m⟩
  | .mask e d lo len :: _, _, s, ε, h, a, b, c, k, ⟨_, _, q, u, w⟩ => by
    have kv : little (K.bytes (τ ++ ε)) = n * P.l := by rw [← c.eq k, little_word', Nat.mod_eq_of_lt lt]
    obtain ⟨δ1, h1, t⟩ := h.internMt (e := fact (.tailw e) [K]) (x := word (tailWord (n * P.l + e))) (k := 8)
      (fact_ok (by simp only [List.all_cons, c.below]; rfl) (by rw [← kv]; rfl)) (fun y hy => by rw [← kv]; exact hy) (by simp [word])
    have wi : ∀ v, word v = integerToBytes v 8 := fun v => eq_of_little (by simp [word]) (by rw [little_word', little_integerToBytes])
    rw [wi] at t
    obtain ⟨δ2, h2, st⟩ := stateFor_ok h1 (a.mono _) t d
    simp only [List.append_assoc] at h2 st
    have mono : ∀ {x y}, Mt (τ ++ ε) x y → Mt (τ ++ (ε ++ (δ1 ++ δ2))) x y := fun m => by rw [← List.append_assoc]; exact m.mono _
    obtain ⟨δ3, h3, m⟩ := build_ok lt h2 (mono a) (mono b) (mono c) k w
    refine ⟨δ1 ++ δ2 ++ δ3, by simpa only [List.append_assoc, build] using h3, ?_⟩
    have := Mt.append ((st.part lo len).mono δ3) m
    rw [q, show _ = _ from u]
    simpa only [List.append_assoc, build, part] using this

theorem builds_ok {ρ N K r n} (lt : n * P.l < 2 ^ 64) : ∀ {ds b s ε}, Fine T P cm (τ ++ ε) s → Mt (τ ++ ε) ρ r → Mt (τ ++ ε) N (word n) →
    Mt (τ ++ ε) K (word (n * P.l)) → K.solid = true → AllAre P τ r n ds b →
    ∃ δ, Fine T P cm (τ ++ ε ++ δ) (builds ρ N K ds s).2 ∧ Mts (τ ++ ε ++ δ) (builds ρ N K ds s).1 b
  | [], [], _, _, h, _, _, _, _, _ => ⟨[], by simpa [builds] using h, trivial⟩
  | _ :: _, _ :: _, _, ε, h, a, b, c, k, w => by
    obtain ⟨δ, h1, m⟩ := build_ok lt h a b c k w.1
    rw [List.append_assoc] at h1 m
    have mono : ∀ {x y}, Mt (τ ++ ε) x y → Mt (τ ++ (ε ++ δ)) x y := fun m => by rw [← List.append_assoc]; exact m.mono _
    obtain ⟨δ', h2, m'⟩ := builds_ok lt h1 (mono a) (mono b) (mono c) k w.2
    have := m.norm.mono δ'
    simp only [List.append_assoc] at h2 m' this ⊢
    exact ⟨δ ++ δ', h2, this, m'⟩

theorem lastRej_ok (h : Fine T P cm τ s) {c xs} (e : lastRej s = some (c, xs)) :
    Rejected P ((strAt xs 0).bytes τ) ((strAt xs 1).bytes τ) ((strAt xs 2).bytes τ) ((strAt xs 3).nat τ + c) ∧
      xs.all (·.below τ.length) = true := by
  obtain ⟨op, ys, e, k, b⟩ := recall_ok h e
  split at e <;> cases e
  simp only [Op.Mean, vals_at] at k
  exact ⟨k, b⟩

variable [π]

def turns (P : Params) (s : S) : Nat := ((lastRej s).map (·.1 / P.l)).getD 0

variable {π}

theorem loop_counted (v : Valid P) {init s' φ l w} (e : enter P s init = some (s', φ, l)) (h : Fine T P cm τ s) (m : Mts τ init w) :
    ∃ I : List Bytes → Nat → Prop, I w (turns P s) ∧ ∀ w n, I w n → ∃ ρ, Fine T P cm (τ ++ ([word n] ++ [word (n * P.l)] ++ ρ)) s' ∧
      Mts (τ ++ ([word n] ++ [word (n * P.l)] ++ ρ)) φ w ∧ ∀ s'' u ρ' w', again P l s'' u = true →
        Fine T P cm (τ ++ ([word n] ++ [word (n * P.l)] ++ ρ) ++ ρ') s'' → Mts (τ ++ ([word n] ++ [word (n * P.l)] ++ ρ) ++ ρ') u w' →
        0 < turns P s'' ∧ n + turns P s'' ≤ 1024 ∧ I w' (n + turns P s'') := by
  obtain ⟨⟨c, xs⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Option.some.injEq, Prod.mk.injEq] at e
  generalize List.map (describe P s (strAt xs 2) c) init = ds at e
  obtain ⟨⟨⟨⟨x3, le⟩, g⟩, ft⟩, rfl, rfl, rfl⟩ := e
  obtain ⟨rj, bx⟩ := lastRej_ok h e1
  have ll : 0 < P.l ∧ P.l ≤ 7 := by rcases v with rfl | rfl | rfl <;> decide
  have small : ∀ n ≤ 1024, n < 2 ^ 64 ∧ n * P.l < 2 ^ 64 := fun n hn => by have := Nat.mul_le_mul hn ll.2; omega
  have z : ∀ σ, (const 0 8).nat σ = 0 := fun _ => nat_c8 0
  rw [x3, z, Nat.zero_add] at rj
  have mρ := Mt.of (good_ok h g).2 (good_ok h g).1
  rw [turns, e1, Option.map_some, Option.getD_some]
  dsimp only
  refine ⟨fun w n => n ≤ 1024 ∧ Rejected P ((strAt xs 0).bytes τ) ((strAt xs 1).bytes τ) ((strAt xs 2).bytes τ) (n * P.l) ∧
    AllAre P τ ((strAt xs 2).bytes τ) n ds w, ⟨le, by rwa [Nat.div_mul_cancel rj.1], ?_⟩, ?_⟩
  · exact allFitD_ok (ε := []) (by simpa using h) (mρ.mono _) (by rw [z, Nat.zero_add]) (by rw [z, Nat.zero_add, Nat.div_mul_cancel rj.1])
      (small _ le) (h.n ▸ ft) (m.mono _)
  rintro w n ⟨hn, rj, ar⟩
  have h2 := (h.push (e := ⟨.free, none⟩) (x := word n) ⟨rfl, trivial, nofun⟩).push (e := ⟨.free, none⟩) (x := word (n * P.l)) ⟨rfl, trivial, nofun⟩
  have mN : Mt (τ ++ [word n] ++ [word (n * P.l)]) (atom s.n 8) (word n) := h.n ▸ (Mt.new (by simp [word])).mono _
  have mK : Mt (τ ++ [word n] ++ [word (n * P.l)]) (atom (s.n + 1) 8) (word (n * P.l)) := by
    rw [h.n, show τ.length + 1 = (τ ++ [word n]).length by simp]; exact Mt.new (by simp [word])
  rw [List.append_assoc] at h2 mN mK
  generalize [word n] ++ [word (n * P.l)] = ε at h2 mN mK ⊢
  have nat : ∀ {σ x u}, Mt σ (atom x 8) (word u) → u < 2 ^ 64 → (atom x 8).nat σ = u := fun m lt => by
    rw [Str.nat, ← m.eq rfl, little_word', Nat.mod_eq_of_lt lt]
  have old : ∀ j δ, (strAt xs j).bytes (τ ++ δ) = (strAt xs j).bytes τ := fun j _ => Str.bytes_mono (below_at bx j)
  have up : ∀ j, (strAt xs j).below (τ ++ ε).length = true := fun j => Str.below_le (by simp) (below_at bx j)
  have h3 := learn_ok (op := .rej 0) (xs := [strAt xs 0, strAt xs 1, strAt xs 2, atom (s.n + 1) 8])
    (learn_ok (op := .link) (xs := [atom s.n 8, atom (s.n + 1) 8]) h2 (by simp only [List.all_cons, mN.below, mK.below]; rfl) (by
      change (atom _ 8).nat _ = (atom _ 8).nat _ * _ ∧ (atom _ 8).nat _ ≤ _ ∧ (atom _ 8).nat _ < _
      rw [nat mN (small n hn).1, nat mK (small n hn).2]; exact ⟨rfl, hn, by have := Nat.mul_le_mul hn ll.2; omega⟩))
    (by simp only [List.all_cons, up, mK.below]; rfl) (by
      change Rejected P ((strAt xs 0).bytes _) ((strAt xs 1).bytes _) ((strAt xs 2).bytes _) ((atom _ 8).nat _ + 0)
      rw [old, old, old, nat mK (small n hn).2]; exact rj)
  obtain ⟨δ, h4, mφ⟩ := builds_ok (small n hn).2 h3 (mρ.mono _) mN mK rfl ar
  refine ⟨δ, by rwa [← List.append_assoc], by rwa [← List.append_assoc], fun s'' u ρ' w' e h5 mu => ?_⟩
  obtain ⟨⟨c', ys⟩, e1, e⟩ := (Option.any_eq_true ..).1 e
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.any_eq_true] at e
  obtain ⟨⟨⟨⟨rfl, p0⟩, c1⟩, ft⟩, y, hy, e2⟩ := e
  simp only [List.append_assoc] at h5 mu
  have mono : ∀ {x y}, Mt (τ ++ ε) x y → Mt (τ ++ (ε ++ (δ ++ ρ'))) x y := fun m => by rw [← List.append_assoc]; exact m.mono _
  have vN := nat (mono mN) (small n hn).1
  have vK := nat (mono mK) (small n hn).2
  have rj' := (lastRej_ok h5 e1).1
  change Rejected P ((strAt xs 0).bytes _) ((strAt xs 1).bytes _) ((strAt xs 2).bytes _) ((atom _ 8).nat _ + _) at rj'
  rw [old, old, old, vK] at rj'
  have dv : n * P.l + c' = (n + c' / P.l) * P.l := by
    rw [Nat.add_mul, Nat.div_mul_cancel ((Nat.dvd_add_right (Nat.dvd_mul_left ..)).1 rj'.1)]
  have dl := Nat.div_le_self c' P.l
  change allFitD s'' s.n (strAt xs 2) (atom s.n 8) (atom (s.n + 1) 8) _ _ _ _ = _ at ft
  generalize atom s.n 8 = N at *
  generalize atom (s.n + 1) 8 = K at *
  split at e2
  · simp only [Bool.and_eq_true, beq_iff_eq] at e2
    have lt := (h5.known _ hy).2.2 rfl
    simp only [Cond.Holds, e2.1.1, cLimit, const, nat_c8, lin_word h5 e2.1.2 e2.2 rfl (by omega), vN] at lt
    rw [turns, e1, Option.map_some, Option.getD_some]
    dsimp only
    exact ⟨p0, by omega, by omega, dv ▸ rj', allFitD_ok h5 (mρ.mono _) (by rw [vN]) (vK ▸ dv) (small _ (by omega)) (h.n ▸ ft) mu⟩
  · cases e2

theorem loop_ok (v : Valid P) {init s' φ l w} (e : enter P s init = some (s', φ, l)) (h : Fine T P cm τ s) (m : Mts τ init w) :
    ∃ (I : List Bytes → Nat → Prop) (k : Nat), I w k ∧ ∀ w k, I w k → ∃ ρ, Fine T P cm (τ ++ ρ) s' ∧ Mts (τ ++ ρ) φ w ∧
      ∀ s'' u ρ' w', again P l s'' u = true → Fine T P cm (τ ++ ρ ++ ρ') s'' → Mts (τ ++ ρ ++ ρ') u w' → ∃ k', k' < k ∧ I w' k' := by
  obtain ⟨I, i, k⟩ := loop_counted v e h m
  refine ⟨fun w k => ∃ n, k = 1024 - n ∧ I w n, _, ⟨_, rfl, i⟩, fun w _ ⟨n, q, i⟩ => ?_⟩
  obtain ⟨ρ, a, b, c⟩ := k w n i
  refine ⟨_, a, b, fun s'' u ρ' w' e x y => ?_⟩
  obtain ⟨c1, c2, c3⟩ := c s'' u ρ' w' e x y
  exact ⟨_, by omega, _, rfl, c3⟩

end PQ.Dsa
