import Proof.Sample.SoundEnd
/-! # The quantities of a call -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

abbrev Shown := List W × Nat × Nat × List Bool × List Nat

/-- The number of entries after a number of candidates. -/
def sofar (sh : Shown) : Nat → Nat
  | 0 => sh.2.2.1
  | t + 1 => sofar sh t + (sh.2.2.2.1.getD t false).toNat

def totalOf (g : Shape) (sh : Shown) : Nat := g.block * sh.2.1

def base (g : Shape) (sh : Shown) (k c : Int) : Nat → Int
  | 0 => 1
  | 1 => (sh.1.getD 0 0).toNat
  | 2 => (sh.1.getD 1 0).toNat + totalOf g sh
  | 3 => (sh.1.getD 2 0).toNat
  | 4 => (sh.1.getD 3 0).toNat
  | 5 => k
  | 6 => c
  | _ => 0

def Def.val (S : Nat → Nat) (t0 : Nat) (γ : Nat → Int) : Def → Int
  | .pop t n => (S (t0 + t + n) : Int) - S (t0 + t)
  | .clamp c top => min (ev γ 0 c) top

def gam (S : Nat → Nat) (t0 : Nat) : List Def → Nat → (Nat → Int) → Nat → Int
  | [], _, γ => γ
  | d :: r, i, γ => gam S t0 r (i + 1) fun j => if j = i then d.val S t0 γ else γ j

theorem gam_below {S t0} : ∀ {l : List Def} {i γ j}, j < i → gam S t0 l i γ j = γ j
  | [], _, _, _, _ => rfl
  | d :: r, i, γ, j, h => by rw [gam, gam_below (by omega), ite_eq_right (by omega)]

theorem gam_at {S t0} : ∀ {l : List Def} {i γ n d}, l[n]? = some d →
    ∃ δ, gam S t0 l i γ (i + n) = d.val S t0 δ ∧ ∀ j, j < i + n → δ j = gam S t0 l i γ j
  | a :: r, i, γ, 0, d, h => by
    cases h
    exact ⟨γ, by rw [gam, gam_below (by omega), ite_eq_left (Nat.add_zero _)], fun j hj => (gam_below (by omega)).symm⟩
  | a :: r, i, γ, n + 1, d, h => by
    have := gam_at (S := S) (t0 := t0) (l := r) (i := i + 1) (γ := fun j => if j = i then a.val S t0 γ else γ j) (n := n) h
    rwa [show i + 1 + n = i + (n + 1) by omega] at this

def posOf (g : Shape) (sh : Shown) (h : Head) (k : Int) : Nat := (totalOf g sh - (h.m * k + h.r)).toNat
def t0Of (g : Shape) (sh : Shown) (h : Head) (k : Int) : Nat := 8 * posOf g sh h k / g.stride
def gamOf (g : Shape) (sh : Shown) (h : Head) (k c : Int) (l : Leaf) : Nat → Int := gam (sofar sh) (t0Of g sh h k) l.defs 7 (base g sh k c)

def verdictOf (g : Shape) (s0 : State) (t : Nat) : Option Nat := (g.verdicts (g.bytes s0)).getD t none
def tellOf (g : Shape) (sh : Shown) (t : Nat) (b : Bool) : W :=
  if g.known then BitVec.ofNat 64 (sh.2.2.2.2.getD t 0) else W.ofBool (sh.2.2.2.1.getD t false != b)
def tgtOf (g : Shape) (s0 : State) (j : Nat) : Nat := (g.entries s0.mem (g.out s0) (g.count s0) ++ g.accepted (g.bytes s0)).getD j 0
def worldOf (g : Shape) (s0 : State) : World := ⟨g.out s0, g.room, g.Readable s0, s0.mem⟩

variable {g : Shape} {s0 : State}

theorem verdict_pattern (t : Nat) : (verdictOf g s0 t).isSome = (g.shown s0).2.2.2.1.getD t false := by
  simp only [verdictOf, Shape.shown, Shape.pattern, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (g.verdicts (g.bytes s0))[t]? <;> rfl

theorem take_count : ∀ (l : List (Option Nat)) (t : Nat),
    ((l.take (t + 1)).filterMap id).length = ((l.take t).filterMap id).length + (l.getD t none).isSome.toNat
  | [], _ => by simp
  | a :: r, 0 => by cases a <;> simp
  | a :: r, t + 1 => by
    have := take_count r t
    cases a <;> simp only [List.take_succ_cons, List.filterMap_cons, id, List.getD_cons_succ, List.length_cons] <;> omega

theorem take_value : ∀ (l : List (Option Nat)) (t v : Nat), l.getD t none = some v →
    (l.filterMap id).getD ((l.take t).filterMap id).length 0 = v
  | [], _, _, h => by cases h
  | a :: r, 0, v, h => by cases h; rfl
  | a :: r, t + 1, v, h => by
    have := take_value r t v h
    cases a <;> simpa using this

theorem sofar_eq : ∀ t, sofar (g.shown s0) t = g.count s0 + (((g.verdicts (g.bytes s0)).take t).filterMap id).length
  | 0 => rfl
  | t + 1 => by rw [sofar, sofar_eq t, take_count, ← verdict_pattern, Nat.add_assoc]; rfl

theorem entries_length (m a n) : (g.entries m a n).length = n := by simp [Shape.entries]

theorem tgt_sofar {t v} (h : verdictOf g s0 t = some v) : tgtOf g s0 (sofar (g.shown s0) t) = v := by
  rw [sofar_eq, tgtOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [entries_length]; omega), entries_length,
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  exact take_value _ _ _ h

theorem sofar_le (t : Nat) : sofar (g.shown s0) t ≤ g.count s0 + (g.accepted (g.bytes s0)).length := by
  rw [sofar_eq]
  exact Nat.add_le_add_left ((List.take_sublist ..).filterMap id).length_le _

theorem bytes_length : (g.bytes s0).length = totalOf g (g.shown s0) := by simp [Shape.bytes, Mem.bytes, totalOf, Shape.shown]

theorem sofar_all {t} (hs : 0 < g.stride) (h : g.stride * t = 8 * totalOf g (g.shown s0)) :
    sofar (g.shown s0) t = g.count s0 + (g.accepted (g.bytes s0)).length := by
  rw [sofar_eq, List.take_of_length_le]
  · rfl
  · simp only [Shape.verdicts, List.length_map, List.length_range, bytes_length, ← h, Nat.mul_div_cancel_left _ hs, Nat.le_refl]

theorem number_bytes (m : Mem) : ∀ (n : Nat) (a : W), number (m.bytes a n) = m.readNat a n
  | 0, _ => rfl
  | n + 1, a => by
    rw [Mem.readNat, ← number_bytes m n, Mem.bytes, List.range_succ_eq_map, List.map_cons, List.map_map, number, Mem.bytes]
    congr 3
    · simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (BitVec.ofNat 64 j)]; rfl

theorem candidate_win (hb : g.bits ≤ g.stride) {t} (h : g.stride * (t + 1) ≤ 8 * totalOf g (g.shown s0)) :
    g.candidate (g.bytes s0) t = win s0.mem (g.inp s0) (g.stride * t) g.bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [win_bit, Shape.candidate, testBit_piece, Shape.bytes, number_bytes, readNat_bit]
  by_cases c : i < g.bits
  · rw [Nat.mul_add] at h
    have : g.stride * t + i < 8 * (g.block * g.many s0) := by simp only [totalOf, Shape.shown] at h; omega
    simp [this, sbit]
  · simp [c]

theorem verdict_cand (hs : 0 < g.stride) (hb : g.bits ≤ g.stride) {t} (h : g.stride * (t + 1) ≤ 8 * totalOf g (g.shown s0)) :
    verdictOf g s0 t = g.rule.take (win s0.mem (g.inp s0) (g.stride * t) g.bits) := by
  have lt : t < 8 * (g.bytes s0).length / g.stride := by
    rw [bytes_length]; exact (Nat.le_div_iff_mul_le hs).2 (by rw [Nat.mul_comm]; exact h)
  simp only [verdictOf, Shape.verdicts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some,
    Option.getD_some, candidate_win hb h]

theorem tell_cand (hs : 0 < g.stride) (hb : g.bits ≤ g.stride) (hk : g.known = true) {t} (b : Bool)
    (h : g.stride * (t + 1) ≤ 8 * totalOf g (g.shown s0)) :
    tellOf g (g.shown s0) t b = BitVec.ofNat 64 (win s0.mem (g.inp s0) (g.stride * t) g.bits) := by
  have lt : t < 8 * (g.bytes s0).length / g.stride := by
    rw [bytes_length]; exact (Nat.le_div_iff_mul_le hs).2 (by rw [Nat.mul_comm]; exact h)
  rw [← candidate_win hb h]
  simp only [tellOf, hk, ite_true, Shape.shown, Shape.candidates, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt,
    Option.map_some, Option.getD_some]

theorem apply_fwd (σ : Nat → W) (m : Mem) : ∀ l : List Store, fwd σ l.reverse m = apply σ l m := by
  have : ∀ (a b : List Store) m, fwd σ (a ++ b) m = fwd σ b (fwd σ a m) := by
    intro a; induction a with
    | nil => intros; rfl
    | cons x r ih => intro b m; exact ih b _
  intro l
  induction l with
  | nil => rfl
  | cons s r ih => rw [List.reverse_cons, this, ih]; rfl

def betaOf (env : Env) : Nat → W := fun j => env.sym (.data j)

theorem world_ok {env p entry code} (T : g.tidy = true) (P : g.Pre env p entry s0) :
    (worldOf g s0).Ok env (cfgOf p code) (betaOf env) := by
  have T := tidy_parts T
  have low := P.low
  have mn : g.block * g.many s0 ≤ g.block * max 1 g.blocks := Nat.mul_le_mul_left _ P.many.2
  refine ⟨by simp only [worldOf]; omega, fun a n h => ?_, ⟨fun j d hd => ⟨rfl, (P.data j d hd).1⟩, fun r hr => ?_, nofun, fun r hr _ _ hw => ?_⟩,
    fun j d hd => (P.data j d hd).2.2.1, fun j d hd => (P.data j d hd).2.2.2⟩
  · have a1 := P.apart.1
    rcases h with h | ⟨h, rfl, rfl⟩
    · simp only [worldOf, Apart] at *; omega
    · exact ⟨by omega, P.apart.2 h⟩
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    simpa [betaOf] using (P.data j d hd).2.1
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    cases hw

theorem safe_of {env p entry code e} (P : g.Pre env p entry s0) (h : (worldOf g s0).Safe (cfgOf p code) (betaOf env) e) :
    g.Safe env p s0 e := by
  rcases h with h | h | ⟨h, k | k | ⟨r, hr, o, h1, h2, h3, _⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, Or.inl k⟩)
  · exact Or.inl k
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem (show r ∈ dataRegions 0 p.data by simpa [cfgOf, Contract.all, bare] using hr)
    by_cases z : e.size = 0
    · exact Or.inl z
    have := (P.data j d hd).2.1
    simp only [Nat.zero_add] at h2 h3
    have v : e.addr.toNat = (env.sym (.data j)).toNat + o := by rw [h3]; exact addr_val (β := betaOf env) (by simp only [betaOf]; omega)
    exact Or.inr (Or.inr ⟨h, Or.inr ⟨j, d, hd, by omega, by omega⟩⟩)

theorem cfg_wf {env p F} (L : Loaded env p) : (cfgOf p (Trie.ofList p.code)).WF env F :=
  ⟨L, rfl, fun i => Trie.get_ofList _ i, rfl, rfl, rfl, fun _ _ h => by simp [cfgOf] at h, rfl⟩

end PQ.Sample
