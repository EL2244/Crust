import Refine.MoulinBlock.Apart.Statement
import Refine.MoulinBlock.Proof.Engine.Model
import Refine.MoulinUnaided.Apart.Proof.Tosses
/-! # The places of the draws of a block -/
noncomputable section
namespace Refine.MoulinBlock.Apart
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided.Ring Refine.MoulinBlock.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le ascii)
open Refine.MoulinUnaided.Engine (elem inTurn kept filledIn stream chain secretsOf crsElem linkWeights modOf slotted keyMasks errorMasks)
open Refine.MoulinUnaided.Apart (spread)
open Refine.MoulinUnaided
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open Refine.MoulinUnaided.Apart (le_same names names_differ names_short gauss_at one_term spread_names titles titles_differ filled_mod)
open Refine.MoulinUnaided.Wire.Guards (ok_bind)

/-- The name, the number and the step of a vector. -/
def Vec.code : Vec → Fin 21
  | .small v => v.castLE (by omega) | .mask v => v.castLE (by omega) | .key v | .keyEven v | .keyMask v => ⟨11 + v, by omega⟩
  | .nz _ => 13 | .ym _ => 14 | .gm => 15 | .lane => 16 | .laneEven => 17 | .hm _ => 18 | .pm _ => 19
def Vec.num : Vec → ℕ | .nz k => k | .ym i => i | .hm p | .pm p => p | .mask _ | .keyEven _ => 1 | .keyMask _ => 2 | _ => 0
def Vec.step : Vec → ℕ | .key _ => 2 | .hm _ | .pm _ => 3 | .mask _ | .keyEven _ | .keyMask _ => 6 | _ => 1
theorem num_lt (v : Vec) : v.num < 728 := by cases v <;> simp only [Vec.num] <;> omega
theorem vec_same {v w : Vec} (h : v.code = w.code) (h' : v.num = w.num) : v = w := by
  have h := congrArg Fin.val h
  cases v <;> cases w <;> simp only [Vec.code, Vec.num, Fin.val_castLE, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h h' <;>
    first | rfl | omega | (congr 1; exact Fin.ext (by omega))
def site (f : ℕ → Stream) (x : Place) : List Bytes × ℕ :=
  ([(f x.v.step).first 64, ascii (names x.v.code), le 2 (4 * x.v.num + x.i % 4)],
    match x.v.law with | some l => 16 * (l.2.2.length * (x.i / 4) + x.t) + x.n | none => x.n)
theorem site_inj (f) : Set.InjOn (site f) {x | x.Read} := by
  rintro ⟨v, i, t, n⟩ hx ⟨w, i', t', n'⟩ hy e
  simp only [site, Prod.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨⟨-, a, b⟩, c⟩ := e
  have := num_lt v; have := num_lt w
  have b := le_same (by omega) (by omega) b
  obtain rfl : v = w := vec_same (names_differ _ _ a) (by omega)
  simp only [Set.mem_ofPred_eq, Place.Read] at hx hy
  generalize v.law = l at hx hy c
  rcases l with _ | l <;> dsimp only at hx hy c
  · obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl⟩ := hy; rw [c]
  · have d : l.2.2.length * (i / 4) + t = l.2.2.length * (i' / 4) + t' := by omega
    have pos : 0 < l.2.2.length := by omega
    have d1 := congrArg (· / l.2.2.length) d; have d2 := congrArg (· % l.2.2.length) d
    simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at d1 d2
    obtain rfl : i = i' := by omega
    obtain rfl : n = n' := by omega
    rw [d2]
variable (H : Calls) (f : ℕ → Stream)
theorem bytes_table {v : Vec} {l} (h : v.law = some l) (i t) : bytes H (site f) v i t =
    fun n => stream H ((f v.step).first 64) (names v.code) (4 * v.num + i % 4) (16 * (l.2.2.length * (i / 4) + t) + n) := by
  funext n; simp only [bytes, site, h]; rfl
theorem value_chain {v : Vec} {n last} (h : v.law = some (13.2, 155, Moulin.Sampler.weights n last)) :
    value H (site f) v = chain H ((f v.step).first 64) n last (names v.code) v.num := by
  funext i
  simp only [value, chain, h, bytes_table H f h, gauss_at]
theorem value_small (v) : value H (site f) (.small v) = MoulinUnaided.Engine.small H ((f 1).first 64) (names (v.castLE (by omega))) 0 := by
  funext i
  have h : (Vec.small v).law = some (4.2, 48, [1]) := rfl
  simp only [value, MoulinUnaided.Engine.small, h, bytes_table H f h, gauss_at]
  exact one_term (MoulinUnaided.Engine.gauss 4.2 48 _) _
theorem bytes_stream {v : Vec} (h : v.law = none) : bytes H (site f) v 0 0 = stream H ((f v.step).first 64) (names v.code) (4 * v.num) := by
  funext n; simp only [bytes, site, h]; rfl
theorem v_nz (k) : value H (site f) (.nz k) = chain H ((f 1).first 64) 16 9062201101803 "nz" k := value_chain H f rfl
theorem v_lane : value H (site f) .lane = chain H ((f 1).first 64) 51 1642492255488433999629502841505270534891003 "lane" 0 := value_chain H f rfl
theorem v_lk : value H (site f) (.key 0) = chain H ((f 2).first 64) 13 28143753123 "lk" 0 := value_chain H f rfl
theorem v_fk : value H (site f) (.key 1) = chain H ((f 2).first 64) 13 28143753123 "fk" 0 := value_chain H f rfl
theorem v_ym (i : Fin 3) (r : Fin 256) : value H (site f) (.ym i) r =
    ![chain H ((f 1).first 64) 22 187917426909946968, chain H ((f 1).first 64) 5 5778, chain H ((f 1).first 64) 6 0] i "ym" i r := by
  have e (c : ℕ → ℕ → String → ℕ → ℕ → ℤ) : c (![22, 5, 6] i) (![187917426909946968, 5778, 0] i) "ym" i r =
      ![c 22 187917426909946968, c 5 5778, c 6 0] i "ym" i r := by fin_cases i <;> simp
  exact (congrFun (value_chain H f (v := .ym i) (n := ![22, 5, 6] i) (last := ![187917426909946968, 5778, 0] i) rfl) r).trans (e (chain H ((f 1).first 64)))
theorem v_pm (p) : value H (site f) (.pm p) = chain H ((f 3).first 64) 45 10561089071334944582554298238593092402 "pm" p := value_chain H f rfl
theorem v_mask (i) : value H (site f) (.mask i) = chain H ((f 6).first 64) 3 0 (names (i.castLE (by omega))) 1 := value_chain H f rfl
theorem v_km0 : value H (site f) (.keyMask 0) = chain H ((f 6).first 64) 15 881438214802 "lk" 2 := value_chain H f rfl
theorem v_km1 : value H (site f) (.keyMask 1) = chain H ((f 6).first 64) 15 881438214802 "fk" 2 := value_chain H f rfl
theorem v_e0 : value H (site f) (.small 9) = MoulinUnaided.Engine.small H ((f 1).first 64) "e0" 0 := value_small H f 9
theorem v_e1 : value H (site f) (.small 10) = MoulinUnaided.Engine.small H ((f 1).first 64) "e1" 0 := value_small H f 10
theorem b_gm : bytes H (site f) .gm 0 0 = stream H ((f 1).first 64) "gm" 0 := bytes_stream H f rfl
theorem b_hm (p) : bytes H (site f) (.hm p) 0 0 = stream H ((f 3).first 64) "hm" (4 * p) := bytes_stream H f rfl
theorem e_lane (h) : even H (site f) h .laneEven = MoulinUnaided.Engine.interval H ((f 1).first 64) h "lane-interval" 0 :=
  funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem e_lk (h) : even H (site f) h (.keyEven 0) = MoulinUnaided.Engine.interval H ((f 6).first 64) h "lk" 1 := funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem e_fk (h) : even H (site f) h (.keyEven 1) = MoulinUnaided.Engine.interval H ((f 6).first 64) h "fk" 1 := funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem drawn_formed {G : Setup} (j : Party G) : drawnOf H ((f 1).first 64) j 0 =
    let v := value H (site f); let e (x : Vec) := elem 1 (v x) 0
    let y := spread j fun i => v (.small (i.castLE (by omega)))
    formed y.1 y.2 (fun k => e (.nz k)) (fun _ => e (.small 9)) (fun _ => e (.small 10)) (fun i r => v (.ym i) r)
      (fun l d => even H (site f) (9 * 2 ^ 152) .laneEven (8 * l + d)) (fun l d => v .lane (8 * l + d))
      (fun c => elem 128 (inTurn .Q1 4608 (bytes H (site f) .gm 0 0)) c) 0 := by
  have e : (spread j fun i => value H (site f) (.small (i.castLE (by omega)))) = secretsOf j fun t => MoulinUnaided.Engine.small H ((f 1).first 64) t 0 :=
    (congrArg (spread j) (funext fun i => value_small H f _)).trans (spread_names j fun t => MoulinUnaided.Engine.small H ((f 1).first 64) t 0)
  simp only [e, v_nz, v_e0, v_e1, v_ym, e_lane, v_lane, b_gm]
  simp only [drawnOf, formed]
theorem draws : Draws := fun f => ⟨site f, site_inj f, fun x p hp => by
    simp only [site, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [by simp [Wire.Stream.first], names_short _, by simp [le, Wire.pack]], fun G H j s l a t hb => by
  have o n := on_streams G H j s l a t (f n) hb
  refine ⟨fun D => ?_, fun z => ?_, ?_, fun weigh => ?_⟩
  · simp only [Held.upload, drawn_formed]
  · simp only [v_lk, v_fk]; exact (o 2).2.2.2.1 z
  · simp only [v_pm, b_hm]; exact (o 3).2.2.2.2.1
  · have e : (spread j fun i => value H (site f) (.mask i)) = secretsOf j fun t => chain H ((f 6).first 64) 3 0 t 1 :=
      (congrArg (spread j) (funext fun i => v_mask H f _)).trans (spread_names j fun t => chain H ((f 6).first 64) 3 0 t 1)
    simp only [e, v_km0, v_km1, e_lk, e_fk]
    exact ⟨_, _, fun v => elem 1 (MoulinUnaided.Engine.interval H ((f 6).first 64) (3 * 2 ^ 47) v 1) 0, rfl, rfl, (o 6).2.2.2.2.2.1 weigh⟩⟩
theorem place_le {G : Setup} (T n) (s : Column G) : (Engine.place T n s).1 < 4 := by cases s <;> simp [Engine.place]
theorem first_toss : First := fun G D => by
  refine ⟨fun x => let c := Engine.place D.T x.2.2.1 x.2.1; let p := 2 * c.2 + x.2.2.2
    ((⟨c.1, (place_le ..).trans (by norm_num)⟩, x.1.castLE (by omega)), p / 8, ⟨p % 8, by omega⟩), fun a => (⟨64 + a, by omega⟩, 0), ?_,
    fun a b h => Fin.ext (by simpa using h), fun x a h => by have := congrArg (·.1.val) h; have := place_le D.T x.2.2.1 x.2.1; dsimp only at *; omega, fun f => ⟨fun r s n => rfl, fun _ _ => rfl⟩⟩
  rintro ⟨r, s, n, e⟩ hx ⟨r', s', n', e'⟩ hy h
  simp only [Prod.mk.injEq, Fin.mk.injEq, Fin.castLE_inj] at h
  obtain ⟨⟨a, rfl⟩, b, c⟩ := h
  have d : (Engine.place D.T n s).2 = (Engine.place D.T n' s').2 := by omega
  obtain rfl : e = e' := Fin.ext (by omega)
  clear b c
  suffices s = s' ∧ n = n' by rw [this.1, this.2]
  simp only [Set.mem_ofPred_eq] at hx hy
  cases s <;> cases s' <;> simp only [Engine.place, Meets, reduceCtorEq, false_and, true_and, Column.ph.injEq, Column.e0.injEq, Column.e1.injEq, Column.rk.injEq,
    Column.e2.injEq, Column.e3.injEq, Fin.ext_iff] at a d hx hy ⊢ <;> omega
theorem later : Later := by
  refine ⟨Sum.elim (fun x => (x.1.castLE (by omega), x.2.castLE (by omega))) fun l => (⟨12 + l, by omega⟩, 0), ?_, fun G H j s t f weigh r h => ?_⟩
  · rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h ⊢ <;> omega
  · obtain ⟨_, -, h⟩ := ok_bind h
    cases h
    refine ⟨fun c i => ?_, fun _ => rfl⟩
    simp only [linkWeights, MoulinUnaided.Engine.apart, MoulinUnaided.Engine.joined, Sum.elim_inl, Fin.val_castLE, Fin.val_ofNat]
    congr 3; funext x
    refine propext (and_congr_right' (and_congr_right' (forall₂_congr fun g hg => ?_)))
    rw [Nat.mod_eq_of_lt (by have := end_le (modOf c); omega)]
def Elt.title : Elt → Fin 7 | .ct _ => 0 | .ka => 1 | .ca => 2 | .cb => 3 | .cm => 4 | .ae .. => 5 | .w .. => 6
def Elt.seed : Elt → Option Bytes | .w s .. => s | _ => none
def Elt.nums : Elt → ℕ × ℕ | .ct k => (k, 0) | .ae i e => (i, e) | .w _ p g e => (32 * p + g, e) | _ => (0, 0)
theorem strings : Strings := by
  refine ⟨fun x => [ascii (titles x.1.title)] ++ x.1.seed.toList ++ [le 2 x.1.nums.1, le 2 x.1.nums.2, le 2 x.2], ?_, fun G H seed => ?_⟩
  · rintro ⟨x, p⟩ ⟨y, p'⟩ h
    have lt (x : Elt) : x.nums.1 < 2 ^ 16 ∧ x.nums.2 < 2 ^ 16 := by cases x <;> simp only [Elt.nums] <;> omega
    obtain ⟨a, b⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true, List.singleton_append] at a b
    have t := titles_differ _ _ a.1; have s : x.seed = y.seed := by have := a.2; revert this; cases x.seed <;> cases y.seed <;> simp
    have b1 := le_same (lt x).1 (lt y).1 b.1; have b2 := le_same (lt x).2 (lt y).2 b.2.1
    obtain rfl : p = p' := Fin.ext (le_same (by omega) (by omega) b.2.2)
    congr 1
    cases x <;> cases y <;> simp only [Elt.title, Elt.seed, Elt.nums, Fin.reduceEq, Elt.ct.injEq, Elt.ae.injEq, Elt.w.injEq, Fin.ext_iff] at t s b1 b2 ⊢ <;> first | omega | exact ⟨s, by omega⟩
  · have e (m d title seed k k') : crsElem H m d title seed k k' = elem d (filledIn m (16384 / d) fun p =>
        H.g (purpose "crs") ([ascii title] ++ Option.toList seed ++ [le 2 k, le 2 k', le 2 (p % 4)])) 0 :=
      congrArg (elem d · 0) (filled_mod m _ fun g => H.g (purpose "crs") ([ascii title] ++ Option.toList seed ++ [le 2 k, le 2 k', le 2 g])).symm
    simp only [strOf, e, Fin.val_ofNat, Elt.title, Elt.seed, Elt.nums, titles, Matrix.cons_val, implies_true, true_and]
    intro j p hp g c
    simp only [hp, Nat.add_sub_cancel]
end Refine.MoulinBlock.Apart
