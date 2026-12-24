import Refine.MoulinUnaided.Apart.Statement
import Refine.MoulinUnaided.Proof.Engine.Model
import Refine.MoulinUnaided.Guards.StreamsProof
/-! # The places of a party's own draws -/
noncomputable section
namespace Refine.MoulinUnaided.Apart
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)

theorem le_same {m n : ℕ} (hm : m < 2 ^ 16) (hn : n < 2 ^ 16) (h : le 2 m = le 2 n) : m = n := Wire.Streams.names.2.2.2.1 m hm n hn h
def names : Fin 21 → String :=
  !["sk", "uk", "ck", "rk", "cn", "e2", "e3", "e4", "e5", "e0", "e1", "lk", "fk", "nz", "ym", "gm", "lane", "lane-interval", "hm", "pm", "wide"]
theorem names_differ : ∀ a b, ascii (names a) = ascii (names b) → a = b := by decide +kernel
theorem names_short : ∀ a, (ascii (names a)).length ≤ 64 := by decide +kernel
/-- The name, the number and the step of a vector. -/
def Vec.code : Vec → Fin 21
  | .small v => v.castLE (by omega) | .mask v => v.castLE (by omega) | .key v | .keyEven v | .keyMask v => ⟨11 + v, by omega⟩
  | .nz _ => 13 | .ym _ => 14 | .gm => 15 | .lane => 16 | .laneEven => 17 | .hm _ => 18 | .pm _ => 19 | .wide => 20
def Vec.num : Vec → ℕ | .nz k => k | .ym i => i | .hm p | .pm p => p | .mask _ | .keyEven _ => 1 | .keyMask _ => 2 | _ => 0
def Vec.step : Vec → ℕ | .key _ => 2 | .hm _ | .pm _ => 3 | .mask _ | .keyEven _ | .keyMask _ => 6 | .wide => 0 | _ => 1
theorem num_lt (v : Vec) : v.num < 192 := by cases v <;> simp only [Vec.num] <;> omega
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
theorem gauss_at (s K g t) : Engine.gauss s K (fun n => g (16 * t + n)) 0 = Engine.gauss s K g t := by simp [Engine.gauss]
theorem bytes_table {v : Vec} {l} (h : v.law = some l) (i t) : bytes H (site f) v i t =
    fun n => stream H ((f v.step).first 64) (names v.code) (4 * v.num + i % 4) (16 * (l.2.2.length * (i / 4) + t) + n) := by
  funext n; simp only [bytes, site, h]; rfl
theorem value_chain {v : Vec} {n last} (h : v.law = some (13.2, 155, Moulin.Sampler.weights n last)) :
    value H (site f) v = chain H ((f v.step).first 64) n last (names v.code) v.num := by
  funext i
  simp only [value, chain, h, bytes_table H f h, gauss_at]
theorem one_term (g : ℕ → ℤ) (k : ℕ) : ∑ t : Fin [1].length, (([1] : List ℕ)[t] : ℤ) * g ([1].length * k + t) = g k := by simp
theorem value_small (v) : value H (site f) (.small v) = small H ((f 1).first 64) (names (v.castLE (by omega))) 0 := by
  funext i
  have h : (Vec.small v).law = some (4.2, 48, [1]) := rfl
  simp only [value, Engine.small, h, bytes_table H f h, gauss_at]
  exact one_term (Engine.gauss 4.2 48 _) _
theorem bytes_stream {v : Vec} (h : v.law = none) : bytes H (site f) v 0 0 = stream H ((f v.step).first 64) (names v.code) (4 * v.num) := by
  funext n; simp only [bytes, site, h]; rfl
theorem spread_names {G : Setup} (j : Party G) (v : String → ℕ → ℤ) : spread j (fun i => v (names (i.castLE (by omega)))) = secretsOf j v :=
  Prod.ext (funext fun x => by cases x <;> rfl) (funext fun x => by cases x <;> rfl)
theorem v_nz (k) : value H (site f) (.nz k) = chain H ((f 1).first 64) 16 9062201101803 "nz" k := value_chain H f rfl
theorem v_lane : value H (site f) .lane = chain H ((f 1).first 64) 51 0 "lane" 0 := value_chain H f rfl
theorem v_lk : value H (site f) (.key 0) = chain H ((f 2).first 64) 13 28143753123 "lk" 0 := value_chain H f rfl
theorem v_fk : value H (site f) (.key 1) = chain H ((f 2).first 64) 13 28143753123 "fk" 0 := value_chain H f rfl
theorem v_ym (i : Fin 3) (r : Fin 256) : value H (site f) (.ym i) r =
    ![chain H ((f 1).first 64) 21 182778553957199204, chain H ((f 1).first 64) 5 5778, chain H ((f 1).first 64) 6 0] i "ym" i r := by
  have e (c : ℕ → ℕ → String → ℕ → ℕ → ℤ) : c (![21, 5, 6] i) (![182778553957199204, 5778, 0] i) "ym" i r =
      ![c 21 182778553957199204, c 5 5778, c 6 0] i "ym" i r := by fin_cases i <;> simp
  exact (congrFun (value_chain H f (v := .ym i) (n := ![21, 5, 6] i) (last := ![182778553957199204, 5778, 0] i) rfl) r).trans (e (chain H ((f 1).first 64)))
theorem v_pm (p) : value H (site f) (.pm p) = chain H ((f 3).first 64) 45 0 "pm" p := value_chain H f rfl
theorem v_mask (i) : value H (site f) (.mask i) = chain H ((f 6).first 64) 3 0 (names (i.castLE (by omega))) 1 := value_chain H f rfl
theorem v_km0 : value H (site f) (.keyMask 0) = chain H ((f 6).first 64) 15 881438214802 "lk" 2 := value_chain H f rfl
theorem v_km1 : value H (site f) (.keyMask 1) = chain H ((f 6).first 64) 15 881438214802 "fk" 2 := value_chain H f rfl
theorem v_wide : value H (site f) .wide = chain H ((f 0).first 64) 13 0 "wide" 0 := value_chain H f rfl
theorem v_e0 : value H (site f) (.small 9) = small H ((f 1).first 64) "e0" 0 := value_small H f 9
theorem v_e1 : value H (site f) (.small 10) = small H ((f 1).first 64) "e1" 0 := value_small H f 10
theorem b_gm : bytes H (site f) .gm 0 0 = stream H ((f 1).first 64) "gm" 0 := bytes_stream H f rfl
theorem b_hm (p) : bytes H (site f) (.hm p) 0 0 = stream H ((f 3).first 64) "hm" (4 * p) := bytes_stream H f rfl
theorem e_lane (h) : even H (site f) h .laneEven = Engine.interval H ((f 1).first 64) h "lane-interval" 0 :=
  funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem e_lk (h) : even H (site f) h (.keyEven 0) = Engine.interval H ((f 6).first 64) h "lk" 1 := funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem e_fk (h) : even H (site f) h (.keyEven 1) = Engine.interval H ((f 6).first 64) h "fk" 1 := funext fun _ => by rw [even, bytes_stream H f rfl]; rfl
theorem drawn_formed {G : Setup} (j : Party G) : drawnOf H ((f 1).first 64) j 0 =
    let v := value H (site f); let e (x : Vec) := elem 1 (v x) 0
    let y := spread j fun i => v (.small (i.castLE (by omega)))
    formed y.1 y.2 (fun k => e (.nz k)) (fun _ => e (.small 9)) (fun _ => e (.small 10)) (fun i r => v (.ym i) r)
      (fun l d => even H (site f) (9 * 2 ^ 152) .laneEven (8 * l + d)) (fun l d => v .lane (8 * l + d))
      (fun c => elem 128 (inTurn .Q1 4608 (bytes H (site f) .gm 0 0)) c) 0 := by
  have e : (spread j fun i => value H (site f) (.small (i.castLE (by omega)))) = secretsOf j fun t => small H ((f 1).first 64) t 0 :=
    (congrArg (spread j) (funext fun i => value_small H f _)).trans (spread_names j fun t => small H ((f 1).first 64) t 0)
  simp only [e, v_nz, v_e0, v_e1, v_ym, e_lane, v_lane, b_gm]
  simp only [drawnOf, formed]
theorem draws : Draws := fun f => ⟨site f, site_inj f, fun x p hp => by
    simp only [site, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [by simp [Wire.Stream.first], names_short _, by simp [le, Wire.pack]], fun G H j s l a t => by
  have o n := on_streams G H j s l a t (f n)
  refine ⟨fun D => ?_, fun z => ?_, ?_, fun weigh => ?_, fun i => ?_⟩
  · simp only [Held.upload, drawn_formed]
  · simp only [v_lk, v_fk]; exact (o 2).2.2.2.1 z
  · simp only [v_pm, b_hm]; exact (o 3).2.2.2.2.1
  · have e : (spread j fun i => value H (site f) (.mask i)) = secretsOf j fun t => chain H ((f 6).first 64) 3 0 t 1 :=
      (congrArg (spread j) (funext fun i => v_mask H f _)).trans (spread_names j fun t => chain H ((f 6).first 64) 3 0 t 1)
    simp only [e, v_km0, v_km1, e_lk, e_fk]
    exact ⟨_, _, fun v => elem 1 (Engine.interval H ((f 6).first 64) (3 * 2 ^ 47) v 1) 0, rfl, rfl, (o 6).2.2.2.2.2.1 weigh⟩
  · simp only [v_wide, Wire.wideMasks, Wire.wideDraw, chain, mul_zero, zero_add, stream]
    exact sum_congr rfl fun _ _ => congrArg _ (by simp only [Wire.tableDraw, Engine.gauss])⟩
end Refine.MoulinUnaided.Apart
