import Sponge.LowPerm
import Sponge.LowGlobe
import Sponge.LangBig
/-! The code of the hash functions in the intermediate form, over the permutation. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open Sponge (sponge firstBlock keccakF)
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {π : Sponge.St → Sponge.St}
variable {c : Call} {s0 : State} {ins : List Bytes}
/-- As sponge_ir. -/
theorem sponge_ir_on (hS : S.Ok) (h : D.Ok vec S) (hK : S.H.lookup kf = some Kp.keccak_f) (hT : ∃ i, D.tbl kf = some i)
    (hR : c.Ready s0 ins) (hI : c.I = D.image) (O : Oracle) {f k : Nat} {d : Dom}
    (hπ : d = .cshake → π firstBlock = keccakF firstBlock) {q : Fn} {i : Info}
    (hp : S.H.lookup f = some (hasher d k)) (hq : fnOf (D.cfg fun _ => none) (hasher d k) = some q) (rk : ranked D.tbl i q = true)
    {vs : List Nat} {fp sp ra : Nat} {s : Ir.St} {m : State} (en : Enters c s0.mem i fp sp ra vs s m) {P r}
    (e : hook (c.env (sponge π) P) d k vs s = some r) :
    q.ps.length = vs.length ∧ vs.length = 2 * k + 3 ∧ r.2.1 = false ∧ (∃ p o, r.1 = [.leak vs, .hash d p o]) ∧ ∃ u s',
      run (c.env O (D.hcalleeOn S π)) (i.deep + 1) q fp { s with var := Ir.bind q.ps vs } = some (u, false, s') ∧ noLeak u = [] ∧
      Turns (fnFlow D.cfgFlat ((hasher d k).with flat) ⟨c.P.code, vs.getD 0 0, fp, (List.range (k + 1)).map fun j => vs.getD (2 * j + 1) 0, [],
        fun _ => true⟩ 0 fun _ => .done)
        (hashLeaksOn d ((List.range k).map fun j => vs.getD (2 * j + 1 + 1) 0) (vs.getD (2 * k + 1 + 1) 0)) u .done ∧
      r.2.2.mem.size = s.mem.size ∧ r.2.2.done = s'.done ∧
      ∀ a, inside (s.read ++ s.write) a 1 = true → rd r.2.2.mem a % 256 = rd s'.mem a % 256 := by
  have pr := proper_of hS hK (lookup_mem hp)
  have nm := hasher_name d k
  simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, g, parts, e1, e2⟩ := e
  obtain ⟨g1, g2, g3, g4⟩ := guard_gives g
  cases e2
  obtain ⟨rfl, hin⟩ := mapM_bytes e1
  clear g e1
  obtain ⟨x, hx⟩ : ∃ x, (fun j => vs.getD (j + 1) 0) = x := ⟨_, rfl⟩
  have xe : ∀ j, vs.getD (j + 1) 0 = x j := fun j => congrFun hx j
  simp only [xe] at g3 g4 hin ⊢
  have lt : ∀ j, vs.getD j 0 < 2 ^ 64 := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases e : vs[j]? with
    | none => decide
    | some v => simpa using List.all_eq_true.1 g2 v (List.mem_of_getElem? e)
  have lay := hR.lay
  let B : Nat → Bytes := fun j => bytes s.mem (x (2 * j)) (x (2 * j + 1))
  have len : ∀ j, (B j).length = x (2 * j + 1) := fun _ => length_bytes'
  have all : (List.range k).map B ++ [B k] = (List.range (k + 1)).map B := by rw [List.range_succ, List.map_append]; rfl
  have at_ : ∀ j < k + 1, ((List.range (k + 1)).map B).getD j [] = B j := fun j hj => by simp [List.getD_eq_getElem?_getD, hj]
  obtain ⟨sc, hw⟩ := hasher_wf hS hp
  have big := hasherOn_big O d hπ ((List.range k).map B) (B k) (by rw [len, ← xe]; exact lt _) (sc := sc) (by simpa using hw)
  rw [all, List.length_map, List.length_range] at big
  obtain ⟨t, m', b1, b2, b3, b4⟩ := big
  let bl : List Blk := (List.range (k + 1)).map fun j => ⟨x (2 * j), .u8, x (2 * j + 1), j == k⟩
  have bl_at : ∀ {j b}, bl[j]? = some b → j < k + 1 ∧ b = ⟨x (2 * j), .u8, x (2 * j + 1), j == k⟩ := fun {j b} e => by
    have hj : j < k + 1 := by simpa [bl] using (List.getElem?_eq_some_iff.1 e).1
    simp [bl, hj] at e
    exact ⟨hj, e.symm⟩
  have bl_get : ∀ j < k + 1, bl[j]? = some ⟨x (2 * j), .u8, x (2 * j + 1), j == k⟩ := fun j hj => by simp [bl, hj]
  have room := en.room
  have safe : ∀ r ∈ s.write, (∀ q ∈ c.rights.read, apart r q) ∧ apart r (fp, c.P.work + c.work - fp) ∧ r.1 + r.2 ≤ s0.mem.size := fun r hr => by
    have wk := lay.write (inside_work (c := c) (Nat.le_refl _) (Nat.le_refl _))
    rcases en.write r hr with w | w
    · refine ⟨hR.ranges.2.1 r (List.mem_cons_of_mem _ (mem_drop_write w)), ?_, lay.write (inside_self (mem_drop_write w))⟩
      have := (List.pairwise_cons.1 (List.pairwise_cons.1 hR.ranges.1).2).1 r w
      unfold apart at this ⊢
      simp only at this ⊢
      omega
    · refine ⟨fun q hq => ?_, by unfold apart; simp only; omega, by omega⟩
      have := hR.ranges.2.1 (c.P.work, c.work) (List.mem_cons_of_mem _ List.mem_cons_self) q hq
      unfold apart at this ⊢
      simp only at this ⊢
      omega
  let s1 : Ir.St := St.at { s with var := Ir.bind q.ps vs } 0
  have mem : Mem (hglobeOn D S π c O (vs.getD 0 0) s0.mem) bl (heapOf ((List.range (k + 1)).map B)) s1 fp := by
    refine ⟨en.agree.1.trans en.size, en.read, ⟨room.1, by show fp ≤ c.P.work + c.work; omega⟩, safe,
      fun a ha => (en.agree.2.2 a (inside_left (en.read ▸ ha))).trans (en.fixed a ha), by simp [bl, heapOf], fun j b e => ?_,
      fun i j b b' e e' n w => ?_⟩
    · obtain ⟨hj, rfl⟩ := bl_at e
      rw [heap_arr, at_ j hj]
      have i1 : inside (s.read ++ s.write) (x (2 * j)) (x (2 * j + 1)) = true := by
        by_cases e : j = k
        · subst e; exact inside_right g3
        · exact hin j (List.mem_range.2 (by omega))
      refine ⟨by simp [len], holds_bytes (s := s1) (by rw [len]; exact i1) (by rw [len]; rfl), fun w => ?_⟩
      obtain rfl : j = k := by simpa using w
      show inside s.write (x (2 * j)) (x (2 * j + 1) * 1) = true
      rwa [Nat.mul_one]
    · obtain ⟨hi, rfl⟩ := bl_at e
      obtain ⟨hj, rfl⟩ := bl_at e'
      obtain rfl : i = k := by simpa using w
      have := g4 j (by omega)
      simp only [apart, Blk.range, nb, sh, Nat.pow_zero, Nat.mul_one]
      omega
  have lens : (wholes ((List.range (k + 1)).map B)).map (·.len) = (List.range (k + 1)).map fun j => x (2 * j + 1) := by
    refine List.ext_getElem (by simp [wholes]) fun j h1 h2 => ?_
    simp [wholes, len]
  have args : Args (hasher d k).head bl [] (wholes ((List.range (k + 1)).map B)) ((List.range (k + 1)).map fun j => x (2 * j))
      (heapOf ((List.range (k + 1)).map B)) := by
    refine ⟨⟨rfl, Nat.zero_le _, by simp [wholes, hasher], by simp [wholes]⟩, nofun, fun j r e => ?_,
      hasher_fits d k _ (by simp [wholes]), entry_apart _ _⟩
    obtain ⟨hj, rfl⟩ := wholes_at e
    have hj : j < k + 1 := by simpa using hj
    obtain ⟨w1, w2⟩ := hasher_arr' d k j hj
    rw [at_ j hj, w1, w2, len]
    exact ⟨_, bl_get j hj, rfl, by simp [List.getD_eq_getElem?_getD, hj], by simp, id⟩
  have vse : vs.getD 0 0 :: [] ++ passed (((List.range (k + 1)).map fun j => x (2 * j)).zip ((wholes ((List.range (k + 1)).map B)).map (·.len)))
      (hasher d k).head.params = vs := by
    rw [lens, passed_open _ _ (by simp [hasher]; rintro _ (⟨_, _, rfl⟩ | rfl) <;> rfl) (by simp [hasher]), List.zip_map', List.flatMap_map, pairs x,
      ← hx]
    exact args_eq (by omega)
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at rk
  obtain ⟨l0, m2, k2, r2, k3⟩ := fnOk (hglobeOn_ok hS h hK hT hR hI O (lt 0)) (List.mem_map.2 ⟨_, lookup_mem hp, rfl⟩) ((fnOf_on pr nm).trans hq) i.deep
    ⟨c.P.code, vs.getD 0 0, fp, (List.range (k + 1)).map fun j => x (2 * j), [], fun _ => true⟩ bl [] _ _ s1 t _
    (fun g hg => have ⟨i', a, b⟩ := rk.2 g hg; ⟨i', a, by show fp + q.frame + i'.room ≤ c.P.work + c.work; omega, b.2⟩)
    (by show fp + q.frame ≤ c.P.work + c.work; omega) ⟨rfl, rfl, rfl⟩ mem args (congrArg (Ir.bind q.ps) vse.symm) b1
  cases r2
  obtain ⟨-, u, s', c1, -, -, c4, c5, c6, c7⟩ := k3 0 rfl
  have shf := run_shift (E := (hglobeOn D S π c O (vs.getD 0 0) s0.mem).E) (io := c.P.io) (dur := c.durable) (n := s.done)
    (fun f k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e) (i.deep + 1) q fp s1
  rw [c1] at shf
  refine ⟨l0.trans (congrArg List.length vse), g1, trivial, ⟨_, _, rfl⟩, u, s'.at s.done, shf, c6.trans b2, ?_, size_splice, rfl, fun a ha => ?_⟩
  · rw [← fnFlow_on (π := π) pr nm]
    refine (c7 fun _ => .done).cast (b3.trans ?_) rfl
    simp [len, Function.comp_def]
  · have out := (c4.blk k _ (bl_get k (by omega))).2.1
    rw [b4] at out
    show rd (splice s.mem _ _) a % 256 = rd s'.mem a % 256
    rw [len] at out
    by_cases w : x (2 * k) ≤ a ∧ a < x (2 * k) + x (2 * k + 1)
    · have sz : x (2 * k) + x (2 * k + 1) ≤ s.mem.size := by
        rw [en.agree.1, en.size]; exact inside_le g3 fun r hr => (safe r hr).2.2
      have := out.2 (a - x (2 * k)) (by simp [length_stream]; omega)
      rw [show x (2 * k) + (a - x (2 * k)) <<< sh .u8 = a by simp [sh]; omega] at this
      rw [rd_splice_in w.1 (by simp [length_stream]; omega) (by omega)]
      show rd (stream (sponge π) d _ _).toArray _ % 256 = _
      rw [← this]
      show load s'.mem a 1 % 256 = _
      rw [load_one, Nat.mod_mod]
    · rw [rd_splice_out (by simp [length_stream]; omega), c5 a (fun b hb wr => ?_) fun w' => ?_]
      · rfl
      · obtain ⟨j, e⟩ := List.getElem?_of_mem hb
        obtain ⟨-, rfl⟩ := bl_at e
        obtain rfl : j = k := by simpa using wr
        simpa [nb, sh] using w
      · have w' : fp ≤ a ∧ a < c.P.work + c.work := w'
        rw [inside_append, Bool.or_eq_true, en.read] at ha
        rcases ha with ha | ha
        · exact lay.rw ha (inside_work (by omega) (by omega))
        · obtain ⟨r, hr, x1, x2⟩ := inside_iff.1 ha
          have := (safe r hr).2.1
          unfold apart at this
          simp only at this
          omega
end Small
