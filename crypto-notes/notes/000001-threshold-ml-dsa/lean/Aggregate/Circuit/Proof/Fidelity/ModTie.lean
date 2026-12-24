import Aggregate.Circuit.Proof.Fidelity.ModPinsNumbers
import Aggregate.Circuit.Proof.Fidelity.Stack
open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Inner Aggregate.Iop.Mod.Systems

open Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Placement Aggregate.Iop.Fields
open Aggregate.Iop.Fidelity.Stack (Want wants listOk codeOk unusedOk keyOf rows_are key_sum ent_turn code_eq key_stmt emb_valQ)

namespace Aggregate.Iop.Mod.Fidelity.End

theorem lays_nodup : (Tie.lays.map Prod.fst).Nodup := by decide

theorem lays_eq (gm : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (st : List K) :
    Tie.lays = Systems.systems.map fun c => (c.pin.byte, layOf (c.pin.sys gm Ms st)) :=
  numbers.2.2.1 gm Ms st

theorem tie_sound {byte : ℕ} {bytes : List UInt8} {P : Tie.Cert} {s : Sh Q}
    (h : Tie.tie byte bytes P s = true) :
    ∃ L, Tie.read bytes = some L ∧ (∃ c ∈ Systems.systems, c.pin.byte = byte) ∧
      ∀ c ∈ Systems.systems, c.pin.byte = byte → ∀ gm st,
        Placed (c.pin.sys gm (mats L) st) (recorded (s.map emb)) (placement P s) ∧
          Within (s.map emb) (recorded (s.map emb)) := by
  unfold Tie.tie at h
  split at h
  · rename_i ly L hl hr
    have mem : (byte, ly) ∈ Tie.lays := by
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 hl
      rw [e]; simp
    refine ⟨L, hr, ?_, fun c hc hb gm st => ?_⟩
    · rw [lays_eq 0 (mats L) []] at mem
      obtain ⟨c, hc, e⟩ := List.mem_map.1 mem
      exact ⟨c, hc, congrArg Prod.fst e⟩
    · have mem' : (byte, layOf (c.pin.sys gm (mats L) st)) ∈ Tie.lays := by
        rw [lays_eq gm (mats L) st]; exact List.mem_map.2 ⟨c, hc, by rw [hb]⟩
      have e : ly = layOf (c.pin.sys gm (mats L) st) :=
        congrArg Prod.snd (List.inj_on_of_nodup_map lays_nodup mem mem' rfl)
      have := check_sound Q valQ emb (c.pin.sys gm (mats L) st) L P s emb_add emb_mul
        (fun _ => emb_of4 _ _ _ _) rfl rfl (e ▸ h)
      exact ⟨this.1, this.2.1⟩
  · cases h

theorem sizes : ∀ c ∈ pinnedClasses, let T := c.2
    T.lmc + 5 ≤ 18 ∧ 6 ≤ T.lc ∧ T.lc ≤ 15 ∧ (T.lm = 9 ∨ T.lm = 10) ∧
    3 ≤ Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8) ∧ T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8) ≤ 19 ∧
    3 + T.le + 2 + 1 ≤ max 19 (c.1.n + 9) := by
  intro c hc
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem stack_sound {c : Pins × Tables.Tabs} (hc : c ∈ pinnedClasses) {byte : ℕ}
    {bytes : List UInt8} (h : stackTest (wants c.2) c.1.n byte bytes = true) :
    ∃ L x, Tie.read bytes = some L ∧ All.circuitOf byte = some x ∧ x.c.n = c.1.n ∧
      (∃ r ∈ Systems.systems, r.pin.byte = byte) ∧ ∀ r ∈ Systems.systems, r.pin.byte = byte →
        x.S.mu = r.pin.MU ∧ x.S.m = r.pin.M ∧
        (∀ (Z : Inner.Statement) bm s, Z.M = c.2.rm β bm s →
          Top.Stacked Z r.pin.MU r.pin.M x.cz (keyOf L)) ∧
        MessageClaim.KeyOk r.pin.MU c.1.n r.pin.ly.mu r.pin.ly.sl r.pin.ly.cut (keyOf L) ∧
        ∀ gm st (P : ℕ → E4),
          (r.pin.sys gm (mats L) st).tab P = ClaimFold.entrySum r.pin.MU r.pin.M (keyOf L) fun i => P i := by
  unfold stackTest at h
  split at h
  swap
  · cases h
  rename_i ly x L el ex er
  simp only [listOk, unusedOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, hmu⟩, hm⟩, ⟨⟨⟨hst, hcz⟩, h18⟩, codes⟩, ⟨k1, k2⟩, k3⟩ := h
  have mem : (byte, ly) ∈ Tie.lays := by
    obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 el
    simp [e]
  have hl := lays_eq 0 (mats L) []
  refine ⟨L, x, er, ex, hn, ?_, fun r hr hb => ?_⟩
  · rw [hl] at mem
    obtain ⟨r, hr, e⟩ := List.mem_map.1 mem
    exact ⟨r, hr, (Prod.mk.inj e).1⟩
  have m2 : (byte, layOf (r.pin.sys 0 (mats L) [])) ∈ Tie.lays := by
    rw [hl]; exact List.mem_map.2 ⟨r, hr, by rw [hb]⟩
  obtain rfl : ly = layOf (r.pin.sys 0 (mats L) []) :=
    (Prod.mk.inj (List.inj_on_of_nodup_map lays_nodup mem m2 rfl)).2
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes c hc
  have cz : x.cz = max 19 (c.1.n + 9) := by rw [All.Circuit.cz, hn]
  have ins : ∀ a ∈ keyOf L, a.ty < 16 ∧ a.sel < 4 ∧ a.x < 2 ^ r.pin.M ∧ a.y < 2 ^ r.pin.MU ∧
      ∃ e ∈ L.entries valQ a.ty, e.col = a.y := fun a ha => by
    obtain ⟨ty, ht, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, _, a, b, c, m1, m2⟩ := inside bytes L ty er e he
    rw [hst] at m1 m2
    refine ⟨List.mem_range.1 ht, a, b.trans_le (Nat.pow_le_pow_right two_pos m1),
      c.trans_le (Nat.pow_le_pow_right two_pos m2), ?_⟩
    rw [entries_map emb emb_mul valQ emb_valQ] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨e', he', rfl⟩
  refine ⟨hmu, hm, fun Z bm s hZ => ⟨?_, fun a ha => ?_, fun ty hty sel hs x' _ y _ => ?_⟩,
    ⟨k1, k2, fun a ha => ⟨(ins a ha).1, fun e => ?_⟩⟩, fun gm st P => key_stmt bytes L _ P er rfl hst
      ((by decide : ∀ q ∈ Mod.Fidelity.Tie.lays, q.2.lty = 4) _ m2)⟩
  · have d : Z.data.rb 1 = c.2.lmc + 5 ∧ Z.data.cb 1 = c.2.lc ∧ Z.data.rb 2 = c.2.lc + 4 ∧
        Z.data.rb 3 = c.2.lc + 4 ∧ Z.data.cb 2 = Z.M.lv1 ∧ Z.data.cb 3 = 3 + c.2.le + 2 + 1 ∧
        Z.M.lm = c.2.lm ∧ Z.M.lv1 = c.2.lm + Nat.clog 2 (2 ^ (c.2.lr - c.2.lm + 1) + 8) := by
      simp only [Statement.data, Matrix.cons_val, hZ]
      exact ⟨rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
    have e4 : Z.data.cb 4 = 9 ∧ Z.data.rb 4 = 11 := ⟨rfl, rfl⟩
    refine ⟨by omega, hcz, h18, by omega, by omega, by omega, by omega, fun k hk => ?_⟩
    obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals constructor <;> omega
  · exact ⟨(ins a ha).1, (ins a ha).2.1, (ins a ha).2.2.1, (ins a ha).2.2.2.1⟩
  · obtain ⟨t1, t2⟩ := mem_Icc.1 hty
    rw [key_sum L (by omega)]
    exact code_eq er hZ s1 s3 s4 t1 t2
      (codes ty (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hs _ _
  · obtain ⟨e', he', q⟩ := (ins a ha).2.2.2.2
    rw [e] at he'
    exact q ▸ k3 e' he'

end Aggregate.Iop.Mod.Fidelity.End
