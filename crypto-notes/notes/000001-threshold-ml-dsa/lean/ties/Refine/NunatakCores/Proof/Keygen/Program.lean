import Refine.NunatakCores.Proof.Keygen.Facts
import Refine.NunatakCores.Proof.Keygen.Whole
import Refine.NunatakCores.Proof.Keys.Base
import Refine.SeedEngine.Proof.Program
import Refine.NunatakCores.Statement.Keygen
/-! # The code builds the program of a key generation -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family Program Parties)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Build hiding slotOf

section
open seed_engine.program
structure Laws : Prop where
  new : ∀ t p, Valid t → Program.new t p = ok (Build.new t p)
  turn : ∀ {c s}, May c (.turnTo s) → Program.turn_to c s = ok (turnTo s c)
  source : ∀ {c f r n}, May c (.source f r n) → Program.source c f r n = ok (source f r n c)
  given : ∀ {c r n a k}, May c (.given r n a k) → Program.given c r n a k = ok (given r n a k c)
  keep : ∀ {c f U a}, May c (.keep f U a) → Program.keep c f U a = ok (keep f U a c)
  «open» : ∀ {c f U a}, May c (.open f U a) → Program.open c f U a = ok (Build.open f U a c)
  finish : ∀ {c n}, Built c n → Program.finish c = ok ((Build.finish c).elim (.Err .Order) .Ok)
theorem laws (W : Words64) : Laws := by
  have h := calls_holds W
  exact ⟨h.1, fun {c _} => (h.2 c).1 _, fun {c _ _ _} => (h.2 c).2.2.1 _ _ _, fun {c _ _ _ _} => (h.2 c).2.2.2.2.1 _ _ _ _,
    fun {c _ _ _} => (h.2 c).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _, fun {c _ _ _} => (h.2 c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _,
    fun b => (closes_holds W _ _ b).1⟩

variable {p : Profile} {t : Terms} {c : Program} {k : ℕ}
theorem unc {α β γ : Type} (f : α → β → γ) (x : α × β) : Std.uncurry f x = f x.1 x.2 := rfl
theorem zero32 : (0#u32 : U32) = set 0 := set_eq rfl
theorem zeroW : (0#usize : Usize) = word 0 := word_eq rfl
theorem product_eq (a b : Wire) : Form.product a b none = ok (product a b) := by
  obtain ⟨f, e, h1, h2, h3⟩ := spec_imp_exists (Batch.Proof.product_spec a b none)
  rw [e]; congr 1
  cases f; simp only at h1 h2 h3; subst h2 h3
  rw [product, vec_eq h1]
theorem linear_eq (a : Wire) : Form.impl.linear a = ok (linear a) := by
  obtain ⟨f, e, h1, h2, h3⟩ := spec_imp_exists (Batch.Proof.linear_spec a)
  rw [e]; congr 1
  cases f; simp only at h1 h2 h3; subst h2 h3
  rw [linear, vec_eq h1]

variable [X : nunatak_cores.Ext] (laws : Laws) (h : Row p) (hs : Serves t p)
include laws h hs
theorem parts_loop (g : St p t c k) (hk : k + 40 < 2 ^ 15) (w : alloc.vec.Vec Usize)
    (hw : nats w.val = (List.range (p.slots.val + 1)).map (words p)) (v : Usize) (hv : v.val < p.n.val) (b : Usize) (hb : b = p.slots) :
    keygen.program_loop0_loop0 ⟨0#usize, b⟩ w c v (alloc.vec.Vec.new Wire) ⦃ c' l =>
      c' = ((List.range p.slots.val).mapM (part p v.val) c).2 ∧ l.val = ((List.range p.slots.val).mapM (part p v.val) c).1 ⦄ := by
  subst hb
  have f := h.f_le; have sl := h.slots_le
  have wl : w.val.length = p.slots.val + 1 := by simpa using congrArg List.length hw
  have wi (i : ℕ) (hi : i < w.val.length) : w.val[i].val = words p i := by
    have := congrArg (·[i]?) hw
    simpa [nats, List.getElem?_eq_getElem hi, List.getElem?_range (wl ▸ hi)] using this
  unfold keygen.program_loop0_loop0
  refine index_loop _ (fun j (x : Program × alloc.vec.Vec Wire) => x.1 = ((List.range j).mapM (part p v.val) c).2 ∧
    x.2.val = ((List.range j).mapM (part p v.val) c).1) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, l⟩ hi e ⟨rfl, I⟩
    obtain ⟨g1, -, l1, -⟩ := parts_to h hs g hk hv i.val hi.le
    obtain ⟨m1, m2, -⟩ := part_step h hs g1 (by omega) hv hi
    rw [word_of_val] at m1 m2
    simp only [keygen.program_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, laws.turn m1]
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = words p (i.val + 1) := by rw [ha, wi, hj]
    have eb : b.val = words p i.val := by rw [hb, wi]
    have := words_mono p (Nat.le_succ i.val)
    step as ⟨d, hd⟩
    obtain rfl : d = word (words p (i.val + 1) - words p i.val) := word_eq (by omega)
    rw [word_of_val] at m2
    rw [zero32, laws.source m2, bind_tc_ok, unc]
    dsimp only at I
    step as ⟨l', hl⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, mapM_snoc, part_run, word_of_val, word_of_val, hl, I]
    exact ⟨rfl, rfl⟩
  · rintro it it' ⟨x, l⟩ e I
    simp only [keygen.program_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, I⟩
theorem tags_loop (g : St p t c k) (hk : k ≤ 100) (w : alloc.vec.Vec Usize)
    (hw : nats w.val = (List.range (p.slots.val + 1)).map (words p)) (n b : Usize) (hn : n = p.n) (hb : b = p.slots)
    (l : alloc.vec.Vec (Wire × alloc.vec.Vec Wire)) (hl : l.val = []) :
    keygen.program_loop0 ⟨0#usize, n⟩ b w c l ⦃ c' l => c' = ((List.range p.n.val).mapM (tag p) c).2 ∧
      (l.val.map fun x => (x.1, x.2.val)) = ((List.range p.n.val).mapM (tag p) c).1 ⦄ := by
  subst hn
  have f := h.f_le; have sl := h.slots_le; have n := h.n_le
  unfold keygen.program_loop0
  refine index_loop _ (fun j (x : Program × alloc.vec.Vec (Wire × alloc.vec.Vec Wire)) => x.1 = ((List.range j).mapM (tag p) c).2 ∧
    (x.2.val.map fun x => (x.1, x.2.val)) = ((List.range j).mapM (tag p) c).1) _ _ _ _ (by simp) ⟨rfl, by rw [hl]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, l⟩ hi e ⟨rfl, I⟩
    obtain ⟨g1, -, l1, -⟩ := tags_to h hs g hk i.val hi.le
    have : i.val * (1 + 2 * p.slots.val) ≤ 31 * 19 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨m1, g2, -⟩ := tag_step h hs g1 (by omega) hi
    rw [word_of_val] at m1 g2
    simp only [keygen.program_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [zero32, show key.SLOTS = word 256 from word_eq Keys.slots_val, laws.source m1, bind_tc_ok, unc]
    refine spec_bind (parts_loop laws h hs g2 (by omega) w hw i hi b hb) ?_
    rintro ⟨c', parts⟩ ⟨rfl, e2⟩
    have ll : l.val.length = i.val := by dsimp only at I; rw [← l1, ← I, List.length_map]
    step as ⟨l', hl⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only at I e2
    rw [List.range_succ, mapM_snoc, tag_run, word_of_val, hl, List.map_append, I, List.map_singleton, e2]
    exact ⟨rfl, rfl⟩
  · rintro it it' ⟨x, l⟩ e I
    simp only [keygen.program_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, I⟩
theorem sigmas_loop (g : St p t c k) (hk : k ≤ 1000) (tags : alloc.vec.Vec (Wire × alloc.vec.Vec Wire)) (T : List (Wire × List Wire))
    (e : (tags.val.map fun x => (x.1, x.2.val)) = T) (hT : T.length = p.n.val) {scaled : Wire} (hy : Is c scaled .F 256 2 0 0)
    (hx : ∀ x ∈ T, ∃ u, Is c x.1 .F 256 0 u 0) (n : Usize) (hn : n = p.n) (l : alloc.vec.Vec Wire) (hl : l.val = []) :
    keygen.program_loop1 ⟨0#usize, n⟩ (all p) c tags l scaled ⦃ c' l =>
      c' = (T.mapM (sigma p scaled) c).2 ∧ l.val = (T.mapM (sigma p scaled) c).1 ⦄ := by
  subst hn
  have n := h.n_le
  have tl : tags.val.length = p.n.val := by rw [← hT, ← e, List.length_map]
  unfold keygen.program_loop1
  refine index_loop _ (fun j (x : Program × alloc.vec.Vec Wire) => x.1 = ((T.take j).mapM (sigma p scaled) c).2 ∧
    x.2.val = ((T.take j).mapM (sigma p scaled) c).1) _ _ _ _ (by simp) ⟨rfl, hl⟩ ?_ ?_
  · rintro i it it' ⟨x, l⟩ hi e' ⟨rfl, I⟩
    have tk : (T.take i.val).length = i.val := by rw [List.length_take]; omega
    obtain ⟨g1, e1, -, l1, -⟩ := sigmas_to h hs g hy (T.take i.val) (by omega) fun x hm => hx x (List.mem_of_mem_take hm)
    obtain ⟨u, hu⟩ := hx T[i.val] (List.getElem_mem _)
    obtain ⟨m, -⟩ := sigma_step h hs g1 (by omega) (hu.mono e1) (hy.mono e1)
    simp only [keygen.program_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, b, ha⟩
    obtain rfl : a = (T[i.val]).1 := by subst e; rw [List.getElem_map, ← ha]
    simp only [product_eq, bind_tc_ok, unc, zeroW, laws.keep m]
    dsimp only at I
    step as ⟨l', hl⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, mapM_snoc, hl, I]
    exact ⟨rfl, rfl⟩
  · rintro it it' ⟨x, l⟩ e' I
    simp only [keygen.program_loop1.body, e', bind_tc_ok, spec_ok]
    rw [List.take_of_length_le hT.le] at I
    exact ⟨_, rfl, I⟩
omit laws h hs in
theorem program_spec (W : Words64) (p : Profile) (t : Terms) : keygen.program p t ⦃ r => match r with
    | .Ok a => Planned p t a.1 a.2
    | .Err e => e = .Order ∧ ¬ (Row p ∧ Serves t p) ⦄ := by
  have laws := laws W
  unfold keygen.program
  step with validRow_spec W as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun x => ‹¬ _› (hb.2 x.1)⟩
  have h := hb.1 ‹_›
  step as ⟨b1, hb1⟩
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun x => ‹¬ _› (hb1.2 x.2)⟩
  have hs := hb1.1 ‹_›
  have w := whole h hs
  have n := h.n_le; have f := h.f_le
  obtain ⟨e1, e2, e3⟩ := id hs
  have en : t.n.val = p.n.val := by rw [e1]
  have ef : t.f.val = p.f.val := by rw [e2]
  have p1 : 2 ^ p.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) n.2
  have p2 : 2 ^ (p.f.val + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 0 < 2 ^ p.n.val := by positivity
  have p4 : 0 < 2 ^ (p.f.val + 1) := by positivity
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ p.n.val := by rw [hi, en, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  step as ⟨al, hal⟩
  obtain rfl : al = all p := set_eq (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2 : i2.val = 2 ^ (p.f.val + 1) := by
    rw [hi2, hi1, ef, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  step as ⟨na, hna⟩
  obtain rfl : na = first p := set_eq (by unfold T; omega)
  step with words_spec W h as ⟨ws, hws⟩
  have fo : decide (t.slots = 1#usize) = decide (p.slots.val = 1) := by
    rw [e3]; exact decide_eq_decide.2 ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  rw [show (if p.sealed then ok (true, all p) else ok (false, first p)) = ok (p.sealed, few p) by unfold few; cases p.sealed <;> rfl,
    bind_tc_ok, unc, zero32, fo, show (⟨all p, set 0, all p, few p, decide (p.slots.val = 1)⟩ : Parties) = parties p from rfl,
    laws.new _ _ (Row.valid h hs), bind_tc_ok, show ok (Build.new t (parties p)) = pure _ from rfl, begun_runs, bind_tc_ok]
  have pl : keygen.PLACES.val = 2816 := by unfold keygen.PLACES; rfl
  have big := @usize_big
  step as ⟨i3, hi3⟩
  have sp : nunatak_cores.seed_engine.roots.SPARES.val = 8 := by unfold nunatak_cores.seed_engine.roots.SPARES; rfl
  step as ⟨i5, hi5⟩
  obtain rfl : i5 = word 5640 := word_eq (by omega)
  have m1 := laws.source w.m1
  have m2 := laws.keep w.m2
  have m3 := laws.open w.m3
  rw [show begun p.sealed t (parties p) (all p) = r0 p t from rfl, m1]
  simp only [bind_tc_ok, unc, product_eq, linear_eq, zeroW]
  rw [show source .All .Residue (word 5640) (r0 p t) = r1 p t from rfl, m2]
  simp only [bind_tc_ok, unc]
  rw [show keep (product (r1 p t).1 (r1 p t).1) (all p) (word 0) (r1 p t).2 = r2 p t from rfl, m3]
  simp only [bind_tc_ok, unc]
  rw [show Build.open (product (r1 p t).1 (r2 p t).1) (all p) (word 0) (r2 p t).2 = r3 p t from rfl, ← zeroW]
  refine spec_bind (tags_loop laws h hs w.s3 (by norm_num) ws hws _ _ e1 e3 _ rfl) ?_
  rintro ⟨c4, tags⟩ ⟨rfl, et⟩
  simp only [unc] at et ⊢
  obtain ⟨k6, hk6, g6⟩ := w.s6
  rw [zeroW, show ((List.range p.n.val).mapM (tag p) (r3 p t).2).2 = (r4 p t).2 from rfl, laws.turn w.m5, bind_tc_ok,
    show key.SLOTS = word 256 from word_eq Keys.slots_val, show (2#usize : Usize) = word 2 from word_eq rfl,
    show turnTo (word 0) (r4 p t).2 = r5 p t from rfl, laws.given w.m6, bind_tc_ok,
    show given .F (word 256) (word 2) (set 0) (r5 p t) = r6 p t from rfl, ← zeroW]
  refine spec_bind (sigmas_loop laws h hs g6 hk6 tags (r4 p t).1 et w.w6.2.1 w.w6.1 w.w6.2.2 _ e1 _ rfl) ?_
  rintro ⟨c7, sigmas⟩ ⟨rfl, es⟩
  simp only [unc] at es ⊢
  obtain ⟨k, -, g⟩ := w.last
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (passes h hs)
  have hP' := hP
  rw [built_eq] at hP'
  rw [zeroW, show ((r4 p t).1.mapM (sigma p (r6 p t).1) (r6 p t).2).2 = (r7 p t).2 from rfl,
    show (256#usize : Usize) = word 256 from word_eq rfl, laws.source w.m8, bind_tc_ok, unc,
    show source .All .Bit (word 256) (r7 p t).2 = r8 p t from rfl, laws.open w.m9, bind_tc_ok, unc,
    show Build.open (linear (r8 p t).1) (few p) (word 2) (r8 p t).2 = r9 p t from rfl,
    show (1536#usize : Usize) = word 1536 from word_eq rfl, show (3#usize : Usize) = word 3 from word_eq rfl, laws.given w.m10, bind_tc_ok, unc,
    show given .Residue (word 1536) (word 3) (set 0) (r9 p t).2 = r10 p t from rfl, laws.open w.m11, bind_tc_ok, unc,
    show Build.open (linear (r10 p t).1) (first p) (word 0) (r10 p t).2 = r11 p t from rfl, laws.finish g.built, hP']
  simp only [Option.elim_some, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
  refine ⟨h, hs, hP, ?_⟩
  rw [built_eq, names, et, es]
  rfl
end

theorem programs_holds [nunatak_cores.Ext] : Programs := fun W p t => ⟨program_spec W p t, fun P _ ⟨h, hs, e, _⟩ => by
  obtain ⟨k, -, g⟩ := (whole h hs).last
  rw [built_eq] at e
  obtain ⟨a, f, -, k, -⟩ := (closes_holds W _ _ g.built).2 P e
  have : 2 ^ 1 ≤ 2 ^ p.n.val := Nat.pow_le_pow_right (by decide) (by have := h.n_le; omega)
  exact ⟨a, f, begun_fields W g.built e g.plain g.kind (by rw [all_val h]; omega), all_val h ▸ begun_kept g.kind k a.plain⟩⟩

end Refine.NunatakCores.Keygen
