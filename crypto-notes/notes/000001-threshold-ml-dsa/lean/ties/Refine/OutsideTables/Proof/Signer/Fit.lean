import Refine.OutsideTables.Proof.Signer.Memory
/-! # Messages, requests and Take keep the shape of the memory -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
variable {p : Profile} {s : Lasting} {m : Memory}

theorem entries_cons (n : ℕ) (x : Pass) {b : Bytes} (h : b ≠ []) : entries s (n + 1) x b = (x.memory.entry s x.approval b).bind fun
    | (.error e, m) => some (some e, { x with memory := m })
    | (.ok y, m) => entries s n (x.after b y.2 m) (b.drop y.1) := by
  cases b with
  | nil => exact (h rfl).elim
  | cons => rfl
theorem after_memory (x : Pass) (b y m) : (x.after b y m).memory = m := by unfold Pass.after; split <;> rfl
theorem piece_length {b : Bytes} {i n : ℕ} (h : i + n ≤ b.length) : (piece b i n).length = n := by simp [piece]; omega
theorem order_fits {b o} (h : orderOf p b = .ok o) : Fits p o := by
  unfold orderOf at h
  split_ifs at h with _ c
  cases h; exact c.choose_spec.1
/-- The tests of a signer on a request. -/
def Joins (s : Lasting) (m : Memory) (salt : Bytes) (r : seed_engine.name.Request) (o : Order) : Prop := let p := s.record.profile
  r.kid = s.record.kid ∧ r.setup = s.record.group.setup ∧ r.preparers.val = setOf (everyone p) ∧ r.outsiders.val = 0 ∧ s.me.val ∈ numbers p o.signers.val ∧
    piece (bytes r.body.val) (16 + 64 * (numbers p o.signers.val).idxOf s.me.val) 64 = salt ∧ m.stock.length < 64
theorem joins_eq (b) : m.joins s b = m.salt.elim (.error .Order) fun salt =>
    if h : ∃ r, SeedEngine.Formed r ∧ requestBytes r = b then (orderOf s.record.profile (bytes h.choose.body.val)).bind fun o =>
      if Joins s m salt h.choose o then .ok (rid h.choose [], o) else .error .Order else .error .Malformed := by
  unfold Memory.joins
  cases m.salt with
  | none => rfl
  | some salt =>
    rw [Option.elim_some]
    split
    · rename_i h
      refine Eq.trans (b := (orderOf s.record.profile (bytes h.choose.body.val)).bind _) rfl (congrArg (Except.bind _) (funext fun o => ?_))
      exact if_congr Iff.rfl rfl rfl
    · rfl
theorem joins_ok {b y} (h : m.joins s b = .ok y) : Fits s.record.profile y.2 ∧ m.stock.length < 64 := by
  rw [joins_eq] at h
  cases e : m.salt <;> rw [e] at h
  · cases h
  rw [Option.elim_some] at h
  split at h
  swap
  · cases h
  generalize eo : orderOf _ _ = o at h
  rcases o with _ | o
  · cases h
  rw [Except.bind] at h
  split at h <;> cases h
  exact ⟨order_fits eo, (‹Joins ..› :).2.2.2.2.2.2⟩
theorem fit_join (f : FitMemory s.record.profile m) {b y} (h : m.joins s b = .ok y) : FitMemory s.record.profile { m with salt := none, live := some y } :=
  ⟨⟨(joins_ok h).2, f.caps.2.1, fun _ e => by cases e; exact (joins_ok h).1⟩, f.stock, f.lists, f.items⟩
theorem fit_drop (f : FitMemory p m) (x) : FitMemory p { m with salt := x, live := none } :=
  ⟨⟨le_trans (by simp) f.caps.1, f.caps.2.1, nofun⟩, f.stock, f.lists, f.items⟩
theorem shown_length {o b i} (l : b.length = takeLen p o) (h : i < count o 0 + count o 2) : (toldShown p o b i).length = 64 * keepers p := by
  refine piece_length ?_
  rw [l, takeLen]
  generalize 64 * keepers p = n, 2688 = c
  have := Nat.mul_le_mul_right n (show i + 1 ≤ count o 0 + count o 2 from h)
  split
  · have := Nat.mul_le_mul_right c (show i + 1 ≤ count o 0 by omega)
    rw [Nat.mul_add]; simp only [Nat.add_mul, one_mul] at *; omega
  · simp only [Nat.add_mul, one_mul] at *; omega
theorem stocks_fit {o b rid h} (f : Fits p o) (l : b.length = takeLen p o) (t : Stocks p o b rid h) : FitHeld p h := by
  obtain ⟨-, rfl⟩ := t.names
  have lc : h.coins.val.length = count h.order 2 := by simpa using congrArg List.length t.coins
  refine ⟨f, ⟨t.attempts.1, by simp [t.kits], lc⟩, fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy, e⟩ := List.getElem_of_mem ha
    obtain ⟨a', e', w, -, v⟩ := t.attempts.2 y (t.attempts.1 ▸ hy)
    obtain rfl : a' = a := by simpa [hy, e, eq_comm] using e'
    refine ⟨⟨by rw [← nats_length, w, split, List.length_map, List.length_range], fun x hx => ?_⟩, ?_⟩
    · have : x.val ∈ nats a'.w.val := List.mem_map_of_mem hx
      obtain ⟨_, -, q⟩ := List.mem_map.1 (w ▸ this)
      exact q ▸ Nat.mod_lt _ (by norm_num)
    · rw [← bytes_length, v, shown_length l (by have := t.attempts.1; omega)]
  · have : some (bytes c.val) ∈ h.coins.val.map (·.map (bytes ·.val)) := List.mem_map_of_mem hc
    obtain ⟨i, hi, q⟩ := List.mem_map.1 (t.coins ▸ this)
    rw [← bytes_length, ← Option.some.inj q, shown_length l (by have := List.mem_range.1 hi; omega)]
theorem fit_take (f : FitMemory p m) {rid o b h} (e : m.live = some (rid, o)) (l : b.length = takeLen p o) (t : Stocks p o b rid h)
    (n : rid ∉ m.stock.map ridOf) : FitMemory p { m with live := none, stock := m.stock ++ [h] } := by
  have c := f.caps.1
  refine ⟨⟨by simpa [e] using c, f.caps.2.1, nofun⟩, ⟨?_, List.forall_mem_append.2 ⟨f.stock.2, List.forall_mem_singleton.2
    (stocks_fit (f.caps.2.2 _ e) l t)⟩⟩, f.lists, f.items.1, fun o ho x hx => ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append_comm, t.names.1]; exact List.nodup_cons.2 ⟨n, f.stock.1⟩
  · exact let ⟨y, a, b⟩ := f.items.2 o ho x hx; ⟨y, List.mem_append_left _ a, b⟩
theorem takes_length {rid o b} (h : takes s rid o b = .ok ()) : b.length = takeLen s.record.profile o := by
  unfold takes at h
  by_contra c
  simp [c] at h

end Refine.OutsideTables.Proof.Sign
