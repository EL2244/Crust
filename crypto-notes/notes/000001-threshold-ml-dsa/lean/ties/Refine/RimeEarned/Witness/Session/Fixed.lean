import Refine.RimeEarned.Witness.Session.Group
import Refine.RimeEarned.Proof.All
/-! # A session of a fixed set runs through a wait to the responses

The matrix, the file, the pieces and nearly all hashes are zero. The samplers, the filters, the admission, the test and the credits
are those of row 10. -/
noncomputable section
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped Plain
namespace Witness
def empty : Slice U8 := toSlice []
theorem empty_bytes : bytes empty.val = [] := toSlice_bytes (Nat.zero_le _)
def blank : Slice U8 := toSlice (Z 619072)
def nought : Array U8 32#usize := toArray _ (Z 32)
theorem nought_bytes : bytes nought.val = Z 32 := toArray_bytes (Z_length _)
def fresh : Array U8 48#usize := toArray _ (List.replicate 48 1)
theorem fresh_bytes : bytes fresh.val ≠ List.replicate 48 0 := by rw [fresh, toArray_bytes (by simp)]; decide
variable [rime_earned.Ext] {x : group.Group}
theorem blank_eq : install toy grp (bytes blank.val) = .ok file := by
  rw [blank, toSlice_bytes (big (by simp))]; exact bare.install
/-- The requests in the order of the run. The last one repeats that of Respond. -/
def asked (k : ℕ) : Fips204.Bytes := ask grp (min k 5)
theorem answers (C : Computes toy) (hx : IsGroup x grp) {f} (ef : file.File.install x blank = ok (.Ok f)) {p i}
    (hp : IsSigner p (party i)) (h : Party (party i) 131071) {q r : ℕ → alloc.vec.Vec U8}
    (hq : ∀ k < 7, bytes (q k).deref.val = asked k) (hr : ∀ k, bytes (r k).val = reply grp k) :
    Answers p f 131071#u64 empty empty q r 1 (fun _ => q) fun _ => r := by
  obtain ⟨-, S, hF, hM, -, hS⟩ := signs_all toy C
  have hf : S.file f file := by have := hF.install x grp blank hx; rwa [ef, spec_ok, blank_eq] at this
  have fit {n c} (h : Live (party i) n c) : Fit c (owner (party i)) := fun z hz _ => by
    obtain rfl : (⟨party i, 1⟩ : Held) = z := Option.some.inj (h.key.symm.trans hz)
    rfl
  have short (k : ℕ) (hk : 3 ≤ k ∧ k < 7) : (q k).deref.length < 2 ^ 31 := by
    rw [Slice.length, ← bytes_length, hq k hk.2]; exact ask_short _ (by omega)
  have opens {y c n} (hy : S.proc y c) (hc : Live (party i) n c) (hn : n ≤ 5) : ∃ s y' c' z vw, Opens y nought f 131071#u64 fresh q r s y' ∧
      S.proc y' c' ∧ Live (party i) (n + 5) c' ∧ S.opened s (opened (party i) 131071 z vw) ∧ ∀ j < 5, Flat (z j) := by
    obtain ⟨z, c₁, ez, l₁, hz⟩ := h.commit hc fresh_bytes
    obtain ⟨⟨s₁, m₀⟩, y₁, e₁, ⟨h₁, a₀⟩, k₁⟩ := commits ((hS y c hy nought).commit fresh (q 0).deref)
      (by rw [hq 0 (by norm_num), nought_bytes]; exact ez)
    obtain ⟨_, c₂, eo, ⟨vw, rfl⟩, l₂⟩ := h.open l₁ hn z
    obtain ⟨⟨o, y₂⟩, e₂, h₂, k₂⟩ := spec_imp_exists ((hS y₁ c₁ k₁ nought).open s₁ _ f _ 131071#u64 (q 1).deref h₁ hf (fit l₁))
    rw [hq 1 (by norm_num), nought_bytes] at h₂ k₂
    obtain ⟨s₂, m₁, rfl, h₂, a₁⟩ := of_next (congrArg Prod.fst eo ▸ h₂)
    exact ⟨s₂, y₂, c₂, z, vw, ⟨s₁, y₁, same_vec a₀ (hr 0) ▸ e₁, same_vec a₁ (hr 1) ▸ e₂⟩, (congrArg Prod.snd eo ▸ k₂ :), l₂, h₂, hz⟩
  obtain ⟨y₀, e₀, k₀⟩ := spec_imp_exists (hM.new nought nought)
  obtain ⟨y₁, e₁, k₁⟩ := spec_imp_exists (hM.admit y₀ _ nought k₀ (show 0 < _ by norm_num))
  rw [nought_bytes] at k₁
  obtain ⟨c₂, et, l₂⟩ := started (party i)
  obtain ⟨⟨b, y₂⟩, e₂, rfl, k₂⟩ := spec_imp_exists (hM.takeUp y₁ _ p _ 1#u64 k₁ hp (by
    rw [Process.admit]; split <;> (show 0 < _; norm_num)))
  rw [show (1#u64).val = 1 from rfl, et] at e₂ k₂
  obtain ⟨s₂, y₃, c₃, z, vw, o₁, k₃, l₃, h₂, hz⟩ := opens k₂ l₂ (by omega)
  have P := hS y₃ c₃ k₃ nought
  obtain ⟨_, _, er, k, vw', rfl, hk₃⟩ := h.refine l₃ hz vw
  obtain ⟨o, e₃, h₃⟩ := spec_imp_exists (P.refine s₂ _ f _ (q 2).deref h₂ hf (fit l₃) fun _ => rfl)
  rw [hq 2 (by norm_num), nought_bytes] at h₃
  obtain ⟨s₃, m₂, rfl, h₃, a₂⟩ := of_next (congrArg Prod.fst er ▸ h₃)
  obtain ⟨_, _, ev, k', vw'', mu, rfl, hk₄⟩ := h.reveal l₃ hk₃ vw'
  obtain ⟨o, e₄, h₄⟩ := spec_imp_exists (P.reveal s₃ _ p.g.gid empty empty (q 3).deref h₃ (fit l₃) (short 3 (by omega)))
  rw [hq 3 (by norm_num), nought_bytes, empty_bytes, hp.group.names.2.1] at h₄
  obtain ⟨s₄, m₃, rfl, h₄, a₃⟩ := of_next (congrArg Prod.fst ev ▸ h₄)
  obtain ⟨_, _, es, w, y, rfl, hw, hy⟩ := h.sign l₃ hk₄ vw'' mu
  obtain ⟨o, e₅, h₅⟩ := spec_imp_exists (P.sign s₄ _ (q 4).deref h₄ (fit l₃))
  rw [hq 4 (by norm_num), nought_bytes] at h₅
  obtain ⟨s₅, m₄, rfl, h₅, a₄⟩ := of_next (congrArg Prod.fst es ▸ h₅)
  obtain ⟨⟨o, y₃'⟩, e₆, h₆, k₆⟩ := spec_imp_exists (P.respond s₅ _ (q 5).deref h₅ (fit l₃) (short 5 (by omega)))
  rw [hq 5 (by norm_num), nought_bytes] at h₆ k₆
  obtain ⟨m₅, rfl, a₅⟩ := of_wait (congrArg Prod.fst (h.waits l₃ vw'' w) ▸ h₆)
  replace k₆ : S.proc y₃' c₃ := (show _ = c₃ from congrArg Prod.snd (h.waits l₃ vw'' w)) ▸ k₆
  obtain ⟨s', y₅, c₅, -, -, o₂, k₅, l₅, -⟩ := opens k₆ l₃ le_rfl
  obtain ⟨_, _, ea, -⟩ := h.respond l₅ hw hy vw''
  obtain ⟨⟨o, y₆⟩, e₇, h₇, -⟩ := spec_imp_exists ((hS y₅ c₅ k₅ nought).respond s₅ _ (q 6).deref h₅ (fit l₅) (short 6 (by omega)))
  rw [hq 6 (by norm_num), nought_bytes] at h₇
  obtain ⟨s₆, m₆, rfl, -, a₆⟩ := of_next (congrArg Prod.fst ea ▸ h₇)
  exact ⟨_, _, _, _, _, y₀, y₁, y₂, y₃, y₃', y₅, y₆, s₂, s₃, s₄, s₅, s₆, _, e₀, e₁, e₂, o₁, same_vec a₂ (hr 2) ▸ e₃,
    same_vec a₃ (hr 3) ▸ e₄, same_vec a₄ (hr 4) ▸ e₅, same_vec a₅ (hr 5) ▸ e₆, ⟨_, _, s', rfl, o₂⟩, same_vec a₆ (hr 6) ▸ e₇⟩
theorem steers (C : Computes toy) (hx : IsGroup x grp) {r : ℕ → alloc.vec.Vec (alloc.vec.Vec U8)}
    (hr : ∀ k, owned (r k).deref.val = all grp (reply grp k)) : ∃ f y q,
      file.File.install x blank = ok (.Ok f) ∧ coordinator.Coordinator.new x f = ok (.Ok y) ∧
      Steers y 131071#u64 empty empty q r 1 (fun _ => q) (fun _ => r) ∧ ∀ k < 7, owned (q k).val = all grp (asked k) := by
  obtain ⟨B, D, hF, hN⟩ := coordinates_all toy C
  obtain ⟨f, _, ef, hf, rfl⟩ := gives (hF.install x grp blank hx) (Q := (· = file)) ⟨_, blank_eq, rfl⟩
  obtain ⟨y, _, ey, ⟨-, -, h⟩, -⟩ := gives (hN x grp f file hx hf fun _ => rfl) (Q := fun _ => True) ⟨(), Plain.need_pos rfl, trivial⟩
  obtain ⟨⟨d₀, q₀⟩, ⟨t₀, _⟩, e₀, ⟨h₀, a₀⟩, s₀, rfl⟩ := gives (h.begin 131071#u64 (Array.repeat 32#usize 1#u8)) (bare.begin quorum _ (by decide))
  obtain ⟨⟨d₁, q₁⟩, ⟨t₁, _⟩, e₁, ⟨h₁, a₁⟩, s₁, rfl⟩ := gives (h.committed d₀ t₀ (r 0).deref h₀) (by rw [hr 0]; exact bare.committed s₀)
  obtain ⟨⟨d₂, q₂⟩, ⟨t₂, _⟩, e₂, ⟨h₂, a₂⟩, s₂, rfl⟩ := gives (h.opened d₁ t₁ (r 1).deref h₁) (by rw [hr 1]; exact bare.opened quorum s₁)
  obtain ⟨d₃, t₃, e₃, h₃, s₃⟩ := gives (h.refined d₂ t₂ (r 2).deref h₂) (by rw [hr 2]; exact bare.refined s₂)
  obtain ⟨⟨d₄, q₃⟩, ⟨t₄, _⟩, e₄, ⟨h₄, a₃⟩, s₄, rfl⟩ := gives (h.reveal d₃ t₃ empty empty h₃ (by
    rw [Slice.length, ← bytes_length, empty_bytes]; norm_num)) (by rw [empty_bytes]; exact bare.reveal s₃)
  obtain ⟨⟨d₅, q₄⟩, ⟨t₅, _⟩, e₅, ⟨h₅, a₄⟩, ⟨w, s₅⟩, rfl⟩ := gives (h.revealed d₄ t₄ (r 3).deref h₄) (by rw [hr 3]; exact bare.revealed quorum s₄)
  obtain ⟨d₆, t₆, e₆, h₆, s₆⟩ := gives (h.flagged d₅ t₅ (r 4).deref h₅) (by rw [hr 4]; exact bare.flagged s₅)
  obtain ⟨t₇, et, s₇⟩ := bare.asks s₆
  obtain ⟨o, e₇, h₇⟩ := spec_imp_exists (h.ask d₆ t₆ h₆)
  rw [et] at h₇
  obtain ⟨⟨d₇, q₅⟩, rfl, h₇, a₅⟩ : ∃ z, o = some z ∧ Asks _ z (t₇, _) := by cases h₇ with | some h => exact ⟨_, rfl, h⟩
  obtain ⟨⟨d₈, o⟩, ⟨t₈, _⟩, e₈, ⟨h₈, z₈⟩, s₈, rfl⟩ := gives (h.responded d₇ t₇ (r 5).deref h₇) (by rw [hr 5]; exact s₇.waits_all (by decide))
  obtain ⟨l, rfl⟩ : ∃ l, o = .Waiting l := by cases o <;> first | exact ⟨_, rfl⟩ | cases z₈
  obtain ⟨⟨d₉, q₆⟩, ⟨t₉, _⟩, e₉, ⟨h₉, a₆⟩, s₉, rfl⟩ := gives (h.again d₈ t₈ h₈) s₈.again
  obtain ⟨⟨d, z⟩, -, e, -⟩ := gives (h.responded d₉ t₉ (r 6).deref h₉) (by rw [hr 6]; exact bare.responded s₉)
  refine ⟨f, y, fun | 0 => q₀ | 1 => q₁ | 2 => q₂ | 3 => q₃ | 4 => q₄ | 5 => q₅ | _ => q₆, ef, ey,
    ⟨_, d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d, l, z, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, fun _ _ => ⟨_, d₀, d₁, e₀, e₁⟩, e₉, e⟩,
    fun k hk => ?_⟩
  interval_cases k
  exacts [a₀, a₁, a₂, a₃, a₄, a₅, a₆]
omit [rime_earned.Ext] in
theorem runs : SessionRuns 10 .fixed := by
  let _ := outside toy
  have C : Computes toy := computes toy_sized
  obtain ⟨x, hx⟩ := group_exists
  let r (k : ℕ) := toVec (reply grp k)
  have er (k : ℕ) : bytes (r k).val = reply grp k := toVec_bytes (big (reply_short k))
  have v (k : ℕ) : (vecOf (List.replicate 17 (r k))).val = List.replicate 17 (r k) := vecOf_val (by simp)
  obtain ⟨f, y, q, ef, ey, hs, hq⟩ := steers C hx (r := fun k => vecOf (List.replicate 17 (r k))) fun k => by
    rw [deref_val, v, owned, List.map_replicate, er]; rfl
  refine ⟨_, toy, C, x, grp, blank, f, y, _, _, _, q, _, 1, _, _, hx, rfl, by decide +kernel, ef, ey, hs, fun l (hl : l < 17) => ?_⟩
  obtain ⟨j, p, hp⟩ := signer_fixed C hx hl
  refine ⟨_, _, hp, rfl, rfl, (members_eq l hl).1.symm, answers C hx ef hp (party_ok hl) (fun k hk => ?_) fun k => by rw [v, at_copies _ hl, er]⟩
  have e : owned (q k).val = List.replicate 17 _ := hq k hk
  have n : l < (q k).val.length := by have := congrArg List.length e; simp [owned] at this; omega
  have := congrArg (·[l]?) e
  simp only [owned, List.getElem?_map, List.getElem?_eq_getElem n, List.getElem?_replicate, if_pos hl, Option.map_some, Option.some.injEq] at this
  rw [deref_val, getElem!_pos _ l n, this]
end Witness
end Refine.RimeEarned
