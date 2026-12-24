import MoulinMajority.Proof.CallPlan
import MoulinMajority.Proof.LinkMachHit
open Common.Hop MoulinMajority.Linking
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : Type} (k : Kit G) (g : Fix') {s₀ s s' : HiddenStore G}

def hidden (s : HiddenStore G) : Finset ℕ := (s.names.filterMap Sum.getLeft?).toFinset \ (s.disclosed.map (·.1)).toFinset
def values (s : HiddenStore G) : Finset Bytes := (s.disclosed.map (·.2)).toFinset
def load (s : HiddenStore G) : ℕ := s.names.length + #(values s) + #(hidden s)
def due (s₀ : HiddenStore G) (K m : ℕ) (s : HiddenStore G) : ℝ≥0∞ := if Quiet s₀ s then ((#(hidden s) + m) * K : ℕ) * each512 else 1
theorem quiet_sub (h : s.disclosed ⊆ s'.disclosed) (q : Quiet s₀ s') : Quiet s₀ s := fun p m n => ⟨(q p (h m) n).1, fun p' m' => (q p (h m) n).2 p' (h m')⟩
theorem same_shown (e : s'.names = s.names) (h : ∀ p, p ∈ s'.disclosed ↔ p ∈ s.disclosed) (K m : ℕ) : load s' = load s ∧ due s₀ K m s' = due s₀ K m s := by
  have a : hidden s' = hidden s := by unfold hidden; rw [e]; congr 1; ext; simp [h]
  have b : values s' = values s := by unfold values; ext; simp [h]
  have c : Quiet s₀ s' ↔ Quiet s₀ s := ⟨quiet_sub fun p => (h p).2, quiet_sub fun p => (h p).1⟩
  simp only [load, due, a, b, c, e, and_self]
theorem at_shown (s : HiddenStore G) (x : SecretCall G) (hx : ∀ n l, x ≠ .disclose n l) : At (onCells g) (fun r => r.2.disclosed = s.disclosed) (Linking.plain k s x) := by
  have draws (x h) : At (onCells g) (fun r => r.2.disclosed = s.disclosed) (s.draws x h) := by
    unfold HiddenStore.draws; split
    · exact at_pure rfl
    · split_ifs <;> exact at_map (at_any fun _ => rfl)
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (h | key) | ⟨h, ct, n, x, y⟩ | ⟨h, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, h⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, h⟩⟩
  case disclose => exact (hx _ _ rfl).elim
  case hedge | source | seed => exact at_pure rfl
  case ask | hash | nonce | enc.inr | outside | tag | commitHash | wideMask | refused.inr => exact at_map (at_any fun _ => rfl)
  case refused.inl =>
    show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
  case enc.inl | check | dither =>
    show At _ _ (if _ then _ else _)
    split_ifs <;> first | exact at_pure rfl | exact at_map (at_any fun _ => rfl)
  case onlinePad =>
    show At _ _ (Sum.elim _ _ _)
    rcases s.pairs.getD n (.inr []) with a | a
    exacts [draws _ _, at_map (at_any fun _ => rfl)]
  case draws =>
    show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    · exact at_pure rfl
    · show At _ _ (Sum.elim _ _ _)
      rcases s.names.getD n (.inr []) with a | a
      exacts [draws _ _, at_map (at_any fun _ => rfl)]
  all_goals simp only [Linking.plain, HiddenStore.answer]; refine at_map ?_; split
  · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure rfl
  · refine at_pure ?_; split_ifs <;> rfl
  · exact at_map (at_any fun _ => rfl)
  · exact at_pure rfl
theorem show_new {c : ℕ} (hc : .inl c ∈ s.names) (hn : c ∉ s.disclosed.map (·.1)) (e : s.names = s₀.names) {K : ℕ} (hK : load s ≤ K) (m : ℕ)
    (t : Bytes → HiddenStore G) (t1 : ∀ x, (t x).names = s.names) (t2 : ∀ x, (t x).disclosed = s.disclosed ++ [(c, x)]) : (∀ x, load (t x) ≤ load s) ∧
      avg (unif (Fin 64 → Fin 256)) (fun v => due s₀ K m (t (List.ofFn v))) ≤ due s₀ K m s := by
  have a (x) : #(hidden (t x)) + 1 = #(hidden s) := by
    have : hidden (t x) = (hidden s).erase c := by unfold hidden; rw [t1, t2]; ext; simp; tauto
    rw [this]; exact card_erase_add_one (by simpa [hidden, hc] using hn)
  have b (x) : #(values (t x)) ≤ #(values s) + 1 := by
    have : values (t x) = insert x (values s) := by unfold values; rw [t2]; ext; simp
    rw [this]; exact card_insert_le ..
  refine ⟨fun x => by have := a x; have := b x; simp only [load, t1]; omega, ?_⟩
  by_cases q : Quiet s₀ s
  swap
  · refine (avg_le_avg fun v _ => ?_).trans (avg_const _ _).le
    rw [due, due, if_neg q, if_neg fun u => q (quiet_sub (by rw [t2]; exact List.subset_append_left ..) u)]
  let R := (s.names.filterMap Sum.getRight? ++ (values s).toList).map integer
  have len : R.length ≤ K := by
    have := List.length_filterMap_le Sum.getRight? s.names
    simp only [R, List.length_map, List.length_append, length_toList]; unfold load at hK; omega
  refine le_trans (b := avg _ fun v => (if integer (List.ofFn v) ∈ R then 1 else 0) + ((#(hidden s) - 1 + m) * K : ℕ) * each512)
    (avg_le_avg fun v _ => ?_) ?_
  · by_cases u : integer (List.ofFn v) ∈ R
    · rw [if_pos u, due]; split_ifs
      · rw [← a (List.ofFn v), Nat.add_sub_cancel]; exact le_add_self
      · exact le_self_add
    · have u1 : Sum.inr (List.ofFn v) ∉ s₀.names := fun w => u (List.mem_map_of_mem (List.mem_append_left _ (by simpa [e] using w)))
      have u2 (p) (w : p ∈ s.disclosed) : p.2 ≠ List.ofFn v := fun w' =>
        u (List.mem_map_of_mem (List.mem_append_right _ (by rw [← w', mem_toList, values, List.mem_toFinset]; exact List.mem_map_of_mem w)))
      rw [if_neg u, zero_add, due, if_pos, ← a (List.ofFn v), Nat.add_sub_cancel]
      intro p mp np
      simp only [t2, List.mem_append, List.mem_singleton] at mp ⊢
      rcases mp with mp | rfl
      · exact ⟨(q p mp np).1, fun p' mp' e' => mp'.elim (fun w => (q p mp np).2 p' w e') fun w => (u2 p mp (by rw [← e', w])).elim⟩
      · exact ⟨u1, fun p' mp' e' => mp'.elim (fun w => (u2 p' w e').elim) fun w => by rw [w]⟩
  · rw [Key.avg_add, avg_const, due, if_pos q]
    refine (add_le_add (((avg_map _ (fun v : Fin 64 → Fin 256 => integer (List.ofFn v)) fun x => if x ∈ R then 1 else 0).symm.trans_le
      (by have := Made.avg_mem _ nonce_mass R; unfold avg; convert this)).trans (mul_le_mul_left (Nat.cast_le.2 len) _)) le_rfl).trans ?_
    rw [← add_mul, ← Nat.cast_add]
    refine mul_le_mul_left (Nat.cast_le.2 (le_of_eq ?_)) _
    rw [← a []]; simp only [Nat.add_sub_cancel]; ring
def Within : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => x.kept
theorem low_due (ok : k.Ok) {y} (hy : Within y) (σ : Low' G) (e : σ.2.1.names = s₀.names) {K : ℕ} (hK : load σ.2.1 ≤ K) (m : ℕ) :
    At g (fun r => r.2.2.1.names = s₀.names ∧ load r.2.2.1 ≤ load σ.2.1) (Linking.low k y σ) ∧
      avg (fixed g (Linking.low k y σ)) (fun r => due s₀ K m r.2.2.1) ≤ due s₀ K m σ.2.1 := by
  have same (h : At g (fun r => r.2.2.1.names = σ.2.1.names ∧ ∀ p, p ∈ r.2.2.1.disclosed ↔ p ∈ σ.2.1.disclosed) (Linking.low k y σ)) :
      At g (fun r => r.2.2.1.names = s₀.names ∧ load r.2.2.1 ≤ load σ.2.1) (Linking.low k y σ) ∧
      avg (fixed g (Linking.low k y σ)) (fun r => due s₀ K m r.2.2.1) ≤ due s₀ K m σ.2.1 :=
    ⟨h.mono fun r u => ⟨u.1.trans e, (same_shown (s₀ := s₀) u.1 u.2 K m).1.le⟩,
      (avg_le_avg fun r u => (same_shown (h r u).1 (h r u).2 K m).2.le).trans (avg_const _ _).le⟩
  rcases y with x | x
  · exact same (at_map (at_any fun _ => ⟨rfl, fun _ => .rfl⟩))
  by_cases c : ∃ n l, x = .disclose n l
  swap
  · refine same fun r u => ⟨congrArg (·.2.1.names) (low_inner k g ok (p := safely x) ⟨hy, fun _ => trivial⟩ σ r (by rwa [safely, serve_one])), ?_⟩
    have : At g (fun r => r.2.2.1.disclosed = σ.2.1.disclosed) (Linking.low k (.inr x) σ) :=
      at_map (at_cell g (at_map (at_shown k g _ x fun n l e => c ⟨n, l, e⟩)))
    rw [this r u]; exact fun _ => .rfl
  obtain ⟨n, l, rfl⟩ := c
  rcases hn : σ.2.1.names.getD n (.inr []) with c | b
  swap
  · refine same (at_map (at_cell g (at_map ?_)))
    simp only [Linking.plain, HiddenStore.answer, hn]; exact at_pure ⟨rfl, fun _ => .rfl⟩
  rcases hl : σ.2.1.disclosed.lookup c with _ | x
  swap
  · refine same (at_map (at_cell g (at_map ?_)))
    obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hl
    simp only [Linking.plain, HiddenStore.answer, hn, hl]
    exact at_map (at_pure ⟨rfl, fun p => by simp [e']; tauto⟩)
  let t (x : Bytes) : HiddenStore G := { σ.2.1 with disclosed := σ.2.1.disclosed ++ [(c, x)], fixed := σ.2.1.fixed ++ [] }
  have law : fixed g (Linking.low k (.inr (.disclose n l)) σ) = (unif (Fin 64 → Fin 256)).map fun v => (List.ofFn v, σ.1, t (List.ofFn v), σ.2.2) := by
    simp only [Linking.low, noted, Linking.plain, HiddenStore.answer, hn, hl]; exact PMF.bind_pure_comp ..
  obtain ⟨u1, u2⟩ := show_new (s₀ := s₀) (List.mem_of_getElem? (some_of_getD hn)) (by simpa using fun x m => (by simpa using List.lookup_eq_none_iff.1 hl : ∀ a b, (a, b) ∈ σ.2.1.disclosed → ¬ c = a) c x m rfl) e hK m t
    (fun _ => rfl) fun _ => rfl
  refine ⟨fun r u => ?_, by rw [law, avg_map]; exact u2⟩
  rw [law, PMF.mem_support_map_iff] at u
  obtain ⟨v, -, rfl⟩ := u; exact ⟨e, u1 _⟩
theorem serve_due (ok : k.Ok) {p : Low G β} (hp : Only Within p) (σ : Low' G) (e : σ.2.1.names = s₀.names) {K : ℕ} (hK : load σ.2.1 ≤ K)
    (m : ℕ) : At g (fun r => load r.2.2.1 ≤ load σ.2.1) (p.serve (Linking.low k) σ) ∧
      avg (fixed g (p.serve (Linking.low k) σ)) (fun r => due s₀ K m r.2.2.1) ≤ due s₀ K m σ.2.1 := by
  induction p generalizing σ with
  | ret a => exact ⟨at_pure le_rfl, (avg_pure ..).le⟩
  | draw p f ih => exact ⟨at_draw fun b => (ih b (hp b) σ e hK).1,
      (avg_bind ..).trans_le ((avg_le_avg (p := p) fun b _ => (ih b (hp b) σ e hK).2).trans (avg_const _ _).le)⟩
  | ask x f ih =>
    obtain ⟨a, b⟩ := low_due k g ok hp.1 σ e hK m
    refine ⟨at_bind a fun r u => (ih r.1 (hp.2 _) r.2 u.1 (u.2.trans hK)).1.mono fun _ w => w.trans u.2, ?_⟩
    refine le_trans (le_of_eq ?_) ((avg_le_avg fun r u => (ih r.1 (hp.2 _) r.2 (a r u).1 ((a r u).2.trans hK)).2).trans b)
    exact (congrArg (avg · _) (fixed_bind ..)).trans (avg_bind ..)
end MoulinMajority.ByteBlame.Road
