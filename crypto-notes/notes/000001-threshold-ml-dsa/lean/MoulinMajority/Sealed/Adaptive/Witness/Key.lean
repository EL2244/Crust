import MoulinMajority.Sealed.Adaptive.Witness
import MoulinMajority.Sealed.Adaptive.Witness.KeyPath
import MoulinMajority.Adaptive.Witness.Won
import MoulinMajority.Witness.NonzeroKey.Facts
/-! # A set-up that makes a key in one committee of any size -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Witness (Path script path_of_still calm_start still_of_path)
open MoulinMajority.Witness.Keyed (s₁)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type}

theorem Single.home (hG : Single G) (j : Party G) : G.committee j = 0 := (mem_filter.1 (hG.2.1 ▸ mem_univ j : j ∈ G.members 0)).2
theorem Single.sizes (hG : Single G) : 3 ≤ G.threshold 0 ∧ G.threshold 0 ≤ G.n ∧ G.params 0 = .c32 := by
  rcases (hG.1.2 0).2.2 with e | e
  · exact absurd (hG.2.1.symm.trans e) (nonempty_iff_ne_empty.1 ⟨⟨0, hG.2.2.1⟩, mem_univ _⟩)
  · rwa [hG.2.1, card_fin] at e
theorem Single.alone (hG : Single G) (S key ρ) : ¬ (Task.reshare S key ρ : Task G).Ok := fun h => by
  obtain ⟨i, hi⟩ := h.2.1
  obtain ⟨j, hj⟩ := h.2.2.2.2.2
  exact h.2.2.2.1 ((mem_filter.1 hj).2.symm.trans ((hG.home j).trans ((hG.home i).symm.trans (mem_filter.1 (h.1 hi)).2)))
/-- At most 36 moves for each machine make the key s₁. -/
theorem key_path (hG : Single G) (g : (z : Ora) → z.Ans) : ∃ (xs : List (Move G)) (z : Stand G) (key : KeyInfo) (v : ℕ → Vals),
    xs.length ≤ 36 * G.n ∧ (∀ x ∈ xs, startsBatch (.move x) = false) ∧ Path g .init (xs.map .move) z ∧ z.falls = [] ∧ key.committee = 0 ∧
    Adaptive.Witness.Holds g z key s₁ v := by
  have all : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (G.static ∅)).parties = univ := hG.2.1
  have hh : MoulinMajority.Witness.hon (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (G.static ∅)) = univ := by
    rw [MoulinMajority.Witness.hon, all]; exact sdiff_empty
  have i₀ : Party G := ⟨0, hG.2.2.1⟩
  obtain ⟨rng, -, hb, -⟩ := MoulinMajority.Witness.Keyed.key_facts
  obtain ⟨xs, key, w, st, c, hp, hx, no, home, img, c0, hin, hall⟩ := MoulinMajority.Witness.Short.Given.key_long (G := G.static ∅) (tie_ok.1 hG.1) (.keygen 0) rfl
    ⟨subset_rfl, by rw [all]; exact ⟨i₀, mem_univ _⟩, by rw [all, card_fin]; exact hG.sizes.2.1, trivial⟩
    (by rw [hh]; exact ⟨i₀, mem_univ _⟩) (by rw [hh, card_fin]; exact hG.2.2.2.1) hG.2.2.2.2 g rng
    (by rw [show (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (G.static ∅)).row = (G.params 0).row from rfl, hG.sizes.2.2]; exact hb)
  obtain ⟨ys, z, hy, hz, hf, hst, -⟩ := path_of_still hG.alone (calm_start []) (still_of_path (G := G) (C := ∅) hp)
  have e : z.s.stored = st.up.stored := congrArg (·.2.stored) hst
  replace home : key.committee = 0 := home
  rw [hh] at hx hin
  refine ⟨ys, z, key.up, c, ?_, fun x m => ?_, hz, hf, home, ⟨rng, img⟩, ?_, fun j _ v => ?_⟩
  · have := hy.length_le
    rw [List.length_map] at this; rw [card_fin] at hx; exact this.trans hx
  · obtain ⟨x, m', rfl⟩ := List.mem_map.1 (hy.subset m)
    rcases x with ⟨j, _ | ⟨S, k, K⟩ | _⟩ | _ | _ | _ | _
    all_goals first | rfl | exact absurd rfl (no _ m' _ _ _ _)
  · rw [show key.up.committee = 0 from home]; exact c0
  · rw [e, up_stored, List.mem_map, show key.up.committee = 0 from home]
    refine ⟨fun ⟨y, m, q⟩ => ?_, fun q => ⟨_, hin j (mem_univ _), by rw [q]; rfl⟩⟩
    have := hall y m
    rw [show y.1 = j from congrArg (·.1) q, show y.2.2 = v from congrArg (·.2.2) q] at this
    exact this
/-- The set-up that makes the acts xs and keeps the shares of one key. -/
def form (xs : List (Act G)) (key : KeyInfo) (W : Wire G) : Form G Unit := ⟨script ((), fun k => decide (k = key)) xs, fun _ _ => G.threshold 0, W⟩
theorem script_none {c : Act G → Bool} (o : α) : ∀ xs : List (Act G), (∀ x ∈ xs, c x = false) → Law.Calls c (script o xs) 0
  | [], _ => trivial
  | x :: xs, h => ⟨by rw [h x List.mem_cons_self]; exact le_rfl, fun _ => by
      rw [Nat.zero_sub]; exact script_none o xs fun y m => h y (List.mem_cons_of_mem _ m)⟩
theorem script_mem {g : (z : Ora) → z.Ans} (o : α) {z z' : Stand G} {xs} (h : Path g z xs z') :
    (o, z') ∈ (fixed g ((script o xs).serve Stand.answer z)).support := by
  induction h with
  | nil => exact (PMF.mem_support_pure_iff ..).2 rfl
  | cons x z r y xs _ hx _ ih => exact (fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, hx, ih⟩
theorem fixed_left (o : Tables G) (p : X α) : fixed o (p.via fun z => .ask (.inl z) .ret) = fixed (fun z => o (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z k ih => exact ih _
/-- The kept shares. -/
def kept (z : Stand G) (key : KeyInfo) : Shares G := z.s.stored.filter fun y => decide (y.2.1 = key)
/-- The state of the game after a set-up that ends in z. -/
def begun (D : Form G Unit) (z : Stand G) (key : KeyInfo) (K : Party G × Party G → Dig) (h : Party G → Dig) : Config (layered D) :=
  ⟨⟨((kept z key).map (·.2.1), ()), z.falls.map .corrupt⟩,
    fun i => ((if i ∈ z.falls then (kept z key).map fun y => (y.1, y.2.1, 0) else mine (kept z key) i, fun j => K (pairOf i j), h i), {}), z.falls⟩
theorem play_mem {xs key W} {o : Tables G} {z} (hp : Path (fun y => o (.inl y)) .init xs z) (K h) {p : Net (form xs key W) α} {y}
    (m : y ∈ outcomes o p (begun _ z key K h)) : y ∈ (fixed o (play (form xs key W) fun _ => p)).support := by
  rw [play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((begun (form xs key W) z key K h).log.pub, (begun (form xs key W) z key K h).state, z.falls), ?_, m⟩
  show _ ∈ (fixed o (_ >>= _)).support
  rw [fixed_bind, fixed_left]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, script_mem _ hp, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨K, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨h, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem share_of {l : Shares G} {key j v} (m : (j, key, v) ∈ l) (u : ∀ v', (j, key, v') ∈ l → v' = v) (K) : share l (.batch univ key K) j = some v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, by simp⟩ : (l.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
  have e := List.find?_some hx
  obtain ⟨i, k, v'⟩ := x
  obtain ⟨rfl, rfl⟩ : i = j ∧ k = key := of_decide_eq_true e
  simp only [share, State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
  rw [u v' (List.mem_of_find?_eq_some hx)]
theorem key_made (hG : Single G) (g : (z : Ora) → z.Ans) : ∃ (xs : List (Act G)) (key : KeyInfo) (l : Shares G),
    ∀ W (o : Tables G), (∀ z, o (.inl z) = g z) → Made (form xs key W) o l key s₁ := by
  obtain ⟨xs, z, key, v, len, no, hp, hf, home, hk⟩ := key_path hG g
  refine ⟨xs.map .move, key, kept z key, fun W o ho => ?_⟩
  obtain rfl : g = fun z => o (.inl z) := (funext ho).symm
  refine ⟨⟨Adaptive.Witness.Won.script_calls _ _ _ _ (by rwa [List.length_map]), script_none _ _ fun x m => ?_⟩, fun K h => ?_,
    ⟨home, fun y m => of_decide_eq_true (List.mem_filter.1 m).2, fun _ _ => rfl⟩, hk.1, v, home ▸ hk.2.1, fun j => ?_⟩
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact no y m'
  · rw [fixed_map]
    refine (PMF.mem_support_map_iff ..).2 ⟨((), begun _ z key K h), play_mem hp K h ((PMF.mem_support_pure_iff ..).2 rfl), ?_⟩
    simp only [begun, opening, hf, List.map_nil, List.not_mem_nil, if_false]
  · have := hk.2.2 j (by rw [home, hG.2.1]; exact mem_univ _)
    rw [home] at this
    exact share_of (List.mem_filter.2 ⟨(this _).2 rfl, by simp⟩) (fun u m => (this u).1 (List.mem_filter.1 m).1) _
end MoulinMajority.Adaptive.Sealed.Witness
