import Refine.StatelessKeygen.Witness.Text
import Refine.StatelessKeygen.Statement.RoundTrip
/-! # Under these calls party 0 accepts a list, ends by a repair and notes its end -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical

def deals : List (Header × Item) := [(header 1, item 96)]
/-- A party 0 under draw 0 that lost nothing and has written nothing. -/
def fresh (sk σ : Bytes) : Party := ⟨sk, .start 1 (zeros 64) 0 0 false σ, fun _ => [], none, none⟩
theorem drawn (sk f : Bytes) : calls.drawn 0 purpose sk 0 f = .ok (fresh sk (zeros 64)) := by
  have e : calls.digest purpose = zeros 64 := Gat_eq ..
  rw [Calls.drawn, Calls.on, if_pos ⟨by decide, serves_purpose, rfl, rfl, rfl, rfl⟩, e, Calls.purposeSeed, G_eq]; rfl

theorem meets {i l : ℕ} (hi : i < 2) (hl : l < 4) (b) : env.Meets list (i, l) b :=
  ⟨header i, by interval_cases i <;> simp [list], rfl, by rw [entry_eq, table_at _ hl]⟩
theorem gathered (σ : Bytes) : (env.gather σ 0 0 list deals [] []).stop list 0 = none := by
  obtain ⟨b, e, l⟩ : ∃ b, env.openDeal σ 0 0 (header 1) (item 96) = some b ∧ b.length = 96 :=
    ⟨_, if_pos ⟨⟨(by decide : 1 ≠ 0), rfl, (keyHash_eq _).symm⟩, valid_header (by decide), by simp [header]⟩, by simp [item]⟩
  have u : Under list (header 1) := ⟨header 1, by simp [list], rfl, rfl⟩
  have n : needed list 0 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] := by decide
  have o : (others 1 0).map (1, ·) = [(1, 2), (1, 3)] := by decide
  have s : (header 1).src = 1 := rfl
  simp only [Setting.gather, deals, List.foldl_cons, List.foldl_nil, Setting.takeDeal, e, l, u, (true_deal b).2 l, if_true,
    not_true, if_false, Found.stop, Option.map_none, Option.none_or, lacking, n, s, o]
  rw [if_pos]
  simp [Held.putAll, Held.put, Setting.ownBytes, meets]

/-- The list is accepted, and the party then has a view. -/
theorem accepted (sk σ : Bytes) : let y := env.onList (fresh sk σ) list deals [] []
    (∃ r, y.1 = .ok r) ∧ y.2.view.isSome := by
  have f : Fit 0 [] := ⟨by simp, by simp⟩
  have e : ¬ env.Elsewhere (fresh sk σ) (env.lambda list) := by simp [Setting.Elsewhere, fresh, Disk.start]
  have b : ¬ (fresh sk σ).Banned := by simp [Party.Banned, fresh, Disk.start]
  have g : (env.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list deals []
    (fresh sk σ).prior).stop list (fresh sk σ).disk.me = none := gathered σ
  simp only [Setting.onList, valid_list, f, e, b, g, not_true, and_false, if_false, sig_eq]
  exact ⟨⟨_, rfl⟩, rfl⟩

/-- Replies whose cubes are all 1, with the twenty values v of ρ. -/
def replies (v : List Fq) : List (List Fq) := [.replicate 5635 0, .replicate 5635 0, .replicate 5635 1 ++ v, .replicate 1536 0]
theorem replies_fit {v : List Fq} (h : v.length = 20) : RepliesFit (replies v) := by
  simp only [RepliesFit, replies, List.map_cons, List.map_nil, List.length_replicate, List.length_append, h]
theorem factors_ones {n : ℕ} (h : 5632 ≤ n) : ∃ f, factors (.replicate n 1) = .ok f := by
  refine ⟨_, if_pos ⟨?_, fun x m => ?_⟩⟩
  · rw [List.filter_eq_self.2 fun x m => ?_, List.length_take, List.length_zipIdx, List.length_replicate]
    · exact min_eq_left h
    · rw [List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx m)]; simp
  · rw [List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 (List.mem_of_mem_take m)).1), one_pow]
theorem derived {v : List Fq} (h : v.length = 20) (b) : ∃ f, env.derive list b (replies v) = .ok f ∧ f.ρ = rhoOf v := by
  obtain ⟨f, e⟩ := factors_ones (n := 5635) (by norm_num)
  have t : (replies v)[2]!.take 5635 = .replicate 5635 1 := List.take_left' List.length_replicate
  have d : (replies v)[2]!.drop 5635 = v := List.drop_left' List.length_replicate
  simp only [Setting.derive, replies_fit h, not_true, if_false, t, d, e]
  exact ⟨_, rfl, rfl⟩

/-- A repair ends the party, with three final signatures. -/
theorem repaired (sk σ : Bytes) {v : List Fq} (h : v.length = 20) :
    let y := env.onRepair (fresh sk σ) list deals [] (replies v) (sigs [1, 2]) (sigs [0, 1, 2])
    (∃ r, y.1 = .ok r) ∧ ∃ f ∈ y.2.final, f.ρ = rhoOf v ∧ ∃ l ∈ y.2.disk.last, l.finals = sigs [0, 1, 2] := by
  have e : ¬ env.Elsewhere (fresh sk σ) (env.lambda list) := by simp [Setting.Elsewhere, fresh, Disk.start]
  have g : (env.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list deals []
    (fresh sk σ).prior).stop list (fresh sk σ).disk.me = none := gathered σ
  obtain ⟨f, d, r⟩ := derived h (env.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list deals []
    (fresh sk σ).prior).held
  have a (x) : env.Enough 3 "commit" x (sigs [0, 1, 2]) := enough _ _ (by simp) (by simp) le_rfl
  have c (x) : env.Enough 2 "final" x (sigs [1, 2]) := enough _ _ (by simp) (by simp) le_rfl
  simp only [Setting.onRepair, valid_list, replies_fit h, e, a, c, g, d, not_true, and_self, if_false, Setting.ending, sig_eq]
  rw [if_neg (by simp [Party.keep, fresh])]
  refine ⟨⟨_, rfl⟩, f, rfl, r, _, rfl, ?_⟩
  simp [Setting.addFinals, sigs, Party.keep, fresh, Disk.start]
/-- A last delivery notes the end of a party that holds three final signatures. -/
theorem noted (t : RoundTrips) {p : Party} {f l} (hf : p.final = some f) (hl : p.disk.last = some l) (h : l.finals.length = 3)
    (e : Expands f.ρ) : let y := env.finish p (Delivery.bytes ⟨[], [], true⟩)
    y.1 = .ok () ∧ (env.stored y.2).isSome := by
  have r : Delivery.read.all (unstamped (Delivery.bytes ⟨[], [], true⟩)) = some ⟨[], [], true⟩ := by
    have := t.delivery ⟨[], [], true⟩ ⟨⟨by simp, by simp⟩, by simp, by simp⟩ []
    rw [List.append_nil] at this
    rw [t.stamps.2.2 _ ⟨⟨by simp, by simp⟩, by simp, by simp⟩]
    simp [Reads.all, this]
  simp only [Setting.finish, r, hf, hl, Setting.addFinals, List.foldl_nil, h, lt_irrefl, if_false, not_true, false_and]
  simp [Setting.stored, hf, e]

/-! ## The two requests are whole -/

theorem header_whole {i : ℕ} (h : i < 4) : (header i).Whole :=
  ⟨⟨h, by simp [header], zeros_length _⟩, Nat.zero_lt_succ _, by simp [header, four], by simp [header, four, Each],
    table_at i h, by simp [header, Each]⟩
theorem list_whole : list.Whole := ⟨by simp [list], by simp [list, header_whole]⟩
theorem deals_whole : Deals deals :=
  ⟨by simp [deals], by simp [deals, header_whole, Item.Whole, Item.Fits, item]⟩
theorem sigs_fit {l : List ℕ} (h : ∀ i ∈ l, i < 4) (n : l.length ≤ 4) : (sigs l).Fits :=
  ⟨by simpa [sigs] using n, fun y m => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; exact ⟨h i hi, zeros_length _⟩⟩
def listing : Request := .one (.list list deals [] [])
def repairing (v : List Fq) : Request := .one (.repair list deals [] (replies v) (sigs [1, 2]) (sigs [0, 1, 2]))
theorem listing_whole : listing.Whole := ⟨list_whole, deals_whole, by simp [UpTo], by simp [UpTo]⟩
theorem repairing_whole {v : List Fq} (h : v.length = 20) : (repairing v).Whole := by
  refine ⟨list_whole, deals_whole, by simp [UpTo], ⟨rfl, fun x m => ?_⟩, sigs_fit (by simp) (by simp), sigs_fit (by simp) (by simp)⟩
  have : x.length ∈ (replies v).map (·.length) := List.mem_map_of_mem m
  rw [replies_fit h] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  unfold Vector14; omega

end Refine.StatelessKeygen.Witness
