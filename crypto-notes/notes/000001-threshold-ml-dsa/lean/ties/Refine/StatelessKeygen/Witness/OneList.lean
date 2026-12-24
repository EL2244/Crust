import Refine.StatelessKeygen.Witness.PartBText
import Refine.StatelessKeygen.Proof.OneList
import Refine.StatelessKeygen.Proof.RoundTrip
/-!
# One list gets its commits, and a wiped disk gives two

The calls are the constant ones, apart from the digest of a list, which shows the number of its dealers. Party 3 is corrupt, each
signature verifies, and two of the three commits are honest. Apart from the wipe these runs have no restart, loss or new draw, and no party writes commits.
-/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical Function
open Refine.Stateless (ascii)

/-- **The premises of OneList are met** in a run that ends with three commits, and **with a wiped disk that is not reported the claim
fails**, under the same calls. -/
def ListsMet : Prop := ∃ (C : Calls) (u : Purpose) (sk : ℕ → Bytes), (∀ j < 4, C.Sound j u (sk j)) ∧
  (∃ w Λ, Runs C u sk 3 False w ∧ (C.env u).Quorum 3 w.signed Λ) ∧
  ∃ w Λ Λ', Runs C u sk 3 True w ∧ (C.env u).Quorum 3 w.signed Λ ∧ (C.env u).Quorum 3 w.signed Λ' ∧ Λ ≠ Λ'

namespace Listing
def calls' : Calls := { calls with view := fun _ p x _ => if p = ascii "list" then .ofNat 256 x.length else 0 }
abbrev env' : Setting := calls'.env purpose
theorem Gat' (v) (p : String) (x) (h : ascii p ≠ ascii "list" := by decide +kernel) : calls'.Gat v p x = zeros 64 := by
  simp only [Calls.Gat, calls', if_neg h]; exact ofFn_zero 64
theorem G' (p : String) (x) (h : ascii p ≠ ascii "list" := by decide +kernel) : env'.G p x = zeros 64 := Gat' _ p x h
theorem pi : env'.π = zeros 64 := Gat' _ "purpose" _
theorem signed' (i k x s) : env'.Signed i k x s ↔ i < 4 := by simp [Setting.Signed, Calls.env, calls', calls]
theorem entry' (i l b) : env'.entry i l b = zeros 64 := G' "table-entry" _
def dealers (n : ℕ) : Listed := (List.range n).map header
def itemFor (j : ℕ) : Item := ⟨j, zeros 64, zeros 1568, zeros 96⟩
def dealt (n j : ℕ) : List (Header × Item) := ((List.range n).filter (· ≠ j)).map fun i => (header i, itemFor j)
theorem lambda' (L : Listed) : env'.lambda L = .ofFn fun _ : Fin 64 => .ofNat 256 (68 + 68 * L.length) := by
  have t : (L.flatMap fun h => n4 h.src ++ env'.tableHash h.src h.table).length = 68 * L.length := by
    induction L with
    | nil => rfl
    | cons h L ih => rw [List.flatMap_cons, List.length_append, ih, Setting.tableHash, G' "table"]; simp; omega
  rw [Setting.lambda, Calls.G, Calls.Gat]
  congr 1; funext _
  show ite (ascii "list" = ascii "list") (Fin.ofNat 256 (List.length _)) 0 = _
  rw [if_pos rfl, List.length_append, List.length_append, t, pi]; simp
theorem apart_lists : env'.lambda (dealers 2) ≠ env'.lambda (dealers 3) := fun e => by
  rw [lambda', lambda'] at e
  exact absurd (congrFun (List.ofFn_injective e) 0) (by decide)
theorem valid' {i : ℕ} (h : i < 4) : env'.ValidHeader (header i) :=
  ⟨Nat.zero_lt_succ _, table_at i h, (by decide : 1 < 4), (signed' ..).2 h⟩
theorem mem_dealers {n : ℕ} {h : Header} (m : h ∈ dealers n) : ∃ i < n, header i = h := by simpa [dealers] using m
theorem validList {n : ℕ} (h : n = 2 ∨ n = 3) : env'.ValidList (dealers n) := by
  refine ⟨by simp [dealers]; omega, by simp [dealers]; omega, fun g m => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_dealers m; exact valid' (by omega)
  · rcases h with rfl | rfl <;> simp [dealers, header, List.range_succ]
theorem meets' {n i l : ℕ} (hi : i < n) (hl : l < 4) (b) : env'.Meets (dealers n) (i, l) b :=
  ⟨header i, List.mem_map_of_mem (List.mem_range.2 hi), rfl, by rw [entry', table_at _ hl]⟩
theorem takes {n i j : ℕ} (hi : i < n) (h4 : i < 4) (ne : i ≠ j) (σ f) : ∃ b, (env'.takeDeal σ j 0 (dealers n) f (header i, itemFor j)).held =
    f.held.putAll ((others i j).map (i, ·)) b ∧ (env'.takeDeal σ j 0 (dealers n) f (header i, itemFor j)).complaint = f.complaint := by
  obtain ⟨b, e, l⟩ : ∃ b, env'.openDeal σ j 0 (header i) (itemFor j) = some b ∧ b.length = 96 :=
    ⟨_, if_pos ⟨⟨ne, rfl, (G' "kem-key" _).symm⟩, valid' h4, by rw [Calls.itemHash, G' "item"]; simp [header]⟩, by simp [itemFor]⟩
  have u : Under (dealers n) (header i) := ⟨header i, List.mem_map_of_mem (List.mem_range.2 hi), rfl, rfl⟩
  have t : env'.TrueDeal (header i) j b := ⟨l, fun x m => by
    have := List.fst_mem_of_mem_zipIdx m
    simp only [others, List.mem_filter, List.mem_range] at this
    rw [entry', table_at _ this.1]⟩
  exact ⟨b, by simp only [Setting.takeDeal, e, l, u, t, if_true, not_true, if_false]; exact ⟨rfl, trivial⟩⟩
theorem gathers {n j : ℕ} (h : (n, j) ∈ [(2, 0), (2, 1), (3, 1), (3, 2)]) (σ) :
    (env'.gather σ j 0 (dealers n) (dealt n j) [] []).stop (dealers n) j = none := by
  have m {i l : ℕ} (hi : i < n) (hl : l < 4) (b) := meets' hi hl b
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨b, e, c⟩ := takes (n := 2) (i := 1) (j := 0) (by omega) (by omega) (by omega) σ ⟨env'.ownBytes σ 0 (dealers 2), fun _ => none, none⟩
    have d : dealt 2 0 = [(header 1, itemFor 0)] := rfl
    have nd : needed (dealers 2) 0 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] := by decide
    have o : (others 1 0).map (1, ·) = [(1, 2), (1, 3)] := by decide
    simp [Setting.gather, d, Found.stop, lacking, e, c, nd, o, Held.putAll, Held.put, Setting.ownBytes, m]
  · obtain ⟨b, e, c⟩ := takes (n := 2) (i := 0) (j := 1) (by omega) (by omega) (by omega) σ ⟨env'.ownBytes σ 1 (dealers 2), fun _ => none, none⟩
    have d : dealt 2 1 = [(header 0, itemFor 1)] := rfl
    have nd : needed (dealers 2) 1 = [(0, 2), (0, 3), (1, 0), (1, 2), (1, 3)] := by decide
    have o : (others 0 1).map (0, ·) = [(0, 2), (0, 3)] := by decide
    simp [Setting.gather, d, Found.stop, lacking, e, c, nd, o, Held.putAll, Held.put, Setting.ownBytes, m]
  · obtain ⟨b, e, c⟩ := takes (n := 3) (i := 0) (j := 1) (by omega) (by omega) (by omega) σ ⟨env'.ownBytes σ 1 (dealers 3), fun _ => none, none⟩
    obtain ⟨b', e', c'⟩ := takes (n := 3) (i := 2) (j := 1) (by omega) (by omega) (by omega) σ
      (env'.takeDeal σ 1 0 (dealers 3) ⟨env'.ownBytes σ 1 (dealers 3), fun _ => none, none⟩ (header 0, itemFor 1))
    have d : dealt 3 1 = [(header 0, itemFor 1), (header 2, itemFor 1)] := rfl
    have nd : needed (dealers 3) 1 = [(0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 3)] := by decide
    have o : (others 0 1).map (0, ·) = [(0, 2), (0, 3)] := by decide
    have o' : (others 2 1).map (2, ·) = [(2, 0), (2, 3)] := by decide
    simp [Setting.gather, d, Found.stop, lacking, e, c, e', c', nd, o, o', Held.putAll, Held.put, Setting.ownBytes, m]
  · obtain ⟨b, e, c⟩ := takes (n := 3) (i := 0) (j := 2) (by omega) (by omega) (by omega) σ ⟨env'.ownBytes σ 2 (dealers 3), fun _ => none, none⟩
    obtain ⟨b', e', c'⟩ := takes (n := 3) (i := 1) (j := 2) (by omega) (by omega) (by omega) σ
      (env'.takeDeal σ 2 0 (dealers 3) ⟨env'.ownBytes σ 2 (dealers 3), fun _ => none, none⟩ (header 0, itemFor 2))
    have d : dealt 3 2 = [(header 0, itemFor 2), (header 1, itemFor 2)] := rfl
    have nd : needed (dealers 3) 2 = [(0, 1), (0, 3), (1, 0), (1, 3), (2, 0), (2, 1), (2, 3)] := by decide
    have o : (others 0 2).map (0, ·) = [(0, 1), (0, 3)] := by decide
    have o' : (others 1 2).map (1, ·) = [(1, 0), (1, 3)] := by decide
    simp [Setting.gather, d, Found.stop, lacking, e, c, e', c', nd, o, o', Held.putAll, Held.put, Setting.ownBytes, m]

def blank (j : ℕ) : Party := ⟨[], .start 1 (zeros 64) j 0 false (zeros 64), fun _ => [], none, none⟩
theorem drawn' {j : ℕ} (h : j < 4) : calls'.drawn j purpose [] 0 [] = .ok (blank j) := by
  have e : calls'.digest purpose = zeros 64 := pi
  have g : calls'.purposeSeed [] (zeros 64) 0 [] = zeros 64 := G' "purpose-seed" _
  rw [Calls.drawn, Calls.on, if_pos ⟨h, serves_purpose, rfl, rfl, rfl, rfl⟩, e, g]; rfl
theorem enough' {l : List ℕ} (k x) (h : ∀ i ∈ l, i < 4) (d : l.Nodup) (hn : 3 ≤ l.length) : env'.Enough 3 k x (sigs l) :=
  ⟨(enough k x h d hn).1, by simpa only [signed', signed_iff] using (enough k x h d hn).2⟩
def certificate : Certificate := ⟨sigs [0, 1, 2], zeros 1952, zeros 3309⟩
/-- A new party names a coordinator, accepts the list and commits to it. -/
theorem commits {wipes w n j} (h : (n, j) ∈ [(2, 0), (2, 1), (3, 1), (3, 2)]) (r : Runs calls' purpose (fun _ => []) 3 wipes w)
    (b : w.party j = blank j) : ∃ w', Runs calls' purpose (fun _ => []) 3 wipes w' ∧
      w'.signed = (j, env'.lambda (dealers n)) :: w.signed ∧ ∀ i ≠ j, w'.party i = w.party i := by
  have hj : j < 3 ∧ (n = 2 ∨ n = 3) := by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
  let p₁ : Party := { blank j with disk.named := [zeros 64] }
  have r₁ := r.other (j := j) (x := zeros 1952) (p := p₁) (by omega) (by omega) (.inr (by
    rw [b]; simp [Setting.nameCoordinator, blank, Disk.start, p₁, Calls.env, calls', calls]))
  have fit (k) : Fit k [] := ⟨by simp, by simp⟩
  obtain ⟨s, o, p₂, v, e₂, hv, hl, d₂⟩ : ∃ s o p v, env'.step p₁ (.list (dealers n) (dealt n j) [] []) = (.ok (.accept s o), p) ∧
      p.view = some v ∧ v.list = dealers n ∧ p.disk = { p₁.disk with parts := p.disk.parts } := by
    have g : (env'.gather p₁.disk.σ p₁.disk.me p₁.disk.draw (dealers n) (dealt n j) [] p₁.prior).stop (dealers n) p₁.disk.me = none :=
      gathers h _
    have el : ¬ env'.Elsewhere p₁ (env'.lambda (dealers n)) := by simp [Setting.Elsewhere, p₁, blank, Disk.start]
    have ban : ¬ p₁.Banned := by simp [Party.Banned, p₁, blank, Disk.start]
    simp only [Setting.step, Setting.onList, validList hj.2, fit, el, ban, g, not_true, and_false, if_false]
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have w₂ : (Request.one (.list (dealers n) (dealt n j) [] [])).Whole := by
    refine ⟨⟨by simp [dealers]; omega, fun g m => ?_⟩, ⟨?_, fun g m => ?_⟩, by simp [UpTo], by simp [UpTo]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_dealers m; exact header_whole (by omega)
    · rw [dealt, List.length_map]; exact (List.length_filter_le ..).trans (by simp; omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
      have := List.mem_range.1 (List.mem_filter.1 hi).1
      exact ⟨header_whole (by omega), by simp [Item.Whole, Item.Fits, itemFor]; omega⟩
  have r₂ := r₁.answer (j := j) (y := (.ok (.accept s o), p₂)) (by omega) (by omega) (roundTrips_hold.request _ w₂)
    (by simp only [update_self]; exact e₂.symm) (by rw [d₂]; nofun)
  obtain ⟨s', o', p₃, v', e₃, hv', hl', d₃⟩ : ∃ s o p v, env'.step p₂ (.commit (some certificate) nothing []) = (.ok (.commit (some s) o), p) ∧
      p.view = some v ∧ v.list = dealers n ∧ p.disk.commits = none := by
    have el : ¬ env'.Elsewhere p₂ (env'.lambda v.list) := by rw [Setting.Elsewhere, d₂]; nofun
    have ban : ¬ p₂.Banned := by rw [Party.Banned, d₂]; simp [p₁, blank, Disk.start]
    have ce : env'.Certifies p₂.disk.named (env'.lambda v.list) certificate :=
      ⟨by rw [d₂]; exact List.mem_singleton.2 rfl, rfl, enough' _ _ (by simp) (by simp) le_rfl⟩
    have l : nothing.length = 5635 := List.length_replicate
    have mk : p₂.disk.mark = none := by rw [d₂]; rfl
    simp only [Setting.step, Setting.onCommit, Setting.onView, hv, el, ban, l, fit, mk, Option.mem_def, Option.some.injEq, exists_eq_left', ce,
      not_true, or_self, if_false, ne_eq, Option.map_some, Option.none_or, if_true]
    exact ⟨_, _, _, _, rfl, rfl, by split_ifs <;> exact hl, by rw [d₂]; rfl⟩
  have w₃ : (Request.one (.commit (some certificate) nothing [])).Whole :=
    ⟨by rintro _ ⟨⟩; exact ⟨sigs_fit (by simp) (by simp), zeros_length _, zeros_length _⟩,
      by rw [Vector14, nothing, List.length_replicate]; norm_num, by simp [UpTo]⟩
  have r₃ := r₂.answer (j := j) (y := (.ok (.commit (some s') o'), p₃)) (by omega) (by omega) (roundTrips_hold.request _ w₃)
    (by simp only [update_self]; exact e₃.symm) (by rw [d₃]; nofun)
  exact ⟨_, r₃, by simp [Setting.committed, hv', hl'], fun i ne => by simp [update_of_ne ne]⟩
theorem quorum {log Λ i k} (a : (i, Λ) ∈ log) (b : (k, Λ) ∈ log) (h : i < k ∧ k < 3) : env'.Quorum 3 log Λ :=
  ⟨sigs [i, k, 3], enough' _ _ (by simp; omega) (by simp; omega) le_rfl, fun x m n _ => by
    simp only [sigs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [a, b, (n rfl).elim]⟩
theorem begun (wipes) : ∃ w, Runs calls' purpose (fun _ => []) 3 wipes w ∧ w.party 2 = blank 2 ∧
    (0, env'.lambda (dealers 2)) ∈ w.signed ∧ (1, env'.lambda (dealers 2)) ∈ w.signed := by
  obtain ⟨w₁, r₁, s₁, k₁⟩ := commits (wipes := wipes) (n := 2) (j := 0) (by simp) (.start (party := blank) fun j h _ => ⟨[], drawn' h⟩) rfl
  obtain ⟨w₂, r₂, s₂, k₂⟩ := commits (n := 2) (j := 1) (by simp) r₁ (k₁ 1 (by omega))
  exact ⟨w₂, r₂, (k₂ 2 (by omega)).trans (k₁ 2 (by omega)), by simp [s₂, s₁], by simp [s₂]⟩
end Listing

open Listing in
theorem listsMet : ListsMet := by
  refine ⟨calls', purpose, fun _ => [], fun _ _ => ⟨by decide, fun _ _ => zeros_length _, fun _ _ e => by cases e; exact ⟨zeros_length _, rfl⟩⟩, ?_, ?_⟩
  · obtain ⟨w, r, -, a, b⟩ := begun False
    exact ⟨w, _, r, quorum a b (by omega)⟩
  · obtain ⟨w, r, k, a, b⟩ := begun True
    obtain ⟨w₁, r₁, s₁, k₁⟩ := commits (n := 3) (j := 1) (by simp) (.wiped (j := 1) trivial r (by omega) (by omega) (drawn' (by omega))) (by simp)
    obtain ⟨w₂, r₂, s₂, -⟩ := commits (n := 3) (j := 2) (by simp) r₁ ((k₁ 2 (by omega)).trans (by simpa using k))
    exact ⟨w₂, _, _, r₂, quorum (i := 0) (k := 1) (by simp [s₂, s₁, a]) (by simp [s₂, s₁, b]) (by omega),
      quorum (i := 1) (k := 2) (by simp [s₂, s₁]) (by simp [s₂]) (by omega), apart_lists⟩

end Refine.StatelessKeygen.Witness
