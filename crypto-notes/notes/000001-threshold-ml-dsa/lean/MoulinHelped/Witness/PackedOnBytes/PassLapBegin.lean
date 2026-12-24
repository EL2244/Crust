import MoulinHelped.Witness.PackedOnBytes.PassLapDefs
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' Keys rosterOf)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (yOf)
open MoulinHelped.Approvals (Does keyOf)
variable {g : Oracles} {h : Bytes → Dig} {L : Low2 R5.Below g h}

def begunRun (key : KeyInfo) (j : Sit) : PrepRun Tri :=
  ⟨j, ⟨tP key, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], ((tP key).plan.party (tP key) j).cont, none⟩
def Fresh (L : Low2 R5.Below g h) (key : KeyInfo) (parts : List Bytes) (keys : Sit → ℕ) (j : Sit) (l : Link Tri) (m : R5.Below) : Prop :=
  l.party = j ∧ l.task = tP key ∧ l.parts = parts ∧ l.runBelow = .inl (cP j) ∧ l.first = cP j ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧
  l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧ l.keys = keys ∧
  l.seeds.length = (if j ∈ (tP key).rounders then (tP key).candidates else 0) ∧ ∀ x ∈ l.seeds, L.named m x
structure Started (L : Low2 R5.Below g h) (key : KeyInfo) (parts : List Bytes) (keys : Sit → Sit → ℕ) (w₀ : Wires Tri)
    (z₀ : GameState Tri) (n : ℕ) (w : Wires Tri) (m : R5.Below) : Prop where
  wire : w.pk = w₀.pk ∧ w.committees = w₀.committees ∧ w.stored = w₀.stored ∧ w.links.length = 5 + n
  links : ∀ j : Sit, j.val < n → ∃ l, w.links[cP j]? = some l ∧ Fresh L key parts (keys j) j l m
  core : (L.core m).2 = z₀.2 ∧ (L.core m).1.tables = z₀.1.tables ∧ (L.core m).1.runs.length = 5 + n ∧
    (L.core m).1.runs.take 5 = z₀.1.runs ∧ ∀ j : Sit, j.val < n → (L.core m).1.runs[cP j]? = some (begunRun key j)

theorem tP_ok {key : KeyInfo} (home : key.committee = 0) : (tP key).Ok := by
  have := packed_ok home
  rwa [packedOn, R5.tri_on_zero] at this
theorem leads_zero {key : KeyInfo} {j : Sit} (u : (tP key).IsLeader j) : j.val = 0 := by
  have u' : (tP key).holders.min = some j := by simpa [Task.IsLeader, Task.parties, show Tri.corrupt = ∅ from rfl] using u
  have h0 : (⟨0, by decide⟩ : Sit) ∈ (tP key).holders :=
    Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_univ _, by decide⟩)
  have := Finset.min_le_of_eq h0 u'
  exact Nat.le_zero.1 this

theorem start_one (Sts : PkStarts) {key : KeyInfo} {name : Bytes}
    {keys : Sit → Sit → ℕ} {w₀ : Wires Tri} {z₀ : GameState Tri} (home : key.committee = 0) (hn₀ : name.length = 64)
    (hk : Keys w₀.pk) (hro : w₀.committees = [(0, rosterOf w₀.pk, yOf h w₀.pk)])
    (hfind : ∀ j : Sit, w₀.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) =
      some (j, name, key, keys j))
    (hz : (∀ a ∈ z₀.1.runs, a.transcript.task = .keygen 0) ∧ z₀.1.runs.length = 5) (hsh : ∀ j : Sit, ∃ v, (j, key, v) ∈ z₀.2.stored)
    {n : ℕ} (hn : n < 5) {w : Wires Tri} {m : R5.Below}
    (S₀ : Started L key (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)) keys w₀ z₀ n w m) :
    ∃ y w' m', L.Makes (.start ⟨n, hn⟩ (encode (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)))) (w, m) (some y) (w', m') ∧
      Started L key (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)) keys w₀ z₀ (n + 1) w' m' := by
  set j : Sit := ⟨n, hn⟩
  obtain ⟨⟨e1, e2, e3, e4⟩, lk, ⟨c1, c2, c3, c4, c5⟩⟩ := S₀
  have share : ((L.core m).2.share (tP key) j).isSome := by
    rw [c1]
    obtain ⟨v, hv⟩ := hsh j
    simp only [State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have st : (L.core m).1.Starts j (tP key) ((L.core m).2.share (tP key) j).isSome := by
    refine ⟨tP_ok home, by simp [Task.parties, Task.receivers, show Tri.corrupt = ∅ from rfl], by rw [c3]; show 5 + n < 64; omega, share, fun u => ?_⟩
    have j0 := leads_zero u
    have hn0 : n = 0 := j0
    subst hn0
    have runs : (L.core m).1.runs = z₀.1.runs := by
      rw [← c4, List.take_of_length_le (by rw [c3])]
    rw [runs, List.countP_eq_zero.2 fun a ha => by simp [hz.1 a ha, Task.cap]]
    show 0 < Tri.maxBatches; decide
  have ds : Does g (.start j (tP key)) (L.core m) (.sent {}) (World.begun Task.plan (L.core m).1 j (tP key), (L.core m).2) :=
    R5.OnBytes.does_start (o := g) st
  obtain ⟨y, l, s', mk, cs, kp, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ :=
    Sts R5.Below g h L w m j key name (keys j) {} _ (by rw [e1]; exact hk) (by rw [e2, hro, e1]) hn₀ home
      (by rw [e3]; exact hfind j) ds
  rw [e1] at mk f3
  have hc : cP j = w.links.length := by simp [cP, e4, j]
  have hc' : cP j = (L.core m).1.runs.length := by simp [cP, c3, j]
  refine ⟨y, _, s', mk, ⟨⟨rfl, e2, e3, by rw [List.length_append, e4]; rfl⟩, fun i hi => ?_, ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩⟩⟩
  · by_cases e : i.val = n
    · obtain rfl : i = j := Fin.ext e
      refine ⟨l, by rw [hc]; simp, f1, f2, f3, by rw [f4, hc'], by rw [f5, hc'], f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
    · obtain ⟨x, hx, fx⟩ := lk i (by omega)
      refine ⟨x, by rw [List.getElem?_append_left (by rw [e4]; simp [cP]; omega)]; exact hx, ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := fx
      exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, fun x m => kp.2 _ (g14 x m)⟩
  · rw [cs]; exact c1
  · rw [cs]; exact c2
  · rw [cs]; simp [World.begun, c3]; omega
  · rw [cs, World.begun, List.take_append_of_le_length (by rw [c3]; omega)]; exact c4
  · rw [cs]
    by_cases e : i.val = n
    · obtain rfl : i = j := Fin.ext e
      rw [hc']; simp [World.begun, begunRun]
    · rw [World.begun, List.getElem?_append_left (by rw [c3]; simp [cP]; omega)]; exact c5 i (by omega)
theorem starts_all (Sts : PkStarts) {tab : Wit.Tab kit} (snd : R5.OnBytes.Sound tab L.toLow) {key : KeyInfo} {name : Bytes}
    {keys : Sit → Sit → ℕ} {w₀ : Wires Tri} {z₀ : GameState Tri} (home : key.committee = 0) (hn₀ : name.length = 64)
    (hk : Keys w₀.pk) (hro : w₀.committees = [(0, rosterOf w₀.pk, yOf h w₀.pk)])
    (hfind : ∀ j : Sit, w₀.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) =
      some (j, name, key, keys j))
    (hz : (∀ a ∈ z₀.1.runs, a.transcript.task = .keygen 0) ∧ z₀.1.runs.length = 5) (hsh : ∀ j : Sit, ∃ v, (j, key, v) ∈ z₀.2.stored)
    {s₀ : Wit.St kit} {m₀ : R5.Below} {l₀} (S₀ : Started L key (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)) keys w₀ z₀ 0 w₀ m₀)
    (p₀ : Wit.Path kit tab s₀ l₀ ((w₀, m₀.1), m₀.2)) :
    ∃ w m l, Started L key (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)) keys w₀ z₀ 5 w m ∧
      Wit.Path kit tab s₀ l ((w, m.1), m.2) := by
  have key' : ∀ n ≤ 5, ∃ w m l, Started L key (packParts (yOf h w₀.pk) name (Approvals.keyOf g h key.rho key.t)) keys w₀ z₀ n w m ∧
      Wit.Path kit tab s₀ l ((w, m.1), m.2) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨w₀, m₀, l₀, S₀, p₀⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, m, l, S₁, p⟩ := ih (by omega)
      obtain ⟨y, w', m', mk, S₂⟩ := start_one Sts home hn₀ hk hro hfind hz hsh (by omega) S₁
      exact ⟨w', m', _, S₂, R5.OnBytes.path_snoc p
        (R5.OnBytes.answers (L := L.toLow) snd (show R5.OnBytes.Plainly (start (G := Tri) _ _) from trivial) mk)⟩
  exact key' 5 le_rfl
end MoulinHelped.ByteMove.PkWit.Pass
