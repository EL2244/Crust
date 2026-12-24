import Refine.MoulinHelped.Join.KeepsOpen
import Refine.MoulinHelped.Join.KeepsTask
import Refine.MoulinHelped.Join.KeepsWin
open Rust MoulinHelped
/-! # A start keeps the tie -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables} {Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop}
  {Signs : Phases G} {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}
variable {j : Party G} {task : Bytes}

theorem given_line (calls : ℕ) : Given (some (_root_.Rust.fixed 64 (arr 64#usize (w.seeds (k.host j))).val)) calls
    (Array.make 2#usize [arr 64#usize (u 0), arr 64#usize (u 1)]).val (lineOf k w j calls u) := by
  refine ⟨rfl, rfl, fun _ e => by cases e; exact (fixed_arr 64#usize _).symm, rfl, fun i hi => ?_⟩
  have : i < 2 := by simpa using hi
  interval_cases i <;> exact (fixed_arr 64#usize _).symm
theorem given_one : Given none 2 [arr 64#usize (u 0)] (lineOf k w j 2 u) := by
  refine ⟨rfl, rfl, nofun, rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  exact (fixed_arr 64#usize _).symm

theorem tied_start' (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (j task) (hn : Free X s j task) : Kept' k X Ready Signs n w t s ch u (.start j task) := by
  unfold Kept'
  show (if _ then _ else _ : _ × World G).1 = _ ∧ Tied k X Ready Signs (n + 1) (if _ then _ else _ : _ × World G).2 _ _
  by_cases ad : w.count.Admits k j task
  swap
  · have e : relayAt k X ch (.start j task) t s ⟨List.ofFn u, 0⟩ = ((none, t), s, ⟨List.ofFn u, 0⟩) := by
      obtain ⟨a, b⟩ := t
      obtain rfl : a = w.count := T.count
      unfold relayAt; simp only [relayed, if_neg ad]; rfl
    rw [e, if_neg ad]; exact ⟨rfl, T.more⟩
  rw [if_pos ad]
  have short := ad.2.1
  have sl := bytes_of_slice E.bits short
  have ok := E.ok.1
  have seed : _root_.Rust.fixed 64 (arr 64#usize (w.seeds (k.host j))).val = w.seeds (k.host j) := fixed_arr 64#usize _
  have own {ρ y c} (m : (ρ, y, c) ∈ w.committees) (h : G.committee j = ρ) : keyIn y j = ownKey X (arr 64#usize (w.seeds (k.host j))) := by
    rw [ownKey, seed, E.kem]; exact (T.formed _ m).2 j (mem_on.2 h) ad.1
  let y₀ := relayAt k X ch (.start j task) t s ⟨List.ofFn u, 0⟩
  let Goal (z : Option Bytes × World G) := z.1 = y₀.1.1 ∧ Tied k X Ready Signs (n + 1) z.2 y₀.1.2 y₀.2.1
  -- where the caller finds no task that the game takes, both refuse
  have no (h : ∀ ρ y c, w.named X (part task 3) = some (ρ, y, c) → ¬ ((part task 1 = [1] ∧ part task 5 = [] ∧ Bears X j task y [] (.keygen ρ)) ∨
      ∃ r, heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r ∧ part task 1 ≠ [1] ∧
        ((part task 1 ≠ [3] ∧ ∃ S K, Bears X j task y [] (.batch S r.2.2.1 K)) ∨
        part task 1 = [3] ∧ ∃ S ρ' y' c', w.named X (part task 6) = some (ρ', y', c') ∧ Bears X j task y y' (.reshare S r.2.2.1 ρ')))) :
      Goal (none, w.counted j task) :=
    have := T.refused (ch := ch) ad (fun _ _ _ a b => let ⟨ρ, y, c, d, e⟩ := T.taken a b.1 b.2; h ρ y c d e) ⟨List.ofFn u, 0⟩
    ⟨this.1.symm, this.2⟩
  have refuses {σ : Type} {r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)} (hr : WP.spec r (· = .Err .Task)) {f}
      (hf : f (.Err .Task) = (none, w.counted j task)) (g : Goal (none, w.counted j task)) : Goal ((w.counted j task).after r f) := by
    obtain ⟨v, rfl, e⟩ := (w.counted j task).after_spec hr f
    rwa [e, hf]
  show Goal ((w.counted j task).start k X j task fun i => arr _ (u i))
  unfold World.start
  dsimp only
  rcases hρ : w.named X (part task 3) with _ | ⟨ρ, y, c⟩ <;> erw [hρ] <;> dsimp only
  · exact no fun _ _ _ e => by rw [hρ] at e; cases e
  have no' (h : ¬ ((part task 1 = [1] ∧ part task 5 = [] ∧ Bears X j task y [] (.keygen ρ)) ∨
      ∃ r, heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r ∧ part task 1 ≠ [1] ∧
        ((part task 1 ≠ [3] ∧ ∃ S K, Bears X j task y [] (.batch S r.2.2.1 K)) ∨
        part task 1 = [3] ∧ ∃ S ρ' y' c', w.named X (part task 6) = some (ρ', y', c') ∧ Bears X j task y y' (.reshare S r.2.2.1 ρ')))) :=
    no fun _ _ _ e => by rw [hρ] at e; cases e; exact h
  have m := (named_mem hρ).1
  have cm := (T.formed _ m).1
  by_cases k1 : part task 1 = [1]
  · rw [if_pos k1]
    by_cases hj : G.committee j = ρ
    swap
    · rw [if_neg hj]
      exact no' fun h => h.elim (fun h => hj (mem_on.1 (by simpa [Task.parties, Task.receivers] using h.2.2.2.1))) fun ⟨_, _, a, _⟩ => a k1
    rw [if_pos hj]
    obtain ⟨yes, nay⟩ := E.keygen c ρ y (arr 64#usize (w.seeds (k.host j))) cm
    by_cases e : task = encode (taskParts X y [] [] (.keygen ρ : MoulinHelped.Task G))
    swap
    · exact refuses (nay _ _ (.inl (sl.symm ▸ e))) rfl (no' fun h => h.elim (fun h => e h.2.2.2.2) fun ⟨_, _, a, _⟩ => a k1)
    obtain ⟨At, st, rounds, conf⟩ := yes j (mem_on.2 hj) (own m hj)
    have b : Bears X j task y [] (.keygen ρ : MoulinHelped.Task G) := ⟨⟨subset_rfl, cm.2.2.1, (E.c32 cm.2.2.1).2.1, trivial⟩, mem_union_left _ (mem_on.2 hj), e⟩
    have := st (slice task) _ _ (sl.trans e) (given_line (k := k) (w := w) (j := j) (u := u) 0)
    rw [keyRun_eq] at this
    rw [seed] at rounds conf
    refine T.opens E hn ad (d := { hostKey := keyIn y }) ⟨T.tests_make ok short hρ b, b.1, b.2.1, iff_of_true (.inl k1) rfl,
      by simp [Leads, Task.IsLeader, Task.cap, Task.parties, k1, hj], fun _ i hi => ⟨y, c, ?_, rfl⟩, fun _ _ _ _ _ h => absurd rfl (h ρ)⟩
      (key_seam X.K ρ) rfl (by rw [firstCall, if_pos (.inl k1)]; exact this) (fun _ => trivial) (fun l a b' _ => ⟨b' ▸ b.decode short, by rw [a, hj]; exact ⟨rfl, k1⟩⟩)
      fun w' s' c' x g r gr a _ F => ⟨rfl, At, _, Makes.grow gr ⟨_, _, rounds, conf, fun z v h => ⟨z, rfl, y, c, hj ▸ m, fun key p1 p2 p3 =>
        h.renumber (p1.trans hj) p2 p3⟩, nofun⟩, a, trivial, F⟩
    rw [mem_on.1 (hi.resolve_right (by simp [Task.receivers]))]; exact m
  rw [if_neg k1]
  have none' (h : ∀ r, heldIn s.1.1 j (G.members ρ) ρ (part task 5) = some r → ¬ ((part task 1 ≠ [3] ∧ ∃ S K, Bears X j task y [] (.batch S r.2.2.1 K)) ∨
        part task 1 = [3] ∧ ∃ S ρ' y' c', w.named X (part task 6) = some (ρ', y', c') ∧ Bears X j task y y' (.reshare S r.2.2.1 ρ'))) :=
    no' fun a => a.elim (fun a => k1 a.1) fun ⟨r, a, _, b⟩ => h r a b
  rcases T.held (j := j) (task := task) ρ with ⟨h1, h2⟩ | ⟨⟨z, r, v⟩, mr, h1, h2⟩ <;> unfold World.held at h1 <;> erw [h1] <;> dsimp only
  · exact none' fun r a => by rw [h2] at a; cases a
  obtain ⟨home, party, ko, x, sh, view, share, keys⟩ := T.row mr m h2
  dsimp only at h2 home party ko sh share keys
  have last (h : ¬ ((part task 1 ≠ [3] ∧ ∃ S K, Bears X j task y [] (.batch S r.2.2.1 K)) ∨
        part task 1 = [3] ∧ ∃ S ρ' y' c', w.named X (part task 6) = some (ρ', y', c') ∧ Bears X j task y y' (.reshare S r.2.2.1 ρ'))) :=
    none' fun r' a => by rw [h2] at a; cases a; exact h
  by_cases k3 : part task 1 = [3]
  swap
  · rw [if_pos k3]
    have mem {S K} (b : Bears X j task y [] (.batch S r.2.2.1 K)) : j ∈ S := by simpa [Task.parties, Task.receivers] using b.2.1
    by_cases hj : G.committee j = ρ
    swap
    · rw [if_neg hj]
      exact last fun h => h.elim (fun ⟨_, S, K, b⟩ => hj ((mem_on.1 (b.1.1 (mem b))).trans home)) fun a => k3 a.1
    rw [if_pos hj]
    obtain rfl := party hj
    obtain ⟨⟨At, st, rounds, d1, d2⟩, nay⟩ := E.batch _ _ _ _ _ sh
    rw [view] at st nay
    by_cases e : ∃ S K, Bears X z.party task y [] (.batch S r.2.2.1 K)
    swap
    · exact refuses (nay _ _ fun S K a => e ⟨S, K, a.1, mem_union_left _ a.2.1, sl.symm.trans a.2.2⟩) rfl
        (last fun h => h.elim (fun a => e a.2) fun a => k3 a.1)
    obtain ⟨S, K, b⟩ := e
    have nk : ¬ Keying task := fun a => a.elim k1 k3
    have sub : S ⊆ G.members ρ := home ▸ b.1.1
    have p := part_of (b.decode short)
    have := st S K (slice task) _ _ ⟨b.1, mem b, sl.trans b.2.2⟩ (given_one (k := k) (w := w) (j := z.party) (u := u))
    rw [batchRun_eq] at this
    have sz := (E.sizes (j := z.party) b.1).1
    refine T.opens E hn ad (d := { share := x.share, keys := fun i => x.keys (G.point i) }) ⟨T.tests_batch ok short hρ h2 sz b, b.1, b.2.1,
      iff_of_false nk (by have := b.1.2.2.2.1; show ¬ K.attempts = 0; omega), iff_of_false (fun a => k1 a.1) (by simp [Task.cap]),
      fun a => absurd a (by have := b.1.2.2.2.1; show ¬ K.attempts = 0; omega), fun i _ a _ o _ => keys i (mem_erase.2 ⟨a, sub o⟩)⟩
      (batch_seam X.K _ S _ K) ((if_pos (mem b)).trans share) (by rw [firstCall, if_neg nk]; exact this) (fun _ => trivial)
      (fun l a b' _ => ⟨b' ▸ b.decode short, _, ko, .inr ⟨S, K, .inl a, b.1, nk, ?_⟩⟩)
      fun w' s' c' x g r gr a o F => ⟨nk, o, At, _, a, trivial, F, rounds, d1, d2⟩
    have eS : namedIn (G.committee z.party) (counted (pointsOf S)) = S := hj ▸ named_counted ok sub
    obtain ⟨K, κ, u', P⟩ := K
    have sz : #S ≤ 128 := sz
    have eP : namedIn (G.committee z.party) (counted (P.sort (· ≤ ·))) = (Task.batch S r.2.2.1 ⟨K, κ, u', P⟩ : MoulinHelped.Task G).signers :=
      hj ▸ named_keepers ok sub b.1.2.2.1.2.2
    have p1 := p 1; have p2 := p 2; have p4 := p 4; have p6 := p 6; have p7 := p 7
    unfold World.keepers holdersOf
    dsimp only
    obtain ⟨-, -, -, -, k2, -, ⟨rfl, rfl⟩ | ⟨k4, k5, -, k6⟩⟩ := b.1
    · rw [show part task 1 = [2] from p1, show part task 2 = MoulinHelped.le 1 K from p2, show part task 4 = counted (pointsOf S) from p4,
        show part task 6 = counted (P.sort (· ≤ ·)) from p6, le_one', if_neg (by decide)]
      exact ⟨⟨eP.symm, eS.symm⟩, byte_val (by omega), by simp⟩
    · obtain ⟨κ, rfl⟩ : ∃ a', κ = a' + 1 := ⟨κ - 1, by omega⟩
      rw [show part task 1 = [4] from p1, show part task 2 = MoulinHelped.le 1 K from p2, show part task 4 = counted (pointsOf S) from p4,
        show part task 6 = counted (P.sort (· ≤ ·)) from p6, show part task 7 = MoulinHelped.le 1 (κ + 1) ++ MoulinHelped.le 1 u' from p7, le_one', le_one', le_one', if_pos rfl]
      refine ⟨⟨eP.symm, ?_⟩, byte_val (by omega), by simp⟩
      let N := namedIn (G := G) (G.committee z.party)
      show _ = N (counted (P.sort (· ≤ ·))) ∪ (((N (counted (pointsOf S)) \ N (counted (P.sort (· ≤ ·)))).sort (· ≤ ·)).take
        ((Fin.ofNat 256 u').val - #(N (counted (P.sort (· ≤ ·)))))).toFinset
      simp only [N]
      rw [eS, eP, byte_val (by omega)]; rfl
  rw [if_neg (not_not.2 k3)]
  have ky : Keying task := .inr k3
  rcases hρ' : w.named X (part task 6) with _ | ⟨ρ', y', c'⟩ <;> erw [hρ'] <;> dsimp only
  · exact last fun h => h.elim (fun a => a.1 k3) fun ⟨_, _, _, _, _, a, _⟩ => by rw [hρ'] at a; cases a
  have fin (h : ∀ S, ¬ Bears X j task y y' (.reshare S r.2.2.1 ρ')) :=
    last fun a => a.elim (fun a => a.1 k3) fun ⟨_, S, _, _, _, a, b⟩ => by rw [hρ'] at a; cases a; exact h S b
  by_cases ne : ρ' = ρ
  · rw [if_pos ne]; exact fin fun S b => b.1.2.2.2.1 (ne.trans home.symm)
  rw [if_neg ne]
  have m' := (named_mem hρ').1
  obtain ⟨give, take⟩ := E.reshare c' ρ' y y' r.2.2.1 x.view (arr 64#usize (w.seeds (k.host j))) (T.formed _ m').1 (home ▸ Ne.symm ne)
  rw [view] at give take
  have apart {S} (b : Bears X j task y y' (.reshare S r.2.2.1 ρ')) : X.hashOf "cohort" [y] ≠ X.hashOf "cohort" [y'] := fun e => by
    have := hρ'; rw [← (named_mem hρ').2, ← e, (named_mem hρ).2, hρ] at this; cases this; exact ne rfl
  have opening {S} (b : Bears X j task y y' (.reshare S r.2.2.1 ρ')) (d : Duty G) (hd : d.hostKey = fun i => keyIn (if G.committee i = ρ' then y' else y) i)
      (hk : j ∈ S → ∀ i ∈ S, i ≠ j → s.2.1.pairs.getD (r.2.2.2 i) [] = d.keys i ∧ r.2.2.2 i < s.2.1.pairs.length) :
      Opening k X w s j task (taskParts X y y' (part task 5) (.reshare S r.2.2.1 ρ' : MoulinHelped.Task G)) (.reshare S r.2.2.1 ρ') (if j ∈ S then r.2.2.2 else 0) d := by
    refine ⟨T.tests_reshare ok short hρ h2 hρ' b, b.1, b.2.1, iff_of_true ky rfl, iff_of_false (fun a => k1 a.1) (by simp [Task.cap]),
      fun _ i hi => ?_, fun i _ a o o' _ => by rw [if_pos (show j ∈ S from o)]; exact hk o i o' a⟩
    rw [hd]
    rcases hi with hi | hi
    · have : G.committee i = ρ := (mem_on.1 (b.1.1 hi)).trans home
      exact ⟨y, c, this ▸ m, by simp [this, Ne.symm ne]⟩
    · have : G.committee i = ρ' := mem_on.1 hi
      exact ⟨y', c', this ▸ m', by simp [this]⟩
  have tie {S} (b : Bears X j task y y' (.reshare S r.2.2.1 ρ')) (l : Link G) (a : l.task = .reshare S r.2.2.1 ρ') (b' : l.parts = taskParts X y y' (part task 5) (.reshare S r.2.2.1 ρ' : MoulinHelped.Task G)) (st) :
      TaskTie w s ⟨j, task, some z, st, none⟩ l := ⟨b' ▸ b.decode short, _, ko, .inl ⟨S, ρ', a, k3⟩⟩
  have makes {At} (R : Rounds X (some (_root_.Rust.fixed 64 (arr 64#usize (w.seeds (k.host j))).val)) At
      (fun s x => ∃ s' ∈ s, ShareIs X s' j { r.2.2.1 with committee := ρ' } y' x) (fun s m b (_ : Here G) => s = none ∧ b = Last.last m)
      (fun s y _ => letI := X.ext; moulin_helped.reshare.Reshare.round s y) ∧
      Confirming X (some (_root_.Rust.fixed 64 (arr 64#usize (w.seeds (k.host j))).val)) At (letI := X.ext; moulin_helped.reshare.Reshare.confirm)) :
      Makes k X w j At id (fun s y _ => letI := X.ext; moulin_helped.reshare.Reshare.round s y) (letI := X.ext; moulin_helped.reshare.Reshare.confirm) := by
    rw [seed] at R
    exact ⟨_, _, R.1, R.2, fun _ v ⟨z', a, h⟩ => ⟨z', a, y', c', (show G.committee j = ρ' from h.home) ▸ m', fun key p1 p2 p3 =>
      h.renumber (p1.trans h.home) (p2.trans h.key'.1) (p3.trans h.key'.2)⟩, fun _ _ _ _ a => a⟩
  by_cases hj : G.committee j = ρ
  · rw [if_pos hj]
    obtain rfl := party hj
    obtain ⟨yes, nay⟩ := give _ _ _ sh view
    have old {S} (b : Bears X z.party task y y' (.reshare S r.2.2.1 ρ')) : z.party ∈ S :=
      (mem_union.1 b.2.1).resolve_right fun a => ne ((mem_on.1 a).symm.trans hj)
    by_cases e : ∃ S, Bears X z.party task y y' (.reshare S r.2.2.1 ρ')
    swap
    · exact refuses (nay _ _ (.inr fun S a o => e ⟨S, a.1, mem_union_left _ o, sl.symm.trans a.2.2⟩)) rfl (fin fun S b => e ⟨S, b⟩)
    obtain ⟨S, b⟩ := e
    obtain ⟨At, R, st⟩ := yes (by dsimp only; rw [if_neg (hj ▸ Ne.symm ne)]; exact own m hj)
    have := st S (slice task) _ _ ⟨b.1, apart b, sl.trans b.2.2⟩ (old b) (given_line (k := k) (w := w) (j := z.party) (u := u) 0)
    rw [reshareRun_eq] at this
    refine T.opens E hn ad (opening b _ rfl fun _ i hi a => ?_) (reshare_seam X.K _ S _ ρ') ((if_pos (old b)).trans share)
      (by rw [firstCall, if_pos ky]; exact this) (fun _ => trivial) (tie b) fun w' s' c' x g r gr a _ F => ⟨nofun, ky, At, _, (makes R).grow gr, a, trivial, F⟩
    have : G.committee i = ρ := (mem_on.1 (b.1.1 hi)).trans home
    dsimp only
    rw [if_neg (this ▸ Ne.symm ne)]
    exact keys i (mem_erase.2 ⟨a, mem_on.2 this⟩)
  rw [if_neg hj]
  have out {S} (b : Bears X j task y y' (.reshare S r.2.2.1 ρ')) : j ∉ S := fun a => hj ((mem_on.1 (b.1.1 a)).trans home)
  by_cases hj' : G.committee j = ρ'
  swap
  · rw [if_neg hj']; exact fin fun S b => hj' (mem_on.1 ((mem_union.1 b.2.1).resolve_left (out b)))
  rw [if_pos hj']
  obtain ⟨yes, nay⟩ := take _ (view ▸ sh.shared)
  by_cases e : ∃ S, Bears X j task y y' (.reshare S r.2.2.1 ρ')
  swap
  · exact refuses (nay _ _ (.inr fun S a => e ⟨S, a.1, mem_union_right _ (mem_on.2 hj'), sl.symm.trans a.2.2⟩)) rfl (fin fun S b => e ⟨S, b⟩)
  obtain ⟨S, b⟩ := e
  obtain ⟨At, R, st⟩ := yes j (mem_on.2 hj') (by dsimp only; rw [if_pos hj']; exact own m' hj')
  have := st S (slice task) _ _ ⟨b.1, apart b, sl.trans b.2.2⟩ (given_line (k := k) (w := w) (j := j) (u := u) 0)
  rw [reshareRun_eq] at this
  exact T.opens E hn ad (opening b _ rfl fun a => absurd a (out b)) (reshare_seam X.K { hostKey := fun i => keyIn (if G.committee i = ρ' then y' else y) i } S _ ρ') (if_neg (out b))
    (by rw [firstCall, if_pos ky]; exact this) (fun _ => trivial) (tie b) fun w' s' c' x g r gr a _ F => ⟨nofun, ky, At, _, (makes R).grow gr, a, trivial, F⟩
theorem tied_start (E : Env k X Ready Signs M) (T : Tied k X Ready Signs n w t s) (hn : n < M) (j task) :
    Kept' k X Ready Signs n w t s ch u (.start j task) := tied_start' E T j task (T.free E hn)
end Refine.Helped
