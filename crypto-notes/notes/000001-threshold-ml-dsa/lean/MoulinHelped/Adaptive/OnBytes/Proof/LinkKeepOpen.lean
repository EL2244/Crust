-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepOpen`.
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActRest
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepField
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem ok_keyHash (i : Inv k g s σ) (key : KeyInfo) : Ok k g (keyHash key) s σ fun y s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ KeyHashed σ' key y ∧ y.length = 64 := by
  unfold keyHash
  refine ok_then (ok_idle i trivial) ?_
  rintro A s σ₁ - ⟨rfl, r₁, -⟩
  refine ok_then (ok_hash _ _ r₁.inv) ?_
  rintro im s σ₂ - ⟨rfl, r₂, -, -, l₂⟩
  exact ok_mono (ok_hash _ _ r₂.inv) fun _ _ _ _ u => ⟨u.1, (r₁.trans r₂).trans u.2.1, ⟨im, l₂, u.2.2.2.1⟩, u.2.2.2.2⟩
theorem name_len (F : Firm k g s σ) {x} (m : x ∈ s.stored) : x.2.1.length = 64 := by
  obtain ⟨l, d, -, ⟨-, n, nb, c⟩, -, -, e, -⟩ := (F.recs x m).1
  rw [← e]; generalize l.digest = y at c; generalize l.n = n' at c; generalize l.attempts = a at c; generalize l.start = b at c
  obtain ⟨-, -, _, _, h⟩ := Act.chain_len c
  exact Act.hashed_len F h
theorem home_find (F : Firm k g s σ) {y ρ} (h : (s.committees.find? fun x => x.2.2 = y).map (·.1) = some ρ) : Home s y ρ ∧ y.length = 64 := by
  obtain ⟨⟨ρ', d, y'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have m := List.mem_of_find?_eq_some e
  obtain rfl : y' = y := by simpa using List.find?_some e
  exact ⟨⟨d, m⟩, Act.hashed_len F (F.rosters _ m).1⟩
theorem short_parts {l : List Bytes} (n : l.length ≤ 9) (h : ∀ p ∈ l, p.length ≤ 512) : (encode l).length < 2 ^ 100 := by
  refine (Byte.encode_length_le l fun p m => Byte.small_lt (by have := h p m; omega)).trans_lt ?_
  have := List.sum_le_card_nsmul (l.map fun p => 256 + p.length) 768 fun x m => by
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m; have := h p mp; omega
  simp only [List.length_map, smul_eq_mul] at this; omega
theorem seats_short {S : Finset (Party G)} (h : #S ≤ 128) : (counted ((S.sort (· ≤ ·)).map G.point)).length ≤ 512 ∧
    (le 1 #S ++ ((S.sort (· ≤ ·)).map G.point).flatMap (le 2)).length ≤ 512 := by
  constructor <;> simp [counted, Byte.le_length, List.length_flatMap, Function.comp_def] <;> omega
theorem points_short {T : Bytes} (h : T = counted (((T.tail.map (·.val)).toFinset : Finset ℕ).sort (· ≤ ·))) : T.length ≤ 512 := by
  have : #((T.tail.map (·.val)).toFinset : Finset ℕ) ≤ 256 := (card_le_card (t := range 256) fun x m => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_range.2 y.2).trans_eq (card_range _)
  rw [h]; generalize (T.tail.map (·.val)).toFinset = U at this
  simp [counted, Byte.le_length, List.length_flatMap, Function.comp_def]; omega
theorem all_targets {l : Link G} (h : l.task.Ok) (m : l.party ∈ l.task.parties ∧ l.task matches .keygen _ ∨ l.party ∈ l.task.receivers) : others l ⊆ targets l := by
  rcases l with ⟨i, t, _⟩; simp only [targets, others, Link.others] at *
  intro j mj
  cases t with
  | keygen ρ =>
    have m' : i ∈ (Task.keygen ρ).partyList := by simpa [mem_olds, Task.receivers] using m
    simpa [Task.rounds, Field.senders, Field.targets, m', Task.receiverList, Task.receivers] using mj
  | batch => simp [Task.receivers] at m
  | reshare S key ρ =>
    have c' : i ∈ (Task.reshare S key ρ).receiverList := by simpa [mem_news] using m
    have c : i ∉ (Task.reshare S key ρ).partyList := fun u => apart_seats h (mem_olds.1 u) (mem_news.1 c')
    simpa [Task.rounds, Field.senders, Field.targets, c, c'] using mj
theorem ok_front (ok : k.Ok) (i : Inv k g s σ) (j : Party G) (data : Bytes)
    (rest : ∀ σ₁ parts t keys, Still k g s σ σ₁ → Reads s σ₁ parts t → (j ∈ t.parties ∪ t.receivers → t.Ok →
      Inherits s { party := j, task := t, parts := parts, runBelow := .inl 0, first := 0, keys := keys }) →
      Ok k g (openRest k s j parts t keys) s σ₁ fun _ => Inv k g) : Ok k g (startRun k j data) s σ fun _ => Inv k g := by
  unfold startRun
  refine ok_get ?_
  split
  swap; · exact ok_fail fun _ => i
  rename_i version kind K roster seats name more _
  dsimp only
  split
  swap; · exact ok_fail fun _ => i
  rename_i ρ hρ
  obtain ⟨hm, l3⟩ := home_find i.1 hρ
  have card : #(seatsOf (G := G) ρ seats) ≤ 128 := (card_le_card (filter_subset ..)).trans (card_on ok.1 ρ)
  have held {x} (e : s.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = ρ ∧ (j ∈ seatsOf ρ seats → y.1 = j)) = some x) :
      Holds s x.2.2.1 name ρ ∧ name.length = 64 ∧ x ∈ s.stored ∧ x.2.1 = name ∧ (j ∈ seatsOf ρ seats → x.1 = j) := by
    have m := List.mem_of_find?_eq_some e; have p := List.find?_some e; simp only [decide_eq_true_eq] at p
    exact ⟨⟨p.2.1, x, m, p.1, rfl⟩, p.1 ▸ name_len i.1 m, m, p.1, p.2.2⟩
  have ver : (text "moulin-h-1").length ≤ 512 := by decide
  split
  · rename_i e1 _
    refine ok_need i fun ⟨_, e2, e3, e4⟩ => ok_need i fun e5 => rest σ _ _ _ (.refl i)
      ⟨short_parts (by simp) ?_, _, _, _, _, _, _, _, ρ, rfl, hm, e1, rfl, rfl⟩ fun m t j' mj nt => (nt (all_targets t (.inl ⟨by simpa [Task.receivers] using m, rfl⟩) mj)).elim
    have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
    simp [e5, ver, l3, e2, this]
  · rename_i T y x e1 e0 _
    obtain ⟨h1, h2, h3, h4, h5⟩ := held e0
    refine ok_then (ok_keyHash i _) ?_
    rintro kh s σ₁ - ⟨rfl, r, kh1, kh2⟩
    refine ok_need r.inv fun ⟨e4, e7, e6⟩ => ok_need r.inv fun e5 => rest σ₁ _ _ _ r
      ⟨short_parts (by simp) ?_, _, _, _, _, _, _, _, ρ, rfl, hm, e1, rfl, rfl, h1, _, ⟨T, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, e6 ▸ kh1⟩
      fun m _ j' _ _ => ⟨x, h3, h5 ((mem_union.1 m).resolve_right (notMem_empty _)), h4, rfl⟩
    have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
    simp [e5, ver, l3, h2, e6, kh2, this, points_short e7]
  · rename_i T a b y x e1 e0 _
    obtain ⟨h1, h2, h3, h4, h5⟩ := held e0
    refine ok_then (ok_keyHash i _) ?_
    rintro kh s σ₁ - ⟨rfl, r, kh1, kh2⟩
    refine ok_need r.inv fun ⟨e3, e4, e7, e6⟩ => ok_need r.inv fun e5 => rest σ₁ _ _ _ r
      ⟨short_parts (by simp) ?_, _, _, _, _, _, _, _, ρ, rfl, hm, e1.trans (if_neg fun u => e3 (Fin.ext u)).symm, rfl, rfl, h1, _,
        ⟨T, rfl, .inr ⟨a, b, e3, rfl, rfl, rfl⟩⟩, e6 ▸ kh1⟩
      fun m _ j' _ _ => ⟨x, h3, h5 ((mem_union.1 m).resolve_right (notMem_empty _)), h4, rfl⟩
    have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
    simp [e5, ver, l3, h2, e6, kh2, this, points_short e7]
  · rename_i new y x e1 e0 _
    obtain ⟨h1, h2, h3, h4, h5⟩ := held e0
    split
    swap; · exact ok_bind (ok_fail fun _ => i)
    rename_i ρ' hρ'
    obtain ⟨hm', l6⟩ := home_find i.1 hρ'
    refine ok_then (ok_keyHash i _) ?_
    rintro kh s σ₁ - ⟨rfl, r, kh1, kh2⟩
    refine ok_need r.inv fun ⟨_, e4, e6⟩ => ok_need r.inv fun e5 => rest σ₁ _ _ _ r
      ⟨short_parts (by simp) ?_, _, _, _, _, _, _, _, ρ, rfl, hm, e1, rfl, h1, _, _, rfl, hm', e6 ▸ kh1⟩ fun m t j' mj nt => ?_
    · have : seats.length ≤ 512 := e4 ▸ (seats_short card).2
      simp [e5, ver, l3, h2, e6, kh2, this, l6]
    · by_cases c : j ∈ seatsOf ρ seats
      · exact ⟨x, h3, h5 c, h4, congrFun (if_pos c) j'⟩
      · exact (nt (all_targets t (.inr ((mem_union.1 m).resolve_left c)) mj)).elim
  · exact ok_bind (ok_fail fun _ => i)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
