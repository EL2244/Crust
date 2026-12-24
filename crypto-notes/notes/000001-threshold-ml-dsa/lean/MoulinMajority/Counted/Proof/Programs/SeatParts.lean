import MoulinMajority.Counted.Proof.Programs.SeatTask
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G}
theorem _root_.Cost.Ev.fewer {l : List α} {r : _root_.Cost.Rep α} (h : Ev E v l (many r a) c m) (e : l.length ≤ b) : Ev E v l (many r b) c m :=
  h.as fun _ u => u.le e
theorem dealers_eq (t : Task G) : t.dealers = if t.cap.1 = 2 then t.partyList else t.partyList.take (2 * t.f + 1) := by cases t <;> rfl
theorem degree_eq (t : Task G) (x : Bool) : t.degree x = G.f (if x then far t else t.committee) := by cases t <;> cases x <;> rfl
theorem dealers_sub {j : Party G} (h : j ∈ t.dealers) : j ∈ t.parties := by
  rw [dealers_eq] at h; split_ifs at h; exacts [by simpa [Task.partyList] using h, by simpa [Task.partyList] using List.mem_of_mem_take h]
theorem dealers_rising (t : Task G) : t.dealers.Pairwise (· < ·) := by
  rw [dealers_eq]; split_ifs; exacts [(sortedLT_sort _).pairwise, (sortedLT_sort _).pairwise.take]
theorem sort_dealers (t : Task G) : t.dealers.toFinset.sort (· ≤ ·) = t.dealers := sort_eq_of (dealers_rising t) (by simp)
theorem sort_rounders (t : Task G) : t.rounders.sort (· ≤ ·) = t.partyList.take (2 * t.f + 1) :=
  sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset
theorem rounders_sub (t : Task G) : t.rounders ⊆ t.parties := fun _ h => by simpa using List.mem_of_mem_take (List.mem_toFinset.1 h)
theorem seats_sub {x : Bool} {j : Party G} (h : j ∈ t.holders x) : j ∈ seats t := by
  rw [mem_seats, mem_union]; unfold Task.holders at h
  split_ifs at h; exacts [.inl (by simpa using h), .inr (by simpa using h), .inl (dealers_sub h)]
theorem partners_sub {i j : Party G} (h : j ∈ t.partners i) : j ∈ seats t := by
  have := List.mem_of_mem_erase h
  split_ifs at this; exacts [this, seats_sub (x := false) this]
section
variable [Fair G]
theorem length_dealers (h : t.Ok) : t.dealers.length ≤ 128 := by
  have := card_old h; rw [dealers_eq]; split_ifs <;> simp [Task.partyList, this]
theorem length_deal (h : t.Ok) (x : Bool) : (t.holders x).length ≤ 128 := by
  have := card_old h; have := card_new t; have := length_dealers h; unfold Task.holders; split_ifs <;> simp [*]
theorem width_pos (h : t.Ok) : t.f + 1 ≤ t.width := by
  have := task_f h; rw [Task.width, dealers_eq]; split_ifs <;> simp [Task.partyList] <;> omega
theorem number_le (t : Task G) (j : Party G) : t.number j ≤ 256 := by have := point_le j; unfold Task.number; split_ifs <;> omega
end

instance {l : List α} {x : α} {d : PLift (BEq α)} [@LawfulBEq α d.down] {r} [h : Ev E v (l.findIdx fun y => decide (y = x)) r c m] :
    Ev E v (@List.idxOf α d.down x l) r c m := by
  have : @List.idxOf α d.down x l = l.findIdx fun y => decide (y = x) := by
    unfold List.idxOf; congr 1; funext y; exact Bool.eq_iff_iff.2 (by simp)
  exact this ▸ h
theorem rotate_made : Made 512 fun c => ∀ (α : Type) (r : _root_.Cost.Rep α) E (z : Held (_root_.Cost.both (many r 128) (upto 129))),
    Ev E z.w (z.a.1.rotate z.a.2) (many r 128) c (2 ^ 16) :=
  ⟨_, fun α r E z => by
    have e : z.a.1.rotate z.a.2 = z.a.1.drop (z.a.2 % z.a.1.length) ++ z.a.1.take (z.a.2 % z.a.1.length) := List.rotate_eq_drop_append_take_mod
    exact ((e ▸ (inferInstance : Ev E z.w (z.a.1.drop (z.a.2 % z.a.1.length) ++ z.a.1.take (z.a.2 % z.a.1.length)) (many r _) _ _)).fewer
      (by simpa using z.ok.1.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem eraseList_made : Made 512 fun c => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (many (seat (G := G)) 256) seat)), z.a.1.Nodup →
    Ev E z.w (z.a.1.erase z.a.2) (many seat 256) c (2 ^ 18) :=
  ⟨_, fun G _ E z h => by
    have e : z.a.1.erase z.a.2 = z.a.1.filter fun x => decide (¬ x = z.a.2) := by
      rw [h.erase_eq_filter]; congr 1; funext y; exact Bool.eq_iff_iff.2 (by simp)
    rw [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem take_made : Made 256 fun c => ∀ (α : Type) (r : _root_.Cost.Rep α) E (z : Held (_root_.Cost.both (many r 256) (sized (α := ℕ) 10))),
    Ev E z.w (z.a.1.take z.a.2) (many r 256) c 40000 :=
  ⟨_, fun α r E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Cost.Ev.firsts {l : List α} {r : _root_.Cost.Rep α} {i : ℕ} (h : Ev E v l (many r a) c m) (h' : Ev E v i (sized b) c' m')
    (e : a ≤ 256) (e' : i < 2 ^ 9) : Ev E v (l.take i) (many r a) (.comp take_made.code (.pair c c')) (m + m' + 1 + 40000 + 1) :=
  (call2 (f := fun l i => List.take i l) (take_made.spec α r E) (h.fewer (h.long.trans e))
    (h'.as (r' := sized 10) fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt e'⟩)).fewer ((List.length_take_le' ..).trans h.long)

variable (G)
theorem f_made : Grants G 256 task (Task.f (G := G)) (upto 63) 256 1 :=
  ⟨_, fun k E β π _ z => have := manned_home z.ok.2.1; (Ev.want (e := G.f z.a.committee)).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m]
instance : Ev E v t.f (upto 63) (.comp (f_made G).code c) (m + (256 + 1 * π) + 1) := (f_made G).ev h
instance (priority := 900) : Ev E v t.f (sized 7) (.comp (f_made G).code c) (m + (256 + 1 * π) + 1) :=
  ((f_made G).ev h).as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 6) (u.2.trans_lt (by decide))⟩
instance (priority := 900) {ρ} [h : Ev E v t ρ c m] [Tasks ρ] : Ev E v t.slots (sized 7) (.comp (slots_made G).code c) (m + (64 + 0 * π) + 1) :=
  ((slots_made G).ev h).as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 6) (u.2.trans_lt (by decide))⟩
instance (priority := 900) {ρ} [h : Ev E v t ρ c m] [Tasks ρ] : Ev E v (signerCount t) (sized 9) (.comp (signerCount_made G).code c) (m + (64 + 0 * π) + 1) :=
  ((signerCount_made G).ev h).as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 8) (u.2.trans_lt (by decide))⟩
instance (priority := 900) {ρ} [h : Ev E v t ρ c m] [Tasks ρ] : Ev E v t.attempts (sized 7) (.comp (taskTries_made G).code c) (m + (64 + 0 * π) + 1) :=
  ((taskTries_made G).ev h).as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (d := 6) (u.2.trans_lt (by decide))⟩
end
theorem narrow_eq [Fair G] (h : t.Ok) : t.roundingRow = thinRow t.f := by
  rcases ((Fair.ok (G := G)).2 t.committee).2.2 with u | u
  · exact absurd u (manned_home h).out.ne_empty
  · rw [Task.roundingRow, Setup.roundingRow, u.2.2]; rfl
instance [l : Lends E G k β π] [h : Ev E v t task c m] : Ev E v t.roundingRow thin (.comp (f_made G).code c) (m + (256 + 1 * π) + 1) :=
  ((f_made G).ev h).as fun _ u => ⟨t.f, (task_f h.ok).1, u.2, narrow_eq h.ok, u.1⟩
variable (G)
theorem dealers_made : Grants G (2 ^ 11) task (Task.dealers (G := G)) (many seat 128) (2 ^ 16) 3 :=
  ⟨_, fun k E β π _ z => by
    have := (inferInstance : Ev E z.w z.a.partyList _ _ _).firsts (i := 2 * z.a.f + 1) Ev.wantCode (by decide) (by have := task_f z.ok.2.1; omega)
    rw [dealers_eq]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem rounders_made : Grants G (2 ^ 11) task (Task.rounders (G := G)) seatSet (2 ^ 16) 2 :=
  ⟨_, fun k E β π _ z => (Ev.rising ((inferInstance : Ev E z.w z.a.partyList _ _ _).firsts (i := 2 * z.a.f + 1) Ev.wantCode (by decide)
    (by have := task_f z.ok.2.1; omega)) (sort_rounders _)
    ((card_le_card (rounders_sub _)).trans ((card_old z.ok.2.1).trans (by decide)))).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega),
    Sized.out.trans (by decide +kernel)⟩
theorem seats_made : Grants G (2 ^ 11) task (seats (G := G)) (many seat 256) (2 ^ 14) 2 :=
  ⟨_, fun k E β π _ z => (inferInstance : Ev E z.w (z.a.partyList ++ z.a.receiverList) _ _ _).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem all_made : Grants G (2 ^ 12) task (fun t : Task G => t.parties ∪ t.receivers) seatSet (2 ^ 31) 2 :=
  ⟨_, fun k E β π _ z => (Ev.union inferInstance inferInstance (card_seats z.ok.2.1)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem degree_made : Grants G (2 ^ 10) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => x.1.degree x.2) (upto 63) (2 ^ 10) 1 :=
  ⟨_, fun k E β π _ z => by
    have : Manned G (if z.a.2 then far z.a.1 else z.a.1.committee) := by split_ifs; exacts [manned_far z.ok.1.2.1, manned_home z.ok.1.2.1]
    simp only [degree_eq]; exact Ev.want.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem leads_made : Grants G (2 ^ 11) (_root_.Cost.both rough seat) (fun x : Task G × Party G => x.1.IsLeader x.2) (sized 2) (2 ^ 17) 257 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.IsLeader z.a.2 ↔ ((z.a.1.parties \ G.corrupt).sort (· ≤ ·)).head? = some z.a.2 := by rw [← min_eq_head]; rfl
    exact (Ev.test inferInstance e.symm).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem number_made : Grants G (2 ^ 11) (_root_.Cost.both rough seat) (fun x : Task G × Party G => x.1.number x.2) (upto 256) (2 ^ 19) 2 :=
  ⟨_, fun k E β π _ z => by
    exact ((Ev.wantCode (e := if z.a.2 ∈ z.a.1.receivers then 128 + G.point z.a.2 else G.point z.a.2)).upto (number_le ..)).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m] {j : Party G} {x : Bool}
instance : Ev E v t.dealers (many seat 128) (.comp (dealers_made G).code c) (m + (2 ^ 16 + 3 * π) + 1) := (dealers_made G).ev h
instance (priority := 1100) : Ev E v t.dealers.toFinset seatSet (.comp (dealers_made G).code c) (m + (2 ^ 16 + 3 * π) + 1) :=
  ((dealers_made G).ev h).rising (sort_dealers t) ((List.toFinset_card_le _).trans ((length_dealers h.ok).trans (by decide)))
instance : Ev E v t.rounders seatSet (.comp (rounders_made G).code c) (m + (2 ^ 16 + 2 * π) + 1) := (rounders_made G).ev h
instance : Ev E v (seats t) (many seat 256) (.comp (seats_made G).code c) (m + (2 ^ 14 + 2 * π) + 1) := (seats_made G).ev h
instance : Ev E v (t.parties ∪ t.receivers) seatSet (.comp (all_made G).code c) (m + (2 ^ 31 + 2 * π) + 1) := (all_made G).ev h
instance [h' : Ev E v x (sized a) c' m'] : Ev E v (t.degree x) (upto 63) (.comp (degree_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 10 + 1 * π) + 1) := (degree_made G).ev₂ h h'
instance {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.IsLeader j) (sized 2) (.comp (leads_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 17 + 257 * π) + 1) := (leads_made G).ev₂ h h'.party
instance {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.number j) (upto 256) (.comp (number_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 19 + 2 * π) + 1) := (number_made G).ev₂ h h'.party
end
variable (G)
theorem width_made : Grants G (2 ^ 12) task (Task.width (G := G)) (upto 128) (2 ^ 17) 4 :=
  ⟨_, fun k E β π _ z => by unfold Task.width; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem deal_made : Grants G (2 ^ 13) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => x.1.holders x.2) (many seat 128) (2 ^ 17) 3 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.holders z.a.2 = if z.a.2 then (if z.a.1.receiverList = [] then z.a.1.partyList else z.a.1.receiverList) else z.a.1.dealers := by
      unfold Task.holders Task.partyList Task.receiverList; congr 1; simp only [← List.length_eq_zero_iff, length_sort, card_eq_zero]; split_ifs <;> rfl
    simp only [e]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem part_made : Grants G (2 ^ 13) (_root_.Cost.both task seat) (fun x : Task G × Party G => x.1.part x.2) (sized 18) (2 ^ 20) 3 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.part z.a.2 = if z.a.1.receivers = ∅ then Groups.le 1 (z.a.1.number z.a.2) else Groups.le 2 (z.a.1.number z.a.2) := by
      unfold Task.part; split_ifs <;> rfl
    simp only [e]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem partners_made : Grants G (2 ^ 14) (_root_.Cost.both task seat) (fun x : Task G × Party G => x.1.partners x.2) (many seat 256) (2 ^ 20) 6 :=
  ⟨_, fun k E β π _ z => by
    have h : Ev E z.w (if z.a.2 ∈ z.a.1.dealers ∨ ¬ z.a.1.slots = 0 then seats z.a.1 else z.a.1.dealers, z.a.2) (_root_.Cost.both (many seat 256) seat) _ _ := Ev.want
    exact (h.comp fun u p => eraseList_made.spec G E ⟨_, u, p⟩ (by
      dsimp only; split_ifs; exacts [nodup_seats z.ok.1.2.1, (dealers_rising _).imp ne_of_lt])).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega),
    Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m] {j : Party G} {x : Bool}
instance : Ev E v t.width (upto 128) (.comp (width_made G).code c) (m + (2 ^ 17 + 4 * π) + 1) := (width_made G).ev h
instance [h' : Ev E v x (sized a) c' m'] : Ev E v (t.holders x) (many seat 128) (.comp (deal_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 17 + 3 * π) + 1) := (deal_made G).ev₂ h h'
instance [h' : Ev E v j (sized a) c' m'] : Ev E v (t.part j) (sized 18) (.comp (part_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 20 + 3 * π) + 1) := (part_made G).ev₂ h h'.party
instance [h' : Ev E v j (sized a) c' m'] : Ev E v (t.partners j) (many seat 256) (.comp (partners_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 20 + 6 * π) + 1) := (partners_made G).ev₂ h h'.party
end
end MoulinMajority.Counted.Programs
