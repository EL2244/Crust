import Moulin.Counted.Linear
import MoulinHelped.Counted.Proof.Programs.SeatTask
open Cost Shared.GamesMoulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G}
theorem _root_.Cost.Ev.fewer {l : List α} {r : _root_.Cost.Rep α} (h : Ev E v l (many r a) c m) (e : l.length ≤ b) : Ev E v l (many r b) c m :=
  h.as fun _ u => u.le e
def holds (t : Task G) : List (Party G) := t.holders.sort (· ≤ ·)
theorem mem_signers {j : Party G} : j ∈ t.signers ↔ j ∈ t.parties ∧ G.point j ∈ signerPoints t := by
  cases t <;> simp [Task.signers, signerPoints, Task.parties]
theorem signers_sub (t : Task G) : t.signers ⊆ t.parties := fun _ u => (mem_signers.1 u).1
def joining (t : Task G) : List (Party G) := ((t.parties \ t.signers).sort (· ≤ ·)).take (signerCount t - #t.signers)
theorem holders_eq (t : Task G) : t.holders = if t.slots = 0 then t.parties else t.parties.filter fun j => j ∈ t.signers ∨ j ∈ joining t := by
  have key : t.signers ∪ (joining t).toFinset = t.parties.filter fun j => j ∈ t.signers ∨ j ∈ joining t := by
    ext j; simp only [mem_union, List.mem_toFinset, mem_filter]
    exact ⟨fun u => ⟨u.elim (fun u => signers_sub t u) fun u => (mem_sdiff.1 (by simpa using List.mem_of_mem_take u)).1, u⟩, fun u => u.2⟩
  rcases t with _ | ⟨S, y, K, _ | _, w, T⟩ | _ <;> first | rfl | exact key
theorem holders_sub (t : Task G) : t.holders ⊆ t.parties := by rw [holders_eq]; split_ifs; exacts [subset_rfl, filter_subset ..]
theorem signers_hold (t : Task G) : t.signers ⊆ t.holders := by
  rw [holders_eq]; split_ifs; exacts [signers_sub t, fun j u => mem_filter.2 ⟨signers_sub t u, .inl u⟩]
theorem dealers_eq (t : Task G) : t.dealers = if t.cap.1 = 2 then t.partyList else (holds t).take (2 * t.f + 1) := by cases t <;> rfl
theorem degree_eq (t : Task G) (x : Bool) : t.degree x = G.f (if x then far t else t.committee) := by cases t <;> cases x <;> rfl
theorem dealers_sub {j : Party G} (h : j ∈ t.dealers) : j ∈ t.parties := by
  rw [dealers_eq] at h; split_ifs at h; exacts [by simpa [Task.partyList] using h, holders_sub t (by simpa [holds] using List.mem_of_mem_take h)]
theorem dealers_rising (t : Task G) : t.dealers.Pairwise (· < ·) := by
  rw [dealers_eq]; split_ifs; exacts [(sortedLT_sort _).pairwise, (sortedLT_sort _).pairwise.take]
theorem sort_dealers (t : Task G) : t.dealers.toFinset.sort (· ≤ ·) = t.dealers := sort_eq_of (dealers_rising t) (by simp)
theorem sort_rounders (t : Task G) : t.rounders.sort (· ≤ ·) = (holds t).take (2 * t.f + 1) :=
  sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset
theorem rounders_sub (t : Task G) : t.rounders ⊆ t.parties := fun _ h => holders_sub t (by simpa using List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem seats_sub {x : Bool} {j : Party G} (h : j ∈ t.dealtTo x) : j ∈ seats t := by
  rw [mem_seats, mem_union]; unfold Task.dealtTo at h
  split_ifs at h; exacts [.inl (by simpa using h), .inr (by simpa using h), .inl (dealers_sub h)]
theorem partners_sub {i j : Party G} (h : j ∈ t.partners i) : j ∈ seats t := by
  have := List.mem_of_mem_erase h
  split_ifs at this; exacts [this, seats_sub (x := false) this]
section
variable [Fair G]
theorem card_signers (h : t.Ok) (e : t.cap.1 = 1) : #t.signers = G.threshold t.committee := by
  cases t with
  | batch S y K =>
    have inj : Set.InjOn G.point S := ((Fair.ok (G := G)).2 y.committee).1.injOn.mono (coe_subset.2 h.1)
    rw [← card_image_of_injOn (inj.mono (coe_subset.2 (signers_sub (.batch S y K))))]
    refine .trans (congrArg card ?_) h.2.2.1.2.1
    ext x; simp only [Task.signers, mem_image, mem_filter]
    exact ⟨fun ⟨j, u, g⟩ => g ▸ u.2, fun u => let ⟨j, a, b⟩ := mem_image.1 (h.2.2.1.2.2 u); ⟨j, ⟨a, b ▸ u⟩, b⟩⟩
  | _ => cases e
theorem card_signers' (h : t.Ok) : #t.signers = ((signerPoints t).sort (· ≤ ·)).length ∧ #t.signers ≤ 128 := by
  refine ⟨?_, (card_le_card (signers_sub t)).trans (card_old h)⟩
  cases t with
  | batch S y K => rw [card_signers h rfl, length_sort]; exact h.2.2.1.2.1.symm
  | _ => simp [Task.signers, signerPoints]
theorem guards_most (h : t.Ok) : t.macCount.1 ≤ 41092 ∧ t.macCount.2 ≤ 34560 := by
  have := tries_le h; have := (card_signers' h).2
  unfold Task.macCount; constructor <;> nlinarith
theorem card_holders (h : t.Ok) : #t.holders = if t.slots = 0 then #t.parties else signerCount t := by
  rcases t with _ | ⟨S, y, K, _ | n, w, T⟩ | _ <;> try rfl
  set t : Task G := .batch S y ⟨K, n + 1, w, T⟩
  have u := card_signers h rfl; have p := pack_cases h; have l := le_max_left (G.threshold t.committee) (2 * G.f t.committee + 1)
  have s := card_sdiff_of_subset (signers_sub t)
  have d : Disjoint t.signers (joining t).toFinset :=
    disjoint_left.2 fun j a b => (mem_sdiff.1 (by simpa using List.mem_of_mem_take (List.mem_toFinset.1 b))).2 a
  change #(t.signers ∪ (joining t).toFinset) = signerCount t
  rw [card_union_of_disjoint d, joining, List.toFinset_card_of_nodup ((sort_nodup ..).sublist (List.take_sublist ..)), List.length_take, length_sort, s]
  have : t.slots = n + 1 := rfl
  unfold Setup.minBatch at p; omega
theorem holders_many (h : t.Ok) : #t.holders ≤ 128 ∧ t.f + 1 ≤ #t.holders ∧ (t.cap.1 ≠ 2 → 2 * t.f + 1 ≤ #t.holders) := by
  have := card_holders h; have := task_f h; have p := pack_cases h; have := card_old h
  have l := le_max_right (G.threshold t.committee) (2 * G.f t.committee + 1); unfold Setup.minBatch at p; unfold Task.f at *
  split_ifs at * <;> omega
theorem length_dealers (h : t.Ok) : t.dealers.length ≤ 128 := by
  have := card_old h; have := (holders_many h).1; rw [dealers_eq]; split_ifs <;> simp [Task.partyList, holds, *]
theorem length_deal (h : t.Ok) (x : Bool) : (t.dealtTo x).length ≤ 128 := by
  have := card_old h; have := card_new t; have := length_dealers h; unfold Task.dealtTo; split_ifs <;> simp [*]
theorem degree_le (h : t.Ok) (x : Bool) : t.degree x ≤ 63 := by
  rw [degree_eq]; cases x; exacts [f_le (manned_home h).out, f_le (manned_far h).out]
theorem width_pos (h : t.Ok) : 1 ≤ t.width ∧ (t.cap.1 ≠ 2 → t.f + 1 ≤ t.width) := by
  have := task_f h; have := holders_many h; rw [Task.width, dealers_eq]; split_ifs <;> simp [Task.partyList, holds] <;> omega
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
theorem signers_made : Grants G (2 ^ 11) rough (Task.signers (G := G)) seatSet (2 ^ 22) 130 :=
  ⟨_, fun k E β π _ z => by
    have h : Ev E z.w (z.a.partyList.filter fun j => decide (G.point j ∈ signerPoints z.a)) (many seat 128) _ _ := Ev.want
    exact (h.rising (sort_eq_of ((sortedLT_sort _).pairwise.filter _) (by simp [mem_signers, Task.partyList]))
      ((card_le_card (signers_sub _)).trans (z.ok.2.2.2.1.trans (by decide)))).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
instance [Lends E G k β π] {ρ} [h : Ev E v t ρ c m] [Tasks ρ] : Ev E v t.signers seatSet (.comp (signers_made G).code c) (m + (2 ^ 22 + 130 * π) + 1) :=
  (signers_made G).ev h
theorem signerCard_made : Grants G (2 ^ 8) task (fun t : Task G => #t.signers) (upto 128) 6400 0 :=
  ⟨_, fun k E β π _ z => by
    have u := card_signers' z.ok.2.1
    have A : Ev E z.w ((signerPoints z.a).sort (· ≤ ·)).length (upto _) _ _ := inferInstance
    exact (A.as (e' := #z.a.signers) (r' := upto 128) fun _ q => ⟨u.1 ▸ q.1, u.2⟩).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩

instance (priority := 1100) [Lends E G k β π] [h : Ev E v t task c m] :
    Ev E v #t.signers (upto 128) (.comp (signerCard_made G).code c) (m + (6400 + 0 * π) + 1) := (signerCard_made G).ev h
def either (y : List (Party G) × Finset (Party G) × Finset (Party G)) : List (Party G) :=
  (y.2.1.sort (· ≤ ·)).filter fun j => decide (j ∈ y.2.2 ∨ j ∈ y.1)
theorem either_made : Made (2 ^ 10) fun c => ∀ [Fair G] E (y : Held (_root_.Cost.both (many (seat (G := G)) 256) (_root_.Cost.both seatSet seatSet))),
    Ev E y.w (either G y.a) (many seat 256) c (2 ^ 27 + 2 ^ 20) :=
  ⟨_, fun E y => by unfold either; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem joined_made : Made (2 ^ 11) fun c => ∀ [Fair G] E (y : Held (_root_.Cost.both (seatSet (G := G)) (_root_.Cost.both seatSet (upto 128)))),
    Ev E y.w (either G (((y.a.1 \ y.a.2.1).sort (· ≤ ·)).take (y.a.2.2 - #y.a.2.1), y.a.1, y.a.2.1)) (many seat 256) c (2 ^ 28 + 2 ^ 21) :=
  ⟨_, fun E y => by
    have A := (inferInstance : Ev E y.w ((y.a.1 \ y.a.2.1).sort (· ≤ ·)) _ _ _).firsts (i := y.a.2.2 - #y.a.2.1) Ev.wantCode (by decide) (by have := y.ok.2.2.2; omega)
    exact (call1 ((either_made G).spec E) (Ev.want (r := _root_.Cost.both (many seat 256) (_root_.Cost.both seatSet seatSet)))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem holders_made : Grants G (2 ^ 13) rough (Task.holders (G := G)) seatSet (2 ^ 28 + 2 ^ 23) 132 :=
  ⟨_, fun k E β π _ z => by
    have s := z.ok.2.2.2.1
    have J := call1 (f := fun y : Finset (Party G) × Finset (Party G) × ℕ =>
      either G (((y.1 \ y.2.1).sort (· ≤ ·)).take (y.2.2 - #y.2.1), y.1, y.2.1)) ((joined_made G).spec E) (Ev.want (E := E) (v := z.w) (e := (z.a.parties, z.a.signers, signerCount z.a)) (r := _root_.Cost.both seatSet (_root_.Cost.both seatSet (upto 128))))
    refine ((Ev.want (e := z.a.slots = 0) (r := sized 2)).branch (fun _ => test_zero)
      (fun e => (inferInstance : Ev E z.w z.a.parties seatSet _ _).as fun _ q => by rwa [holders_eq, if_pos e]) fun e =>
      Ev.rising (S := z.a.holders) J (sort_eq_of ((sortedLT_sort _).pairwise.filter _) (fun j => by simp only [holders_eq, if_neg e, joining, either, List.mem_filter, mem_sort, decide_eq_true_eq]; exact mem_filter))
        ((card_le_card (holders_sub _)).trans (s.trans (by decide)))).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
instance [Lends E G k β π] {ρ} [h : Ev E v t ρ c m] [Tasks ρ] :
    Ev E v t.holders seatSet (.comp (holders_made G).code c) (m + (2 ^ 28 + 2 ^ 23 + 132 * π) + 1) := (holders_made G).ev h
instance [Lends E G k β π] {ρ} [h : Ev E v t ρ c m] [Tasks ρ] :
    Ev E v (holds t) (many seat 128) (.comp (holders_made G).code c) (m + (2 ^ 28 + 2 ^ 23 + 132 * π) + 1) :=
  let ⟨_, _, _, u, _⟩ := h.out
  ((holders_made G).ev h).as fun _ g => seatSet_sort g ((card_le_card (holders_sub t)).trans (Sub.out (r' := rough) _ _ u).2.2.2.1)
theorem dealers_made : Grants G (2 ^ 14) task (Task.dealers (G := G)) (many seat 128) (2 ^ 28 + 2 ^ 24) 133 :=
  ⟨_, fun k E β π _ z => by
    have := (inferInstance : Ev E z.w (holds z.a) _ _ _).firsts (i := 2 * z.a.f + 1) Ev.wantCode (by decide) (by have := task_f z.ok.2.1; omega)
    rw [dealers_eq]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem rounders_made : Grants G (2 ^ 14) task (Task.rounders (G := G)) seatSet (2 ^ 28 + 2 ^ 24) 133 :=
  ⟨_, fun k E β π _ z => (Ev.rising ((inferInstance : Ev E z.w (holds z.a) _ _ _).firsts (i := 2 * z.a.f + 1) Ev.wantCode (by decide)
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
theorem leads_made : Grants G (2 ^ 14) (_root_.Cost.both rough seat) (fun x : Task G × Party G => x.1.IsLeader x.2) (sized 2) (2 ^ 28 + 2 ^ 24) 388 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.IsLeader z.a.2 ↔ ((z.a.1.holders \ G.corrupt).sort (· ≤ ·)).head? = some z.a.2 := by rw [← min_eq_head]; rfl
    exact (Ev.test inferInstance e.symm).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem spends_made : Grants G (2 ^ 12) (_root_.Cost.both rough seat) (fun x : Task G × Party G => x.1.IsSpender x.2) (sized 2) (2 ^ 23) 386 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.IsSpender z.a.2 ↔ ((z.a.1.signers \ G.corrupt).sort (· ≤ ·)).head? = some z.a.2 := by rw [← min_eq_head]; rfl
    exact (Ev.test inferInstance e.symm).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem number_made : Grants G (2 ^ 11) (_root_.Cost.both rough seat) (fun x : Task G × Party G => x.1.number x.2) (upto 256) (2 ^ 19) 2 :=
  ⟨_, fun k E β π _ z => by
    exact ((Ev.wantCode (e := if z.a.2 ∈ z.a.1.receivers then 128 + G.point z.a.2 else G.point z.a.2)).upto (number_le ..)).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m] {j : Party G} {x : Bool}
instance : Ev E v t.dealers (many seat 128) (.comp (dealers_made G).code c) (m + (2 ^ 28 + 2 ^ 24 + 133 * π) + 1) := (dealers_made G).ev h
instance (priority := 1100) : Ev E v t.dealers.toFinset seatSet (.comp (dealers_made G).code c) (m + (2 ^ 28 + 2 ^ 24 + 133 * π) + 1) :=
  ((dealers_made G).ev h).rising (sort_dealers t) ((List.toFinset_card_le _).trans ((length_dealers h.ok).trans (by decide)))
instance : Ev E v t.rounders seatSet (.comp (rounders_made G).code c) (m + (2 ^ 28 + 2 ^ 24 + 133 * π) + 1) := (rounders_made G).ev h
instance : Ev E v (seats t) (many seat 256) (.comp (seats_made G).code c) (m + (2 ^ 14 + 2 * π) + 1) := (seats_made G).ev h
instance : Ev E v (t.parties ∪ t.receivers) seatSet (.comp (all_made G).code c) (m + (2 ^ 31 + 2 * π) + 1) := (all_made G).ev h
instance [h' : Ev E v x (sized a) c' m'] : Ev E v (t.degree x) (upto 63) (.comp (degree_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 10 + 1 * π) + 1) := (degree_made G).ev₂ h h'
instance {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.IsLeader j) (sized 2) (.comp (leads_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 28 + 2 ^ 24 + 388 * π) + 1) := (leads_made G).ev₂ h h'.party
instance {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.IsSpender j) (sized 2) (.comp (spends_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 23 + 386 * π) + 1) := (spends_made G).ev₂ h h'.party
instance {ρ} [h : Ev E v t ρ c m] [Tasks ρ] [h' : Ev E v j (sized a) c' m'] : Ev E v (t.number j) (upto 256) (.comp (number_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 19 + 2 * π) + 1) := (number_made G).ev₂ h h'.party
end
variable (G)
theorem width_made : Grants G (2 ^ 15) task (Task.width (G := G)) (upto 128) (2 ^ 28 + 2 ^ 25) 134 :=
  ⟨_, fun k E β π _ z => by unfold Task.width; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem deal_made : Grants G (2 ^ 15) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => x.1.dealtTo x.2) (many seat 128) (2 ^ 28 + 2 ^ 25) 133 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.dealtTo z.a.2 = if z.a.2 then (if z.a.1.receiverList = [] then z.a.1.partyList else z.a.1.receiverList) else z.a.1.dealers := by
      unfold Task.dealtTo Task.partyList Task.receiverList; congr 1; simp only [← List.length_eq_zero_iff, length_sort, card_eq_zero]; split_ifs <;> rfl
    simp only [e]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem part_made : Grants G (2 ^ 13) (_root_.Cost.both task seat) (fun x : Task G × Party G => x.1.part x.2) (sized 18) (2 ^ 20) 3 :=
  ⟨_, fun k E β π _ z => by
    have e : z.a.1.part z.a.2 = if z.a.1.receivers = ∅ then Groups.le 1 (z.a.1.number z.a.2) else Groups.le 2 (z.a.1.number z.a.2) := by
      unfold Task.part; split_ifs <;> rfl
    simp only [e]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
theorem partners_made : Grants G (2 ^ 16) (_root_.Cost.both task seat) (fun x : Task G × Party G => x.1.partners x.2) (many seat 256) (2 ^ 29 + 2 ^ 26) 266 :=
  ⟨_, fun k E β π _ z => by
    have h : Ev E z.w (if z.a.2 ∈ z.a.1.dealers ∨ ¬ z.a.1.slots = 0 then seats z.a.1 else z.a.1.dealers, z.a.2) (_root_.Cost.both (many seat 256) seat) _ _ := Ev.want
    exact (h.comp fun u p => eraseList_made.spec G E ⟨_, u, p⟩ (by
      dsimp only; split_ifs; exacts [nodup_seats z.ok.1.2.1, (dealers_rising _).imp ne_of_lt])).le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega),
    Sized.out.trans (by decide +kernel)⟩
variable {G}
section
variable [l : Lends E G k β π] [h : Ev E v t task c m] {j : Party G} {x : Bool}
instance : Ev E v t.width (upto 128) (.comp (width_made G).code c) (m + (2 ^ 28 + 2 ^ 25 + 134 * π) + 1) := (width_made G).ev h
instance [h' : Ev E v x (sized a) c' m'] : Ev E v (t.dealtTo x) (many seat 128) (.comp (deal_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 28 + 2 ^ 25 + 133 * π) + 1) := (deal_made G).ev₂ h h'
instance [h' : Ev E v j (sized a) c' m'] : Ev E v (t.part j) (sized 18) (.comp (part_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 20 + 3 * π) + 1) := (part_made G).ev₂ h h'.party
instance [h' : Ev E v j (sized a) c' m'] : Ev E v (t.partners j) (many seat 256) (.comp (partners_made G).code (.pair c c'))
    (m + m' + 1 + (2 ^ 29 + 2 ^ 26 + 266 * π) + 1) := (partners_made G).ev₂ h h'.party
end
end MoulinHelped.Counted.Programs
