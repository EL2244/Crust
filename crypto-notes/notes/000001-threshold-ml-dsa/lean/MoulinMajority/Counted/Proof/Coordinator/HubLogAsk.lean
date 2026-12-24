import MoulinMajority.Counted.Proof.Coordinator.HubLogSend
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.OnBytes (Log Question)
open MoulinMajority.Counted.Programs.Safe (evIte evTab)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}

theorem seats_le [L : Lends E G k β π] {x y : ℕ} : G.n * (x + y * G.n.size) ≤ (x + y * 256) * G.n := by
  rw [Nat.mul_comm]; have := L.caps
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.size_le.2 (by omega))) _)
abbrev allCode (G : Setup) (c : Code) : Code := upToBy (capCode G.n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))
theorem evSeatsTab [L : Lends E G k β π] {f : Party G → X} {r : Cost.Rep X} (h : ∀ z : Cost.Held (seat (G := G)), Ev E (pair v z.w) (f z.a) r c m) :
    Ev E v f (table r) (allCode G c) ((m + 1100) * G.n + 300) :=
  (evTab (N := G.n) fun i => h ⟨i.a, i.w, i.ok.1, i.ok.1 ▸ seat_size i.a⟩).le (by
    have := seats_le (E := E) (x := m + 28) (y := 4); rw [show m + 4 * G.n.size + 28 = m + 28 + 4 * G.n.size by omega]
    have := Nat.mul_le_mul_right G.n (show m + 28 + 4 * 256 ≤ m + 1100 by omega); omega)
abbrev listCode (G : Setup) (c : Code) : Code := .comp (upToBy .snd (.num 0) storeRound) (.pair c (capCode G.n))
theorem evList [L : Lends E G k β π] [Data X] {f : Party G → X} (h : Ev E v f (table (sized b)) c m) :
    Ev E v f (fun f w => w = code f) (listCode G c) (m + 2000 * G.n + 300) :=
  (h.store (N := G.n)).le (by
    have := seats_le (E := E) (x := 47) (y := 7); rw [show 5 * G.n.size + 30 + 2 * G.n.size + 17 = 47 + 7 * G.n.size by omega]; omega)
theorem asSet_table {s : Finset (Party G)} : asSet s w ↔ table (sized 2) (· ∈ s) w :=
  ⟨fun h x => ⟨h x, h x ▸ Small.out (α := Prop) _⟩, fun h x => (h x).1⟩
theorem sorted_made (k : Kit G) : Made (2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (s : Finset (Party G)) w, asSet s w →
    Ev E w s (fun s u => u = code s) g (2 ^ 13 * G.n + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E β π L s w h => ?_, ?_⟩
  · have A : Ev E w (List.finRange G.n) (many seat G.n) _ _ := (List.ofFn_id G.n) ▸
      (evList (evSeatsTab (f := id) (r := seat) (v := w) fun z => ev_snd z.ok)).as fun _ p => p ▸ many_seats (by simp)
    have B (z : Cost.Held (seat (G := G))) : Ev E (pair w z.w) (decide (z.a ∈ s)) (sized 2) _ _ :=
      (evMem (h := evFst h) (h' := ev_snd z.ok)).bool (by simp)
    refine' ((inferInstance : Ev E w ((List.finRange G.n).filter fun j => decide (j ∈ s)) (many seat G.n) _ _).as fun _ p => ?a).le ?b
    case a => rw [(code_of_many p).1, ← sort_eq_of (S := s) ((List.pairwise_lt_finRange _).filter _) (by simp)]; rfl
    case b =>
      have := seats_le (E := E) (x := 0) (y := 1); simp only [Nat.zero_add, Nat.one_mul] at this
      rw [show max 4 1 = 4 from rfl]; ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)

theorem missing_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] n (t : Task G) o y (a : ByteBlame.CorruptReply G) x wt wo wy wa wx,
    task t wt → flag o wo → heardAt t y wy → asSet a.mute wa → mine n x wx →
    Ev E (pair (pair wt (pair wo wy)) (pair wa wx)) (missing t o y a x) (mine n) g (2 ^ 12 * G.n + 2 ^ 17 + π) := by
  apply Exists.intro; refine ⟨fun E β π L n t o y a x wt wo wy wa wx ht ho hy ha hx => ?_, ?_⟩
  · have T : Ev E (pair (pair wt (pair wo wy)) (pair wa wx)) t task (.comp .fst .fst) 3 := ⟨_, _, rfl, ht, le_rfl⟩
    refine' ((inferInstance : Ev E _ t.partyList (many seat 128) _ _).members.keep fun u hu => ?a).le ?b
    case a =>
      have X : Ev E (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) () (same wx) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
      refine' (ev_pair (evPart 0 (u := wx) hx.1 X) (ev_pair (evPart 1 (u := wx) hx.2.1 X) ((evSeatsTab (r := sized 2) (m := 2200)
        (f := (· ∈ (missing t o y a x).2)) fun z => ?c).as (e' := (missing t o y a x).2) fun _ => asSet_table.2))).as fun _ p => p
      case c =>
        have J := ev_snd (E := E) (v := pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.ok
        have A : Ev E (pair (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.w) x.2 asSet
          (.comp (.comp .snd .snd) (.comp .snd (.comp .snd (.comp .fst .fst)))) 11 := ⟨_, _, rfl, hx.2.2, le_rfl⟩
        have B : Ev E (pair (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.w) a.mute asSet
          (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, ha, le_rfl⟩
        have C : Ev E (pair (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.w) t.partyList asSet (.comp .snd .fst) 3 := ⟨_, _, rfl, hu, le_rfl⟩
        have D : Ev E (pair (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.w) o (sized 2)
          (.comp (placeCode 1) (.comp .fst (.comp .fst .fst))) 9 := ⟨_, _, rfl, ho, le_rfl⟩
        have F : Ev E (pair (pair (pair (pair wt (pair wo wy)) (pair wa wx)) u) z.w) y (table (Cost.both (sized (2 ^ 38)) cnt))
          (.comp (.comp .snd .snd) (.comp .fst (.comp .fst .fst))) 9 := ⟨_, _, rfl, hy.1, le_rfl⟩
        have A := evMem (h := A) (h' := J); have B := evMem (h := B) (h' := J); have C := evMem (h := C) (h' := J)
        have F : Ev E _ (y z.a).1 (sized (2 ^ 38)) _ _ := (evGet F J).comp (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
        exact ((inferInstance : Ev E _ ((z.a ∈ x.2 ∨ z.a ∈ a.mute) ∨ z.a ∈ t.partyList ∧ o = true ∧ (y z.a).1 = none) (sized 2) _ _).test
          (by simp [missing, Task.partyList, or_assoc])).le (by decide)
    case b => simp only [sizes]; omega
  · exact Sized.out.trans (by decide +kernel)

theorem size_code [Data X] : ∀ l : List X, (code l).size = (l.map fun x => (code x).size + 1).sum + 1
  | [] => rfl
  | x :: l => by
    have := size_code l
    change (code x).size + (code l).size + 1 = _; simp only [List.map_cons, List.sum_cons]; omega
theorem size_off [Data X] {f : Party G → X} {l : List (Party G)} (h : ∀ i, (code (f i)).size ≤ b) (h' : ∀ i ∉ l, (code (f i)).size ≤ 2) :
    (code f).size ≤ l.length * b + 3 * G.n + 1 := by
  change (code (List.ofFn f)).size ≤ _
  rw [size_code, List.map_ofFn, List.sum_ofFn]
  refine Nat.succ_le_succ ((sum_le_sum (g := fun i => (if i ∈ l.toFinset then b else 0) + 3) fun i _ => ?_).trans ?_)
  · have := h i; have := h' i; split_ifs with e <;> simp at e ⊢ <;> [omega; (have := this e; omega)]
  · rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin]
    have := Nat.mul_le_mul_right b l.toFinset_card_le
    simp only [smul_eq_mul]; omega
def told' : Cost.Rep (ByteBlame.View G) := fun x w => view x w.fst ∧ table (fun o u => sized (2 ^ 38) o u.fst) x.said w.snd ∧
  ∃ l : List (Party G), l.length ≤ 128 ∧ ∀ i ∉ l, x.own i = [] ∧ x.said i = none
theorem question_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] N (x : ByteBlame.CoordRuns G) y wx wy, mine (128 * N) x wx →
    told' y wy → Ev E (pair wx wy) (some (x, y) : Option (Question G)) (sized (wide G N)) g (2 ^ 14 * G.n + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun E β π L N x y wx wy hx ⟨h₀, h₁, l, h₂, h₃⟩ => ?_, ?_⟩
  · have X : Ev E (pair wx wy) () (same wx) .fst 1 := evFst rfl
    have V : Ev E (pair wx wy) y view (.comp .fst .snd) 3 := ⟨_, _, rfl, h₀, le_rfl⟩
    have S : Ev E (pair wx wy) y.said (table fun o u => sized (2 ^ 38) o u.fst) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have M : Ev E (pair wx wy) x.2 asSet (.comp (.comp .snd .snd) .fst) 5 := ⟨_, _, rfl, hx.2.2, le_rfl⟩
    have O := evSeatsTab (k := k) fun z => evOwn V.inRound (ev_snd z.ok)
    have S := evSeatsTab (k := k) (r := sized (2 ^ 38)) fun z => (evGet S.inRound (ev_snd z.ok)).comp (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, p, le_rfl⟩
    have o : ∀ i, (code (y.own i)).size ≤ 2 ^ 38 := fun i => O.fact fun _ p => (p i).1 ▸ (p i).2.trans (by decide)
    have s : ∀ i, (code (y.said i)).size ≤ 2 ^ 38 := fun i => S.fact fun _ p => (p i).1 ▸ (p i).2
    refine (((evPart 0 (u := wx) hx.1 X).two ((M.comp ((sorted_made k).spec E β π x.2)).two ((evCommon V).two ((evList O).two (evList S))))).tag 1
      ?_).le (by simp only [sizes]; omega)
    rintro _ ⟨_, _, rfl, p₀, _, _, rfl, rfl, _, _, rfl, ⟨rfl, p₂⟩, _, _, rfl, rfl, rfl⟩
    obtain ⟨rfl, p₁⟩ := code_of_many p₀
    refine ⟨rfl, ?_⟩
    have a₀ := Nat.mul_le_mul_right (301 + 1) p₀.1
    have a₁ := set_size x.2
    have a₂ := Nat.mul_le_mul_right 258 ((card_le_univ x.2).trans (Fintype.card_fin _).le)
    have a₃ := size_off (l := l) o fun i e => by rw [(h₃ i e).1]; decide
    have a₄ := size_off (l := l) s fun i e => by rw [(h₃ i e).2]; decide
    have a₅ := Nat.mul_le_mul_right (2 ^ 38) h₂
    have : (code y.common).size ≤ 2 ^ 38 := p₂.trans (by decide)
    simp only [Val.size, sizes, wide] at *; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Coordinator
