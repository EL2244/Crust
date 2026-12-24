import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultFix
/-! # The fall of a host -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} (k : Kit G) (ideal : Bool) {F : Finset (Party G)} {S : List (Party G)} {P : List (Party G × OnBytes.Held G)} {l : Link G}

theorem flatMap_kept {α γ : Type} {p : α → Bool} {f g : α → List γ} : ∀ {l : List α}, (∀ x ∈ l, g x = if p x then f x else []) →
    (l.filter p).flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    have := flatMap_kept (l := l) fun y e => h y (List.mem_cons_of_mem _ e)
    cases e : p x <;> simp [e, h x List.mem_cons_self, this]
/-- What the fall fixes for a link that has the task of its session I. -/
def settled (l : Link G) (I : SessionId G) (F : Finset (Party G)) (P : List (Party G × OnBytes.Held G)) : List (ℕ × Disclosure) × List Pad :=
  ((l.rows I F P).flatMap (sets l) ++ (P.lookup l.party).elim [] (own l),
    (l.rows I F P).flatMap fun y => pads l y.1 l.party y.1 y.2.1 ++ pads l y.1 y.1 l.party y.2.2)
theorem fixes_eq {I : SessionId G} (h : l.rid = some I) : l.fixes F P = settled { l with task := I.1 } I F P :=
  (congrArg (Option.elim · _ _) h).trans (Prod.ext (congrArg (· ++ _) (flatMap_kept fun y _ => by simp [sets])) rfl)
theorem fixes_nil (h : ¬ Touched S l) (hs : ∀ I ∈ l.rid, l.party ∈ seats I.1) (sub : ∀ j, ¬ P.lookup j = none → j ∈ S) : l.fixes F P = ([], []) := by
  cases e : l.rid with
  | none => exact congrArg (Option.elim · _ _) e
  | some I =>
    have no (j) (g : j ∈ seats I.1) : P.lookup j = none := by_contra fun u => h ⟨I, e, j, sub j u, g⟩
    have : ({ l with task := I.1 } : Link G).rows I F P = [] := List.filterMap_eq_nil_iff.2 fun o g => by
      simp [no _ (hs I e), no o (List.mem_of_mem_erase (List.mem_of_mem_filter g))]
    rw [fixes_eq e, settled, this, no _ (hs I e)]; rfl
def fixed (n : ℕ) : Cost.Rep (List (ℕ × Disclosure) × List Pad) := fun x w =>
  Cost.both (many setAt n) (many padAt n) x w ∧ x.1.length + x.2.length ≤ n
theorem settled_made : Made (2 ^ 17 + 2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] B (l : Link G) I F S P a u w t, link β l a → l.task = I.1 →
    l.party ∈ seats l.task → rid I u → (∀ j ∈ seats I.1, sized 2 (j ∈ F) (w.get (code j).path)) → shelved B P t → (∀ j, ¬ P.lookup j = none → j ∈ S) →
    ∀ n, n = 156 * reach F S l + (if l.party ∈ S then 65 else 0) + 1 →
    Ev E (pair (pair (pair a u) w) t) (settled l I F P) (fixed n) c (n * (2 ^ 29 + 6 * π)) := by
  apply Exists.intro; refine ⟨fun E β π L B l I F S P a u w t ha e hs hu hw ht sub n hn => ?_, ?_⟩
  · have K := (rows_made k).spec E β π B l I F S P a u w t ha e hs hu hw ht sub
    have few : reach F S l ≤ 256 := List.countP_le_length.trans (by
      have := others_le (link_seat ha).1 hs; rw [List.length_erase_of_mem hs] at this; unfold seats at *; omega)
    have len := K.long
    unfold settled
    generalize l.rows I F P = R, reach F S l = r, ho : (if l.party ∈ S then 65 else 0) = o at *
    have : Has (link β) l a := ⟨ha⟩
    have : Has (shelved B) P t := ⟨ht⟩
    have sum (i : ℕ) : (R.map fun _ => i).sum = R.length * i := by simp
    apply Ev.le
    · apply K.keep
      intro x hx
      have A := evGather (E := E) (v := pair (pair (pair (pair a u) w) t) x) (f := sets l) (p := 377000000 + 5 * π) (fun _ => 152) (ev_snd hx)
        (fun z _ => (((Ev.want (e := l) (r := link β)).two (ev_snd z.ok)).comp (by
          rintro _ ⟨_, _, rfl, p, q⟩; exact (sets_made k).spec E β π l z.a _ _ p q)).le (by omega)) (by simp) (by rw [sum]; omega)
      have Y {v o i j y c₀ c₁ c₂ c₃ c₄ m₀ m₁ m₂ m₃ m₄} (h₀ : Ev E v l (link β) c₀ m₀) (h₁ : Ev E v o (within l.task) c₁ m₁) (h₂ : Ev E v i seat c₂ m₂)
          (h₃ : Ev E v j seat c₃ m₃) (h₄ : Ev E v y arc c₄ m₄) : Ev E v (pads l o i j y) (many padAt 2) _ _ :=
        ((((h₀.two h₁).two h₂).two h₃).two h₄).comp (by
          rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, p₂⟩, p₃⟩, p₄⟩; exact (pads_made k).spec E β π l o i j y _ _ _ _ _ p₀ p₁ p₂ p₃ p₄)
      have C := evGather (E := E) (v := pair (pair (pair (pair a u) w) t) x) (p := 381000000 + 6 * π)
        (f := fun y => pads l y.1 l.party y.1 y.2.1 ++ pads l y.1 y.1 l.party y.2.2) (fun _ => 4) (ev_snd hx) (fun z _ =>
          have : Has (Cost.both seat (Cost.both arc arc)) z.a z.w := ⟨⟨z.ok.1.1, z.ok.2.1⟩⟩
          (evAppend (Y Ev.want Ev.want Ev.want Ev.want Ev.want) (Y Ev.want Ev.want Ev.want Ev.want Ev.want)).le (by
            norm_num [size_lit]; omega)) (by simp) (by rw [sum]; omega)
      have D : Ev E (pair (pair (pair (pair a u) w) t) x) ((P.lookup l.party).elim [] (own l)) (many setAt o) _ (_ + max 1 (o * (2 ^ 22 + 3 * π) + 1) + 11) :=
        Ev.caseOption (r := fun y w => heldAt B true l.party y w ∧ o = 65) (Option.elim · [] (own l)) ((evShelved (B := B) Ev.want Ev.want).as fun _ p => by
          have := sub l.party
          cases g : P.lookup l.party <;> rw [g] at p this
          exacts [p, ⟨p.1, p.2, ho ▸ if_pos (this nofun)⟩]) Cost.evNil fun z => (((Ev.want (e := l) (r := link β)).two (ev_snd z.ok.1)).comp (r' := many setAt 65) (by
            rintro _ ⟨_, _, rfl, p, q⟩; exact (own_made k).spec E β π B l z.a _ _ p q)).mono (fun _ p => z.ok.2 ▸ p) (by rw [z.ok.2]; omega)
      rw [sum] at A C
      apply (((evAppend A D).two C).mono ?_ ?_).le (n := R.length * (59000000000 + 784 * π) + o * (2 ^ 22 + 3 * π) + 2 ^ 12) le_rfl
      · rintro _ ⟨_, _, rfl, p, q⟩
        have := p.1; have := q.1
        exact ⟨⟨p.le (by omega), q.le (by omega)⟩, by omega⟩
      · have := Nat.mul_le_mul_left R.length (show (R.length * 152).size ≤ 16 from Nat.size_le.2 (by omega))
        norm_num; ring_nf at *; omega
    · have := Nat.mul_le_mul_right π len
      subst hn; ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
theorem fixes_made : Made (2 ^ 18) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] B (l : Link G) F S P t w, shelved B P t →
    (∀ j, ¬ P.lookup j = none → j ∈ S) → falling β F l w → Ev E (pair t w) (l.fixes F P) (fixed (load F S l)) c (load F S l * (2 ^ 29 + 6 * π) + 20) :=
  ⟨_, fun E β π _ B l F S P t w ht sub ⟨I, e, ha, hs, hu, hw, _⟩ => fixes_eq e ▸ (evAfter ((settled_made k).spec E β π B _ I F S P _ _ _ t ha rfl hs hu hw ht
    sub _ (congrArg (Option.elim · _ _) e)) (c' := .pair (.pair (.pair (.comp (placeCode 0) .snd) (.comp (placeCode 1) .snd)) (.comp (placeCode 2) .snd)) .fst)
    (k := 19) rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem load_le {β w} [Adaptive.Code.Fair G] (h : falling β F l w) : 1 ≤ load F S l ∧ load F S l ≤ 2 ^ 16 := by
  obtain ⟨I, e, ha, hs, -⟩ := h
  have := others_le (link_seat ha).1 hs
  rw [List.length_erase_of_mem hs] at this
  have := List.countP_le_length (l := seats I.1) (p := fun o => o ≠ l.party ∧ o ∉ F ∧ l.party ∉ F ∧ (l.party ∈ S ∨ o ∈ S))
  rw [load, show l.rid = _ from e, Option.elim]; split_ifs <;> omega
/-- A place that falls, with what the steps hold of it. -/
def fell (B : ℕ) (S : List (Party G)) : Cost.Rep (Party G × OnBytes.Held G) := fun y w => (seat y.1 w.fst ∧ heldAt B ideal y.1 y.2 w.snd) ∧ y.1 ∈ S
theorem set_made : Made (2 ^ 19 + 2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] B (L : List (Link G)) F S P n u w, many (fell ideal B S) n P u →
    n ≤ 2 ^ 16 → many (falling β F) (2 ^ 300) (L.filter (Touched S)) w → (∀ l ∈ L, ∀ I ∈ l.rid, l.party ∈ seats I.1) →
    ∀ X N, X = (if ideal then L.map (·.fixes F P) else []) → N = ((L.filter (Touched S)).map (load F S)).sum →
    Ev E (pair u w) (X.flatMap (·.1), X.flatMap (·.2)) (fun x t => fixed N x t ∧ N < 2 ^ 320) c (N * (2 ^ 30 + 2 ^ 12 + 12 * π) + 2 ^ 27) := by
  apply Exists.intro; refine ⟨fun E β π _ B L F S P n u w hu hn hw hs X N hX hN => ?_, ?_⟩
  · have sub (j) (e : ¬ P.lookup j = none) : j ∈ S := by
      obtain ⟨y, g⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 g
      exact (Counted.Programs.held_of_many hu (j, y) (by simp)).choose_spec.2
    have le (l) (e : l ∈ L.filter (Touched S)) := load_le (S := S) (Counted.Programs.held_of_many hw l e).choose_spec
    have few : N < 2 ^ 320 := by
      have := List.sum_le_card_nsmul ((L.filter (Touched S)).map (load F S)) (2 ^ 16) (List.forall_mem_map.2 fun l e => (le l e).2)
      have := hw.1
      simp only [List.length_map, smul_eq_mul] at *; omega
    have eq {γ : Type} (f : List (ℕ × Disclosure) × List Pad → List γ) (e : f ([], []) = []) (i : ideal) :
        X.flatMap f = (L.filter (Touched S)).flatMap fun l => f (l.fixes F P) := by
      rw [hX, if_pos i, List.flatMap_map]
      exact (flatMap_kept fun l g => by split_ifs with d; exacts [rfl, by rw [fixes_nil (by simpa using d) (hs l g) sub, e]]).symm
    have := Nat.size_le.2 (show n < 2 ^ 17 by omega)
    have := Nat.mul_le_mul hn (show 2 * 257 + 2 * n.size + 66 ≤ 614 by omega)
    apply Ev.le
    · apply ((flag_made ideal).spec E _).branch (fun _ => test_bool); swap
      · exact fun i => ⟨pair (num 0) (num 0), 3, (rfl : run E (.pair (.num 0) (.num 0)) _ = _), by
          rw [hX, if_neg i]; exact ⟨⟨⟨many_nil.2 rfl, many_nil.2 rfl⟩, Nat.zero_le _⟩, few⟩, le_rfl⟩
      intro i
      apply (evIndex (r := heldAt B true) (c := .fst) (m := 1) ⟨_, _, rfl, many_mono (fun _ _ p => i ▸ p.1) hu hu.1, le_rfl⟩).keep
      intro t ht
      have K {γ : Type} {r : Cost.Rep γ} (f : List (ℕ × Disclosure) × List Pad → List γ) (c : Code)
          (h : ∀ n x w, fixed n x w → Ev E w (f x) (many r n) c 1) := evGather (E := E) (v := pair (pair u w) t) (p := 2 ^ 29 + 6 * π + 30) (c := .comp .snd .fst)
        (m := 3) (f := fun l => f (l.fixes F P)) (load F S) ⟨_, _, rfl, hw, le_rfl⟩ (fun z e =>
          ((evAfter ((fixes_made k).spec E β π B z.a F S P t z.w ht sub z.ok) (c' := .pair (.comp .snd .fst) .snd) rfl).comp (h _ _)).le (by
            have := (le _ e).1; rw [Nat.mul_add _ _ 30]; omega)) (fun l e => (le l e).1) (hN ▸ few)
      rw [eq _ rfl i, eq _ rfl i]
      refine ((K (·.1) .fst fun _ _ _ p => ⟨_, _, rfl, p.1.1, le_rfl⟩).two (K (·.2) .snd fun _ _ _ p => ⟨_, _, rfl, p.1.2, le_rfl⟩)).as ?_
      rintro _ ⟨_, _, rfl, p, q⟩
      refine ⟨⟨⟨hN ▸ p, hN ▸ q⟩, ?_⟩, few⟩
      simp only [hN, List.length_flatMap, ← List.sum_map_add]
      refine List.sum_le_sum fun l e => ?_
      obtain ⟨x, g⟩ := Counted.Programs.held_of_many hw l e
      obtain ⟨_, _, -, p, -⟩ := ((fixes_made k).spec E β π B l F S P t x ht sub g).out
      exact p.2
    · rw [← hN]; ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable {E : Library} {δ φ} {β B N : ℕ} {v w : Val} {h : Party G}
theorem exFell (e : seat h w ∧ h ∈ S) : Cost.Ex E δ (lowPort G β φ B ideal) (pair v w) ((h, ·) <$> bare (.fall h)) (fell ideal B S)
    (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (sendCode 0 (.pair (.num 10) .snd)))) (φ.move + 410) :=
  exLe (exMap (exBare (x := .fall h) 10 270 ((evTag 10).two (ev_snd e.1)) (by
    rintro _ ⟨_, _, rfl, rfl, rfl, p⟩; exact ⟨rfl, rfl, by norm_num [Val.size, size_lit] at *; omega⟩)) fun y =>
      ⟨pair w y.w, 5, rfl, ⟨⟨e.1, y.ok⟩, e.2⟩, le_rfl⟩) (by norm_num [beneathPort, port, size_lit]; omega)
theorem exLeak [Adaptive.Code.Fair G] {y u a z} (e : fixed N y w ∧ N < 2 ^ 320) : Cost.Ex E δ (lowPort G β φ B ideal) (pair (pair (tuple [u, code h, a, v]) z) w)
    (safely (.fall h y.1 y.2)) (secReply B (.fall h [] [])) (sendCode 1 (.pair (.num 28) (.pair (.comp (placeCode 1) (.comp .fst .fst))
      (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.num 0)))))) (N * (2 ^ 31 + 1 + φ.sec) + φ.sec + 500) := by
  obtain ⟨⟨⟨p, q⟩, g⟩, g'⟩ := e
  have := many_size p; have := many_size q; have := seat_size h; have := Nat.mul_le_mul_right (2 ^ 31 + 1) g; have := Nat.mul_le_mul_right φ.sec g
  exact exLe (exSec (x := .fall h y.1 y.2) (N * (2 ^ 31 + 1) + 300) (y := ()) (r := fun _ t => t = tuple [num 28, code h, w.fst, w.snd])
    ⟨_, _, rfl, rfl, le_rfl⟩ (by
      rintro _ rfl; exact ⟨⟨_, _, rfl, p.le le_rfl, q.le le_rfl, by omega⟩, by (conv_lhs => norm_num [tuple, Val.size, size_lit]); omega⟩)) (by
    conv_lhs => norm_num [secFee, size_lit]
    ring_nf at *; omega)
end
abbrev fallen (π : ℕ) (φ : Fees) (n N : ℕ) : ℕ := n * (φ.move + 2 ^ 11) + N * (2 ^ 32 + 12 * π + φ.sec) + φ.sec + 2 ^ 28
theorem fall_made : Made (2 ^ 19 + 2 ^ 11) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B h S F (L : List (Link G)) w,
    vaultCall β (.fall h S F L) w → Cost.Ex E δ (lowPort G β φ B ideal) w (Vault.answer ideal (.fall h S F L)) (vaultReply B (.fall h S F L)) c
      (fallen π φ S.length ((L.filter (Touched S)).map (load F S)).sum) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ B h S F L w ⟨a, u, e, ha, _, hu, hs⟩ => ?_, ?_⟩
  · subst e
    have len := ha.1
    have := Nat.mul_le_mul_left S.length (Nat.size_le.2 (show S.length < 2 ^ 17 by omega))
    generalize hN : ((L.filter (Touched S)).map (load F S)).sum = N
    apply exLe
    · apply exBind (exMapM (r := fun j w => seat j w ∧ j ∈ S) (r' := fell ideal B S) (c := placeCode 2) (m := 5)
        ⟨_, _, rfl, many_imp ha fun _ g _ p => ⟨p, g⟩, le_rfl⟩ fun z => exFell ideal z.ok)
      intro x
      apply exMap (Ex.once (fun y : _ × _ => safely (.fall h y.1 y.2)) (evAfter ((set_made k ideal).spec E β π B L F S x.a _ x.w u x.ok len hu hs _ N rfl hN.symm)
        (c' := .pair .snd (.comp (placeCode 3) .fst)) rfl) fun y => exLeak ideal y.ok)
      intro y
      have M := Ev.revMap (E := E) (v := pair (pair (tuple [num 9, code h, a, u]) x.w) y.w) (c := .comp .snd .fst) (m := 3) (s := sized (B + 258))
        (f := fun z => (z.1, Counted.points z.2.online z.2.stored)) ⟨_, _, rfl, x.ok, le_rfl⟩ fun z =>
          ⟨pair z.w.fst (place 3 z.w.snd), _, (rfl : run E (.pair (.comp .fst .snd) (.comp (placeCode 3) (.comp .snd .snd))) _ = _),
            ⟨by rw [z.ok.1.1.1, z.ok.1.2.1.1]; rfl, by have := z.ok.1.1.2; have := z.ok.1.2.1.2; simp only [Val.size]; omega⟩, le_rfl⟩
      have M' := M.revAppend (Cost.evNil (k := 0))
      rw [List.reverse_reverse, List.append_nil] at M'
      refine ((ev_snd y.ok).two M'.coded).as ?_
      rintro _ ⟨_, _, rfl, ⟨rfl, p⟩, rfl, q⟩
      have := Nat.mul_le_mul_right (B + 258 + 1) len
      exact ⟨by simp only [Counted.exposed, List.map_map]; rfl, by simp only [Val.size, Nat.add_zero] at *; omega⟩
    · norm_num [fallen, beneathPort, port, size_lit]; ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
